import Panini.Whole.DeclFast
import Panini.Whole.DeclStateRank

/-!
# Selecting readings of an unspaced clause

A finite machine tests the observable nominal tags in order. Its initial
transition sees the same first-word flag as the nominal scanner. It can
reject a transition or decline a completed sequence. These are selection
criteria supplied by the caller. The underlying grammatical analysis,
including its agreement requirement, remains that of DeclInverse.

Recover the verb and adverb tail once. Count or retrieve directly in the
state-indexed chart for the remaining nonempty text. Positions start at
zero in the filtered order. Neither operation constructs the full list.
-/

namespace Panini.Whole.DeclQuery
open Batch Certified
open DeclListen (Reading header)
open DeclChunk (Tag)
open DeclState (Machine allows)
open DrinkGrade (Cue)
open Sight (Event)
open B063 (Count)

variable {σ : Type} (a : Machine Tag σ) (s : σ)

def read (w : String) : List Reading :=
  (DeclListen.read w).filter fun r => allows a s true r.1

theorem sublist (w : String) : List.Sublist (read a s w) (DeclListen.read w) :=
  List.filter_sublist

theorem distinct (w : String) : (read a s w).Nodup :=
  (sublist a s w).nodup (DeclListen.distinct w)

theorem read_iff (t : Tense.Calendar) (p : Tense.Present t) (w : String) (zs : List Tag)
    (q : Cue) (e : Event) (m : Count) :
    (zs,q,e,m) ∈ read a s w ↔
      DeclInverse.Realizes t w zs q e m ∧ allows a s true zs = true := by
  simp only [read,List.mem_filter,DeclInverse.inverse,p,true_and]

variable [DecidableEq σ]

def count (w : String) : Nat :=
  match header w with
  | none => 0
  | some (u,_,_,m) =>
    if u = "" then 0 else DeclState.count (DeclChunk.read m) a s true u.data

def unrank (w : String) (k : Nat) : Option Reading :=
  (header w).bind fun h => if h.1 = "" then none else
    (DeclStateRank.unrank (DeclChunk.read h.2.2.2) a s true h.1.data k).map (·,h.2)

theorem exact (w : String) : count a s w = (read a s w).length := by
  unfold count read DeclListen.read
  cases header w with
  | none => rfl
  | some h =>
    rcases h with ⟨u,q,e,m⟩
    by_cases ne : u = "" <;>
      simp [ne,DeclState.exact,DeclListen.blocks,List.filter_map,Function.comp_def]

theorem count_le (w : String) : count a s w ≤ DeclFast.count w := by
  rw [exact,DeclFast.exact]
  exact (sublist a s w).length_le

theorem at_index (w : String) (k : Nat) : unrank a s w k = (read a s w)[k]? := by
  unfold unrank read DeclListen.read
  cases header w with
  | none => simp
  | some h =>
    rcases h with ⟨u,q,e,m⟩
    by_cases ne : u = "" <;>
      simp [ne,DeclStateRank.exact,DeclListen.blocks,List.filter_map,Function.comp_def]

theorem outside (w : String) (k : Nat) : unrank a s w k = none ↔ count a s w ≤ k := by
  rw [at_index,exact,List.getElem?_eq_none_iff]

-- connects: Panini.Whole.DeclStateRank | Panini.Whole.DeclInverse | gets | Retrieve exactly the clause readings with a consistent participant assignment whose nominal tags pass the finite machine.
theorem gets (t : Tense.Calendar) (p : Tense.Present t) (w : String) (zs : List Tag)
    (q : Cue) (e : Event) (m : Count) :
    (∃ k, unrank a s w k = some (zs,q,e,m)) ↔
      DeclInverse.Realizes t w zs q e m ∧ allows a s true zs = true := by
  simp only [at_index,← List.mem_iff_getElem?,read_iff a s t p]

theorem unique {w : String} {r : Reading} {i j : Nat}
    (h : unrank a s w i = some r) (k : unrank a s w j = some r) : i = j := by
  rw [at_index] at h k
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp h
  exact List.getElem?_inj hi (distinct a s w) (h.trans k.symm)

theorem positive (t : Tense.Calendar) (p : Tense.Present t) (w : String) :
    0 < count a s w ↔
      ∃ zs q e m, DeclInverse.Realizes t w zs q e m ∧ allows a s true zs = true := by
  simp only [exact,List.length_pos_iff_exists_mem,Prod.exists,read_iff a s t p]

theorem rejected (t : Tense.Calendar) (p : Tense.Present t) (w : String) :
    count a s w = 0 ↔
      ¬∃ zs q e m, DeclInverse.Realizes t w zs q e m ∧ allows a s true zs = true := by
  rw [← positive a s t p w]
  omega

/- A sample query keeps readings whose nominal tags have a common gender.
For tee there are two single-tag and four two-tag readings. Exactly the two
mixed pairs are removed. An empty nominal region remains inadmissible even
though the machine itself would accept an empty sequence. -/
private def sameGender : Machine Tag (Option Grammar.Paradigm.Gender) where
  states := [none,some .masc,some .neuter]
  covers u := by cases u with
    | none => decide
    | some g => cases g <;> decide
  step u _ z := if u = none ∨ u = some z.gender then some (some z.gender) else none
  accept _ := true

example :
    DeclFast.count "teetrapaśyati" = 6 ∧
    count sameGender none "teetrapaśyati" = 4 ∧
    count sameGender (some .masc) "teetrapaśyati" = 2 ∧
    unrank sameGender none "teetrapaśyati" 0 =
      some ([⟨"t",.masc,.locus,.sg⟩,⟨"",.masc,.locus,.sg⟩],.place,.see,.sg) ∧
    unrank sameGender none "teetrapaśyati" 4 = none ∧
    count sameGender none "trapaśyati" = 0 := by
  rw [outside,at_index]
  decide +kernel

end Panini.Whole.DeclQuery
