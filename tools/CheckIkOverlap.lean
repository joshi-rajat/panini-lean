import Panini.Whole.IkChainExamples
import Panini.Whole.TimedIkSides

/-!
# When does an overlap of two vowel contacts have two answers?

The two sites are both eligible at the start. Try all 7 × 7 × 13
triples. Lengths distinguish a right-hand glide, which strands the
leftmost vowel, from a right-hand contraction, which leaves a new site.
-/

namespace Panini.Whole.IkChain
open Batch B126 TimedIk
open Initial (Vowel)

def triple (x y : Left) (z : Vowel) : Form :=
  [actual x.vowel, actual y.vowel, actual z]

def classify (y : Left) (z : Vowel) : List (Nat × Form) → Bool
  | [(2,u),(m,v)] =>
    if together y z then m == 2 && u == v else m == 1 && u != v
  | _ => false

def probe (x y : Left) (z : Vowel) :=
  classify y z ((through 3 (triple x y z)).map fun r => (r.1.length,r.2))

def rights : List Vowel :=
  [.a,.«ā»,.i,.«ī»,.u,.«ū»,.«ṛ»,.«ṝ»,.«ḷ»,.e,.o,.ai,.au]

def starts : List Left := [.i,.ii,.u,.uu,.vocalicR,.longR,.vocalicL]

set_option maxHeartbeats 6000000 in
theorem probe_all (x y : Left) :
    rights.all (probe x y) = true := by
  cases x <;> cases y <;> decide +kernel

theorem triple_class (x y : Left) (z : Vowel) :
    classify y z (summaries (triple x y z)) = true := by
  have k := List.all_eq_true.mp (probe_all x y) z (by cases z <;> decide)
  have bound : vowels (triple x y z) ≤ 3 := by
    exact List.countP_le_length
  rw [probe,through_eq _ _ bound] at k
  exact k

def TwoOutputs (w : Form) := ∃ ms u ns v, Derivation w ms u ∧ Derivation w ns v ∧ u ≠ v

theorem multiple (w : Form) : TwoOutputs w ↔
    ∃ i u j v, (i,u) ∈ summaries w ∧ (j,v) ∈ summaries w ∧ u ≠ v := by
  constructor
  · rintro ⟨ms,u,ns,v,a,b,k⟩
    exact ⟨_,_,_,_,(summaries_iff ..).mpr ⟨ms,a,rfl⟩,(summaries_iff ..).mpr ⟨ns,b,rfl⟩,k⟩
  · rintro ⟨i,u,j,v,a,b,k⟩
    obtain ⟨ms,p,_⟩ := (summaries_iff ..).mp a
    obtain ⟨ns,q,_⟩ := (summaries_iff ..).mp b
    exact ⟨ms,u,ns,v,p,q,k⟩

theorem shape {w : Form} {y : Left} {z : Vowel} (k : classify y z (summaries w) = true) :
    ∃ u j v, summaries w = [(2,u),(j,v)] ∧
      ((together y z = true ∧ j = 2 ∧ u = v) ∨
       (together y z = false ∧ j = 1 ∧ u ≠ v)) := by
  unfold classify at k
  split at k
  · rename_i u j v eq
    refine ⟨u,j,v,eq,?_⟩
    cases e : together y z <;> simp_all
  · contradiction

theorem different_iff {w : Form} {y : Left} {z : Vowel}
    (k : classify y z (summaries w) = true) :
    TwoOutputs w ↔ together y z = false := by
  obtain ⟨u,j,v,q,a|a⟩ := shape k
  · obtain ⟨b,rfl,rfl⟩ := a
    simp [multiple,q,b]
  · obtain ⟨b,rfl,c⟩ := a
    rw [multiple, q,iff_true_intro b,iff_true]
    exact ⟨_,_,_,_,List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,c⟩

/-- Non-uniqueness is controlled by the family of the last two vowels. -/
theorem overlap (x y : Left) (z : Vowel) :
    TwoOutputs (triple x y z) ↔ sameFamily y z = false := by
  rw [different_iff (triple_class x y z)]
  simp only [← Bool.not_eq_true,family_iff]

def triples : List (Left × Left × Vowel) :=
  starts.flatMap fun x => starts.flatMap fun y => rights.map fun z => (x,y,z)

theorem inventory (q : Left × Left × Vowel) : q ∈ triples := by
  have a (x : Left) : x ∈ starts := by cases x <;> decide
  have b (z : Vowel) : z ∈ rights := by cases z <;> decide
  rcases q with ⟨x,y,z⟩
  exact List.mem_flatMap.mpr ⟨x,a _,List.mem_flatMap.mpr ⟨y,a _,List.mem_map.mpr ⟨z,b _,rfl⟩⟩⟩

def diverging (q : Left × Left × Vowel) := !together q.2.1 q.2.2

theorem diverging_iff (x y : Left) (z : Vowel) :
    diverging (x,y,z) = true ↔ TwoOutputs (triple x y z) := by
  rw [different_iff (triple_class x y z)]
  simp [diverging]

set_option maxHeartbeats 2000000 in
theorem totals :
    triples.length = 637 ∧ (triples.filter diverging).length = 518 ∧
    (triples.filter (fun q => !diverging q)).length = 119 := by
  decide +kernel


theorem unique_triples : triples.Nodup := by
  have s : starts.Nodup := by decide
  have r : rights.Nodup := by decide
  rw [triples,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro x _
    rw [List.pairwise_flatMap]
    constructor
    · intro y _
      rw [List.pairwise_map]
      exact r.imp fun h e => h (Prod.mk.inj (Prod.mk.inj e).2).2
    · refine s.imp ?_
      intro a b ne u hu v hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      exact fun e => ne (Prod.mk.inj (Prod.mk.inj e).2).1
  · refine s.imp ?_
    intro a b ne u hu v hv
    obtain ⟨_,_,k⟩ := List.mem_flatMap.mp hu
    obtain ⟨_,_,l⟩ := List.mem_flatMap.mp hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
    exact fun e => ne (Prod.mk.inj e).1

end Panini.Whole.IkChain

#print axioms Panini.Whole.IkChain.overlap
#print axioms Panini.Whole.IkChain.totals
#print axioms Panini.Whole.IkChain.unique_triples

open Panini.Whole.IkChain

open Panini.Whole.TimedIk (longName writeVowel)

def displayPhone (p : Panini.Batch.B126.Phone) : String :=
  match vowel? p with
  | some z => writeVowel z
  | none => longName p

def main (args : List String) : IO Unit := do
  let mut table := #["first,middle,last,left_edits,left_output,right_edits,right_output,agree"]
  let mut differences := 0
  for (x,y,z) in triples do
    let [a,b] := search (triple x y z) | throw <| IO.userError "Expected exactly two histories."
    let l :: _ := a.1 | throw <| IO.userError "Missing first edit."
    let r :: _ := b.1 | throw <| IO.userError "Missing second path."
    unless l.site.1.isEmpty && r.site.1.length == 1 do
      throw <| IO.userError "Wrong initial positions."
    table := table.push <| String.intercalate "," [
      writeVowel x.vowel,writeVowel y.vowel,writeVowel z,
      toString a.1.length,String.join (a.2.map displayPhone),
      toString b.1.length,String.join (b.2.map displayPhone),toString (a.2 == b.2)]
    if a.2 != b.2 then differences := differences + 1
    unless (a.2 != b.2) == diverging (x,y,z) do
      throw <| IO.userError "Family classification disagrees with search."
  unless triples.length == 637 && differences == 518 do
    throw <| IO.userError "Unexpected overlap totals."
  if args.contains "--report" then
    IO.FS.writeFile "reports/ik-overlap.csv" (String.intercalate "\n" table.toList ++ "\n")
  IO.println s!"Checked {triples.length} overlapping triples. In {differences} the outputs differ, in {triples.length - differences} they agree."
