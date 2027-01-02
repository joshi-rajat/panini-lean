import Panini.Whole.Unknown
import Panini.Whole.FordWord

/-!
# Detecting a competing reading when the intended stem is unknown

Fix a case, gender and count in the ordinary short-a model.  A surface
word determines the spelling of its stem.  It need not determine which
analysis supplied that stem.  We use this distinction to test the
alternative interpretations of 3.3.120 when *several* analyses are
available for the same observation.

As in FordWord and Grammar.Paradigm, use precomposed IAST, a pause after
the word and no accents. Alternative analyses are supplied, not inferred
from a text. Additional stems may come from any source. The short-a
parser rejects out-of-domain spellings and all alternatives here use
the same nominal paradigm. Compare the reading of 3.3.120 documented
in Panini.Whole.FordWord.
-/

namespace Panini.Whole.NamePool
open Batch Grammar Integration
open B063 (Case Count)
open Paradigm (Gender)

def width (g : Gender) (c : Case) (n : Count) :=
  ((Paradigm.tails g false c n).headD "").data.length

/-- Retroflexion and the two pause variants preserve the ending width. -/
theorem uniform (g : Gender) (live : Bool) (c : Case) (n : Count) :
    ∀ t ∈ Paradigm.tails g live c n, t.data.length = width g c n := by
  cases g <;> cases live <;> cases c <;> cases n <;> decide +kernel

def forms (s : String) (g : Gender) (c : Case) (k : Nat) :=
  (Nominal.grammar false).outputs ⟨s,g,c,k⟩

def cut (g : Gender) (c : Case) (k : Nat) (w : String) :=
  Unknown.restore w (width g c ((NumberCase.number? k).getD .sg))

-- connects: Panini.Whole.Unknown | Panini.Whole.Nominal | recover | Case, gender and count fix one cut even where more than one ending is possible.
theorem recover {s g c k w} (h : w ∈ forms s g c k) : cut g c k w = s := by
  rw [forms, Nominal.agreement] at h
  cases hb : Retroflex.base? s with
  | none => simp [Paradigm.derive?,hb] at h
  | some b =>
    cases hn : NumberCase.number? k with
    | none => simp [Paradigm.derive?,hb,hn] at h
    | some n =>
      simp [Paradigm.derive?,hb,hn,Paradigm.forms] at h
      obtain ⟨t,ht,rfl⟩ := h
      simp only [cut,hn,Option.getD_some,← uniform _ _ _ _ _ ht]
      exact Unknown.restores hb t

/-- One cut followed by replay. Invalid words and zero counts fail. -/
def decode (g : Gender) (c : Case) (k : Nat) (w : String) :=
  let s := cut g c k w
  if w ∈ forms s g c k then some s else none

theorem decode_iff (g : Gender) (c : Case) (k : Nat) (w s : String) :
    decode g c k w = some s ↔ w ∈ forms s g c k := by
  unfold decode
  dsimp
  constructor
  · split
    · intro h
      rw [← Option.some.inj h]
      assumption
    · simp
  · intro h
    rw [recover h,if_pos h]

def words (xs : List String) (g : Gender) (c : Case) (k : Nat) :=
  xs.flatMap fun s => forms s g c k

theorem progress (s : String) (g : Gender) (c : Case) (k : Nat) :
    (∃ w, w ∈ forms s g c k) ↔ (∃ b, Nominal.BaseOf s b) ∧ 0 < k := by
  simp only [forms,Nominal.agreement,Paradigm.derive?,← Nominal.parse_iff]
  have hk := (NumberCase.count_iff k).1
  cases hb : Retroflex.base? s <;> cases hn : NumberCase.number? k <;>
    simp [hn,hb] at hk ⊢
  all_goals first | omega | exact ⟨fun _ => by omega,fun _ => ⟨_,Paradigm.form_mem ..⟩⟩

/-- A competing stem is observable exactly when it is well formed, the
count is positive and no rival supplies that very stem. Multiplicity
and order of the analyses are deliberately ignored. -/
theorem separates (xs ys : List String) (g : Gender) (c : Case) (k : Nat) :
    (∃ w, w ∈ words xs g c k ∧ w ∉ words ys g c k) ↔
      0 < k ∧ ∃ s ∈ xs, s ∉ ys ∧ ∃ b, Nominal.BaseOf s b := by
  constructor
  · rintro ⟨w,p,q⟩
    obtain ⟨s,h,v⟩ := List.mem_flatMap.mp p
    obtain ⟨b,j⟩ := (progress s g c k).mp ⟨w,v⟩
    exact ⟨j,s,h,fun r => q (List.mem_flatMap.mpr ⟨s,r,v⟩),b⟩
  · rintro ⟨j,s,h,r,b⟩
    obtain ⟨w,v⟩ := (progress s g c k).mpr ⟨b,j⟩
    refine ⟨w,List.mem_flatMap.mpr ⟨s,h,v⟩,fun q => ?_⟩
    obtain ⟨s',m,u⟩ := List.mem_flatMap.mp q
    exact r (((recover u).symm.trans (recover v)) ▸ m)

open Certified.InstrumentNames ReadingContrast

structure Analysis where
  frame : Frame
  transitive : Bool

def candidates (b : Bool) (other : List String) (xs : List Analysis) :=
  other ++ xs.flatMap fun a => FordWord.stems b a.frame a.transitive

def run (b : Bool) (other : List String) (xs : List Analysis) (c : Case) (k : Nat) :=
  words (candidates b other xs) .masc c k

def Name (a : Analysis) :=
  IL a.frame ∧ a.frame.site.left = "ava" ∧ a.frame.site.root = "tṝ" ∧
  a.frame.naming = true

def Crossing (xs : List Analysis) := ∃ a ∈ xs, RiverException a.frame

def Hidden (other : List String) (xs : List Analysis) :=
  "avatāra" ∈ other ∨ ∃ a ∈ xs, Name a

theorem strict_iff (other : List String) (xs : List Analysis) :
    "avatāra" ∈ candidates false other xs ↔ Hidden other xs := by
  simp only [candidates,List.mem_append,Hidden,List.mem_flatMap,FordWord.stems_iff]
  apply or_congr Iff.rfl
  refine exists_congr (fun a => and_congr_right (fun _ => ?_))
  by_cases h : a.frame.site.root = "tṝ"
  · simp [FordWord.Allowed,FordWord.base,h,Name]
  · simp [FordWord.base,h,Name]

theorem extra (other : List String) (xs : List Analysis) (s : String) :
    s ∈ candidates true other xs ↔ s ∈ candidates false other xs ∨
      (Crossing xs ∧ s = "avatāra") := by
  simp only [candidates,List.mem_append,List.mem_flatMap,FordWord.stems_iff]
  constructor
  · rintro (h|⟨a,h,(n|⟨_,r⟩),e⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨a,h,.inl n,e⟩)
    · refine .inr ⟨⟨a,h,r⟩,?_⟩
      rw [e,FordWord.base,if_pos r.2.1]
      rfl
  · rintro ((h|⟨a,h,(n|⟨u,_⟩),e⟩)|⟨⟨a,h,r⟩,rfl⟩)
    · exact .inl h
    · exact .inr ⟨a,h,.inl n,e⟩
    · cases u
    · refine .inr ⟨a,h,.inr ⟨rfl,r⟩,?_⟩
      rw [FordWord.base,if_pos r.2.1]
      rfl

/-- Identify every extra spelling, even in the two-output ablative cell. -/
-- connects: Panini.Whole.FordWord | Panini.Whole.Unknown | difference_iff | A recovered avatāra can separate the river reading only if no ordinary candidate supplies the same stem.
theorem difference_iff (other : List String) (xs : List Analysis) (c : Case) (k : Nat)
    (w : String) :
    (w ∈ run true other xs c k ∧ w ∉ run false other xs c k) ↔
    Crossing xs ∧ ¬ Hidden other xs ∧ w ∈ forms "avatāra" .masc c k := by
  constructor
  · rintro ⟨h,n⟩
    obtain ⟨s,e,t⟩ := List.mem_flatMap.mp h
    rcases (extra ..).mp e with m|⟨r,rfl⟩
    · exact False.elim (n (List.mem_flatMap.mpr ⟨s,m,t⟩))
    exact ⟨r,fun u => n (List.mem_flatMap.mpr ⟨_,(strict_iff ..).mpr u,t⟩),t⟩
  · rintro ⟨r,n,t⟩
    refine ⟨List.mem_flatMap.mpr ⟨_,(extra ..).mpr (.inr ⟨r,rfl⟩),t⟩,fun h => ?_⟩
    obtain ⟨s,e,u⟩ := List.mem_flatMap.mp h
    exact n ((strict_iff ..).mp (((recover u).symm.trans (recover t)) ▸ e))

theorem observable (other : List String) (xs : List Analysis) (c : Case) (k : Nat) :
    (∃ w, w ∈ run true other xs c k ∧ w ∉ run false other xs c k) ↔
      Crossing xs ∧ ¬ Hidden other xs ∧ 0 < k := by
  have accepted : Nominal.BaseOf "avatāra" "avatār" := by
    rw [← Nominal.parse_iff]
    decide +kernel
  simp only [difference_iff,exists_and_left]
  simp [progress,show ∃ b, Nominal.BaseOf "avatāra" b from ⟨_,accepted⟩]

def ford : Analysis := ⟨FordWord.river,true⟩
def name : Analysis := ⟨exampleFrame "ava" "tṝ" .locus,true⟩
def spread : Analysis := ⟨exampleFrame "ava" "stṝ" .instrument,false⟩

theorem examples :
    decode .masc .instr 1 "avatāreṇa" = some "avatāra" ∧
    decode .masc .instr 1 "avatārena" = none ∧
    decode .masc .abl 1 "avatārād" = some "avatāra" ∧
    decode .masc .abl 1 "avatārāt" = some "avatāra" ∧
    decode .masc .abl 0 "avatārāt" = none ∧
    run false [] [ford,spread] .nom 1 = ["avastāraḥ"] ∧
    run true [] [ford,spread] .nom 1 = ["avatāraḥ","avastāraḥ"] ∧
    run false [] [ford,name] .nom 1 = ["avatāraḥ"] ∧
    run true [] [ford,name] .nom 1 = ["avatāraḥ","avatāraḥ"] := by
  decide +kernel

end Panini.Whole.NamePool
