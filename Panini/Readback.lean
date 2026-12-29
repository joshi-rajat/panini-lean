import Panini.Decode
import Panini.Derivation.SoundReference
import Panini.Priority

/-!
# Which grammar predictions survive a change of sound table?

A compressed layout is an index into the same 41 *sets*. It does not
promise the same sequence, multiplicity or place in the traditional
recitation. Keep the original code and row for disambiguating the name,
then look up its interval in the new layout. Replacing a table this way
preserves clients that inspect membership alone.

For quantity expansion, positions still store representatives of the 42
listed sounds. A long phone has a base in that alphabet. Other potential
notions of expansion or direct storage of 46 different sounds are outside
the claim.
-/

namespace Panini.Readback
open Design
open Batch.B163 (Phone)
open Derivation.SoundReference

def members (xs : List Sound) (ms : List Nat) (c : Code) : List Sound :=
  match locate xs ms c with
  | some w => extract xs w
  | none => []

variable {xs : List Sound} {ms : List Nat}

theorem same (ok : Represents xs ms) {c : Code} (hc : c ∈ inventory) (x : Sound) :
    x ∈ members xs ms c ↔ denote c x := by
  obtain ⟨w,h⟩ := (locate_iff ..).mpr (ok c hc)
  simp only [members,h]
  exact ((locate_sound h).2.2 x).symm

def Expanded (xs : List Sound) (ms : List Nat) : Prop :=
  ∀ c ∈ inventory, ∃ lo hi, hi ∈ ms ∧ ∀ p : Phone,
    denote c p.base ↔ ∃ i, lo ≤ i ∧ i < hi ∧ Occurs xs p.base i

-- coverage: 1.1.69 | expansion_iff | Expanding each position by the shared base projection to 46 phones retains exactly the same feasible representative layouts.
-- connects: Panini.Batch.B163 | Panini.Optimality | expansion_iff | Each listed sound is its own representative. Project all phones in one direction and specialize to listed phones in the other.
theorem expansion_iff (xs : List Sound) (ms : List Nat) : Expanded xs ms ↔ Represents xs ms := by
  constructor
  · intro h c hc
    obtain ⟨lo,hi,m,spec⟩ := h c hc
    exact ⟨lo,hi,m,fun x => spec (.listed x)⟩
  · intro h c hc
    obtain ⟨lo,hi,m,spec⟩ := h c hc
    exact ⟨lo,hi,m,fun p => spec p.base⟩

-- connects: Panini.Design | Panini.Batch.B163 | expanded_budget | The feasible budgets for grouping the 46 phones by their listed bases coincide with the exact four-point frontier.
theorem expanded_budget (slots cuts : Nat) :
    (∃ xs ms, Expanded xs ms ∧ xs.length ≤ slots ∧ ms.length ≤ cuts) ↔ within slots cuts := by
  simp only [expansion_iff]
  exact fits_iff slots cuts

def groupAt (xs : List Sound) (ms : List Nat) (c : Code) (stop : Marker) (p : Phone) : Bool :=
  decide (c.2 ∈ possibleRows c.1 stop) &&
    (members xs ms c).any (fun x => mention .className (.listed x) p)

-- coverage: 1.1.71 | group_eq | For each of the 41 source codes and every marker, including a wrong marker, the new lookup agrees with the resolved class test for all 46 phones.
-- connects: Panini.Derivation.SoundReference | Panini.Decode | group_eq | Retain the original row check. Interpret membership through a new interval, including long vowels by base projection.
theorem group_eq (ok : Represents xs ms) {c : Code} (hc : c ∈ inventory)
    (stop : Marker) (p : Phone) : groupAt xs ms c stop p = group c.1 stop c.2 p := by
  apply Bool.eq_iff_iff.mpr
  simp only [groupAt,group,Bool.and_eq_true,List.any_eq_true,same ok hc,denote]

open Initial

def grades (xs : List Sound) (ms : List Nat) (v : Vowel) : Bool × Bool × Bool :=
  (decide (v = .«ā» ∨ v.base ∈ members xs ms (.ai,4)),
   decide (v = .a ∨ v.base ∈ members xs ms (.e,3)),
   decide (v.base ∈ members xs ms (.i,2)))

-- coverage: 1.1.1 | grades_eq | Expanding aiC in any representing table preserves the vṛddhi test for all modeled vowel lengths.
-- coverage: 1.1.2 | grades_eq | Reading eṄ in a new table preserves the guṇa test with its separate short a.
-- coverage: 1.1.3 | grades_eq | Reading iK in a new table preserves the default grade target class with quantities projected.
-- connects: Panini.Initial | Panini.Decode | grades_eq | Three tests on the 13 vowels use the searched intervals in any encoding.
theorem grades_eq (ok : Represents xs ms) (v : Vowel) :
    grades xs ms v = (vrddhi v,guna v,ik v) := by
  have u := same ok (c := (.ai,4)) (by decide) v.base
  have t := same ok (c := (.e,3)) (by decide) v.base
  have w := same ok (c := (.i,2)) (by decide) v.base
  simp only [grades,vrddhi,guna,ik,u,t,w,denote]

-- coverage: 1.1.7 | cluster_eq | Re-encoding haL preserves the contiguous consonant cluster test on input lists of arbitrary length.
-- connects: Panini.Initial | Panini.Decode | cluster_eq | Cluster detection uses a newly recovered haL, even if the chosen interval contains a different number of h positions.
theorem cluster_eq (ok : Represents xs ms) (input : List Sound) :
    (decide (2 ≤ input.length) && input.all (fun x => decide (x ∈ members xs ms (.h,14)))) =
    cluster input := by
  have eq : (fun x => decide (x ∈ members xs ms (.h,14))) = consonant := by
    funext x
    exact Bool.eq_iff_iff.mpr (by simpa [consonant] using same ok (c := (.h,14)) (by decide) x)
  rw [eq]
  rfl


open Conflict Conflict.Rule

def allowed (xs : List Sound) (ms : List Nat) (s : State) (r : Rule) : Bool :=
  s.vowel == .a && match r with
  | .replace => s.ending == .bhis
  | .lengthen => (members xs ms (.y,8)).contains s.ending.initial
  | .raise => s.ending.plural && (members xs ms (.jh,14)).contains s.ending.initial

def predict (xs : List Sound) (ms : List Nat) (base : String) (p : Priority) (u : Ending) :=
  let s := start u
  let rs := rules.filter (allowed xs ms s)
  ((rs.filter fun r => rs.all fun q => p q ≤ p r).map (effect s)).map (display base)

-- coverage: 7.3.102 | allowed_eq | Testing the yaÑ onset against a reassigned interval preserves lengthening eligibility on every modeled state.
-- coverage: 7.3.103 | allowed_eq | Testing the jhaL onset against a reassigned interval preserves the plural raising condition on every modeled state.
-- connects: Panini.Conflict | Panini.Decode | allowed_eq | Neither the multiplicity nor order of the members in a new yaÑ or jhaL interval changes candidate selection.
theorem allowed_eq (ok : Represents xs ms) (s : State) :
    allowed xs ms s = enabled s := by
  have eq (c : Code) (hc : c ∈ inventory) (x : Sound) :
      (members xs ms c).contains x = (decode c.1 c.2).contains x :=
    Bool.eq_iff_iff.mpr (by simpa using (same ok hc x))
  funext r
  cases r <;> simp only [allowed,enabled,eq (.y,8) (by decide),eq (.jh,14) (by decide)]

-- coverage: 7.1.9 | predict_eq | With bhis replacement competing against the two vowel changes, every re-encoding preserves the entire ordered list of predictions for every scoring policy, including ties.
-- connects: Panini.Conflict | Panini.Decode | predict_eq | Substitute two independently recovered intervals in candidate generation and keep all highest-ranked effects.
theorem predict_eq (ok : Represents xs ms) (base : String) (p : Priority) (u : Ending) :
    predict xs ms base p u = forms base p u := by
  simp only [predict,allowed_eq ok,forms,outcomes,Conflict.candidates]

-- coverage: 1.4.2 | identification | For this three-rule subsystem the two supplied mantra targets impose exactly the same strict ranking on every representing layout.
-- connects: Panini.Conflict | Panini.Decode | identification | The surface constraints on the two mantra forms are invariant under arbitrary changes of interval table.
theorem identification (ok : Represents xs ms) (p : Priority) :
    (predict xs ms "mantr" p .bhis = [some "mantraiḥ"] ∧
     predict xs ms "mantr" p .bhyas = [some "mantrebhyaḥ"]) ↔
    p lengthen < p raise ∧ p raise < p replace := by
  rw [predict_eq ok,predict_eq ok,mantra_priority_iff]

-- connects: Panini.Priority | Panini.Decode | identifies_iff | Even the smallest distinguishing test sets for the strict ranking are invariant under re-encoding.
theorem identifies_iff (ok : Represents xs ms) (tests : List Ending) :
    (∀ p : Priority,
      (∀ u ∈ tests, predict xs ms "mantr" p u = predict xs ms "mantr" rightFirst u) →
      p lengthen < p raise ∧ p raise < p replace) ↔
    Ending.bhis ∈ tests ∧ Ending.bhyas ∈ tests := by
  simp only [predict_eq ok]
  exact PriorityStudy.identifies_iff tests

end Panini.Readback
