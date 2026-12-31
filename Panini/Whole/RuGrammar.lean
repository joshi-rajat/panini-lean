import Panini.Whole.RuFinish

/-!
# Soundness, completeness and progress of the final-as stage

Use alternative conditions on the initial sounds and register
rather than replaying the procedures to specify a treatment.
-/

namespace Panini.Whole.Ru
open Batch Certified
open B126 (Phone)
open ConsonantChoice (PlaceInText Seen)

def Compulsory (i : Site) :=
  (i.unj = true ∧ ∃ x, i.onset = some x ∧ x.radical = .u) ∨
  zone i.onset = .hash

def Glide (i : Site) (t : Treatment) :=
  ∃ v, t = .glide v ∧ (Compulsory i → v = .lost)

theorem all_glides (i : Site) (t : Treatment) :
    t ∈ fallbacks i ↔ Glide i t := by
  have k : (i.unj && i.onset.any (fun r => r.radical == .u) || zone i.onset == .hash) = true ↔
      Compulsory i := by cases h : i.onset <;> simp [Compulsory,h]
  by_cases h : Compulsory i
  · simp [fallbacks,k,h,Glide]
  · cases t <;> simp [fallbacks,k,h,Glide]
    rename_i v
    cases v <;> simp

def Grade (i : Site) (t : Treatment) :=
  ((∀ g, ¬Reason i.recital g) ∧ t = .absorb) ∨
  ((∃ g, Reason i.recital g) ∧ t = .preserve)

theorem treatment (i : Site) (t : Treatment) :
    t = elision i ↔ Grade i t := by
  rw [Grade,← (elision_iff i).1,← (elision_iff i).2]
  unfold elision
  split <;> simp

def Permitted (p : Policy) (i : Site) (t : Treatment) :=
  match zone i.onset with
  | .pause | .hard => t = Treatment.breath
  | .shortA =>
    if p.access.a ∧ p.preferU then Grade i t else Glide i t
  | .hash =>
    if p.access.hash ∧ p.preferU then t = Treatment.beforeHash else Glide i t
  | .rest => Glide i t

theorem applies (p : Policy) (i : Site) (t : Treatment) :
    t ∈ applyRules p i ↔ Permitted p i t := by
  rw [schedule,Permitted]
  cases zone i.onset <;> simp [predicted,effective,all_glides]
  all_goals split <;> simp [treatment,all_glides]

theorem nonempty (p : Policy) (i : Site) :
    (applyRules p i).length = 1 ∨ (applyRules p i).length = 3 := by
  rw [schedule]
  have h : (fallbacks i).length = 1 ∨ (fallbacks i).length = 3 := by
    unfold fallbacks
    split <;> decide
  cases zone i.onset <;> simp [predicted,h]
  all_goals split <;> simp [h]

def grammar (p : Policy) : Pass Site Treatment String where
  accepts _ := True
  allows i t w := Permitted p i t ∧ w = write i t
  run i := (applyRules p i).map fun t => (t,write i t)
  checked i t w := by simp [applies,eq_comm (a := w),and_left_comm]
  progress i := by
    refine iff_of_true trivial ?_
    have k := nonempty p i
    have m : 0 < (applyRules p i).length := by omega
    obtain ⟨t,h⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos m)
    exact ⟨t,_,(applies ..).mp h,rfl⟩

theorem sound_complete (p : Policy) (i : Site) (w : String) :
    w ∈ (grammar p).outputs i ↔ ∃ t, Permitted p i t ∧ w = write i t :=
  (grammar p).realizes i w

theorem actual (p : Policy) (i : Site) :
    (grammar p).outputs i = (applyRules p i).map (write i) := by
  simp [grammar,Pass.outputs,List.map_map,Function.comp_def]

end Panini.Whole.Ru
