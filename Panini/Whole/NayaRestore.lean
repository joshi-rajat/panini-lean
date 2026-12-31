import Panini.Whole.NayaCore

/-!
# Restore an original ṇ only across a licensing junction

The source must govern the same verb occurrence. Imperative
status does not turn the root into the ending āni of 8.4.16.
-/

namespace Panini.Whole.Naya
open Batch Certified ClusterChanges
open B018 (Pada)

def speak (b : Pre) (i j : Nat) (s : String) :=
  if restored (restore b i j) && s.data.head? == some 'n' then
    b.text ++ String.mk ('ṇ' :: s.data.tail)
  else b.text ++ s

def output : Pre → Pada → String
  | .aa,.parasmai => "ānaya"
  | .aa,.atmane => "ānayasva"
  | .upa,.parasmai => "upanaya"
  | .upa,.atmane => "upanayasva"
  | .pra,.parasmai => "praṇaya"
  | .pra,.atmane => "praṇayasva"
  | .pari,.parasmai => "pariṇaya"
  | .pari,.atmane => "pariṇayasva"

theorem changed (b : Pre) (p : Pada) (i j : Nat) :
    speak b i j (body p) = output b p ↔ i = j ∨ ¬Retracts b := by
  have e : restored (restore b i j) =
      decide (i = j ∧ (b = .pra ∨ b = .pari)) :=
    Bool.eq_iff_iff.mpr (by simp only [retroflex,Retracts,decide_eq_true_eq])
  rw [speak,e]
  by_cases h : i = j
  · subst j
    rw [iff_true_intro (Or.inl rfl : i = i ∨ ¬Retracts b)]
    cases b <;> cases p <;> simp [output,body,Pre.text]
  · simp only [h,false_and,decide_false,Bool.false_and,Bool.false_eq_true,
      if_false,false_or,Retracts]
    cases b <;> cases p <;> decide

theorem prior (b : Pre) (i : Nat) :
    ¬ ImperativeSpec (restore b i i) ∧
    (RestoredSpec (restore b i i) ↔ Retracts b) := by
  rw [← exactRestore.iff_spec,retroflex,← exactImperative.iff_spec]
  simp [imperative,applyVerb,run,restore]

theorem no_memory (b : Pre) (i : Nat) (p : Pada) :
    let stripped := {restore b i i with citation := [lit .n,.plain .ii]}
    ¬ RestoredSpec stripped ∧ (b.text ++ body p = output b p ↔ ¬ Retracts b) := by
  constructor
  · intro k
    obtain ⟨tail,h⟩ := k.2.1.2
    simp [lit] at h
  · simpa [speak,retroflex] using changed b p i (i+1)

end Panini.Whole.Naya
