import Panini.Whole.TimedIkLaws

/-!
# The accepted step and its complete input domain

Use the same pair of events to time both proposals. The two possible
edits are different even before comparing their phonemes. One emits
two phones, the other emits one. Outside close contact the procedure
returns no edit, which by itself says nothing about possible hiatus.
-/

namespace Panini.Whole.TimedIk
open Certified Batch B126
open Initial (Vowel)

inductive Cause where
  | glide | length
  deriving DecidableEq, Repr

def Permit (t : Timing) (x : Left) (z : Vowel) (d : Cause) (w : Form) :=
  Touch t x ∧ match d with
    | .length => later x z w = true
    | .glide => first x z w = true ∧ ¬ ∃ out, later x z out = true

def selected (x : Left) (z : Vowel) :=
  if together x z then (Cause.length,[stretch x]) else (Cause.glide,slide x z)

def number : Cause → Nat
  | .length => 101
  | .glide => 77

def run (t : Timing) (x : Left) (z : Vowel) :=
  let r := selected x z
  if inGroup (.a,4) z.base && LexicalChanges.gate (ask t x z (number r.1) r.2) then
    some r
  else none

theorem result (t : Timing) (x : Left) (z : Vowel) :
    run t x z = if t.next = t.onset + ticks t x.vowel + (t.scale+1) then
      some (selected x z) else none := by
  have on : inGroup (.a,4) z.base = true :=
    (lookup (by decide : (.a,4) ∈ inventory) _).mpr (Initial.base_mem_aC z)
  have a (d : Cause) : 73 ≤ number d := by cases d <;> decide
  have b (d : Cause) : number d ≤ 157 := by cases d <;> decide
  simp [run,on,contact_iff,a,b,Touch]

theorem license (x : Left) (z : Vowel) (d : Cause) (w : Form) :
    selected x z = (d,w) ↔ match d with
    | .length => later x z w = true
    | .glide => first x z w = true ∧ ¬ ∃ out, later x z out = true := by
  cases d <;> cases h : together x z <;>
    simp [selected,stretch_iff,slide_iff,h] <;> exact eq_comm

-- connects: Panini.Whole.TimedIkContact | Panini.Whole.TimedIkLaws | sound_complete | Exactly the competing glide or contraction survives the timed scope test and homogeneous override.
theorem sound_complete (t : Timing) (x : Left) (z : Vowel) (d : Cause) (w : Form) :
    run t x z = some (d,w) ↔ Permit t x z d w := by
  rw [result,Permit.eq_def,← license]
  unfold Touch
  split <;> simp_all


theorem total (t : Timing) (x : Left) (z : Vowel) :
    (∃ d w, Permit t x z d w) ↔ Touch t x := by
  constructor
  · rintro ⟨_,_,h⟩
    exact h.1
  · intro h
    exact ⟨(selected x z).1,(selected x z).2,h,(license ..).mp rfl⟩

theorem unique {t : Timing} {x : Left} {z : Vowel} {a b : Cause} {u v : Form}
    (f : Permit t x z a u) (g : Permit t x z b v) : a = b ∧ u = v :=
  Prod.mk.inj (Option.some.inj (((sound_complete ..).mpr f).symm.trans
    ((sound_complete ..).mpr g)))

end Panini.Whole.TimedIk
