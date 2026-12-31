import Panini.Whole.WishKrt

/-!
# Check the blessing supplement against the earlier case study

CraftNouns carries the primary derivation and an ordinary control.
WishKrt additionally tests a speaker, an actor, an event, markers and
case. Compare the two where the lexical domains overlap, with subject
singular as the stem-shaped output. The independent skill report can
still license the ordinary i form. It must never be inferred from a wish.
-/

namespace Panini.Whole.WishCompare
open Batch Derivation WishKrt

def matchRoot : Root → Option B039.SimpleRoot
  | .jiv => some .jiv
  | .nand => some .nand
  | .pru => some .pru
  | .sr => some .sr
  | .lu => some .lu
  | .bhu => none

theorem compare (x : Input) (k : B039.SimpleRoot)
    (m : matchRoot x.root = some k) (s : x.slot = .subject) :
    CraftNouns.feminine k .blessing = [result x .blessing] ∧
    CraftNouns.regularWish k = [result x .skill] := by
  unfold result
  rw [s]
  cases e : x.root <;> rw [e] at m <;> cases m <;> exact ⟨rfl,rfl⟩

def receipts (x : Input) (k : B039.SimpleRoot) :=
  (CraftNouns.feminine k .blessing).filter fun w => (grammar.outputs x).contains w

def controls (x : Input) (k : B039.SimpleRoot) :=
  (CraftNouns.regularWish k).filter fun w => (grammar.outputs x).contains w

-- connects: Panini.Derivation.CraftNouns | Panini.Whole.WishKrt | licenses | A blessing admits the protected female partner, while the unprotected candidate requires independent evidence for skill.
theorem licenses (x : Input) (k : B039.SimpleRoot)
    (m : matchRoot x.root = some k) (s : x.slot = .subject) :
    (receipts x k ≠ [] ↔ Eligible x .blessing) ∧
    (controls x k ≠ [] ↔ Eligible x .skill) := by
  obtain ⟨a,b⟩ := compare x k m s
  simp [receipts,controls,a,b,readback]

theorem separates (x : Input) (k : B039.SimpleRoot) (m : matchRoot x.root = some k)
    (s : x.slot = .subject) (h : Eligible x .blessing) :
    receipts x k ≠ [] ∧ (controls x k = [] ↔ ¬Skill x) := by
  obtain ⟨a,b⟩ := licenses x k m s
  refine ⟨a.mpr h,?_⟩
  have q : Eligible x .skill ↔ Skill x := by
    exact ⟨fun t => t.2.2,fun t => ⟨h.1,h.2.1,t⟩⟩
  rw [← q,← b]
  simp

theorem examples :
    receipts (sample .jiv) .jiv = ["jīvakā"] ∧
    receipts (sample .nand) .nand = ["nandakā"] ∧
    controls (sample .jiv) .jiv = [] ∧
    controls (sample .nand) .nand = [] ∧
    receipts (sample .pru) .pru = ["pravakā"] ∧
    controls (sample .pru) .pru = ["pravikā"] := by decide +kernel

end Panini.Whole.WishCompare
