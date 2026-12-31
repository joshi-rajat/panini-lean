import Panini.Whole.NearRepeat
import Panini.Whole.RuGrammar

/-!
# Both copies of adhas must reach external sandhi

Start from adhas adhas. The new second occurrence is low. This
matters for the Yajus exception with dh after initial a. Retain
the second final s for the next, independent contact.
-/

namespace Panini.Whole.Near
open Batch Certified
open Repetition (Form Nearness)

structure Manner where
  left : Option Nat := none
  right : Option Nat := none
  yajus : Bool := false
  deriving DecidableEq, Repr

def Holds (m : Manner) := (∃ j, m.left = some j ∧ m.right = some j) ∨ m.yajus = true

def castTone : B183.Tone → Hiatus.Tone
  | .udatta => .high
  | .anudatta => .low
  | .svarita => .svarita

def middle (m : Manner) (p : Echo.Pair) : Ru.Site :=
  let t := (p.lower.head?.map castTone).getD .unspecified
  {body := "adh",right := [.p .a,.p .dh,.p .a,.p .s],
    context := {left := "adhas",right := "adhas",tone := t, leftQuarter := m.left,rightQuarter := m.right,yajus := m.yajus}}

theorem low {i p} (a : (.adhas,p) ∈ generate i) (m : Manner) :
    (middle m p).recital.tone = .low := by
  rw [Ru.Site.recital,middle,(recover a).1]
  rfl

theorem why {i p} (a : (.adhas,p) ∈ generate i) (m : Manner) (g : Ru.Ground) :
    Ru.Reason (middle m p).recital g ↔
      (g = .line ∧ ∃ j, m.left = some j ∧ m.right = some j) ∨
      (g = .velar ∧ m.yajus = true) := by
  cases g <;> simp only [Ru.Reason,low a m] <;>
    simp [Ru.SameQuarter,Ru.Site.recital,middle,B126.Phone.radical]

theorem preservation {i p} (a : (.adhas,p) ∈ generate i) (m : Manner) :
    Ru.elision (middle m p) = .preserve ↔ Holds m := by
  rw [(Ru.elision_iff _).2]
  simp only [why a m,Holds]
  exact ⟨fun ⟨_,k⟩ => k.imp And.right And.right,
    fun k => k.elim (fun h => ⟨.line,.inl ⟨rfl,h⟩⟩) (fun h => ⟨.velar,.inr ⟨rfl,h⟩⟩)⟩

def unmerged (m : Manner) :=
  (m.left.isSome && m.left == m.right) || m.yajus

theorem unmerged_iff (m : Manner) : unmerged m = true ↔ Holds m := by
  cases k : m.left <;> simp [unmerged,Holds,k,eq_comm (a := m.right)]

def inside (m : Manner) := if unmerged m then "adhoadhas" else "adhodhas"

-- connects: Panini.Whole.NearRepeat | Panini.Whole.RuGrammar | adhas | A second occurrence made low by repetition supplies the vowel required by the Yajus protection, with a separate protection within a single ṛc quarter.
theorem adhas {i p} (a : (.adhas,p) ∈ generate i) (m : Manner) :
    (Ru.grammar Ru.chosen).outputs (middle m p) = [inside m] := by
  rw [Ru.actual,Ru.schedule]
  have k : Ru.zone (middle m p).onset = .shortA := rfl
  rw [k]
  change [Ru.write (middle m p) (Ru.elision (middle m p))] = _
  unfold inside
  split
  · rw [(preservation a m).mpr ((unmerged_iff m).mp ‹_›)]
    rfl
  · have h := mt (preservation a m).mp (mt (unmerged_iff m).mpr ‹_›)
    unfold Ru.elision at *
    split
    · rfl
    · rename_i j
      exact (h (if_neg j)).elim

end Panini.Whole.Near
