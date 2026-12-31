import Panini.Whole.StackCount

/-!
# When a verbal designation is forced

Except at kṛñ, none of the competing particle rules can leave the
designation optional. The presence of an ordinary linked preverb is
therefore decidable even before the position check. Use the sense
rather than the supplied authority-context flag in this determination.
-/

namespace Panini.Whole.Stack
open Batch Certified.Particles
open B017 (Register)

def Prefix (a : Action) (b : Bool) (x : Token) := Basis a x ∧ ¬ KP a b x

def bit (a : Action) (b : Bool) (x : Token) := allow a b x true

theorem forced (a : Action) (b : Bool) (x : Token) (v : Bool) (h : a.root ≠ .krn) :
    Legal a b x v ↔ v = bit a b x := by
  have y : ¬Choice a b x := fun e => h e.2.2.2.2.1
  have t := flexibility a b x
  have z : ¬(allow a b x true = true ∧ allow a b x false = true) :=
    fun m => y ((ambivalent ..).mp m)
  rw [← allow_iff,bit]
  cases v <;> cases i : allow a b x true <;> cases j : allow a b x false <;>
    simp [i,j] at t z ⊢

theorem bit_iff (a : Action) (b : Bool) (x : Token) (h : a.root ≠ .krn) :
    bit a b x = true ↔ Prefix a b x := by
  have y : ¬Choice a b x := fun e => h e.2.2.2.2.1
  simp [bit,allow_iff,Legal,y,Prefix]

theorem no_change (a : Action) (x : Token) (h : a.root ≠ .krn) :
    bit a false x = bit a true x := by
  have e : context a false x = context a true x := by simp [context,h]
  rw [Bool.eq_iff_iff,bit_iff a _ _ h,bit_iff a _ _ h,Prefix,Prefix,KP,KP,e]

theorem fits (a : Action) (b : Bool) (xs : List Token) (vs : List Bool) (h : a.root ≠ .krn) :
    Suits a b xs vs ↔ vs = xs.map (bit a true) := by
  have e : bit a b = bit a true := by
    cases b
    · exact funext fun x => no_change a x h
    · rfl
  induction xs generalizing vs with
  | nil => cases vs <;> simp [Suits]
  | cons x xs ih =>
    cases vs <;> simp [Suits,forced a _ _ _ h,e,ih]

theorem layout (r : Register) (a : Action) (b : Bool) (xs : List Token)
    (h : a.root ≠ .krn) :
    0 < count r a b xs ↔ Spans r b (xs.map (bit a true)) := by
  simp only [exists_iff,Valid,fits a _ _ _ h,exists_eq_left]

theorem deterministic (r : Register) (a : Action) (b : Bool) (xs : List Token)
    (h : a.root ≠ .krn) :
    count r a b xs ≤ 1 := by
  rw [count_eq,solve]
  have u : ∀ vs ∈ paths r a b b xs, vs = xs.map (bit a true) :=
    fun vs j => (fits a _ _ _ h).mp ((paths_iff ..).mp j).1
  have d := unique r a b b xs
  generalize paths r a b b xs = z at u d ⊢
  cases z with
  | nil => decide
  | cons v t =>
    cases t with
    | nil => simp
    | cons w t =>
      simp only [List.forall_mem_cons] at u
      exact ((List.nodup_cons.mp d).1 (List.mem_cons.mpr (.inl (u.1.trans u.2.1.symm)))).elim

end Panini.Whole.Stack
