import Panini.Certified.Hiatus
import Panini.Certified.Sandhi

/-!
# The i + a and i + u contacts in adhi and upari

Use ordinary unprotracted phones at a word boundary. Distinguish
forced protection from the optional unmerged pronunciation.
-/

namespace Panini.Whole.Near
open Batch Certified

inductive Next where | a | u
  deriving DecidableEq, Repr

def Next.sym : Next → Sound
  | .a => .a
  | .u => .u

structure Flags where
  protectedVowel : Bool := false
  markers : List Sound := []
  fixedCompound : Bool := false

inductive Action where | keep | glide
  deriving DecidableEq, Repr

open Hiatus in
def proposal (f : Flags) (n : Next) (a : Action) : Sakala :=
  let x := lit .i
  let y := lit n.sym
  let out := if a = .keep then Edit.protect x y else Edit.release x y
  {s := {c := {x,y,out},pragrhya := f.protectedVowel},
    rightMarkers := f.markers,fixedCompound := f.fixedCompound}

open Sandhi in
def glide (n : Next) : Window :=
  ⟨basic .i,basic n.sym,true,[basic .y,basic n.sym]⟩

open Sandhi in
def merger (n : Next) (out : List Letter) : Window := {glide n with out}

def change (n : Next) :=
  Sandhi.beforeVowel Sandhi.yan (glide n) &&
    !Sandhi.homogeneous (merger n [Sandhi.ii])

def test (f : Flags) (n : Next) (a : Action) : Bool :=
  if Hiatus.protection (proposal f n .keep).s then a == .keep
  else
    let option := Hiatus.different (proposal f n .keep)
    match a with
    | .keep => option
    | .glide => (!option || Hiatus.different (proposal f n .glide)) && change n

def Allowed (f : Flags) : Action → Prop
  | .keep => f.protectedVowel = true ∨
      (Sound.s ∉ f.markers ∧ f.fixedCompound = false)
  | .glide => f.protectedVowel = false

theorem forced (f : Flags) (n : Next) :
    Hiatus.protection (proposal f n .keep).s = true ↔ f.protectedVowel = true := by
  rw [Hiatus.exactProtection.iff_spec]
  have h (f : Flags) : Hiatus.AtTrigger (proposal f n .keep).s := by
    exact ⟨rfl,⟨.p .i,rfl,by decide⟩,
      ⟨.p n.sym,rfl,by cases n <;> decide⟩,rfl⟩
  simp only [Hiatus.ProtectionSpec,h,true_and]
  simp [proposal,Hiatus.preserve,Hiatus.lit]

theorem option (f : Flags) (n : Next) (a : Action) :
    Hiatus.different (proposal f n a) = true ↔
      f.protectedVowel = false ∧ Sound.s ∉ f.markers ∧ f.fixedCompound = false := by
  have k (q : Flags) (b : Action) :
      Hiatus.DifferentSpec (proposal q n b) ↔
      Hiatus.DifferentSpec (proposal {protectedVowel := q.protectedVowel} n b) ∧
        Sound.s ∉ q.markers ∧ q.fixedCompound = false := by
    simp [Hiatus.DifferentSpec,proposal,Hiatus.OnRoute,and_assoc,and_comm,and_left_comm]
  rw [Hiatus.exactDifferent.iff_spec,k,← Hiatus.exactDifferent.iff_spec]
  apply and_congr_left'
  cases f.protectedVowel <;> cases n <;> cases a <;> decide +kernel

theorem never (n : Next) (o : List Sandhi.Letter) : ¬Sandhi.Homogeneous (merger n o) := by
  rw [← Sandhi.exactHomogeneous.iff_spec]
  cases n <;> intro h <;> exact Bool.noConfusion (show false = true from h)

theorem changed (n : Next) : change n = true := by
  rw [change,Bool.and_eq_true,Sandhi.exactGlide.iff_spec,Bool.not_eq_true',
    ← Bool.not_eq_true,Sandhi.exactHomogeneous.iff_spec]
  exact ⟨(Sandhi.exactGlide.iff_spec _).mp (by cases n <;> decide +kernel),never _ _⟩

theorem exactly (f : Flags) (n : Next) (a : Action) :
    test f n a = true ↔ Allowed f a := by
  unfold test
  split
  · rename_i h
    have p := (forced ..).mp h
    cases a <;> simp [Allowed,p]
  · rename_i h
    have p := Bool.eq_false_iff.mpr (mt (forced ..).mpr h)
    have same : Hiatus.different (proposal f n .keep) = Hiatus.different (proposal f n .glide) :=
      Bool.eq_iff_iff.mpr ((option ..).trans (option ..).symm)
    cases a
    · simp [Allowed,option,p]
    · simp [Allowed,changed,same,p]

end Panini.Whole.Near
