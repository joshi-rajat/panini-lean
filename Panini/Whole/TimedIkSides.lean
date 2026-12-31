import Panini.Whole.TimedIkReplay

/-!
# Two constituent views, one pronunciation

After the two competing rules have been resolved, follow a length
replacement through the joint-span and sharing instructions. Carry
arbitrary material to either side. A glide is never a joint event.
-/

namespace Panini.Whole.TimedIk
open Certified Batch B126 VowelJunctions
open Initial (Vowel)

structure Sides where
  left : List String
  right : List String
  spoken : List String
  deriving DecidableEq

def longName : Phone → String
  | .ii => "ī"
  | .uu => "ū"
  | .rr => "ṝ"
  | .aa => "ā"
  | .p x => String.singleton (B165.letter x)

def fuse (x : Left) (z : Vowel) (a b : List String) (p : Phone) : Fusion :=
  ⟨⟨6,1,101⟩,⟨a,writeVowel x.vowel,writeVowel z,b⟩,longName p,true⟩

def requested (x : Left) (z : Vowel) (a b : List String) (p : Phone) (q : Sides) :=
  let f := fuse x z a b p
  mergeBoth ⟨f,q.spoken⟩ && share ⟨f,.constituent,q.left,q.right,q.spoken⟩

def displayBoth (a b : List String) (p : Phone) : Sides :=
  ⟨a ++ [longName p],longName p :: b,a ++ longName p :: b⟩

theorem requested_iff (x : Left) (z : Vowel) (a b : List String) (p : Phone) (q : Sides) :
    requested x z a b p q = true ↔ q = displayBoth a b p := by
  simp only [requested,Bool.and_eq_true,exactJoint.iff_spec,exactShare.iff_spec]
  constructor
  · rintro ⟨_,_,_,l,r,w⟩
    cases q
    simp [fuse,B127.Junction.surface] at l r w
    simp [displayBoth,l,r,w]
  · rintro rfl
    have h := B127.jointReplacement (fuse x z a b p).joint (longName p)
    have u : Scoped (fuse x z a b p) := ⟨rfl,rfl,by change 85 ≤ 101; decide,by change 101 ≤ 111; decide,rfl⟩
    exact ⟨⟨u,h.2.2,h.2.1,h.1⟩,u,rfl,rfl,rfl,rfl⟩

def shared (t : Timing) (x : Left) (z : Vowel) (a b : List String) :=
  match replay t x z with
  | some ⟨_,.length,[p]⟩ => some (displayBoth a b p)
  | _ => none

-- connects: Panini.Whole.TimedIkReplay | Panini.Certified.VowelJunctions | shared_iff | Derive both constituent views and one pronunciation from the winning timed contraction.
theorem shared_iff (t : Timing) (x : Left) (z : Vowel) (a b : List String) (q : Sides) :
    shared t x z a b = some q ↔
      ∃ dst p, Valid t x z ⟨dst,.length,[p]⟩ ∧ requested x z a b p q = true := by
  simp only [← replay_iff,requested_iff]
  constructor
  · unfold shared
    split
    · rename_i dst p e
      exact fun h => ⟨_,_,e,(Option.some.inj h).symm⟩
    · simp
  · rintro ⟨dst,p,h,rfl⟩
    rw [shared,h]

end Panini.Whole.TimedIk
