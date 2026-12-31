import Panini.Whole.TimedIkContact

/-!
# Deriving the alternatives, then resolving their competition

Use the ordinary default 6.1.77, displaced by 6.1.101 where the
two vowels share a long result. No supplementary option for short
liquids. The candidate criteria are the local tests on an arbitrary
proposed output. The generator uses the short table and the place
comparison instead. It checks timing before emitting a proposal.
-/

namespace Panini.Whole.TimedIk
open Certified Batch B126
open Initial (Vowel)

def window (x : Left) (z : Vowel) (w : Form) : Sandhi.Window :=
  ⟨.ordinary (actual x.vowel),.ordinary (actual z),true,w.map .ordinary⟩

def first (x : Left) (z : Vowel) (w : Form) := Sandhi.beforeVowel Sandhi.yan (window x z w)
def later (x : Left) (z : Vowel) (w : Form) := Sandhi.homogeneous (window x z w)

theorem faithful (xs ys : Form) :
    xs.map Sandhi.Letter.ordinary = ys.map Sandhi.Letter.ordinary ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih => cases ys <;> simp [ih]

theorem before (z : Vowel) : Sandhi.Ac (.ordinary (actual z)) := by
  cases z <;> first | exact .inl (by decide) | exact .inr (.inl (by decide))

-- connects: Panini.Whole.TimedIkContact | Panini.Certified.Sandhi | slide_iff | The glide surviving the place comparison agrees with the ordered correspondence on every ik phone.
theorem slide_iff (x : Left) (z : Vowel) (w : Form) :
    first x z w = true ↔ w = slide x z := by
  rw [first,Sandhi.exactGlide.iff_spec]
  simp only [Sandhi.BeforeVowel,window,before,true_and,Sandhi.MapsTo,
    Sandhi.Letter.base,sound,Option.some.injEq,exists_eq_left,slide,picked]
  have eq (src : Sound) (mid : List Sandhi.Letter) (h : denote (.i,2) src) :
      (src,mid) ∈ Sandhi.yanRows ↔ mid = [Sandhi.basic (glide src)] := by
    rw [denote,decode_iK] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [Sandhi.yanRows,glide]
  constructor
  · rintro ⟨_,mid,rfl,h,e⟩
    rw [(eq _ _ (ik x)).mp h] at e
    exact (faithful w [.p (glide x.vowel.base),actual z]).mp e
  · rintro rfl
    exact ⟨_,_,rfl,(eq _ _ (ik x)).mpr rfl,rfl⟩

theorem key (x : Left) (r : Sandhi.Letter) :
    Sandhi.Family (.ordinary (actual x.vowel)) r ↔ r = .ordinary (stretch x) := by
  cases x <;> simp [Sandhi.Family,Sandhi.Letter.base,sound,Left.vowel,Vowel.base,
    stretch,Sandhi.ii,Sandhi.uu,Sandhi.rr]

theorem second (x : Left) (z : Vowel) :
    Sandhi.Family (.ordinary (actual z)) (.ordinary (stretch x)) ↔ together x z = true := by
  unfold Sandhi.Family
  cases x <;> cases z <;> decide +kernel

theorem stretch_iff (x : Left) (z : Vowel) (w : Form) :
    later x z w = true ↔ together x z = true ∧ w = [stretch x] := by
  rw [later,Sandhi.exactHomogeneous.iff_spec]
  simp only [Sandhi.Homogeneous,window,key,exists_eq_left,second,true_and]
  exact and_congr Iff.rfl (faithful w [stretch x])

end Panini.Whole.TimedIk
