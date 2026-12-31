import Panini.Whole.IkChainSites

/-!
# Termination independent of the junction schedule

Both operations consume exactly one vowel. Glide formation may
preserve the length of the text, so counting letters would fail.
-/

namespace Panini.Whole.IkChain
open Batch B126 TimedIk

structure Move where
  site : Site
  history : History
  deriving DecidableEq, Repr

def Move.source (m : Move) :=
  m.site.1 ++ m.site.2.1 :: m.site.2.2.1 :: m.site.2.2.2

def Move.target (m : Move) :=
  m.site.1 ++ m.history.emitted ++ m.site.2.2.2

def Step (w : Form) (m : Move) :=
  w = m.source ∧ Proposal m.site.2.1 m.site.2.2.1 m.history

def assess (r : Site) := (offer? r.2.1 r.2.2.1).map (Move.mk r)

def choices (w : Form) := (sites w).filterMap assess

theorem step_iff (w : Form) (m : Move) : m ∈ choices w ↔ Step w m := by
  rcases m with ⟨⟨p,a,b,q⟩,h⟩
  rw [choices,List.mem_filterMap]
  constructor
  · rintro ⟨⟨r,c,d,u⟩,input,e⟩
    simp only [assess] at e
    cases o : offer? c d with
    | none => simp [o] at e
    | some k =>
      rw [o] at e
      have eq : Move.mk (r,c,d,u) k = ⟨(p,a,b,q),h⟩ := Option.some.inj e
      cases eq
      exact ⟨(sites_iff ..).mp input,(offer_iff ..).mp o⟩
  · rintro ⟨e,t⟩
    exact ⟨(p,a,b,q),(sites_iff ..).mpr e,by
      change (offer? a b).map _ = _
      rw [(offer_iff a b h).mpr t]
      rfl⟩

def vowels (w : Form) := w.countP Phone.vowel

theorem vowel (z : Initial.Vowel) : (actual z).vowel = true := by cases z <;> decide

theorem output_count {t x z h} (e : Valid t x z h) : vowels h.emitted = 1 := by
  have eq := (license ..).mpr e.2.1.2
  have out := congrArg Prod.snd eq
  change (selected x z).2 = h.emitted at out
  rw [← out, selected]
  split
  · cases x <;> decide
  · have consonant : (Phone.p (winning x)).vowel = false := by
      rw [picked]
      cases x <;> decide
    simp [vowels,slide,List.countP_cons,consonant,vowel]

-- connects: Panini.Whole.IkChainSites | Panini.Whole.TimedIkChoice | decrease | One less vowel at every step, including a glide that preserves the number of phones.
theorem decrease {w m} (h : Step w m) :
    vowels m.target + 1 = vowels w := by
  obtain ⟨rfl,x,z,t,a,b,e⟩ := h
  have k := output_count e
  unfold vowels at k
  simp only [Move.target,Move.source,vowels,List.countP_append,List.countP_cons,
    a,b,vowel,if_true,k]
  omega

def Follows (u w : Form) := ∃ m, Step w m ∧ u = m.target

theorem termination : WellFounded Follows := by
  refine Subrelation.wf ?_ (measure vowels).wf
  rintro _ _ ⟨m,h,rfl⟩
  exact Nat.lt_of_succ_le (Nat.le_of_eq (decrease h))

end Panini.Whole.IkChain
