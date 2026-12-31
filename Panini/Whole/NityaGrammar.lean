import Panini.Whole.NityaDerive

/-!
# An independently checkable derivation

An utterance must be backed by an episode at speech time, the
participant count and person, a licensed series, the finite steps,
the degree analysis, two identical occurrences with the correct
designation and contour, and two stable contacts when degree occurs.
-/

namespace Panini.Whole.Nitya
open Batch Certified Repetition
open B018 (Pada)

def Exterior : Option Scale → Prop
  | none => True
  | some s =>
    let d := selected s.frame
    Survives d ∧ PrefixMeanings.longSpec (long d .action) ∧
    admissible (left d) (before d) (before d) ∧
    Interpretation.adverb (layers d ++ [.taddhita ⟨5,4,11⟩]) ∧
    text d = written s.frame

theorem outside (s : Option Scale) (h : Above s) : Exterior s := by
  cases s with
  | none => trivial
  | some q =>
    exact graded q (d := selected q.frame) (by rw [filtered,if_pos (show q.standard < q.rank from h)]; exact .head _)

def Evidence (x : Request) (t : Trace) (w : String) :=
  let f := form x (base x t.pada)
  Recurrent x.story ∧ Eligible x t.pada ∧ Above x.scale ∧
  Permits x.story.event t.pada ∧ Steps x.story.event.root t.pada ∧ Exterior x.scale ∧
  Accent f t.pair ∧ Repeated t.phrase f [] (outer x.scale) ∧
  Stable x.story.event.root t.pada (outer x.scale) ∧ w = render t.phrase

theorem build (x : Request) (p : Pada) (h : Applicable x) (j : Permits x.story.event p) :
    Evidence x (expected x p) (output x p) := by
  have a := (admit x _ h.1).mpr h.2.1
  refine ⟨h.1,(admit _ _ h.1).mp a,h.2.2,j,(finite ..).2,outside _ h.2.2,
    accent _,(repeat_iff ..).mp rfl,stable ..,?_⟩
  simp [expected,output,render,repeatForm,List.replicate,form,said,String.join]

theorem evidence (x : Request) (t : Trace) (w : String) :
    Evidence x t w ↔ Applicable x ∧ Permits x.story.event t.pada ∧
      t = expected x t.pada ∧ w = output x t.pada := by
  constructor
  · intro h
    obtain ⟨p,k,u⟩ := t
    obtain ⟨s,e,a,j,_,_,⟨c,_⟩,y,_,rfl⟩ := h
    have g := (admit x .parasmai s).mp ((admit x p s).mpr e)
    have z := ((Echo.presentation ..).mp c).2.2
    have n := (repeat_iff ..).mpr y
    change k = Echo.pair (form x (base x p)) at z
    change u = repeatForm (form x (base x p)) [] (outer x.scale) at n
    subst k u
    exact ⟨⟨s,g,a⟩,j,rfl,(build x p ⟨s,g,a⟩ j).2.2.2.2.2.2.2.2.2.symm⟩
  · rintro ⟨h,j,k,l⟩
    simpa only [← k,← l] using build x t.pada h j

-- connects: Panini.Whole.NityaFinite | Panini.Whole.NityaCopy | exact | Each proposed trace and surface are accepted exactly when the continuous present, ending, two occurrences and suffix all agree.
theorem exact (x : Request) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Evidence x t w := by
  classical
  rw [enumerate,evidence]
  split
  · rename_i a
    simp only [a,true_and,List.mem_map,voices,result,Prod.mk.injEq]
    constructor
    · rintro ⟨p,h,rfl,rfl⟩
      exact ⟨h,rfl,rfl⟩
    · exact fun ⟨h,u,v⟩ => ⟨_,h,u.symm,v.symm⟩
  · rename_i a
    simp [a]

theorem alternatives (e : Event) :
    series e = [.parasmai] ∨ series e = [.atmane] ∨
      (series e = [.parasmai,.atmane] ∧ e.root = .cook ∧ Spoken e) := by
  unfold series
  split
  · rename_i h
    exact .inr (.inr ⟨rfl,(choice _).mp h⟩)
  · split
    · exact .inr (.inl rfl)
    · rename_i _ h
      rw [if_pos ((RemainingVoices.exactResidual.iff_spec _).mpr (default_ok _ h))]
      exact .inl rfl

def grammar : Pass Request Trace String where
  accepts := Applicable
  allows := Evidence
  run := run
  checked := exact
  progress x := by
    constructor
    · intro h
      have k : ∃ p, p ∈ series x.story.event := by
        rcases alternatives x.story.event with a|a|⟨a,_⟩ <;> rw [a] <;> simp
      obtain ⟨p,u⟩ := k
      exact ⟨_,_,build _ p h ((voices ..).mp u)⟩
    · exact fun ⟨t,w,h⟩ => ((evidence x t w).mp h).1

theorem outputs (x : Request) (w : String) :
    w ∈ grammar.outputs x ↔ Applicable x ∧
      ∃ p, Permits x.story.event p ∧ w = output x p := by
  rw [Pass.realizes]
  change (∃ t, Evidence x t w) ↔ _
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨j,k,_,l⟩ := (evidence ..).mp h
    exact ⟨j,_,k,l⟩
  · rintro ⟨h,p,j,rfl⟩
    exact ⟨_,build _ p h j⟩

end Panini.Whole.Nitya
