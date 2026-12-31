import Panini.Whole.EndingContrast

/-!
# A complete test for sensitivity to source priority

In this inventory no two mandatory rules with different endings
can compete. In particular, the two uras senses are disjoint.
All optional introductions are of ṭac. The special restoration of
a after nañ + pathin never competes with a different proposal.
-/

namespace Panini.Whole.Samasanta
open Certified CompoundsFinal CompoundSuffixes

def usual (f : Frame) : Suffix :=
  if ["fc","pur","ap","Dur","paTin"].contains f.right then .a
  else if ["sAman","loman","akzi","varcas","tamas","vasIyas","Sreyas",
      "rahas","aDvan","aNguli","rAtri"].contains f.right ||
      (f.right == "uras" && f.sense == .locative) then .ac
  else .tac

theorem form (i : Input) (g : Ground) (a : Applicable i g) :
    (i.f.right = "paTin" → g = .five) ∧
    (optional g = false → affix g = usual i.f) := by
  obtain ⟨r,h⟩ := a
  cases g <;> simp only [Grants,
      fiveSpec,hair,apertureSpec,splendour,dark,blessingSpec,secrecy,chestSpec,
      roadSpec,digitSpec,nightSpec,royalSpec,cattleSpec,leadingSpec,denominationSpec,
      carpenter,surpass,likeDogSpec,thighSpec,boatSpec,halfBoat,measureSpec,handfulSpec,
      hymnSpec,localPriestSpec,priestSpec] at h
  case five =>
    refine ⟨fun _ => rfl,fun _ => ?_⟩
    rcases h.1 with ⟨e,_,_⟩|e|e|⟨e,_⟩|e <;> unfold usual <;> rw [e] <;> rfl
  case hair =>
    rcases h.2.1 with e|e <;> simp [usual,e,affix]
  case aperture => simp [usual,h.1,affix]
  case splendour => simp [usual,h.2.1,affix]
  case dark => simp [usual,h.2.1,affix]
  case blessing =>
    rcases h.2.1 with e|e <;> simp [usual,e,affix]
  case secrecy => simp [usual,h.2.1,affix]
  case chest => simp [usual,h.2.1,h.2.2.1,affix]
  case road => simp [usual,h.2.1,affix]
  case digit => simp [usual,h.2.2.1,affix]
  case night => simp [usual,h.1,affix]
  case royal =>
    rcases h.2.1 with e|e|e <;> simp [usual,e,affix]
  case cattle => simp [usual,h.2.1,affix]
  case leading => simp [usual,h.2.1,h.2.2.1,affix]
  case denomination =>
    rcases h.2.1 with e|e|e|e <;> simp [usual,e,affix]
  case carpenter => simp [usual,h.2.2.1,affix]
  case surpass => simp [usual,h.2.2.1,affix]
  case likeDog => simp [usual,h.2.1,affix]
  case thigh => simp [usual,h.2.1,affix]
  case boat => simp [usual,h.2.1,affix]
  case halfBoat => simp [usual,h.2.2.1,affix]
  case measure => simp [optional,h.2.1]
  case handful => simp [optional,h.2.2.1]
  case hymn =>
    suffices i.f.right ≠ "paTin" by simp [optional,this]
    intro e
    have k := h.2.2.2.1
    have z : anEnd i.f = true ∨ asEnd i.f = true := by
      exact k.imp List.isSuffixOf_iff_suffix.mpr List.isSuffixOf_iff_suffix.mpr
    unfold anEnd asEnd at z
    rw [e] at z
    exact (by decide : ¬ (['a','n'].isSuffixOf "paTin".toList = true ∨
      ['a','s'].isSuffixOf "paTin".toList = true)) z
  case localPriest => simp [usual,h.2.1,affix]
  case priest => simp [optional,h.2.2.1]


theorem introduced (g : Ground) (h : optional g = true) :
    affix g = .tac := by
  cases g <;> first | rfl | contradiction

theorem veto_stable (i : Input) (h : Blocked i) (t : Tat i.f) :
    Invariant i := by
  apply (independent i t).mpr
  intro g d a b
  by_cases e : i.f.right = "paTin"
  · rw [(form i g a).1 e,(form i d b).1 e]
    exact ⟨Iff.rfl,Iff.rfl,fun _ => rfl⟩
  · simp [Same,Leaves,Adds,Exception,h,e]

theorem normal (i : Input) (g d : Ground) (a : Applicable i g) (b : Applicable i d)
    (h : ¬ Blocked i) : Same i g d ↔ optional g = optional d := by
  have e : Same i g d ↔ (optional g = true ↔ optional d = true) ∧
      affix g = affix d := by simp [Same,Leaves,Adds,h]
  rw [e]
  constructor
  · rintro ⟨u,_⟩
    exact Bool.eq_iff_iff.mpr u
  · intro u
    refine ⟨by rw [u],?_⟩
    cases k : optional g
    · exact ((form i g a).2 k).trans ((form i d b).2 (u.symm.trans k)).symm
    · rw [introduced g k,introduced d (u.symm.trans k)]

def Mixed (i : Input) :=
  (∃ g, Applicable i g ∧ optional g = true) ∧
  (∃ d, Applicable i d ∧ optional d = false)

theorem distinction (i : Input) (t : Tat i.f) :
    ¬ Invariant i ↔ ¬ Blocked i ∧ Mixed i := by
  constructor
  · intro h
    have v : ¬ Blocked i := fun a => h (veto_stable i a t)
    refine ⟨v,?_⟩
    apply Classical.byContradiction
    intro m
    apply h
    apply (independent i t).mpr
    intro g d a b
    apply (normal i g d a b v).mpr
    cases x : optional g <;> cases y : optional d
    · rfl
    · exact False.elim (m ⟨⟨_,b,y⟩,_,a,x⟩)
    · exact False.elim (m ⟨⟨_,a,x⟩,_,b,y⟩)
    · rfl
  · rintro ⟨u,⟨g,a,x⟩,⟨d,b,y⟩⟩ h
    have e := (normal i g d a b u).mp ((independent i t).mp h g d a b)
    rw [x,y] at e
    contradiction


def preferClass (b : Bool) : Ranking := fun g => if optional g = b then 1 else 0

theorem prefer_class (i : Input) (b : Bool) (h : ∃ g, Applicable i g ∧ optional g = b)
    (d : Ground) :
    Winner (preferClass b) i d ↔ Applicable i d ∧ optional d = b := by
  obtain ⟨g,u,v⟩ := h
  constructor
  · rintro ⟨p,q⟩
    refine ⟨p,?_⟩
    have k := q g u
    by_cases z : optional d = b
    · exact z
    · simp [preferClass,v,z] at k
  · rintro ⟨a,e⟩
    refine ⟨a,?_⟩
    intro x _
    simp only [preferClass,e,if_true]
    split <;> decide

theorem bare_test (π : Ranking) (i : Input) (t : Tat i.f) (u : ¬ Blocked i) :
    bare i.f ∈ (endings π).outputs i ↔ ∃ g, Winner π i g ∧ optional g = true := by
  rw [observable]
  simp [Produces,separate,Leaves,u,t]

/-- Two fixed rankings and one observable suffice to decide sensitivity
to every change of rank, even with arbitrary ties and arbitrary inputs. -/
theorem two_tests (i : Input) :
    ¬ Invariant i ↔
      bare i.f ∈ (endings (preferClass true)).outputs i ∧
      bare i.f ∉ (endings (preferClass false)).outputs i := by
  constructor
  · intro h
    have t : Tat i.f := by
      apply Classical.byContradiction
      intro v
      exact h (by intro π ρ r; simp [observable,v])
    obtain ⟨u,a,b⟩ := (distinction i t).mp h
    rw [bare_test _ i t u,bare_test _ i t u]
    constructor
    · obtain ⟨g,v,w⟩ := a
      exact ⟨g,(prefer_class i true ⟨g,v,w⟩ g).mpr ⟨v,w⟩,w⟩
    · rintro ⟨g,v,w⟩
      have k := ((prefer_class i false b g).mp v).2
      exact Bool.noConfusion (w.symm.trans k)
  · rintro ⟨a,b⟩ inv
    exact b ((inv _ _ _).mp a)

def sensitive (i : Input) :=
  tat i.f && !stopped i .five && grounds.any (fun g => active i g && optional g) &&
    grounds.any (fun g => active i g && !optional g)

theorem decision_procedure (i : Input) :
    sensitive i = true ↔ ¬ Invariant i := by
  have v : tat i.f = true ↔ Tat i.f := by simp [tat,Tat]
  by_cases t : Tat i.f
  · rw [distinction i t]
    simp [sensitive,v,t,← Bool.not_eq_true,blocked,exhaustive,exists_iff,Mixed,and_assoc]
  · have e : Invariant i := by intro π ρ r; simp [observable,t]
    simp [sensitive,v,t,e]

end Panini.Whole.Samasanta
