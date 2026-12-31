import Panini.Whole.ApproachStart

/-!
# Audit arbitrary four-word histories

In particular, observing a surface am does not license a nominative
history in this accusative-object construction.
-/

namespace Panini.Whole.Approach
open Batch Certified Nominal Construction

def NominalPath (i : Input CaseAssignment.Argument) (h : Before) (z : Tail) :=
  plan.Selects i h.1 h.2.1 ∧ Attached h.2.1 h.2.2.1 h.2.2.2.1 ∧
    Resolved h.2.2.2.1 h.2.2.2.2 z

def Evidence (x : Query) (t : Words) :=
  Absolutives.FiniteSpec designation ∧ Common x ∧ Aligned x ∧
    Consonant x.subject ∧ Consonant x.patient ∧
    NominalPath (actor x.roles x.subject) t.subject t.left ∧
    Vipsa.Covers x.scene x.key ∧
    Echo.Copies ⟨4,unit x t.subject,[]⟩ (unit x t.subject) t.copies ∧
    NominalPath (goal x.roles x.patient) t.object t.right ∧
    t.object.1.1 = .acc ∧ Eti.Permits x.verb x.pre t.finite t.verb

theorem actor_iff (r : Roles) (s : Stem) (h : Before) (z : Tail) :
    NominalPath (actor r s) h z ↔
    h = trace (actor r s) .nom s.body ∧ z = ⟨s.body,"as"⟩ := by
  rw [NominalPath,← plan.before_iff false,actor_form,List.mem_singleton,Prod.mk.injEq]

theorem goal_iff (r : Roles) (s : Stem) (h : Before) (z : Tail) :
    NominalPath (goal r s) h z ∧ h.1.1 = .acc ↔
    Free r ∧ h = trace (goal r s) .acc s.body ∧ z = ⟨s.body,"am"⟩ := by
  rw [NominalPath,← plan.before_iff false,goal_form,List.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl,rfl⟩,e⟩
    change objCase r = .acc at e
    rw [e]
    exact ⟨(object_case _).mp e,rfl,rfl⟩
  · rintro ⟨f,rfl,rfl⟩
    rw [(object_case _).mpr f]
    exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem evidence (x : Query) (t : Words) :
    Evidence x t ↔ Valid x ∧ t = expected x := by
  obtain ⟨h,u,k,j,v,r,w⟩ := t
  simp only [Evidence,actor_iff,Echo.presentation,Eti.split]
  constructor
  · rintro ⟨_,c,a,g,l,⟨rfl,rfl⟩,d,⟨_,_,rfl⟩,m,e,⟨_,p,f⟩,rfl,rfl⟩
    obtain ⟨q,rfl,rfl⟩ := (goal_iff ..).mp ⟨m,e⟩
    exact ⟨⟨c,d,a,q,p,f,g,l⟩,rfl⟩
  · rintro ⟨⟨c,d,a,q,p,f,g,l⟩,eq⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := Words.mk.inj eq
    exact ⟨(mark x.roles).1,c,a,g,l,⟨rfl,rfl⟩,d,⟨by change 2 ≤ 4 ∧ 4 ≤ 15; decide,
      List.mem_cons_self,rfl⟩,((goal_iff ..).mpr ⟨q,rfl,rfl⟩).1,rfl,⟨member c,p,f⟩,rfl,rfl⟩

theorem audit (a : Bool) (x : Query) (t : Words) :
    t ∈ start a x ↔ Evidence x t := (started ..).trans (evidence ..).symm

end Panini.Whole.Approach
