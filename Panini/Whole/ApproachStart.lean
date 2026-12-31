import Panini.Whole.ApproachCommon

/-!
# Assemble the four grammatical words

Keep all internal labels. The second copy depends on the choice
already made for the first. Case and number are checked before
the three independent boundary choices are made.
-/

namespace Panini.Whole.Approach
open Batch Certified Nominal Construction

structure Words where
  subject : Before
  left : Tail
  copies : Echo.Pair
  object : Before
  right : Tail
  finite : Eti.History
  verb : String

def Valid (x : Query) :=
  Common x ∧ Vipsa.Covers x.scene x.key ∧ Aligned x ∧ Free x.roles ∧
    Eti.Short x.pre.word ∧ x.roles.event ∈ x.pre.targets ∧
    Consonant x.subject ∧ Consonant x.patient

def expected (x : Query) : Words :=
  let h := trace (actor x.roles x.subject) .nom x.subject.body
  ⟨h,⟨x.subject.body,"as"⟩,echo x h,trace (goal x.roles x.patient) .acc x.patient.body,
    ⟨x.patient.body,"am"⟩,Eti.path,Eti.output x.pre⟩

def Ready (x : Query) (h t : Before) :=
  common x && repeatable x h && decide (t.1.1 = B063.Case.acc) &&
  decide (Consonant x.subject) && decide (Consonant x.patient)

def start (a : Bool) (x : Query) : List Words :=
  ((plan.before a).run (actor x.roles x.subject)).flatMap fun (h,u) =>
    ((plan.before a).run (goal x.roles x.patient)).flatMap fun (t,v) =>
      if Ready x h t then
        ((Eti.grammar x.pre).run x.verb).map fun (r,w) => ⟨h,u,echo x h,t,v,r,w⟩
      else []

theorem control (x : Query) (h : Before) :
    Ready x h (trace (goal x.roles x.patient) (objCase x.roles) x.patient.body) = true ↔
    Common x ∧ Vipsa.Covers x.scene x.key ∧ Aligned x ∧ Free x.roles ∧
      Consonant x.subject ∧ Consonant x.patient := by
  simp only [Ready,Bool.and_eq_true,all,repeats,decide_eq_true_eq,trace,object_case,and_assoc]

theorem accepted (a : Bool) (x : Query) (h : Valid x) : start a x = [expected x] := by
  obtain ⟨c,d,e,f,g,i,u,v⟩ := h
  have k := Eti.generates x.verb x.pre ⟨member c,g,i⟩
  simp only [start,actor_form,goal_form,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [if_pos ((control ..).mpr ⟨c,d,e,f,u,v⟩),(object_case _).mpr f]
  simp only [Eti.grammar,k]
  rfl

theorem rejected (a : Bool) (x : Query) (h : ¬Valid x) : start a x = [] := by
  simp only [start,actor_form,goal_form,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  split
  · rename_i m
    obtain ⟨c,d,e,f,u,v⟩ := (control ..).mp m
    have j : ¬ (Eti.grammar x.pre).accepts x.verb :=
      fun z => h ⟨c,d,e,f,z.2.1,z.2.2,u,v⟩
    rw [Pass.productive] at j
    rw [Classical.byContradiction j]
    rfl
  · rfl

theorem started (a : Bool) (x : Query) (t : Words) :
    t ∈ start a x ↔ Valid x ∧ t = expected x := by
  by_cases h : Valid x
  · simp [accepted a x h,h]
  · simp [rejected a x h,h]

end Panini.Whole.Approach
