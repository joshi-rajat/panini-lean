import Panini.Whole.QuenchSeries
import Panini.Whole.GomatiWord
import Panini.Whole.CommandEdge

/-!
# A single drinker, her description, one object and a deictic word

Combine the possessive feminine and transitive constructions. Supply
an agent, a patient and a report of possession. Test whether the
possessor can be the agent by the expression of agency on the verb.
Use singular agreement on both groups. Inflect an open class of short-a
object nouns, masculine or neuter, whose initial consonant is j or d.
All forms are constructed tests. No general animacy or selectional
restriction on what can be drunk is asserted.

The input base excludes the final short a. This permits base names of
arbitrary length over the same alphabet as the nominal analyzer. No
internal sandhi is inferred inside a supplied base.
-/

namespace Panini.Whole.Liquid
open Batch Grammar Integration Certified
open CaseAssignment (Argument Unexpressed)
open DrinkGrade (Cue)
open B063 (Case)

structure Input where
  owner : Gomati.Claim
  event : Nat
  agent : Personal.Party
  patient : Personal.Party
  time : Tense.Calendar
  base : String
  gender : Paradigm.Gender
  cue : Cue

def actual (x : Input) : DrinkGrade.Input :=
  ⟨{reading := .drink,time := x.time,party := x.agent},x.cue,true⟩

def topic (x : Input) : Argument :=
  ⟨⟨x.event,x.owner.bearer,.agent⟩,
    [⟨⟨x.event,(actual x).verb.party.id,.agent⟩,some .ting⟩]⟩

def goal (x : Input) : Argument :=
  ⟨⟨x.event,x.patient.id,.object⟩,
    [⟨⟨x.event,(actual x).verb.party.id,.agent⟩,some .ting⟩]⟩

def admit (q : Argument) (k : Nat) (c : Case) :=
  Arguments.ordinary (Cases.canonical q .sg c) && Nominal.acceptsNumber c k .sg

theorem role (x : Input) (c : Case) :
    admit (topic x) x.agent.count c = true ↔
      ((x.owner.bearer ≠ x.agent.id ∧ c = .instr) ∨
       (x.owner.bearer = x.agent.id ∧ c = .nom)) ∧ x.agent.count = 1 := by
  simp only [admit,Bool.and_eq_true,Arguments.ordinary_exact,Arguments.Prescribed,
    Cases.reads_iff,Nominal.number_iff]
  simp [Cases.canonical,Arguments.row,Nominal.Numbered,topic,actual,Unexpressed,eq_comm]

theorem object (x : Input) (c : Case) :
    admit (goal x) x.patient.count c = true ↔ c = .acc ∧ x.patient.count = 1 := by
  simp only [admit,Bool.and_eq_true,Arguments.ordinary_exact,Arguments.Prescribed,
    Cases.reads_iff,Nominal.number_iff]
  simp [Cases.canonical,Arguments.row,Nominal.Numbered,goal,actual,Unexpressed]

def onset (b : String) := ['j','d'].contains (b.data.headD ' ')

def Valid (b : String) := Retroflex.supported b = true ∧
    (b.data.headD ' ' = 'j' ∨ b.data.headD ' ' = 'd')

theorem stem (b : String) :
    (onset b = true ∧ Retroflex.base? (b ++ "a") = some b) ↔ Valid b := by
  have k : (b ++ "a").data = b.data ++ ['a'] := rfl
  rw [Retroflex.accepted_iff]
  simp only [onset,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,k,
    true_and,Valid]
  constructor
  · exact fun ⟨h,_,m⟩ => ⟨m,h⟩
  · rintro ⟨m,h⟩
    exact ⟨h,fun e => by simp [e] at h,m⟩

def request (x : Input) : Nominal.Request :=
  ⟨x.base ++ "a",x.gender,.acc,x.patient.count⟩

def actors (x : Input) :=
  if admit (topic x) x.agent.count .nom then Gomati.words x.owner else []

def targets (x : Input) :=
  if admit (goal x) x.patient.count .acc && onset x.base then
    (Nominal.grammar false).outputs (request x) else []

def Person (x : Input) :=
  Gomati.Holds x.owner ∧ x.owner.bearer = x.agent.id ∧ x.agent.count = 1

theorem actor (x : Input) (w : String) :
    w ∈ actors x ↔ Person x ∧ w = x.owner.item.expected := by
  simp only [actors,List.mem_ite_nil_right,role,Gomati.exact,Person]
  simp only [reduceCtorEq,and_false,or_false,and_true]
  simp [and_comm,and_left_comm,and_assoc]

theorem target (x : Input) (w : String) :
    w ∈ targets x ↔ x.patient.count = 1 ∧ Valid x.base ∧ w = x.base ++ "am" := by
  simp only [targets,List.mem_ite_nil_right,Bool.and_eq_true,object,true_and,Nominal.agreement]
  rw [and_assoc]
  apply and_congr_right
  intro h
  rw [← stem]
  have single (b : String) (g : Paradigm.Gender) :
      Paradigm.forms b g .acc .sg = [b ++ "am"] := by
    unfold Paradigm.forms
    cases g <;> cases (Retroflex.nasalAfter b == 'R') <;> rfl
  cases e : Retroflex.base? (x.base ++ "a") with
  | none => simp [request,Paradigm.derive?,e]
  | some b =>
    have q : x.base = b := by
      have z := (Retroflex.accepted_iff.mp e).1
      change x.base.data ++ ['a'] = b.data ++ ['a'] at z
      exact String.ext (List.append_cancel_right z)
    subst b
    simp [request,Paradigm.derive?,e,h,show NumberCase.number? 1 = some .sg from rfl,single]

end Panini.Whole.Liquid
