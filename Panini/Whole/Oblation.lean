import Panini.Whole.CommandVerb
import Panini.Whole.Stake
import Panini.Certified.Designations
import Panini.Certified.Relations

/-!
# Tie an offering to the same command, object and recipient

Only ordinary addressed singular loṭ in the three stem analyses of
CommandVerb is considered. Read the genitive of 2.3.61 as replacing
the otherwise available accusative of this unexpressed object.
Independent reasons for a genitive and the inversion of the clause
into a passive are outside this test.
-/

namespace Panini.Whole.Oblation
open Batch Cases Certified Directive
open CaseAssignment (Argument Expression Unexpressed)
open Designations (Head restrict)
open B063 (Case Count)

structure Event where
  speech : Speech
  verb : Verb
  object : Nat
  graph : B015.Scene
  links : List (Nat × Head)
  priority : Nat → Relations.Scale
  recipients : List (Nat × Nat)
  divine : List Nat
  edible : List Nat
  modifiers : List (String × Nat)
  marks : List Expression

def actor (i : Event) := i.speech.actor.id
def event (i : Event) := i.speech.event

def aim (i : Event) : Relations.Aim :=
  ⟨⟨i.graph,i.object,[.karman]⟩,actor i,i.priority⟩

def registered (i : Event) :=
  restrict (14054,⟨event i,i.links,actor i⟩) &&
    restrict (14049,⟨event i,i.links,i.object⟩) &&
    actor i != i.object &&
    Relations.agentRun ⟨i.graph,actor i,[.kartr]⟩ && Relations.wanted (aim i)

def Participants (i : Event) :=
  (actor i,Head.action (event i)) ∈ i.links ∧ (i.object,Head.action (event i)) ∈ i.links ∧
    actor i ≠ i.object ∧ Relations.Principal i.graph (actor i) ∧
    Relations.Maximal (aim i).target (i.priority (actor i))

theorem people (i : Event) : registered i = true ↔ Participants i := by
  simp only [registered,Participants,Bool.and_eq_true,bne_iff_ne,and_assoc,
    Designations.exactDomain.iff_spec,Designations.KarakaScope,Designations.Contributes,
    Relations.exactAgent.iff_spec,Relations.agentSpec,Relations.exactGoal.iff_spec,
    Relations.wantedSpec,Relations.Receives,aim]
  simp

def argument (i : Event) : Argument :=
  ⟨⟨event i,i.object,.object⟩,⟨⟨event i,actor i,.agent⟩,some .ting⟩ :: i.marks⟩

def Free (i : Event) :=
  Unexpressed ⟨⟨event i,i.object,.object⟩,i.marks⟩

theorem free_iff (i : Event) : Unexpressed (argument i) ↔ Free i := by
  simp [argument,Free,Unexpressed]

def parties (i : Event) : List (CaseAssignment.Role × Nat) :=
  (i.recipients.filter fun p => p.1 == event i).map fun p => (.recipient,p.2)

theorem related (i : Event) (d : Nat) :
    (.recipient,d) ∈ parties i ↔ (event i,d) ∈ i.recipients := by
  simp [parties,List.mem_map,Prod.exists,and_assoc]

def order (i : Event) : CaseOptions.Order :=
  ⟨root i.verb,preverbs i.verb,"loṭ",
    if sip.person == .madhyama then "madhyama" else "",
    match sip.number with | .eka => .sg | .dvi => .du | .bahu => .pl,
    argument i,parties i,i.divine,i.edible,i.modifiers⟩

def Offering (i : Event) :=
  i.object ∈ i.edible ∧ ("prasthita",i.object) ∉ i.modifiers ∧
    ∃ d ∈ i.divine, (event i,d) ∈ i.recipients

def obligation := (localRule CaseOptions.exactOblation).along order
def fallback := (localRule CaseAssignment.exactObject).along argument
def test := obligation.overrides fallback

theorem special (i : Event) (n : Count) (c : Case) :
    obligation.allows (canonical i n c) ↔ Free i ∧ Offering i ∧ c = .gen := by
  change CaseOptions.oblationSpec (canonical (order i) n c) ↔ _
  have h : root i.verb = .bru ∨ root i.verb = .isDivadi ∧ preverbs i.verb = ["pra"] := by
    cases i.verb <;> simp [root,preverbs]
  simp only [CaseOptions.oblationSpec,reads_iff]
  simp only [canonical,order,h,free_iff,related]
  simp [Offering,argument,Free,sip,Agreement.make,and_assoc,Unexpressed]

theorem general (i : Event) (n : Count) (c : Case) :
    fallback.allows (canonical i n c) ↔ Free i ∧ c = .acc := by
  change CaseAssignment.objectSpec (canonical (argument i) n c) ↔ _
  simp only [CaseAssignment.objectSpec,reads_iff]
  change (Unexpressed (argument i) ∧ _ ∧ _) ↔ _
  rw [free_iff]
  simp [canonical,argument]

def CaseFor (i : Event) (c : Case) :=
  (Offering i ∧ c = .gen) ∨ (¬Offering i ∧ c = .acc)

theorem governs (i : Event) (n : Count) (c : Case) :
    test.plan.permits i n c ↔ Free i ∧ CaseFor i c := by
  change (obligation.overrides fallback).allows (canonical i n c) ↔ _
  rw [Test.priority,general]
  simp only [special,CaseFor]
  by_cases p : Free i <;> by_cases q : Offering i <;> simp [p,q]

end Panini.Whole.Oblation
