import Panini.Whole.NayaPrefix
import Panini.Certified.ActiveChoice

/-!
# Four sources of a middle ending

Independent grants are preserved. Under this reading the two-series
option for an explicit beneficiary affects the beneficiary ground
alone. A demand under 1.3.36 or 37 can still exclude parasmaipada.
-/

namespace Panini.Whole.Naya
open Batch Certified
open B018 (Pada)
open ActiveChoice (Fact)
open Voices (Meaning Argument)

structure Input where
  speech : Directive.Speech
  pre : Pre
  links : List Nat
  bhvadi : List ItMarkers.Lexeme
  senses : List (Nat × Meaning) := []
  args : List Argument := []
  facts : List (Nat × Fact) := []

def Input.id (x : Input) := x.speech.event
def Input.actor (x : Input) := x.speech.actor.id
def idx (p : Pada) := B018.selectTing p .madhyama .eka

def verb (x : Input) : Voices.Query :=
  {root := .niLead,actor := x.actor,event := x.id,left := [.preverb x.pre.name],
   args := x.args,senses := x.senses,proposed := .ting (idx .atmane)}

def recipient (x : Input) : ActiveChoice.Query :=
  {stem := .plain .other,actor := x.actor,event := x.id,facts := x.facts,
   candidate := .ting (idx .atmane),
   marks := if parsed.any Derivation.Markers.byBenefit then [.nya] else []}

def Special (x : Input) :=
  (x.id,Meaning.honour) ∈ x.senses ∨ (x.id,Meaning.lift) ∈ x.senses ∨
  (x.id,Meaning.initiate x.actor) ∈ x.senses ∨ (x.id,Meaning.ascertain) ∈ x.senses ∨
  (x.id,Meaning.payWages) ∈ x.senses ∨ (x.id,Meaning.settleDebt) ∈ x.senses ∨
  (x.id,Meaning.expend) ∈ x.senses

def Internal (x : Input) :=
  ∃ a ∈ x.args, a.event = x.id ∧ a.role = .object ∧ a.locus = some x.actor ∧
    a.kind ≠ .body ∧ a.kind ≠ .bodilyPart

def Benefit (x : Input) :=
  ∃ j, (x.id,Fact.principal j x.actor) ∈ x.facts

def Word (x : Input) :=
  ∃ j, (x.id,Fact.principal j x.actor) ∈ x.facts ∧ (x.id,Fact.cue j x.actor) ∈ x.facts

def special (x : Input) := Voices.run Voices.leading (verb x)
def internal (x : Input) := Voices.run Voices.internal (verb x)
def direct (x : Input) := ActiveChoice.benefitMiddle ActiveChoice.marked (recipient x)
def spoken (x : Input) := ActiveChoice.both ActiveChoice.explicitWord (recipient x)

theorem grounds (x : Input) :
    (special x = true ↔ Special x) ∧ (internal x = true ↔ Internal x) ∧
    (direct x = true ↔ Benefit x ∧ ¬Word x) ∧ (spoken x = true ↔ Word x) := by
  have v : Voices.Grant (verb x) := ⟨rfl,.inl ⟨idx .atmane,rfl,by decide⟩⟩
  have a : ActiveChoice.Middle (recipient x) := ⟨rfl,.inl ⟨idx .atmane,rfl,by decide⟩⟩
  have k : ActiveChoice.MarkedBase (recipient x) := .inr (.head _)
  rw [special,Voices.exactLeading.iff_spec,Voices.SpecialLeading,internal,
    Voices.exactInternal.iff_spec,Voices.InAgent,direct,ActiveChoice.exactMarked.iff_spec,
    ActiveChoice.ForActor,spoken,ActiveChoice.exactWord.iff_spec,ActiveChoice.Explicit]
  simp only [v,a,k,true_or,or_true,true_and,and_true]
  simp only [Special,Internal,Voices.Means,Voices.Linked,verb,and_assoc,true_and,iff_self]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Panini.Whole.Naya
