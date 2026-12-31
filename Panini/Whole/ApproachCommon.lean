import Panini.Whole.ApproachForms

/-!
# One action predication over distinct individuals

The caller supplies the same stem for the members of a distributive
set, and one common object. A representative member controls the verb
we print. Test the verb again for every other target, so a pronoun
that controls another member cannot silently change person.
-/

namespace Panini.Whole.Approach
open Batch Certified Nominal Construction

structure Query where
  scene : Vipsa.Scene
  subject : Stem
  tones : B183.Contour
  patient : Stem
  patientId : Nat
  pre : Eti.Left
  verb : Eti.Request
  prior : List CaseAssignment.Expression := []

def Query.roles (x : Query) : Roles :=
  ⟨x.verb.prior.occurrence,x.verb.party.id,x.patientId,x.prior⟩

def Query.key (x : Query) : Vipsa.Key :=
  ⟨x.roles.event,.action,x.pre.word ++ " " ++ Eti.go.entry⟩

def Query.nominal (x : Query) : Vipsa.Query := ⟨x.scene,x.subject.word,x.tones⟩

def Query.phones (x : Query) := (x.subject.sounds ++ [B126.Phone.p .a]).map Grammar.Phonemes.from126

def Aligned (x : Query) :=
  B132.nuclei (Grammar.Phonemes.slp x.phones) = x.tones.length

theorem sounds {x : Query} (h : Aligned x) : Vipsa.Aligned x.nominal := by
  refine ⟨x.phones,?_,h⟩
  rw [Query.phones,List.map_append,Grammar.Phonemes.spell_append]
  rfl

def unit (x : Query) (h : Before) := Vipsa.unit x.nominal h

def echo (x : Query) (h : Before) := Echo.pair (unit x h)

def repeatable (x : Query) (h : Before) :=
  Vipsa.accepts x.scene x.key (unit x h) [] (echo x h) &&
    B132.nuclei (Grammar.Phonemes.slp x.phones) == x.tones.length

theorem repeats (x : Query) (h : Before) :
    repeatable x h = true ↔ Vipsa.Covers x.scene x.key ∧ Aligned x := by
  rw [repeatable,Bool.and_eq_true,Vipsa.accepted,beq_iff_eq]
  exact and_congr (and_iff_left rfl) Iff.rfl

def controller (x : Query) (i : Nat) : Eti.Request := {x.verb with party.id := i}

def Common (x : Query) :=
  x.verb.party.id ∈ x.scene.targets ∧ ∀ i ∈ x.scene.targets, Eti.Eligible (controller x i)

def common (x : Query) :=
  x.scene.targets.contains x.verb.party.id && x.scene.targets.all (Eti.admit ∘ controller x)

theorem all (x : Query) : common x = true ↔ Common x := by
  simp [common,Common,Eti.eligible]

theorem member {x : Query} (h : Common x) : Eti.Eligible x.verb := h.2 _ h.1

theorem agreement (x : Query) :
    Common x ↔ x.verb.party.id ∈ x.scene.targets ∧ Eti.Eligible x.verb ∧
      ∀ i ∈ x.scene.targets, B018.agree i x.verb.associate = .prathama := by
  constructor
  · intro h
    refine ⟨h.1,member h,?_⟩
    intro i hi
    have t := ((Agreement.controls ..).mp (h.2 i hi).2.2.2).1
    exact ((Grammar.Personal.controller_iff ..).mp t).1.symm
  · rintro ⟨m,e,f⟩
    refine ⟨m,fun i hi => ⟨e.1,e.2.1,e.2.2.1,(Agreement.controls ..).mpr ⟨?_,rfl⟩⟩⟩
    have t := ((Agreement.controls ..).mp e.2.2.2).1
    exact (Grammar.Personal.controller_iff ..).mpr
      ⟨(f i hi).symm,((Grammar.Personal.controller_iff ..).mp t).2⟩

end Panini.Whole.Approach
