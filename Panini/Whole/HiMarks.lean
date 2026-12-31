import Panini.Whole.Directive
import Panini.Certified.Retention
import Panini.Certified.StemElisions

/-!
# Transfer the effective imperative markers

Retain the second singular address throughout the substitution.
The sārvadhātuka designation tests the source of the ending. The
special ṅit treatment uses the marker list after 3.4.87–88.
-/

namespace Panini.Whole.Directive
open Batch Grammar Certified
open StemElisions (Affix)

def designation (x : B062.Imperative) : Absolutives.Designation :=
  { basis := .dhatoh, personal := some (.lot,⟨.parasmai,.second,.sg⟩),
    markers := if x.pit then ['p'] else [], out := [.sarvadhatuka] }

def classTest (x : B062.Imperative) : Certified.Retention.Request :=
  { left := [], suffix := .other, front := .ordinary .h, result := .asNg,
    markers := if x.pit then [.p] else [], pada := some .parasmai,
    classes := if Absolutives.assigns (designation x) .sarvadhatuka then
      (designation x).out else [] }

def ng (x : B062.Imperative) := Certified.Retention.fromClass (classTest x)

theorem designated (x : B062.Imperative) :
    Absolutives.assigns (designation x) .sarvadhatuka = true :=
  (Absolutives.exactSarva.iff_spec _).mpr ⟨rfl,.inl ⟨_,_,rfl⟩,rfl⟩

theorem ng_iff (x : B062.Imperative) : ng x = true ↔ x.pit = false := by
  rw [ng,Certified.Retention.exactClass.iff_spec,Certified.Retention.classSpec,classTest,designated]
  cases e : x.pit <;> simp [designation,e]

def following (x : B062.Imperative) : Affix :=
  { tag := .hi, series := .sarva, sounds := (Personal.spell x.body).data,
    marks := if ng x then ['N'] else (designation x).markers }

theorem inherited (p : Bool) :
    (following (hi p)).sounds = ['h','i'] ∧
    (following (hi p)).marks = if p then ['p'] else ['N'] := by
  constructor
  · rfl
  · simp only [following,ng_iff]
    cases p <;> rfl

-- connects: Panini.Whole.Directive | Panini.Certified.Retention | marked | Keep the same addressed singular occurrence through assignment, hi substitution and the effective marker test.
theorem marked (i : Speech) (x : B062.Imperative) (e : x ∈ forms i) :
    Agreement.CertifiedChoice i.actor i.associate .parasmai sip ∧
    AgreementEndings.assignment ⟨cell i,sip.citation⟩ ∧
    Absolutives.SarvaSpec (designation x) ∧
    (following x).sounds = ['h','i'] ∧
    (following x).marks = if x.pit then ['p'] else ['N'] := by
  obtain ⟨a,h⟩ := (choices ..).mp e
  have u := certified i a
  refine ⟨u.1,u.2,(Absolutives.exactSarva.iff_spec _).mp (designated x),?_⟩
  rcases h with rfl|⟨_,rfl⟩
  · exact inherited false
  · exact inherited true

end Panini.Whole.Directive
