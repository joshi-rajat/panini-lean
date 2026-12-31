import Panini.Whole.CommandSamples

/-!
# Replaying the command

Read the actual history, checking the pre-pause noun, the status of
the marked imperative, the resolved slot and the final boundary.
An accepted history also supplies evidence for the parallel mood choice.
-/

namespace Panini.Whole.Oblation
open Batch Certified Directive

def replay (s : Bool) (q : Input) (t : Trace) (w : String) :=
  registered q.facts && (Integration.NumberCase.number? q.count == some t.number) &&
  (!q.facts.speech.metrical && requests q.facts.speech) &&
  (t.verbal == (hi false,finalSlot q.facts.verb)) &&
  (join q.facts.verb t.verbal.2 == some t.verb) &&
  Evidence.prefixOK test s (noun q) t.nominal t.left &&
  (contact t.number t.left t.verb).contains w

theorem validates (s first : Bool) (q : Input) (t : Trace) (w : String) :
    replay s q t w = true ↔ (t,w) ∈ generate s first q := by
  simp only [replay,trace_iff,Licenses,Eligible,Bool.and_eq_true,Bool.not_eq_true',
    List.contains_iff,beq_iff_eq,people,Nominal.column,asks,and_assoc]
  by_cases h : t.verbal = (hi false,finalSlot q.facts.verb)
  · simp only [h,joined,Option.some.injEq,eq_comm (a := t.verb)]
  · simp [h]

def Marked (i : Speech) (x : B062.Imperative) :=
  Agreement.CertifiedChoice i.actor i.associate .parasmai sip ∧
    AgreementEndings.assignment ⟨cell i,sip.citation⟩ ∧
    Absolutives.SarvaSpec (Directive.designation x) ∧ (following x).sounds = ['h','i'] ∧
      (following x).marks = ['N']

-- connects: Panini.Whole.HiMarks | Panini.Whole.Command | evidence | A replayed path has the right pre-deletion markers and supports the independent liṅ choice for the same speech.
theorem evidence {s : Bool} {q : Input} {t : Trace} {w : String}
    (h : replay s q t w = true) (first : Bool) :
    Marked q.facts.speech t.verbal.1 ∧
    Realization first (site q.facts.verb) q.facts.speech t.verbal.1 t.verbal.2 ∧
    Mood.run .direct Mood.directives (Mood.single .ling) (query q.facts.speech .ling) = true ∧
    t.nominal.1.2 = t.number := by
  obtain ⟨_,p,a,k,_,e,_⟩ := (trace_iff ..).mp ((validates s first ..).mp h)
  obtain ⟨_,u,_⟩ := admitted ((Evidence.prefix_iff ..).mp e)
  rw [k]
  have m : hi false ∈ forms q.facts.speech := (choices ..).mpr ⟨a.2,.inl rfl⟩
  refine ⟨marked _ _ m,(run_iff ..).mp ?_,also_ling _ a.2,Construction.number_unique u p⟩
  rw [resolved _ _ _ a]
  exact List.mem_cons_self

def grid (live : Bool) :=
  keys.flatMap fun k => account live k.role k.number k.verb

theorem count (live : Bool) :
    (grid live).Nodup ∧ (grid live).length = 24 := by
  cases live <;> decide +kernel

end Panini.Whole.Oblation
