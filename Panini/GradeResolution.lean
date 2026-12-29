import Panini.Certified.Opening
import Panini.Certified.GradeLocus

/-!
# Combining the six initial rules at one candidate location

The calling prescription supplies its possible sites before the ik test.
Each result says whether a grade can be realized at this site, and if so
what the conventional substitution table produces. The analysis distinguishes
a conferred marker from one confined to the lakāra. If the marker rule
allows mṛj to take the exceptional branch, that branch cannot turn off a
different prohibition.

This check concerns one step with those inputs. It uses the table in
Initial, including its additional assumptions on r and l following
a or ā. It does not infer the upstream prescription. No priority rule
for arbitrary competing operations is assumed.
-/

namespace Panini.GradeResolution
open Certified.GradeLocus
open Batch
abbrev G := B001.Grade

def operative (d : Derivation) : Bool :=
  supplies d.target &&
  !(issue afterLoss ⟨d,.block⟩) &&
  !(issue protectedOrigin ⟨d,.block⟩) &&
  (!(issue afterMarker ⟨d,.block⟩) || issue afterMarker ⟨d,.reinstate⟩)

def permits (d : Derivation) : Prop :=
  licensed d.target ∧
  (d.ardha = true → .deletion d.trigger .rootPart ∉ d.events) ∧
  d.target.atSite.source = .regular ∧
  (hasCause d → exception d)

private theorem avoidOrigin (x : B001.Source) :
    ¬(x = .didhi ∨ x = .vevi ∨ x = .itAugment) ↔ x = .regular := by
  cases x <;> decide

theorem operative_iff (d : Derivation) : operative d = true ↔ permits d := by
  have forbidden (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [operative, Bool.and_eq_true, Bool.or_eq_true,forbidden,
    exactLocus.iff_spec,exactLoss.iff_spec,exactOrigin.iff_spec,exactMarker.iff_spec,
    permits,lostPart,originSpec,markerSpec]
  by_cases h : licensed d.target
  · simp only [h, true_and, and_true, reduceCtorEq,false_or,true_or,avoidOrigin]
    by_cases hc : hasCause d <;> simp [hc,and_assoc,not_and]
  · simp [h]

def gradeKind : G → Initial.Grade
  | .guna => .guna
  | .vrddhi => .vrddhi

def result (d : Derivation) (v : Initial.Vowel) : Option Initial.Substitute :=
  if v.base == d.target.atSite.base && operative d then
    Initial.substitute? (gradeKind d.target.kind) v
  else none

-- connects: Panini.Certified.GradeLocus | Panini.Initial | exists_iff | Two directions for the grade replacement using the implicit locus, all three prohibitions and the specified substitution table.
-- coverage: 1.1.3 | exists_iff | A matching vowel yields a grade substitute exactly at an authorized locus after the three prohibitions.
-- coverage: 1.1.4 | exists_iff | The possible marker exception leaves the independent same-cause loss prohibition intact.
-- coverage: 1.1.5 | exists_iff | Reinstatement at mṛj can defeat the marker block without reinstating a lost or protected operand.
-- coverage: 1.1.6 | exists_iff | The origin test remains binding even after a marker exception.
theorem exists_iff (d : Derivation) (v : Initial.Vowel) :
    (result d v).isSome = true ↔ v.base = d.target.atSite.base ∧ permits d := by
  by_cases h : v.base = d.target.atSite.base ∧ permits d
  · have ik : Initial.ik v = true := by
      have key := h.2.1.2.2.2
      simpa [Initial.ik, h.1, decode_iK] using key
    simp [result, h.1, operative_iff, h.2, Initial.substitute_domain, ik]
  · simp [result, Bool.and_eq_true, operative_iff,h]

def pronounce (v : Initial.Vowel) (a : B200.Accent) (nasal : Bool) :
    Certified.Opening.Phone :=
  ⟨v.base, match v with
    | .a | .i | .u | .«ṛ» | .«ḷ» => 1
    | _ => 2, a,nasal,true⟩

theorem from_table (g : G) (v : Initial.Vowel) (a : B200.Accent) (nasal : Bool) :
    Certified.Opening.grade g (pronounce v a nasal) = true ↔
      (gradeKind g).accepts v = true := by
  cases g
  · rw [Certified.Opening.exactGu.iff_spec]
    cases v <;> simp only [Certified.Opening.vr,Certified.Opening.gu,pronounce] <;> decide +kernel
  · rw [Certified.Opening.exactVr.iff_spec]
    cases v <;> simp only [Certified.Opening.vr,Certified.Opening.gu,pronounce] <;> decide +kernel

-- connects: Panini.Certified.Opening | Panini.Certified.GradeLocus | grade_correct | Every permitted output has the requested grade at every accent and nasality.
-- coverage: 1.1.1 | grade_correct | Every vṛddhi result of the combined resolver has that designation at its actual duration.
-- coverage: 1.1.2 | grade_correct | Every guṇa result of the combined resolver has that designation at its actual duration.
theorem grade_correct {d : Derivation} {v : Initial.Vowel} {output : Initial.Substitute}
    (h : result d v = some output) (a : B200.Accent) (nasal : Bool) :
    Certified.Opening.grade d.target.kind (pronounce output.nucleus a nasal) = true := by
  rw [from_table]
  unfold result at h
  split at h
  · exact Initial.substitute_grade _ _ h
  · contradiction

/-- A marked mṛj request can yield ār, but an independent loss from
the same affix remains decisive. Moving that loss to a different
occurrence restores the first reading. -/
def withLoss (cause : Nat) : Derivation :=
  let d := markedExample .g .affix
  { d with ardha := true, events := .deletion cause .rootPart :: d.events }

theorem independent_bans :
    result (markedExample .g .affix) .«ṛ» = some ⟨.«ā»,[.r]⟩ ∧
    result (withLoss 7) .«ṛ» = none ∧
    result (withLoss 8) .«ṛ» = some ⟨.«ā»,[.r]⟩ := by decide

end Panini.GradeResolution
