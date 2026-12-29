import Panini.Batch.B160
import Panini.Priority

/-!
# Comparing bhis decisions in two fragments

At a short-a base with bhis, compare only the set of suffix choices before
phonology. Both stem operations in `Conflict` retain bhis, so they count as
one suffix choice even when both win. The ordinary common noun is shared
ground. The other comparisons test what happens if one reuses that same
input state outside its intended scope, ignoring register or lexical data.
The Vedic test uses the two short-a witnesses in `Batch.B160`. It excludes
nadī and makes no claim about other Vedic uses or subsequent stem changes.
-/

namespace Panini.PriorityAgreement

-- connects: Panini.Conflict | Panini.Batch.B160 | register_needed | A single priority cannot cover both ordinary and Vedic readings on identical inputs.

open Conflict Conflict.Rule Batch.B160

private def suffix : Conflict.State → Option Batch.B160.Ending
  | ⟨_, .ais⟩ => some (.replace "ais")
  | ⟨_, .bhis⟩ => some (.keep .bhis)
  | _ => none

/-- Compare membership to discard order and duplicate suffix choices. -/
def Agrees (p : Priority) (choices : List Batch.B160.Ending) : Prop :=
  ∀ e, e ∈ (outcomes p (start .bhis)).filterMap suffix ↔ e ∈ choices

def stemMax (p : Priority) := max (p lengthen) (p raise)

private theorem projected_iff (p : Priority) (e : Batch.B160.Ending) :
    e ∈ (outcomes p (start .bhis)).filterMap suffix ↔
      (stemMax p ≤ p replace ∧ e = .replace "ais") ∨
      (p replace ≤ stemMax p ∧ e = .keep .bhis) := by
  simp only [outcomes, bhis_candidates, List.filterMap_map, List.mem_filterMap,
    List.mem_filter, List.all_eq_true, decide_eq_true_eq, List.forall_mem_cons,
    List.forall_mem_nil, List.mem_cons, List.not_mem_nil]
  simp [and_assoc, or_and_right, exists_or, effect, start, suffix, stemMax]
  simp only [@eq_comm _ (.replace "ais") e, @eq_comm _ (.keep .bhis) e]
  by_cases hr : e = .replace "ais" <;> by_cases hk : e = .keep .bhis <;>
    simp [hr, hk] <;> omega

private theorem choices_iff (p : Priority) :
    (Agrees p [.replace "ais"] ↔ stemMax p < p replace) ∧
    (Agrees p [.replace "ais", .keep .bhis] ↔ stemMax p = p replace) ∧
    (Agrees p [.keep .bhis] ↔ p replace < stemMax p) := by
  have ais (es) (h : Agrees p es) : stemMax p ≤ p replace ↔ .replace "ais" ∈ es := by
    simpa using (projected_iff _ _).symm.trans (h (.replace "ais"))
  have bhis (es) (h : Agrees p es) : p replace ≤ stemMax p ↔ .keep .bhis ∈ es := by
    simpa using (projected_iff _ _).symm.trans (h (.keep .bhis))
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · have hk := bhis _ h
    simp at hk
    exact hk
  · intro h e
    rw [projected_iff]
    simp [Nat.le_of_lt h, Nat.not_le_of_lt h]
  · exact Nat.le_antisymm ((ais _ h).mpr (by simp)) ((bhis _ h).mpr (by simp))
  · intro h e
    rw [projected_iff]
    simp [h]
  · have hr := ais _ h
    simp at hr
    exact hr
  · intro h e
    rw [projected_iff]
    simp [Nat.le_of_lt h, Nat.not_le_of_lt h]

-- coverage: 7.1.9 | ordinary_iff | For any ordinary common noun in short a, the two models agree exactly when replacement beats both stem operations.
theorem ordinary_iff (p : Priority) (w : Word) (ha : w.getLast? = some 'a') (g : Bool) :
    Agrees p (rewriteSup .ordinary ⟨w, .common, g⟩ .bhis) ↔ stemMax p < p replace := by
  rw [(ordinaryAisIff w g).mpr ha]
  exact (choices_iff p).1

/-- A ranking inferred from the two reference forms passes every such test. -/
theorem ordinary_of_matches {p : Priority} {tests : List Conflict.Ending}
    (both : Conflict.Ending.bhis ∈ tests ∧ Conflict.Ending.bhyas ∈ tests)
    (pass : PriorityStudy.Matches tests p) (w : Word) (ha : w.getLast? = some 'a') (g : Bool) :
    Agrees p (rewriteSup .ordinary ⟨w, .common, g⟩ .bhis) := by
  apply (ordinary_iff p w ha g).mpr
  have order := (PriorityStudy.identifies_iff tests).mpr both p pass
  unfold stemMax
  omega

-- coverage: 7.1.10 | vedic_iff | For the modeled Vedic deva and sarva alternatives, the unchanged three-rule input requires an exact tie.
theorem vedic_iff (p : Priority) (b : Nominal)
    (witness : (b.kind = .common ∧ b.stem = "deva".toList) ∨
      (b.kind = .pronoun ∧ b.stem = "sarva".toList)) :
    Agrees p (rewriteSup .vedic b .bhis) ↔ stemMax p = p replace := by
  have choices : rewriteSup .vedic b .bhis = [.replace "ais", .keep .bhis] := by
    rcases witness with ⟨kind, stem⟩ | ⟨kind, stem⟩ <;>
      simp [rewriteSup, bhisChoices, kind, stem, Kind.blocksAis]
  rw [choices]
  exact (choices_iff p).2.1

theorem register_needed (g : Bool) :
    let deva : Nominal := ⟨"deva".toList, .common, g⟩
    ¬ ∃ p, Agrees p (rewriteSup .ordinary deva .bhis) ∧
      Agrees p (rewriteSup .vedic deva .bhis) := by
  intro deva
  rintro ⟨p, ordinary, vedic⟩
  have hi := (ordinary_iff p "deva".toList (by decide) g).mp ordinary
  have tie := (vedic_iff p deva (Or.inl ⟨rfl, rfl⟩)).mp vedic
  exact (Nat.ne_of_lt hi) tie

-- coverage: 7.1.11 | deictic_iff | At a supplied short-a deictic base, omitting the inserted-k flag would require opposite strict comparisons.
theorem deictic_iff (p : Priority) (w : Word) (ha : w.getLast? = some 'a')
    (origin : Demonstrative) (g : Bool) :
    (Agrees p (rewriteSup .ordinary ⟨w, .deictic origin false, g⟩ .bhis) ↔
      p replace < stemMax p) ∧
    (Agrees p (rewriteSup .ordinary ⟨w, .deictic origin true, g⟩ .bhis) ↔
      stemMax p < p replace) := by
  obtain ⟨withoutK, withK⟩ := demonstrativeBlock w ha origin g
  rw [withoutK, withK]
  exact ⟨(choices_iff p).2.2, (choices_iff p).1⟩

theorem inserted_k_needed (w : Word) (ha : w.getLast? = some 'a')
    (origin : Demonstrative) (g : Bool) :
    ¬ ∃ p, ∀ k, Agrees p (rewriteSup .ordinary ⟨w, .deictic origin k, g⟩ .bhis) := by
  rintro ⟨p, h⟩
  obtain ⟨lo, hi⟩ := deictic_iff p w ha origin g
  exact Nat.lt_asymm (lo.mp (h false)) (hi.mp (h true))

end Panini.PriorityAgreement
