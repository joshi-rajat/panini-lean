import Panini.Batch.B160
import Panini.Fruit

/-!
# Comparing the two nominative derivations at affix substitution

B160 rewrites a supplied case ending. Fruit first attaches an ending and
then rewrites it, eventually producing a whole word. We compare the cited
endings at their shared stage, before deletion of the marker ś, insertion
of n or vowel sandhi. We keep the distinction between a substitution,
retaining an affix and deleting it. A second possible output would also
count as a disagreement.

The common domain consists of ordinary neuter short-a nouns in the
non-vocative first case. The modules agree throughout this domain.
The converse in `agreement_iff` concerns the features encoded by B160,
including combinations that need not be linguistically possible. Neither
module establishes lexical class or handles the exceptions of 7.1.25.
See the analyses linked in both imported modules for the rule readings.
-/

namespace Panini.FruitAgreement

-- connects: Panini.Fruit | Panini.Batch.B160 | agreement_iff | Exact conditions for all three affix choices to agree.

open Batch.B160

/-- Translate grammatical number alone. No substitute is specified here. -/
def slot : Fruit.Number → Sup
  | .singular => .direct .nom .sg
  | .dual => .direct .nom .du
  | .plural => .direct .nom .pl

/-- Check the input to the rewrite independently of its output. -/
theorem same_attachment (n : Fruit.Number) :
    (Fruit.trace n).head?.map (fun e => (e.1, e.2.ending.text)) =
      some (.attach, (slot n).citation) := by
  cases n <;> decide

/-- Read every affix substitution from the actual trace. The post-step
state supplies the citation, including the length distinction śī / śi. -/
def replacements (xs : Fruit.Trace) : List Ending :=
  xs.filterMap fun (r, s) =>
    match r with
    | .replaceSu | .replaceAu | .replaceJas => some (.replace s.ending.text)
    | _ => none

def Agrees (b : Nominal) (n : Fruit.Number) : Prop :=
  rewriteSup .ordinary b (slot n) = replacements (Fruit.trace n)

private theorem no_numeral_shi (w : Word) (k : Kind) :
    numeralPlural w k ≠ some (.replace "śi") := by
  cases k <;> simp [numeralPlural]
  split <;> simp

-- coverage: 7.1.24 | singular_iff | The two singular substitutions agree exactly for neuters ending in short a before lexical exceptions.
theorem singular_iff (b : Nominal) :
    Agrees b .singular ↔ b.neuter = true ∧ b.stem.getLast? = some 'a' :=
  neuterAmIff .ordinary .nom b

-- coverage: 7.1.19 | dual_agreement | The long-vowel dual substitute agrees for any neuter at the shared affix stage.
theorem dual_agreement (w : Word) (k : Kind) :
    Agrees ⟨w, k, true⟩ .dual :=
  neuterDual .ordinary .nom w k

-- coverage: 7.1.20 | plural_iff | For a neuter, agreement on the short-vowel plural substitute is equivalent to no numeral override.
theorem plural_iff (w : Word) (k : Kind) :
    Agrees ⟨w, k, true⟩ .plural ↔ numeralPlural w k = none := by
  change rewriteSup .ordinary ⟨w, k, true⟩ (.direct .nom .pl) = [.replace "śi"] ↔ _
  simp only [rewriteSup, directEnding, ↓reduceIte, List.singleton_inj]
  cases h : numeralPlural w k with
  | none => simp
  | some e =>
    have he : e ≠ .replace "śi" := by
      intro he
      exact no_numeral_shi w k (h.trans (congrArg some he))
    simp [he]

/-- The singular forces the stem and gender tests. The plural also
excludes the exceptional numeral paths. These conditions suffice jointly. -/
theorem agreement_iff (b : Nominal) :
    (∀ n, Agrees b n) ↔ b.neuter = true ∧ b.stem.getLast? = some 'a' ∧
      numeralPlural b.stem b.kind = none := by
  rcases b with ⟨w, k, g⟩
  constructor
  · intro h
    obtain ⟨hg, ha⟩ := (singular_iff _).mp (h .singular)
    change g = true at hg
    subst g
    exact ⟨rfl, ha, (plural_iff w k).mp (h .plural)⟩
  · rintro ⟨hg, ha, hp⟩ n
    change g = true at hg
    subst g
    cases n with
    | singular => exact (singular_iff _).mpr ⟨rfl, ha⟩
    | dual => exact dual_agreement w k
    | plural => exact (plural_iff w k).mpr hp

/-- This applies even if the trace was supplied separately and checked
using Fruit's replay function. Both the original affix and the full list
of replacements agree for any common neuter short-a stem. -/
theorem complete_agreement (w : Word) (ha : w.getLast? = some 'a')
    (n : Fruit.Number) (xs : Fruit.Trace) (h : Fruit.complete (Fruit.start n) xs = true) :
    xs.head?.map (fun e => (e.1, e.2.ending.text)) = some (.attach, (slot n).citation) ∧
    rewriteSup .ordinary ⟨w, .common, true⟩ (slot n) = replacements xs := by
  rw [(Fruit.complete_iff n xs).mp h]
  exact ⟨same_attachment n, (agreement_iff ⟨w, .common, true⟩).mpr ⟨rfl, ha, rfl⟩ n⟩

/-- The additional conservative ṇatva guard in Fruit can reduce the set
of accepted inputs. Every accepted input still passes B160's vowel test. -/
theorem accepted_agreement {stem base : String} (h : Fruit.base? stem = some base)
    (n : Fruit.Number) : Agrees ⟨stem.data, .common, true⟩ n := by
  have ha : stem.data.getLast? = some 'a' := by
    rw [List.getLast?_eq_head?_reverse]
    unfold Fruit.base? at h
    split at h
    · rename_i rest hr
      rw [hr]
      rfl
    · contradiction
  exact (agreement_iff ⟨stem.data, .common, true⟩).mpr ⟨rfl, ha, rfl⟩ n

/-- B160 can substitute an affix for patra before ṇatva would matter.
Fruit declines to produce a surface form. This is a domain difference. -/
theorem patra_boundary :
    Fruit.derive? "patra" 3 = none ∧
    Agrees ⟨"patra".data, .common, true⟩ .plural :=
  ⟨by decide, (plural_iff _ _).mpr rfl⟩

end Panini.FruitAgreement
