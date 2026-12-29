import Std

/-!
# Placement and karmapravacanīya in 1.4.80–98, then the new domain of 1.4.99

* Source numbering follows
  https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
* Kāśikāvṛtti ad 1.4.80–100, including the causal reading in 84, the
  inclusive boundary in 89, the exclusion of bhāga in 91 and the
  suppression of prefix-dependent operations in 93–96
  https://sa.wikisource.org/wiki/काशिकावृत्तिः/प्रथमोध्यायः
* The two orders of separation in 1.4.82, and the finite and participial
  substitutes in 1.4.99
  https://sanskritvidya.com/panini/1/4/82
  https://ashtadhyayi.com/sutraani/1/4/99
* Bālamanoramā ad 1.4.98 for carrying forward īśvare with kṛ
  https://avg-sanskrit.org/sutras/1-4-98.html
* Kāśikā ad 2.3.8–11 for a downstream check on the relational uses
  https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
  https://avg-sanskrit.org/sutras/2-3-10.html

The input is an analysed occurrence. The meaning, the verbal association
when independently available, and the relevant dependent are supplied.
Cases below are local predictions for one such dependent. No case is
predicted for a merely verbal effect or for an object of kṛ. We do not
recover semantic analyses from spellings or implement accent or ṣatva.
The closed particle inventory and the comparisons on natural numbers
are a small model of the cited constructions.
-/

namespace Panini.Batch.B017

inductive Register where
  | ordinary | vedic
  deriving DecidableEq, Repr

/-- Either designation suffices for the positional constraint. -/
inductive Verbal where
  | gati | upasarga
  deriving DecidableEq, Repr

/-- Positions are slots in a sequence of units, before phonological fusion.
We consider a single linked pair with no stacked prefixes. -/
def placement (reg : Register) (_kind : Verbal) (particle root : Nat) : Bool :=
  decide (particle + 1 = root) ||
    (reg == .vedic && (decide (root < particle) || decide (particle + 1 < root)))

-- coverage: 1.4.80 | ordinary_placement | A single linked gati or upasarga immediately precedes its root in the ordinary register.
theorem ordinary_placement (v : Verbal) (i j : Nat) :
    placement .ordinary v i j = true ↔ j = i + 1 := by
  simp [placement]
  omega

-- coverage: 1.4.81 | vedic_both_orders | Both adjacent orders are licensed for a Vedic verbal particle.
theorem vedic_both_orders (v : Verbal) (i : Nat) :
    placement .vedic v i (i + 1) = true ∧
    placement .vedic v (i + 1) i = true ∧
    placement .ordinary v (i + 1) i = false := by
  simp [placement]
  omega

-- coverage: 1.4.82 | separated_placement | Vedic placement permits arbitrarily many intervening slots, ordinary placement excludes them.
theorem separated_placement (v : Verbal) (i j : Nat)
    (h : i + 1 < j ∨ j + 1 < i) (r : Register) :
    placement r v i j = true ↔ r = .vedic := by
  cases r <;> simp [placement] <;> omega

theorem vedic_distinct (v : Verbal) (i j : Nat) :
    placement .vedic v i j = true ↔ i ≠ j := by
  simp [placement]
  omega

inductive Particle where
  | anu | upa | apa | pari | ang | prati | abhi | adhi | su | ati | api
  deriving DecidableEq, Repr

inductive Reference where
  | landmark | characterization | share | distribution
  deriving DecidableEq, Repr

inductive Exchange where
  | substitute | returnGift
  deriving DecidableEq, Repr

/-- In the first reading an unspoken word contributes a meaning, e.g.
an implied small quantity. The fourth reading is censure. -/
inductive ApiUse where
  | ellipsis | possibility | permission | reproach | conjunction
  deriving DecidableEq, Repr

inductive Boundary where
  | exclusive | inclusive
  deriving DecidableEq, Repr

inductive Domain where
  | independent | beforeKr
  deriving DecidableEq, Repr

/-- A larger score means a higher rank. Measure is the total compared
with a base quantity. Performance counts repetitions beyond completion.
These are independent tests for hīna, adhika and atikramaṇa. -/
inductive Frame where
  | causalSign
  | association
  | rank (subject standard : Nat)
  | measure (total base : Nat)
  | exclusion
  | limit (edge : Boundary)
  | reference (use : Reference)
  | exchange (use : Exchange)
  | noAddedMeaning
  | performance (praise : Bool) (extraSteps : Nat)
  | utterance (use : ApiUse)
  | authority (context : Domain)
  | other
  deriving DecidableEq, Repr

/-- The four shared readings of 1.4.90, extended selectively by 1.4.91. -/
def referenceParticles (r : Reference) : List Particle :=
  [.prati, .pari, .anu] ++ (if r = .share then [] else [.abhi])

/-- Distribute the heading of 1.4.83 over the semantic frames. In 84 the
causal sign is treated separately from the simple landmark of 90. The
association in 85 is restricted to the river/army type of connection.
Both 87 and 95 retain an earlier reading through ca. -/
def candidates : Frame → List Particle
  | .causalSign | .association => [.anu]
  | .rank a b => if a < b then [.anu, .upa] else []
  | .measure a b => if b < a then [.upa] else []
  | .exclusion => [.apa, .pari]
  | .limit _ => [.ang]
  | .reference r => referenceParticles r
  | .exchange _ => [.prati]
  | .noAddedMeaning => [.adhi, .pari]
  | .performance praised extra =>
      if praised then [.su, .ati] else if 0 < extra then [.ati] else []
  | .utterance _ => [.api]
  | .authority _ => [.adhi]
  | .other => []

inductive Case where
  | accusative | instrumental | ablative | locative
  deriving DecidableEq, Repr

/-- Selected application of 2.3.8–11. The designated dependent is the
standard for comparison, the source for exchange, or the related term in
an independent ownership construction. For a limit we select the ablative
construction exemplified with Pāṭaliputra. Other uses have no external
dependent in this model. -/
def dependent : Frame → Option Case
  | .measure .. | .authority .independent => some .locative
  | .exclusion | .limit _ | .exchange _ => some .ablative
  | .causalSign | .association | .rank .. | .reference _ => some .accusative
  | _ => none

/-- Each branch chooses a single analysis. The optional prior designation
on the fallback branch records a verbal link if the caller supplied one. -/
inductive Analysis where
  | kp (governs : Option Case)
  | fallback (prior : Option Verbal)
  deriving DecidableEq, Repr

/-- The kṛ option modifies only the inherited authority reading. -/
def analyses (p : Particle) (f : Frame) (prior : Option Verbal) : List Analysis :=
  if p ∈ candidates f then
    [.kp (dependent f)] ++ (if f = .authority .beforeKr then [.fallback prior] else [])
  else [.fallback prior]

-- coverage: 1.4.83 | scope_iff | A successful scoped rule supplies exactly the karmapravacanīya branch and its associated case prediction.
theorem scope_iff (p : Particle) (f : Frame) (prior : Option Verbal)
    (c : Option Case) :
    Analysis.kp c ∈ analyses p f prior ↔ p ∈ candidates f ∧ c = dependent f := by
  unfold analyses
  split <;> rename_i h
  · simp only [h, true_and]
    split <;> simp
  · simp [h]

theorem fallback_iff (p : Particle) (f : Frame) (prior : Option Verbal) :
    Analysis.fallback prior ∈ analyses p f prior ↔
      p ∉ candidates f ∨ f = .authority .beforeKr := by
  unfold analyses
  split <;> rename_i h
  · simp only [h, not_true_eq_false, false_or]
    split <;> rename_i hk <;> simp [hk]
  · simp [h]

/-- Case selection from a specific branch. No effect leaves the prior
case alone. In the next two tests the competing case is the instrumental. -/
def applyCase (prior : Case) : Analysis → Case
  | .kp (some c) => c
  | _ => prior

-- coverage: 1.4.84 | causal_anu | The causal sign with anu overrides the competing instrumental in the selected case construction.
theorem causal_anu (p : Particle) (v : Option Verbal) :
    (analyses p .causalSign v).map (applyCase .instrumental) = [.accusative] ↔
      p = .anu := by
  by_cases h : p = .anu <;> simp [analyses, candidates, dependent, applyCase, h]

-- coverage: 1.4.85 | associated_anu | In the army by a river type of association only anu changes the instrumental to accusative.
theorem associated_anu (p : Particle) (v : Option Verbal) :
    (analyses p .association v).map (applyCase .instrumental) = [.accusative] ↔
      p = .anu := by
  by_cases h : p = .anu <;> simp [analyses, candidates, dependent, applyCase, h]

-- coverage: 1.4.86 | inferior_anu | Strict inferiority to a standard triggers the anu designation and accusative prediction.
theorem inferior_anu (a b : Nat) (v : Option Verbal) :
    Analysis.kp (some .accusative) ∈ analyses .anu (.rank a b) v ↔ a < b := by
  rw [scope_iff]
  by_cases h : a < b <;> simp [candidates, dependent, h]

-- coverage: 1.4.87 | upa_comparisons | Upa inherits inferiority and marks an excess over a measure with a distinct case.
theorem upa_comparisons (a b : Nat) (v : Option Verbal) :
    (Analysis.kp (some .accusative) ∈ analyses .upa (.rank a b) v ↔ a < b) ∧
    (Analysis.kp (some .locative) ∈ analyses .upa (.measure a b) v ↔ b < a) ∧
    (Analysis.kp (some .locative) ∉ analyses .anu (.measure a b) v) := by
  simp only [scope_iff]
  by_cases h : a < b <;> by_cases k : b < a <;> simp [candidates, dependent, h, k]

-- coverage: 1.4.88 | exclusion_iff | Both apa and pari give the ablative prediction in an exclusion frame.
theorem exclusion_iff (p : Particle) (v : Option Verbal) :
    Analysis.kp (some .ablative) ∈ analyses p .exclusion v ↔ p = .apa ∨ p = .pari := by
  simp [scope_iff, candidates, dependent]

/-- A semantic check on a linearly ordered stretch ending at stop. -/
def reaches (b : Boundary) (stop site : Nat) : Bool :=
  decide (site < stop) || (b == .inclusive && site == stop)

-- coverage: 1.4.89 | ang_limits | Both boundary readings license āṅ while disagreeing on whether the endpoint is included.
theorem ang_limits (p : Particle) (v : Option Verbal) (b : Boundary) (stop : Nat) :
    (Analysis.kp (some .ablative) ∈ analyses p (.limit b) v ↔ p = .ang) ∧
    (reaches b stop stop = true ↔ b = .inclusive) ∧
    reaches b stop (stop + 1) = false := by
  simp [scope_iff, candidates, dependent, reaches]

-- coverage: 1.4.90 | reference_iff | The four reference readings share prati, pari and anu and predict accusative for the dependent.
theorem reference_iff (p : Particle) (r : Reference) (v : Option Verbal) :
    Analysis.kp (some .accusative) ∈ analyses p (.reference r) v ↔
    (p = .prati ∨ p = .pari ∨ p = .anu) ∨ (p = .abhi ∧ r ≠ .share) := by
  by_cases h : r = .share <;> simp [scope_iff, candidates, referenceParticles, dependent, h, or_assoc]

-- coverage: 1.4.91 | abhi_iff | Abhi inherits precisely the non-share readings within the four reference readings.
theorem abhi_iff (r : Reference) (v : Option Verbal) :
    Analysis.kp (some .accusative) ∈ analyses .abhi (.reference r) v ↔ r ≠ .share := by
  simp [reference_iff]

/-- The same particle can govern different cases depending on the relation. -/
theorem pari_case_change (r : Reference) (v : Option Verbal) :
    analyses .pari .exclusion v = [.kp (some .ablative)] ∧
    analyses .pari (.reference r) v = [.kp (some .accusative)] := by
  cases r <;> constructor <;> rfl

-- coverage: 1.4.92 | exchange_iff | Prati selects the original or source term in substitution and return-gift constructions.
theorem exchange_iff (p : Particle) (r : Exchange) (v : Option Verbal) :
    Analysis.kp (some .ablative) ∈ analyses p (.exchange r) v ↔ p = .prati := by
  simp [scope_iff, candidates, dependent]

/-- Projection onto the position check of 80–82. This says only whether
that check applies. Other word-order constraints are outside the model. -/
def verbalCheck (r : Register) (i j : Nat) : Analysis → Option Bool
  | .fallback (some v) => some (placement r v i j)
  | _ => none

-- coverage: 1.4.93 | no_added_meaning | Semantically redundant adhi and pari suppress an otherwise available verbal placement check.
theorem no_added_meaning (p : Particle) (v : Verbal) (r : Register) (i j : Nat) :
    (analyses p .noAddedMeaning (some v)).map (verbalCheck r i j) = [none] ↔
      p = .adhi ∨ p = .pari := by
  by_cases h : p = .adhi ∨ p = .pari <;>
    simp [analyses, candidates, h, dependent, verbalCheck]

-- coverage: 1.4.94 | praise_su | Praise of the action blocks the prior upasarga designation for su independently of repetition.
theorem praise_su (praised : Bool) (extra : Nat) :
    (analyses .su (.performance praised extra) (some .upasarga) =
      [.kp none] ↔ praised = true) ∧
    (analyses .su (.performance praised extra) (some .upasarga) =
      [.fallback (some .upasarga)] ↔ praised = false) := by
  cases praised <;> cases extra <;> simp [analyses, candidates, dependent]

-- coverage: 1.4.95 | ati_both | Ati inherits praise and adds the case of acting beyond completion.
theorem ati_both (praised : Bool) (extra : Nat) (v : Option Verbal) :
    Analysis.kp none ∈ analyses .ati (.performance praised extra) v ↔
      praised = true ∨ 0 < extra := by
  cases praised <;> cases extra <;> simp [scope_iff, candidates, dependent]

-- coverage: 1.4.96 | api_five | Api in any of the five selected readings blocks the prior verbal designation without imposing a case.
theorem api_five (p : Particle) (u : ApiUse) (v : Verbal) :
    (analyses p (.utterance u) (some v) = [.kp none] ↔ p = .api) ∧
    (analyses p (.utterance u) (some v) = [.fallback (some v)] ↔ p ≠ .api) := by
  by_cases h : p = .api <;> simp [analyses, candidates, dependent, h]

/-- Inverse check across the whole fragment. Neither praise nor
continuation past completion alone suffices to classify api. -/
theorem api_only (f : Frame) (v : Option Verbal) (c : Option Case) :
    Analysis.kp c ∈ analyses .api f v ↔ (∃ u, f = .utterance u) ∧ c = none := by
  rw [scope_iff]
  cases f <;> simp [candidates, referenceParticles, dependent] <;>
    split <;> simp <;> split <;> simp

-- coverage: 1.4.97 | authority_adhi | Adhi in the independent owner-owned relation selects the locative construction.
theorem authority_adhi (p : Particle) (v : Option Verbal) :
    Analysis.kp (some .locative) ∈ analyses p (.authority .independent) v ↔ p = .adhi := by
  simp [scope_iff, candidates, dependent]

-- coverage: 1.4.98 | optional_iff | Exactly adhi marking authority with kṛ has both a designated branch and the prior analysis.
theorem optional_iff (p : Particle) (f : Frame) (v : Option Verbal) :
    (Analysis.kp (dependent f) ∈ analyses p f v ∧
      Analysis.fallback v ∈ analyses p f v) ↔ p = .adhi ∧ f = .authority .beforeKr := by
  rw [scope_iff, fallback_iff]
  by_cases hk : f = .authority .beforeKr
  · subst f
    simp [candidates]
  · simp [hk]

theorem kr_checks (r : Register) (i j : Nat) :
    (analyses .adhi (.authority .beforeKr) (some .gati)).map (verbalCheck r i j) =
      [none, some (placement r .gati i j)] := by
  rfl

/-- Only analysed l-substitutes enter the next classifier. A finite
ending uses the zero-based order of 3.4.78. The participles are the
ones in the Kāśikā on 1.4.99–100. -/
inductive LaSubstitute where
  | ting (slot : Fin 18)
  | satr | kvasu | sanac | kanac
  deriving DecidableEq, Repr

inductive Pada where
  | parasmai | atmane
  deriving DecidableEq, Repr

/-- The next rule 1.4.100 narrows the default of 1.4.99. -/
def pada : LaSubstitute → Pada
  | .ting i => if 9 ≤ i.val then .atmane else .parasmai
  | .sanac | .kanac => .atmane
  | _ => .parasmai

-- coverage: 1.4.99 | parasmai_iff | Default parasmaipada survives on the first three finite triads and śatṛ and kvasu after the 1.4.100 exception.
theorem parasmai_iff (s : LaSubstitute) :
    pada s = .parasmai ↔
      (∃ i : Fin 18, s = .ting i ∧ i.val / 3 < 3) ∨ s = .satr ∨ s = .kvasu := by
  cases s <;> simp [pada]
  omega

example : pada (.ting 8) = .parasmai ∧ pada (.ting 9) = .atmane := by decide
example : analyses .abhi (.reference .share) none = [.fallback none] := by decide
example : analyses .ang .other (some .upasarga) = [.fallback (some .upasarga)] := by decide
example : analyses .upa (.measure 3 3) none = [.fallback none] := by decide

end Panini.Batch.B017
