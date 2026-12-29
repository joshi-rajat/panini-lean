import Panini.Catalog
import Panini.Integration.Competition
import Panini.Batch.B028

/-!
# Resolving competing proposals at a single site

The caller supplies the competing candidates, their applicability and
any special precedence. Each has a checked citation from the numbering in
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt .
Validity checks a number, not a reading of the text. The three policies are
explicit hypotheses. In particular, raw catalog order is a comparison
model when the prescriptions may have different strength. We make no
general assumption about when 1.4.2 applies.

An optional second result belongs to one rule. Ties between rules instead
retain each winning proposal with its own citation. Output order follows
proposal order and is not another preference. Repeated values can have
distinct derivations. An empty input produces no prediction.
-/

namespace Panini.Grammar.Scheduler

open Catalog

structure Candidate (α : Type) where
  ref : Ref
  checked : valid ref
  strength : Nat
  result : α
  alternative : Option α := none
  deriving DecidableEq, Repr

variable {α : Type}

/-- Validate a supplied reference before computing any order from it. -/
def propose (r : Ref) (strength : Nat) (result : α) (alternative : Option α := none) :
    Option (Candidate α) :=
  if h : valid r then some ⟨r, h, strength, result, alternative⟩ else none

theorem propose_iff (r : Ref) (k : Nat) (x : α) (y : Option α) :
    (propose r k x y).isSome = true ↔ r ∈ refs := by
  rw [mem_refs]
  by_cases h : valid r <;> simp [propose, h]

theorem propose_preserves {r : Ref} {k : Nat} {x : α} {y : Option α} {c : Candidate α}
    (h : propose r k x y = some c) :
    c.ref = r ∧ c.strength = k ∧ c.result = x ∧ c.alternative = y := by
  unfold propose at h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

inductive Policy where
  | later
  | strength
  | strengthThenLater
  deriving DecidableEq, Repr

def score (p : Policy) (c : Candidate α) : Nat :=
  match p with
  | .later => ordinal c.ref
  | .strength => c.strength
  | .strengthThenLater => c.strength * 3983 + ordinal c.ref

/-- The checked ordinal bound makes the combined key lexicographic. -/
theorem higher_iff (x y : Candidate α) :
    score .strengthThenLater x < score .strengthThenLater y ↔
      x.strength < y.strength ∨
      (x.strength = y.strength ∧ ordinal x.ref < ordinal y.ref) := by
  have hx := (ordinal_spec x.checked).1
  have hy := (ordinal_spec y.checked).1
  simp only [score]
  omega

theorem tie_iff (x y : Candidate α) :
    score .strengthThenLater x = score .strengthThenLater y ↔
      x.strength = y.strength ∧ x.ref = y.ref := by
  obtain ⟨hx, ix⟩ := ordinal_spec x.checked
  obtain ⟨hy, iy⟩ := ordinal_spec y.checked
  simp only [score]
  constructor
  · intro h
    have same : ordinal x.ref = ordinal y.ref := by omega
    exact ⟨by omega, ix.symm.trans ((congrArg atOrdinal same).trans iy)⟩
  · rintro ⟨hs, hr⟩
    rw [hs, hr]

def winners (p : Policy) (cs : List (Candidate α)) : List (Candidate α) :=
  cs.filter fun x => cs.all fun y => decide (score p y ≤ score p x)

def Candidate.outputs (c : Candidate α) : List α := c.result :: c.alternative.toList

def resolve (p : Policy) (cs : List (Candidate α)) : List α :=
  (winners p cs).flatMap Candidate.outputs

theorem winner_iff (p : Policy) (cs : List (Candidate α)) (x : Candidate α) :
    x ∈ winners p cs ↔ x ∈ cs ∧ ∀ y ∈ cs, score p y ≤ score p x := by
  simp [winners]

/-- Once a winner is known, membership for every other proposal is exactly
equality of score, including when it offers different alternatives. -/
theorem tied_winner_iff {p : Policy} {cs : List (Candidate α)} {x y : Candidate α}
    (hx : x ∈ winners p cs) (hy : y ∈ cs) :
    y ∈ winners p cs ↔ score p y = score p x := by
  obtain ⟨present, top⟩ := (winner_iff _ _ _).mp hx
  rw [winner_iff]
  constructor
  · intro h
    exact Nat.le_antisymm (top y hy) (h.2 x present)
  · intro h
    rw [h]
    exact ⟨hy, top⟩

theorem outcome_iff (p : Policy) (cs : List (Candidate α)) (z : α) :
    z ∈ resolve p cs ↔ ∃ x ∈ cs,
      (∀ y ∈ cs, score p y ≤ score p x) ∧ (z = x.result ∨ x.alternative = some z) := by
  simp [resolve, winner_iff, Candidate.outputs, and_assoc]

private theorem maximum (p : Policy) (x : Candidate α) (xs : List (Candidate α)) :
    ∃ c ∈ x :: xs, ∀ d ∈ x :: xs, score p d ≤ score p c := by
  induction xs generalizing x with
  | nil => exact ⟨x, by simp⟩
  | cons y ys ih =>
    obtain ⟨c, hc, top⟩ := ih y
    rcases Nat.le_total (score p x) (score p c) with low | high
    · refine ⟨c, List.mem_cons_of_mem _ hc, ?_⟩
      exact List.forall_mem_cons.mpr ⟨low, top⟩
    · refine ⟨x, List.mem_cons_self, ?_⟩
      exact List.forall_mem_cons.mpr ⟨Nat.le_refl _, fun d hd => Nat.le_trans (top d hd) high⟩

theorem winner_exists (p : Policy) (cs : List (Candidate α)) (h : cs ≠ []) :
    ∃ c, c ∈ winners p cs := by
  cases cs with
  | nil => exact absurd rfl h
  | cons x xs =>
    obtain ⟨c, hc⟩ := maximum p x xs
    exact ⟨c, (winner_iff _ _ _).mpr hc⟩

theorem nonempty_iff (p : Policy) (cs : List (Candidate α)) :
    resolve p cs ≠ [] ↔ cs ≠ [] := by
  constructor
  · rintro h rfl
    exact h rfl
  · intro h
    obtain ⟨c, hc⟩ := winner_exists p cs h
    have present : c.result ∈ resolve p cs :=
      List.mem_flatMap.mpr ⟨c, hc, by simp [Candidate.outputs]⟩
    exact List.ne_nil_of_mem present

/-- Rearranging proposals changes neither which values are possible nor
which candidate justifies each such value. -/
theorem perm_invariant (p : Policy) {cs ds : List (Candidate α)} (h : cs.Perm ds) :
    (∀ c, c ∈ winners p cs ↔ c ∈ winners p ds) ∧
    (∀ z, z ∈ resolve p cs ↔ z ∈ resolve p ds) := by
  constructor
  · intro c
    simp only [winner_iff, h.mem_iff]
  · intro z
    simp only [outcome_iff, h.mem_iff]

/-!
## A short-a nominal stem

We take the competing rules and effects from Conflict. The stem-only
benchmark is B013's later-rule comparison at bhyas with its two controls,
and the independent visible-affix calculation in B175. Compare
https://sanskritvidya.com/hi/panini/1/4/2 and
https://ashtadhyayi-lite.github.io/sutra/1.4.2.html .
For the additional suffix candidate at bhis and the limitations of
these policy models see the sources in Conflict, especially
https://www.cam.ac.uk/system/files/rajpopat_phd_thesis_15_dec_2022.pdf#page=51 .
-/

open Conflict Conflict.Rule Batch Integration.Competition

def source : Rule → Ref
  | replace => ⟨7, 1, 9⟩
  | lengthen => ⟨7, 3, 102⟩
  | raise => ⟨7, 3, 103⟩

theorem source_valid (r : Rule) : valid (source r) := by cases r <;> decide

def offer (w : Priority) (r : Rule) : Candidate Rule :=
  ⟨source r, source_valid r, w r, r, none⟩

def effective (p : Policy) (w : Priority) : Priority :=
  fun r => score p (offer w r)

def schedule (p : Policy) (w : Priority) (s : State) : List State :=
  (resolve p ((candidates s).map (offer w))).map (effect s)

-- connects: Panini.Catalog | Panini.Conflict | schedule_exact | The resolver on cited proposals retains exactly the ordered list computed by Conflict at the effective scores.
theorem schedule_exact (p : Policy) (w : Priority) (s : State) :
    schedule p w s = outcomes (effective p w) s := by
  unfold schedule resolve winners outcomes
  simp only [List.filter_map, List.flatMap_map, List.all_map, Function.comp_def,
    Candidate.outputs, offer, Option.toList_none, List.flatMap_singleton']
  rfl

theorem strength_exact (w : Priority) (s : State) :
    schedule .strength w s = outcomes w s :=
  schedule_exact _ _ _

-- connects: Panini.Catalog | Panini.Priority | catalog_is_serial | For these three rules, comparisons of actual catalog ordinals recover the serial policy on all states.
theorem catalog_is_serial (w : Priority) (s : State) :
    schedule .later w s = outcomes serial s := by
  rw [schedule_exact]
  have forget : effective .later w = effective .later serial := rfl
  rw [forget]
  exact (PriorityStudy.agreement_iff _ _).mpr (by decide) s

-- coverage: 1.4.2 | shared_iff | Equal-strength later selection at bhyas and its controls agrees exactly when the resolver puts raising above lengthening.
-- coverage: 7.3.102 | shared_iff | A short-a stem lengthens before bhyām and competes with raising before bhyas.
-- coverage: 7.3.103 | shared_iff | Agreement on the plural bhyas and su outputs is checked before further phonology.
-- connects: Panini.Batch.B013 | Panini.Batch.B175 | shared_iff | Characterize the policies matching both chosen changes and actual affixed strings on every shared ending.
-- connects: Panini.Integration.Competition | Panini.Conflict | shared_iff | The scored resolver agrees with both previous benchmarks for an arbitrary prefix exactly under one relative priority.
theorem shared_iff (p : Policy) (w : Priority) (xs : B175.Phones) :
    (∀ u : Shared,
      schedule p w (start u.ending) = [⟨vowel (B013.chosenChange u.sup), u.ending⟩] ∧
      (schedule p w (start u.ending)).map (word xs) =
        [B175.withEnding (xs ++ ['a']) u.affix]) ↔
      effective p w lengthen < effective p w raise := by
  simp only [schedule_exact]
  constructor
  · intro h
    exact (selection_iff _ .bhyas).mp (h .bhyas).1 rfl
  · intro h u
    exact ⟨(selection_iff _ _).mpr (fun _ => h), (common_words_iff _ _).mpr h u⟩

-- connects: Panini.Catalog | Panini.Batch.B013 | later_agrees | With the raw catalog order the result is independent of caller weights on the three common inputs.
-- connects: Panini.Catalog | Panini.Batch.B175 | later_agrees | The local word is checked against B175.withEnding for every short-a prefix.
theorem later_agrees (w : Priority) (xs : B175.Phones) (u : Shared) :
    schedule .later w (start u.ending) = [⟨vowel (B013.chosenChange u.sup), u.ending⟩] ∧
    (schedule .later w (start u.ending)).map (word xs) =
      [B175.withEnding (xs ++ ['a']) u.affix] := by
  apply (shared_iff .later w xs).mpr _ u
  change ordinal (source lengthen) < ordinal (source raise)
  decide

-- coverage: 7.1.9 | special_iff | With the two supplied ordinary targets, replacement needs strictly higher strength than raising because its citation is earlier.
-- connects: Panini.Catalog | Panini.Conflict | special_iff | For the two unique targets, the citation order breaks a stem-rule tie but cannot promote a tied suffix rule.
theorem special_iff (w : Priority) :
    (schedule .strengthThenLater w (start .bhis) = [⟨.a, .ais⟩] ∧
      schedule .strengthThenLater w (start .bhyas) = [⟨.e, .bhyas⟩]) ↔
      w lengthen ≤ w raise ∧ w raise < w replace := by
  rw [schedule_exact, schedule_exact]
  change Fits (effective .strengthThenLater w) ↔ _
  rw [priority_iff]
  have stem : ordinal (source lengthen) < ordinal (source raise) := by decide
  have earlier : ¬ ordinal (source raise) < ordinal (source replace) := by decide
  simp [effective, higher_iff, offer, stem, earlier]
  omega

/-- A test assignment, giving precedence only to the suffix operation. -/
def suffixStrength : Priority
  | replace => 1
  | _ => 0

theorem policy_contrast :
    schedule .later suffixStrength (start .bhis) = [⟨.e, .bhis⟩] ∧
    schedule .strengthThenLater suffixStrength (start .bhis) = [⟨.a, .ais⟩] ∧
    schedule .later suffixStrength (start .bhyas) = [⟨.e, .bhyas⟩] ∧
    schedule .strengthThenLater suffixStrength (start .bhyas) = [⟨.e, .bhyas⟩] ∧
    schedule .strength suffixStrength (start .bhyas) =
      [⟨.longA, .bhyas⟩, ⟨.e, .bhyas⟩] := by decide

/-!
## A second benchmark: agreement of binary dvandvas

Use B028's supplied analyses, its small lexicon and its examples of groups
of domestic animals or birds. Both nouns denote concrete populations of
the same kind. The ordinary proposal permits collective or coordinate
agreement. In this model the named lexical conditions have higher strength
and the explicit counts take precedence over those conditions. Only the
three population readings below are tested. We neither infer the domain
from the spelling nor license a compound from an arbitrary pair of words.

The lexical and count assumptions follow B028. See
https://avg-sanskrit.org/sutras/2-4-9.html ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.11.htm ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.12.htm ,
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.15.htm and
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.16.htm .
-/

inductive Population where
  | livestock | birds
  deriving DecidableEq, Repr

def Population.domain : Population → B028.Domain
  | .livestock => .domesticAnimal
  | .birds => .bird

def Population.listed (k : Population) (x y : String) (avang : Bool) : Bool :=
  k == .livestock && B028.gavashvaList x y avang

inductive Count where
  | groups | exactlyTen | aboutTen
  deriving DecidableEq, Repr

def Count.quantity : Count → B028.Quantity
  | .groups => .groups
  | .exactlyTen => .exactlyTen
  | .aboutTen => .aboutTen

/-- Generate independently applicable proposals. In particular the general
optional rule stays in the pool even when a lexical condition holds. -/
def groupOffers (enemies listed : Bool) (count : Count) :
    List (Candidate B028.Reading) :=
  (if enemies then [⟨⟨2, 4, 9⟩, by decide, 1, .collective, none⟩] else []) ++
  (if listed then [⟨⟨2, 4, 11⟩, by decide, 1, .collective, none⟩] else []) ++
  [⟨⟨2, 4, 12⟩, by decide, 0, .collective, some .coordinate⟩] ++
  match count with
  | .groups => []
  | .exactlyTen => [⟨⟨2, 4, 15⟩, by decide, 2, .coordinate, none⟩]
  | .aboutTen =>
    if enemies || listed then [⟨⟨2, 4, 16⟩, by decide, 2, .collective, some .coordinate⟩]
    else []

def groupAgreement (p : Policy) (k : Population) (x y : String) (last : B028.Gender)
    (count : Count) (avang : Bool) : List B028.Agreement :=
  (resolve p (groupOffers (B028.enemies x y) (k.listed x y avang) count)).map
    (B028.agreement count.quantity last)

private theorem group_readings (e l : Bool) (q : Count) :
    resolve .strengthThenLater (groupOffers e l q) =
      (B028.quantify q.quantity (if e || l then .required else .optional)).readings ∧
    resolve .later (groupOffers e l q) = (B028.quantify q.quantity .optional).readings := by
  cases q <;> cases e <;> cases l <;> decide

-- coverage: 2.4.9 | group_agreement | The supplied enduring-hostility lexicon takes precedence over population optionality before explicit counting.
-- coverage: 2.4.11 | group_agreement | The domestic-animal list includes the supplied avaṅ distinction for go and aśva.
-- coverage: 2.4.12 | group_agreement | For domestic animals and groups of birds the general candidate permits both collective and coordinate agreement.
-- coverage: 2.4.15 | group_agreement | In these populations, an exact count of ten leaves the coordinate reading.
-- coverage: 2.4.16 | group_agreement | An approximate count of ten restores optionality to the otherwise required collective.
-- connects: Panini.Catalog | Panini.Batch.B028 | group_agreement | Resolving cited lexical, population and count proposals reproduces the separate dvandva procedure for all modeled population inputs.
theorem group_agreement (k : Population) (x y : String) (g h : B028.Gender)
    (q : Count) (avang : Bool) :
    groupAgreement .strengthThenLater k x y h q avang =
      B028.dvandva ⟨x, k.domain, g⟩ ⟨y, k.domain, h⟩ q.quantity avang := by
  have many : decide (q.quantity ≠ .oneEach) = true := by cases q <;> decide
  rw [groupAgreement, (group_readings _ _ _).1, B028.dvandva, many]
  cases k <;> simp [Population.domain, Population.listed, B028.uncounted]

-- connects: Panini.Catalog | Panini.Batch.B028 | later_failure_iff | Determine exactly when catalog order loses a required collective to a later optional proposal.
theorem later_failure_iff (k : Population) (x y : String) (g h : B028.Gender)
    (q : Count) (avang : Bool) :
    groupAgreement .later k x y h q avang ≠
      B028.dvandva ⟨x, k.domain, g⟩ ⟨y, k.domain, h⟩ q.quantity avang ↔
    q = .groups ∧ (B028.enemies x y || k.listed x y avang) = true := by
  rw [← group_agreement]
  unfold groupAgreement
  rw [(group_readings _ _ _).1, (group_readings _ _ _).2]
  cases q <;> cases cond : (B028.enemies x y || k.listed x y avang) <;>
    simp [Count.quantity, B028.quantify, B028.Policy.readings]

/-- With kāka and ulūka, one optional winner under raw order contrasts
with one mandatory winner under lexical precedence. -/
theorem crow_and_owl :
    let pool := groupOffers (B028.enemies "kāka" "ulūka") false .groups
    (winners .later pool).map Candidate.ref = [⟨2, 4, 12⟩] ∧
    resolve .later pool = [.collective, .coordinate] ∧
    (winners .strengthThenLater pool).map Candidate.ref = [⟨2, 4, 9⟩] ∧
    resolve .strengthThenLater pool = [.collective] := by decide

theorem invalid_rejected :
    propose ⟨7, 3, 121⟩ 1000 raise = none ∧
    propose ⟨7, 3, 103⟩ 0 raise = some (offer (fun _ => 0) raise) := by decide

end Panini.Grammar.Scheduler
