import Panini.Batch.B022
import Panini.Batch.B026
import Panini.Batch.B028
import Panini.Batch.B120

/-!
# A genitive whole, its part and the order of a tatpuruṣa

In a genitive expansion the dependent can be the whole in a part
construction, the standard in a selection, or an ordinary possessor.
In the first analysis we test just the part words in 2.2.1–3. Their
special orders take precedence over the ordinary genitive route. The
four fraction keys are read as neuter in the examples. In particular
the ordinal prohibition in 11 cannot be used to remove the whole-first
alternative in 3. Contrast 10, where a group supplies two case choices
but the genitive fails to license a compound. For 5 the expanded case
of jāta is supplied separately, as in māso jātasya.

Follow the Kāśikā on the following rules.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.41.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.101.htm

Supply related words in their intended senses with distinct stem keys.
The list of individuals names each whole once. The dependent has a
referent identifier for the whole or group. A part has an independently
supplied owner identifier. Empty output means no compound on this route,
leaving uncombined phrases outside the output. We use lexical stems
before sandhi. The gender projection is for ordinary tatpuruṣas outside
the special gender lists and without further suffix changes. The final
section on khārī instead studies the choice of a marked suffix alone.
-/

namespace Panini.Derivation.GenitiveCompounds

open Batch
open B022 (Nom Members)
open B026 (Content Vibhakti)

structure Input where
  dependent : Nom
  head : Nom
  individuals : List Nat
  depGender : B028.Gender
  headGender : B022.Gender
  deriving Repr

inductive Reading where
  | residual (content : List Content) (owner : Nat)
  | selection (criterion : B022.Criterion) (picked : List Nat)
  | duration (measured : Nat) (observed : Vibhakti)
  deriving Repr

/-- Used only after the nonempty test in casesFor. -/
private def number : List Nat → B026.Count
  | [_] => .singular
  | [_, _] => .dual
  | _ => .plural

/-- The age construction uses the case of jāta in the supplied phrase.
The other readings compute the cases available for the dependent. -/
def casesFor (q : Input) : Reading → List Vibhakti
  | .residual cs _ =>
    if q.individuals.isEmpty then []
    else (B026.nominal cs (number q.individuals)).toList.map (·.ending.row)
  | .selection _ picked => B026.comparison picked q.individuals
  | .duration _ c => [c]

def genitives (q : Input) (r : B022.Relation) : List Members :=
  (B022.readings q.dependent q.head r).filterMap id

def propose (q : Input) : Reading → List Members
  | .residual cs owner =>
    if B026.links cs = [.whole] then
      B022.partOrders q.head.stem q.headGender owner q.individuals.length q.dependent
    else genitives q .possession
  | .selection k _ => genitives q (.fromGroup k)
  | .duration measured _ => B022.ageOrders q.head.stem measured q.dependent

def orders (q : Input) (r : Reading) : List Members :=
  if q.dependent.stem ≠ q.head.stem ∧ .gen ∈ casesFor q r then propose q r else []

def direct (q : Input) : Members := (q.dependent.stem, q.head.stem)
def reversed (q : Input) : Members := (q.head.stem, q.dependent.stem)

-- coverage: 2.3.50 | genitive_iff | Even with additional intrinsic features only one owner, whole or parent link provides a residual genitive here.
theorem genitive_iff (q : Input) (cs : List Content) (o : Nat) :
    .gen ∈ casesFor q (.residual cs o) ↔
      q.individuals ≠ [] ∧ (B026.links cs = [.owner] ∨
        B026.links cs = [.whole] ∨ B026.links cs = [.parent]) := by
  rw [← B026.dependentGenitive cs (number q.individuals)]
  cases h : B026.nominal cs (number q.individuals) <;>
    by_cases hn : q.individuals = [] <;> simp [casesFor, h, hn] at * <;> exact eq_comm

theorem whole_orders (q : Input) (cs : List Content) (o : Nat)
    (h : B026.links cs = [.whole]) :
    orders q (.residual cs o) =
      if q.dependent.stem ≠ q.head.stem ∧ q.individuals ≠ [] then
        B022.partOrders q.head.stem q.headGender o q.individuals.length q.dependent
      else [] := by
  by_cases hd : q.dependent.stem ≠ q.head.stem <;> by_cases hn : q.individuals ≠ [] <;>
    simp [orders, hd, genitive_iff, hn, propose, h] at *

def Single (q : Input) (o : Nat) : Prop :=
  q.dependent.stem ≠ q.head.stem ∧ o = q.dependent.referent ∧ q.individuals.length = 1

instance (q : Input) (o : Nat) : Decidable (Single q o) := by
  unfold Single
  infer_instance

private theorem both {α : Type} (p q : Prop) [Decidable p] [Decidable q] (a b : α) :
    (if p ∧ q then a else b) = (if p then (if q then a else b) else b) := by
  by_cases h : p <;> simp [h]

-- coverage: 2.2.1 | region | A part word such as pūrva displaces the normal genitive-first order only for a single matching whole.
-- connects: Panini.Batch.B022 | Panini.Batch.B026 | region | The residual case analysis feeds the single-whole and owner tests for each of the four region keys.
theorem region (q : Input) (cs : List Content) (o : Nat) (h : B026.links cs = [.whole])
    (hr : q.head.stem ∈ B022.regions) :
    orders q (.residual cs o) = if Single q o then [reversed q] else [] := by
  rw [whole_orders _ _ _ h, B022.region_order _ hr]
  by_cases hn : q.individuals = [] <;>
    simp [Single, reversed, hn, both, and_assoc]

-- coverage: 2.2.2 | half | The equal half requires neuter ardha and keeps the part-first order.
theorem half (q : Input) (cs : List Content) (o : Nat) (h : B026.links cs = [.whole])
    (hh : q.head.stem = "ardha") :
    orders q (.residual cs o) =
      if Single q o ∧ q.headGender = .neuter then [reversed q] else [] := by
  rw [whole_orders _ _ _ h]
  have hr : "ardha" ∉ B022.regions := by decide
  have hf : "ardha" ∉ B022.fractions := by decide
  by_cases hn : q.individuals = [] <;>
    simp [Single, reversed, hh, hn, B022.partOrders, hr, hf, both, and_assoc]

-- coverage: 2.2.3 | fraction | Both orders survive exactly at an identified single whole for the four fraction keys.
theorem fraction (q : Input) (cs : List Content) (o : Nat) (h : B026.links cs = [.whole])
    (hf : q.head.stem ∈ B022.fractions) :
    orders q (.residual cs o) = if Single q o then [reversed q, direct q] else [] := by
  have disjoint : ∀ x ∈ B022.fractions, x ∉ B022.regions ∧ x ≠ "ardha" := by
    simp [B022.fractions, B022.regions]
  obtain ⟨hr, ha⟩ := disjoint _ hf
  rw [whole_orders _ _ _ h]
  by_cases hn : q.individuals = [] <;>
    simp [Single, reversed, direct, hn, B022.partOrders, hr, ha, hf, both, and_assoc]

-- coverage: 2.2.5 | duration | In the selected expanded genitive, a time measure naming the age of that same jāta referent goes first.
theorem duration (q : Input) (m : Nat) (c : Vibhakti) :
    orders q (.duration m c) =
      if c = .gen ∧ q.head.stem ∈ B022.durations ∧
        m = q.dependent.referent ∧ q.dependent.stem = "jāta"
      then [reversed q] else [] := by
  by_cases hm : q.head.stem ∈ B022.durations
  · have h : q.head.stem ≠ "jāta" := by
      intro e
      rw [e] at hm
      exact (by decide : "jāta" ∉ B022.durations) hm
    by_cases hh : q.dependent.stem = "jāta" <;>
      simp [orders, casesFor, propose, B022.ageOrders, hm, hh, Ne.symm h,
        reversed, both, eq_comm (a := Vibhakti.gen)]
  · simp [orders, casesFor, propose, B022.ageOrders, hm]

-- coverage: 2.2.8 | possession | A simple possessive or kinship relation allows the usual genitive-first compound only for distinct referents.
theorem possession (q : Input) (cs : List Content) (o : Nat)
    (h : B026.links cs = [.owner] ∨ B026.links cs = [.parent])
    (hf : q.head.form = .simple) (hs : q.head.sense = .ordinary) :
    orders q (.residual cs o) =
      if q.dependent.stem ≠ q.head.stem ∧ q.individuals ≠ [] ∧
         q.dependent.referent ≠ q.head.referent then [direct q] else [] := by
  rcases h with h | h <;>
    by_cases same : q.dependent.referent = q.head.referent <;>
    simp [orders, genitive_iff, propose, h, genitives, B022.readings, B022.genitive,
      B022.headRestriction, B022.agentPolicy, hf, hs, direct, both, same]

-- coverage: 2.2.11 | restored_order | The genitive-first fraction order survives for a single matching whole even though the ordinary ordinal route is blocked.
theorem restored_order (q : Input) (cs : List Content) (o : Nat)
    (hc : B026.links cs = [.whole]) (hf : q.head.stem ∈ B022.fractions)
    (hs : q.head.sense = .ordinal) :
    genitives q .possession = [] ∧ (direct q ∈ orders q (.residual cs o) ↔ Single q o) := by
  constructor
  · simp [genitives, B022.readings, B022.genitive, B022.headRestriction, hs]
  · rw [fraction _ _ _ hc hf]
    split <;> simp_all

def Proper (picked whole : List Nat) : Prop :=
  picked ≠ [] ∧ (∀ x ∈ picked, x ∈ whole) ∧ ∃ y ∈ whole, y ∉ picked

-- coverage: 2.3.41 | selection_iff | A nonempty proper selection is necessary and sufficient for a genitive standard in this comparison fragment.
theorem selection_iff (q : Input) (k : B022.Criterion) (xs : List Nat) :
    .gen ∈ casesFor q (.selection k xs) ↔ Proper xs q.individuals := by
  constructor
  · simp only [casesFor, B026.comparison, List.all_eq_true, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    split
    · simp
    rename_i hn
    split
    · simp
    split
    · rename_i h
      exact fun _ => ⟨fun he => hn (Or.inl he), h⟩
    · simp
  · rintro ⟨hn, inside, y, hy, outside⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs hn
    rw [casesFor, B026.partOfWhole hx hy inside outside]
    simp

theorem at_least_two (xs ys : List Nat) (h : Proper xs ys) : 2 ≤ ys.length := by
  obtain ⟨hn, inside, y, hy, outside⟩ := h
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs hn
  have mem := inside x hx
  match ys with
  | [] => simp at hy
  | [z] =>
    simp only [List.mem_singleton] at mem hy
    exact False.elim (outside ((mem.trans hy.symm) ▸ hx))
  | _ :: _ :: _ => simp

/-- The two exclusions are independent. Rule 10 blocks the genitive
route even before the part word is inspected. A genuine group would
also fail the one-whole test if the part analysis were attempted. -/
-- coverage: 2.2.10 | selection_excludes | Any of three criteria blocks the genitive compound despite an available genitive and locative.
-- connects: Panini.Batch.B022 | Panini.Batch.B026 | selection_excludes | Every licensed selection has enough distinct individuals to exclude the single-whole route as well.
theorem selection_excludes (q : Input) (k : B022.Criterion) (xs : List Nat)
    (h : .gen ∈ casesFor q (.selection k xs)) (cs : List Content)
    (whole : B026.links cs = [.whole]) (o : Nat) :
    casesFor q (.selection k xs) = [.gen, .loc] ∧
    orders q (.selection k xs) = [] ∧ orders q (.residual cs o) = [] := by
  have hp := (selection_iff q k xs).mp h
  have two := at_least_two _ _ hp
  have ne : q.individuals.length ≠ 1 := by omega
  obtain ⟨hn, inside, y, hy, outside⟩ := hp
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs hn
  refine ⟨B026.partOfWhole hx hy inside outside, ?_, ?_⟩
  · simp [orders, propose, genitives, B022.readings, B022.genitive]
  · rw [whole_orders _ _ _ whole]
    simp [B022.partOrders, ne]

/-! ## Which member controls gender? -/

def gender : B022.Gender → B028.Gender
  | .masculine => .masc
  | .feminine => .fem
  | .neuter => .neuter

def assign (q : Input) (m : Members) : List (Members × B028.Gender) :=
  let last := if m.2 = q.dependent.stem then q.depGender else gender q.headGender
  (B028.genders (.tat .ordinary { first := m.1 }) (.other last)).map (m, ·)

def outputs (q : Input) (r : Reading) : List (Members × B028.Gender) :=
  (orders q r).flatMap (assign q)

theorem preserved (q : Input) (r : Reading) :
    (outputs q r).map Prod.fst = orders q r := by
  unfold outputs
  induction orders q r with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons, List.map_append, ih]
    rfl

-- coverage: 2.4.26 | fraction_genders | For ordinary heads outside the gender exceptions each order of a fraction compound inherits its actual final member's gender.
-- connects: Panini.Batch.B022 | Panini.Batch.B028 | fraction_genders | A change of order changes which input controls tatpuruṣa agreement.
theorem fraction_genders (q : Input) (cs : List Content) (o : Nat)
    (hc : B026.links cs = [.whole]) (hf : q.head.stem ∈ B022.fractions) :
    outputs q (.residual cs o) =
      if Single q o then [(reversed q, q.depGender), (direct q, gender q.headGender)]
      else [] := by
  rw [outputs, fraction q cs o hc hf]
  split
  · rename_i h
    have hd := Ne.symm h.1
    simp [reversed, direct, assign, hd, B028.genders, B028.mandatory, B028.admitsOption,
      B028.Head.lexicalGender]
  · rfl

def compatible (q : Input) (r : Reading) (g : B028.Gender) : List Members :=
  (outputs q r).filterMap fun mg => if mg.2 = g then some mg.1 else none

/-- With a neuter fraction, neuter agreement isolates the whole-first
order precisely when the whole itself has another gender. -/
theorem neuter_identifies (q : Input) (cs : List Content) (o : Nat)
    (hc : B026.links cs = [.whole]) (hf : q.head.stem ∈ B022.fractions)
    (hn : q.headGender = .neuter) :
    compatible q (.residual cs o) .neuter = [direct q] ↔
      Single q o ∧ q.depGender ≠ .neuter := by
  rw [compatible, fraction_genders _ _ _ hc hf]
  by_cases h : Single q o <;> by_cases g : q.depGender = .neuter <;>
    simp [hn, gender, h, g]

-- coverage: 2.2.5 | age_gender | On the measured-age reading the gender follows jāta, even though it was the genitive dependent in the expansion.
-- connects: Panini.Batch.B022 | Panini.Batch.B028 | age_gender | Ordering the temporal measure before jāta fixes which gender reaches agreement.
theorem age_gender (q : Input) (m : Nat) (c : Vibhakti) :
    outputs q (.duration m c) =
      if c = .gen ∧ q.head.stem ∈ B022.durations ∧
        m = q.dependent.referent ∧ q.dependent.stem = "jāta"
      then [(reversed q, q.depGender)] else [] := by
  rw [outputs, duration]
  split
  · simp [assign, reversed, B028.genders, B028.mandatory, B028.admitsOption,
      B028.Head.lexicalGender]
  · rfl

/-! ## A compound-final alternative

Translate precisely this IAST pair into B120's SLP1 keys. An empty
list means that the half-khārī route is inapplicable. A member paired
with none is the licensed branch without ṭac. -/
def khariStep (pair : Members) : List (String × Option B120.Affix) :=
  if pair = ("ardha", "khārī") then (B120.tat "arDa" "KArI" .ordinary).alternatives
  else []

def khari (q : Input) (cs : List Content) (o : Nat) :=
  if B026.links cs = [.whole] then (orders q (.residual cs o)).flatMap khariStep else []

-- coverage: 5.4.101 | khari_options | In the ordinary half-khārī analysis both marked ṭac and its absence require a licensed half compound.
-- connects: Panini.Batch.B022 | Panini.Batch.B120 | khari_options | Owner, number and lexical gender gate the optional compound-final suffix before marker deletion.
theorem khari_options (q : Input) (cs : List Content) (o : Nat)
    (hc : B026.links cs = [.whole]) (hh : q.head.stem = "ardha") :
    khari q cs o =
      if q.dependent.stem = "khārī" ∧ o = q.dependent.referent ∧
        q.individuals.length = 1 ∧ q.headGender = .neuter
      then [("KArI", some .wac), ("KArI", none)] else [] := by
  rw [khari, if_pos hc, half _ _ _ hc hh]
  by_cases hk : q.dependent.stem = "khārī"
  · have hd : "khārī" ≠ "ardha" := by decide
    simp [Single, hk, hh, hd, reversed, and_assoc]
    split <;> rfl
  · split <;> simp [khariStep, reversed, hh, hk]

/-! ## Concrete checks on the expanded forms -/

private def alms : Input :=
  ⟨B022.basic "bhikṣā" 7, ⟨"turya", 8, .simple, .ordinal⟩, [7], .fem, .neuter⟩

private def asWhole : List Content := [.stem, .extra .whole, .number]

theorem fraction_examples :
    outputs alms (.residual asWhole 7) =
      [(("turya", "bhikṣā"), .fem), (("bhikṣā", "turya"), .neuter)] ∧
    compatible alms (.residual asWhole 7) .fem = [("turya", "bhikṣā")] ∧
    compatible alms (.residual asWhole 7) .neuter = [("bhikṣā", "turya")] ∧
    outputs alms (.residual asWhole 9) = [] ∧
    outputs alms (.residual (.extra .owner :: asWhole) 7) = [] ∧
    outputs {alms with individuals := [1, 2]} (.residual asWhole 7) = [] := by decide

private def age : Input :=
  ⟨⟨"jāta", 3, .kta, .ordinary⟩, B022.basic "māsa" 5, [3], .masc, .masculine⟩

private def measure : Input :=
  ⟨B022.basic "khārī" 2, B022.basic "ardha" 3, [2], .fem, .neuter⟩

theorem contextual_controls :
    orders age (.duration 3 .gen) = [("māsa", "jāta")] ∧
    orders age (.duration 5 .gen) = [] ∧
    orders age (.duration 3 .loc) = [] ∧
    khari measure asWhole 2 = [("KArI", some .wac), ("KArI", none)] ∧
    khari {measure with headGender := .masculine} asWhole 2 = [] ∧
    khari {measure with individuals := [2, 3]} asWhole 2 = [] := by decide

private def people : Input :=
  ⟨B022.basic "manuṣya" 8, B022.basic "kṣatriya" 1, [1, 2, 3], .masc, .masculine⟩

theorem group_examples :
    casesFor people (.selection .kind [1]) = [.gen, .loc] ∧
    orders people (.selection .kind [1]) = [] ∧
    casesFor people (.selection .kind [1, 2, 3]) = [] ∧
    casesFor people (.selection .kind [4]) = [.abl] := by decide

end Panini.Derivation.GenitiveCompounds
