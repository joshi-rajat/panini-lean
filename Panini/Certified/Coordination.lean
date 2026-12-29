import Panini.RuleExact
import Panini.Batch.B022
import Panini.Batch.B023
import Panini.Batch.B004

/-!
# Compound formation and member order in 2.2

These are local structural decisions. We start from grammatical analyses
with lexical identity, meanings, dependency and case already determined.
An occurrence identifier distinguishes even two tokens of the same word.
The result of a formation instruction contains *all* the member occurrences
and the compound designation, before ending loss and sandhi. Separate
order rules can further constrain linearization. In particular the two
orientations in 2.2.3–4 are distinct structural analyses.

The alternative to a compound is the original unjoined construction.
A prohibition excludes the specified route. Independent routes remain open.
For instance the 2.2.11 ban in the co-referential case does not bar 2.1.57.
The numbered readings use Kāśikāvṛtti in the Puṣpā transcription linked
below, matched to the pinned sūtrapāṭha.
-/
namespace Panini.Certified.Coordination

open Batch
open B023 (Vibhakti Ca)
open B022 (Gender)

inductive Class where
  | tatpurusa | bahuvrihi | dvandva | avyayibhava
  deriving DecidableEq

inductive Plan where
  | separate (ids : List Nat)
  | join (kind : Class) (ids : List Nat)
  | exclude (kind : Class) (ids : List Nat)
  deriving DecidableEq

inductive Force where
  | optional | reversible | obligatory | prohibit
  deriving DecidableEq

structure Query (α : Type) where
  input : α
  result : Plan

def offers (c : Class) (xs : List Nat) : Force → List Plan
  | .optional => [.join c xs, .separate xs]
  | .reversible => [.join c xs, .join c xs.reverse, .separate xs]
  | .obligatory => [.join c xs]
  | .prohibit => [.exclude c xs]

def issue (c : Class) (xs : List Nat) (f : Force) (result : Plan) :=
  (offers c xs f).contains result

def Choice (c : Class) (xs : List Nat) (p : Plan) : Prop :=
  p = .separate xs ∨ p = .join c xs

def EitherOrder (a b : Nat) (p : Plan) : Prop :=
  p = .separate [a,b] ∨ p = .join .tatpurusa [a,b] ∨ p = .join .tatpurusa [b,a]

theorem optional_iff (c : Class) (xs : List Nat) (p : Plan) :
    issue c xs .optional p = true ↔ Choice c xs p := by
  simp [issue, offers, Choice, or_comm]

theorem reversible_iff (a b : Nat) (p : Plan) :
    issue .tatpurusa [a,b] .reversible p = true ↔ EitherOrder a b p := by
  simp [issue, offers, EitherOrder, or_left_comm, or_comm, or_assoc]

/-- An actual suP analysis is recorded by its case. A finite verb or
other non-suP unit has none. The key is a normalized lexical citation,
including any markers relevant to the rule. Occurrence and referent
identifiers belong to separate domains. -/
structure Word where
  id : Nat
  key : String
  vibhakti : Option Vibhakti
  deriving DecidableEq

/-- Dependencies join occurrences of the relevant interpretation,
in either direction. These are semantic dependencies of the ordinary
utterance and can exist without an applicable compound rule. -/
structure Pair where
  x : Word
  y : Word
  dependencies : List (Nat × Nat)

def Pair.ids (p : Pair) := [p.x.id,p.y.id]

def related (p : Pair) : Bool :=
  p.x.id != p.y.id && p.x.vibhakti.isSome && p.y.vibhakti.isSome &&
  p.dependencies.any (fun edge =>
    (edge.1 == p.x.id && edge.2 == p.y.id) || (edge.1 == p.y.id && edge.2 == p.x.id))

def Supported (p : Pair) : Prop :=
  p.x.id ≠ p.y.id ∧ (∃ cx, p.x.vibhakti = some cx) ∧ (∃ cy, p.y.vibhakti = some cy) ∧
  ((p.x.id,p.y.id) ∈ p.dependencies ∨ (p.y.id,p.x.id) ∈ p.dependencies)

theorem related_iff (p : Pair) : related p = true ↔ Supported p := by
  simp only [related, Supported, Bool.and_eq_true, bne_iff_ne, Option.isSome_iff_exists,
    List.any_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨i,j⟩, h, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact ⟨_,h,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,h,.inr ⟨rfl,rfl⟩⟩

private def pair (a b : String) (ca cb : Vibhakti) : Pair :=
  ⟨⟨1,a,some ca⟩,⟨2,b,some cb⟩,[(2,1)]⟩

/-! ## Parts, measures and alternatives

The first word of a partition query denotes the part when a source
whole is available. The second word denotes a collection of entities.
Ekādhikaraṇa counts things denoted, independently of the grammatical
number of the expression. The source must be that very single thing.
In particular the owner of the animal cannot replace the animal in
the half-of-an-animal reading. For ardha the part amounts and the
residual amount are compared in the same units.
-/

structure Partition where
  words : Pair
  source : Option Nat
  wholes : List Nat
  gender : Gender
  amount : Nat
  remaining : Nat

def oneWhole (p : Partition) : Bool :=
  related p.words && p.wholes.length == 1 && p.wholes.head? == p.source

def PartOf (p : Partition) : Prop :=
  Supported p.words ∧ ∃ entity, p.source = some entity ∧ p.wholes = [entity]

theorem oneWhole_iff (p : Partition) : oneWhole p = true ↔ PartOf p := by
  cases hp : p.wholes with
  | nil => simp [oneWhole, PartOf, hp]
  | cons entity rest =>
    cases rest <;> simp [oneWhole, PartOf, hp, related_iff]
    exact fun _ => eq_comm

def partStep (test : Partition → Bool) (f : Force) (q : Query Partition) :=
  oneWhole q.input && test q.input &&
    issue .tatpurusa q.input.words.ids f q.result

def portion (p : Partition) :=
  ["pūrva","apara","adhara","uttara"].contains p.words.x.key

def regionSpec (q : Query Partition) : Prop :=
  PartOf q.input ∧
    (q.input.words.x.key = "pūrva" ∨ q.input.words.x.key = "apara" ∨
     q.input.words.x.key = "adhara" ∨ q.input.words.x.key = "uttara") ∧
  Choice .tatpurusa q.input.words.ids q.result

private def parts (x y : String) : Partition :=
  ⟨pair x y .nom .gen, some 7, [7], .neuter, 1, 1⟩

private def direct := Plan.join .tatpurusa [1,2]
private def inverse := Plan.join .tatpurusa [2,1]

-- coverage: 2.2.1 | exactPortion | The four region terms optionally form a part-first tatpuruṣa with the one whole whose part they denote.
-- reading: 2.2.1 | exactPortion | Kāśikā on ekadeśin and ekādhikaraṇa as a single entity, displacing the ordinary genitive order. The separate ahan inference is outside this prescription. | Lexical keys, suP analyses, semantic dependencies, the part's source and the candidate whole's referents are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactPortion : RuleExact "2.2.1" (partStep portion .optional) regionSpec := by
  constructor
  · intro q
    simp [partStep, oneWhole_iff, portion, optional_iff, regionSpec, and_assoc]
  · exact ⟨⟨parts "pūrva" "kāya", direct⟩, rfl⟩
  · exact ⟨⟨{parts "pūrva" "chātra" with wholes := [7,8]}, direct⟩, rfl⟩

def equalPart (p : Partition) :=
  p.words.x.key == "ardha" && p.gender == .neuter &&
  p.amount != 0 && p.amount == p.remaining

def halfSpec (q : Query Partition) : Prop :=
  PartOf q.input ∧ q.input.words.x.key = "ardha" ∧ q.input.gender = .neuter ∧
  (∃ size, 0 < size ∧ q.input.amount = size ∧ q.input.remaining = size) ∧
  Choice .tatpurusa q.input.words.ids q.result

-- coverage: 2.2.2 | exactHalf | Only neuter ardha expressing one equal half has this optional part-first tatpuruṣa with its single whole.
-- reading: 2.2.2 | exactHalf | Kāśikā on samapravibhāga and the inherited single-whole conditions. | The partition supplies commensurable part and remainder magnitudes, the gender of ardha, dependency and referents. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactHalf : RuleExact "2.2.2" (partStep equalPart .optional) halfSpec := by
  constructor
  · intro q
    simp [partStep, oneWhole_iff, equalPart, optional_iff, halfSpec, and_assoc,
      Nat.pos_iff_ne_zero]
    intro _ _ _ h _
    rw [h]
  · exact ⟨⟨parts "ardha" "pippalī", direct⟩, rfl⟩
  · exact ⟨⟨{parts "ardha" "grāma" with gender := .masculine}, direct⟩, rfl⟩

def fractional (p : Partition) :=
  ["dvitīya","tṛtīya","caturtha","turya","turīya"].contains p.words.x.key

def fractionSpec (q : Query Partition) : Prop :=
  PartOf q.input ∧
    (q.input.words.x.key = "dvitīya" ∨ q.input.words.x.key = "tṛtīya" ∨
     q.input.words.x.key = "caturtha" ∨ q.input.words.x.key = "turya" ∨
     q.input.words.x.key = "turīya") ∧
  EitherOrder q.input.words.x.id q.input.words.y.id q.result

-- coverage: 2.2.3 | exactFractions | Dvitīya, tṛtīya, caturtha, turya and turīya in the single-whole construction allow both orders and the unjoined phrase.
-- reading: 2.2.3 | exactFractions | Kāśikā including turīya. Anyatarasyām also permits the genitive order despite the ordinal ban of 2.2.11. | Legitimate part and whole readings, lexical identity, referents, case analyses and semantic dependency are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactFractions : RuleExact "2.2.3" (partStep fractional .reversible) fractionSpec := by
  constructor
  · intro q
    simp [partStep, oneWhole_iff, fractional, Pair.ids, reversible_iff,
      fractionSpec, and_assoc]
  · exact ⟨⟨parts "turīya" "bhikṣā", inverse⟩, rfl⟩
  · exact ⟨⟨{parts "dvitīya" "bhikṣuka" with source := some 2}, direct⟩, rfl⟩

def attain (q : Query Pair) :=
  related q.input && q.input.y.vibhakti == some .acc &&
    ["prāpta","āpanna"].contains q.input.x.key &&
    issue .tatpurusa q.input.ids .reversible q.result

def attainSpec (q : Query Pair) : Prop :=
  Supported q.input ∧ q.input.y.vibhakti = some .acc ∧
  (q.input.x.key = "prāpta" ∨ q.input.x.key = "āpanna") ∧
  EitherOrder q.input.x.id q.input.y.id q.result

-- coverage: 2.2.4 | exactAttainment | Prāpta and āpanna with a related accusative permit both tatpuruṣa orientations and the separate phrase.
-- reading: 2.2.4 | exactAttainment | Kāśikā retaining the accusative-first alternative. The single-whole condition has ceased. | The two lexemes, case analyses, occurrence identifiers and dependencies are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactAttainment : RuleExact "2.2.4" attain attainSpec := by
  constructor
  · intro q
    simp [attain, related_iff, Pair.ids, reversible_iff, attainSpec, and_assoc]
  · exact ⟨⟨pair "āpanna" "jīvikā" .nom .acc, inverse⟩, rfl⟩
  · exact ⟨⟨pair "prāpta" "jīvikā" .nom .gen, direct⟩, rfl⟩

/-! ## Measures and particles -/

inductive Dimension where
  | time | other
  deriving DecidableEq

/-!
The Nyāsa under 2.2.5 gives two distinct structures. With dvyaha
already formed by aggregation, dvyaha and jāta participate here as
two words (dvyahajāta). The plural kālāḥ also allows a single
three-word construction with a numeral in first position, as in
dvi, ahan, jāta (dvyahnajāta). Only *after* those three words have
been grouped does 2.1.51 (2.1.50 in the Nyāsa edition) apply to the
first two in the presence of the third. The different later behavior of ahan under 5.4.88–89
is outside this step. Bālamanoramā attributes that second analysis
to a supplementary provision. We follow the Nyāsa here.
See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.5.htm .

As in the Kāśikā, a time measure stands first relative to the
measured term even in the domain of genitive compounding. The
semantic dependency is decisive. The genitive in māso jātasya
is not imposed on all paraphrases (the Nyāsa also gives dve ahanī
jātam asya). An independent cardinal modifies the time unit with
case agreement. The analysis supplies both the numeral class and
the direction of quantification, so a numeral counting the measured
entities instead of the units of time is insufficient.
-/
structure Measure where
  words : Pair
  /-- Dimension and target of the amount expressed using words.x. -/
  measures : Option (Dimension × Nat)
  modifier : Option Word
  numerals : List Nat
  quantifies : List (Nat × Nat)

def countedDuration (m : Measure) (n : Word) : Bool :=
  m.numerals.contains n.id && m.quantifies.contains (n.id,m.words.x.id) &&
  n.id != m.words.y.id && n.vibhakti == m.words.x.vibhakti &&
  related ⟨n,m.words.x,m.words.dependencies⟩

def timeStep (q : Query Measure) :=
  related q.input.words &&
    q.input.measures.any (fun e => e.1 == .time && e.2 == q.input.words.y.id) &&
    q.input.modifier.toList.all (countedDuration q.input) &&
    issue .tatpurusa (q.input.modifier.toList.map Word.id ++ q.input.words.ids)
      .optional q.result

def NumberOfUnits (m : Measure) (n : Word) : Prop :=
  n.id ∈ m.numerals ∧ (n.id,m.words.x.id) ∈ m.quantifies ∧
  n.id ≠ m.words.y.id ∧ n.vibhakti = m.words.x.vibhakti ∧
  Supported ⟨n,m.words.x,m.words.dependencies⟩

def timeSpec (q : Query Measure) : Prop :=
  let p := q.input.words
  Supported p ∧ q.input.measures = some (.time,p.y.id) ∧
    ((q.input.modifier = none ∧ Choice .tatpurusa [p.x.id,p.y.id] q.result) ∨
      ∃ n, q.input.modifier = some n ∧ NumberOfUnits q.input n ∧
        Choice .tatpurusa [n.id,p.x.id,p.y.id] q.result)

private def aggregate : Measure :=
  ⟨pair "dvyaha" "jāta" .nom .gen, some (.time,2), none, [], []⟩

private def threeWords : Measure :=
  ⟨{pair "ahan" "jāta" .nom .nom with dependencies := [(3,1),(1,2)]},
   some (.time,2), some ⟨3,"dvi",some .nom⟩, [3], [(3,1)]⟩

-- coverage: 2.2.5 | exactMeasure | A time measure and the measured term may form a tatpuruṣa or remain separate, including all three occurrences when an independent numeral counts the time units.
-- reading: 2.2.5 | exactMeasure | Kāśikā with the Nyāsa reading of plural kālāḥ allowing a three-member analysis alongside an already aggregated measure. | Dimension and target of measurement, numeral class and quantification links, case analyses and semantic dependencies are supplied. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.5.htm
theorem exactMeasure : RuleExact "2.2.5" timeStep timeSpec := by
  constructor
  · intro q
    have dimension :
        q.input.measures.any (fun e => e.1 == .time && e.2 == q.input.words.y.id) = true ↔
        q.input.measures = some (.time,q.input.words.y.id) := by
      cases q.input.measures with
      | none => simp
      | some e => cases e; simp
    simp only [timeStep, Bool.and_eq_true, related_iff, dimension, optional_iff, timeSpec]
    cases h : q.input.modifier <;>
      simp [countedDuration, NumberOfUnits, related_iff, Pair.ids, and_assoc]
  · exact ⟨⟨threeWords, .join .tatpurusa [3,1,2]⟩, rfl⟩
  · exact ⟨⟨threeWords, direct⟩, rfl⟩

theorem distinctDurationAnalyses :
    timeStep ⟨aggregate, direct⟩ = true ∧
    timeStep ⟨threeWords, .separate [3,1,2]⟩ = true ∧
    timeStep ⟨{threeWords with quantifies := [(3,2)]}, .join .tatpurusa [3,1,2]⟩ = false ∧
    timeStep ⟨{threeWords with numerals := []}, .join .tatpurusa [3,1,2]⟩ = false ∧
    timeStep ⟨{aggregate with measures := some (.time,3)}, direct⟩ = false ∧
    timeStep ⟨{aggregate with measures := some (.other,2)}, direct⟩ = false := by
  decide

def negateStep (q : Query Pair) :=
  q.input.x.key == "nañ" && related q.input &&
    issue .tatpurusa q.input.ids .optional q.result

def negativeSpec (q : Query Pair) : Prop :=
  Supported q.input ∧ q.input.x.key = "nañ" ∧ Choice .tatpurusa q.input.ids q.result

-- coverage: 2.2.6 | exactNegative | Nañ can form a tatpuruṣa with a compatible subanta or leave the negative phrase unjoined.
-- reading: 2.2.6 | exactNegative | Kāśikā on nañ with the related suP expression. Subsequent n-loss and insertion are separate operations. | The negative particle has its marked lexical identity. A nominal case slot includes the slot of an indeclinable before elision. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactNegative : RuleExact "2.2.6" negateStep negativeSpec := by
  constructor
  · intro q
    simp [negateStep, related_iff, optional_iff, negativeSpec, and_assoc, and_left_comm]
  · exact ⟨⟨pair "nañ" "brāhmaṇa" .nom .nom, direct⟩, rfl⟩
  · exact ⟨⟨{pair "nañ" "brāhmaṇa" .nom .nom with dependencies := []}, direct⟩, rfl⟩

/-- In this analysis even pīta etc. may have independent underived
adjective entries. A distinct kṛt analysis is excluded. See the Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.7.htm . -/
inductive Predication where
  | quality | className | other
  deriving DecidableEq

structure Degree where
  words : Pair
  meaning : Predication
  finalKrt : Option String

def degreeStep (q : Query Degree) :=
  q.input.words.x.key == "īṣat" && q.input.finalKrt.isNone &&
    q.input.meaning == .quality && related q.input.words &&
    issue .tatpurusa q.input.words.ids .optional q.result

def degreeSpec (q : Query Degree) : Prop :=
  Supported q.input.words ∧ q.input.words.x.key = "īṣat" ∧
    q.input.meaning = .quality ∧ (∀ k, q.input.finalKrt ≠ some k) ∧
    Choice .tatpurusa q.input.words.ids q.result

-- coverage: 2.2.7 | exactDegree | Īṣat optionally forms a tatpuruṣa with a related quality adjective lacking a final kṛt affix.
-- reading: 2.2.7 | exactDegree | Kāśikā with the quality restriction and the Nyāsa analysis of pīta and similar lexical adjectives as underived here. | The lexical particle, dependency, nominal slots, predicate sense and final kṛt identity if any are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactDegree : RuleExact "2.2.7" degreeStep degreeSpec := by
  constructor
  · intro q
    cases h : q.input.finalKrt <;>
      simp [degreeStep, degreeSpec, h, related_iff, optional_iff, and_assoc, and_left_comm, and_comm]
  · exact ⟨⟨⟨pair "īṣat" "piṅgala" .nom .nom, .quality, none⟩, direct⟩, rfl⟩
  · exact ⟨⟨⟨pair "īṣat" "gārgya" .nom .nom, .className, none⟩, direct⟩, rfl⟩


/-! ## Residual class and coordination

The independent licenses concern the *same analysis*, coded by its
ordered occurrence identifiers. Thus another reading of a homophone
cannot preempt this one. Formation and classification are separate:
the residual designation never manufactures a license to compound.
-/

inductive OtherClass where
  | avyayibhava | tatpurusa | dvandva
  deriving DecidableEq

abbrev Record := List (OtherClass × List Nat)

def unused (labels : Record) (ids : List Nat) :=
  !(labels.map Prod.snd).contains ids

def Residual (labels : Record) (ids : List Nat) : Prop :=
  ∀ k, (k, ids) ∉ labels

theorem unused_iff (labels : Record) (ids : List Nat) :
    unused labels ids = true ↔ Residual labels ids := by
  simp only [unused, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff,
    List.mem_map, Residual]
  constructor
  · exact fun h k hm => h ⟨_,hm,rfl⟩
  · rintro h ⟨⟨k,xs⟩,hm,he⟩
    change xs = ids at he
    subst xs
    exact h k hm

structure Inventory where
  groups : List (List Nat)
  assigned : Record

def residualRun (q : Query Inventory) :=
  ((q.input.groups.filter (unused q.input.assigned)).map
    (Plan.join .bahuvrihi)).contains q.result

def residualSpec (q : Query Inventory) : Prop :=
  ∃ ids ∈ q.input.groups, Residual q.input.assigned ids ∧ q.result = .join .bahuvrihi ids

-- coverage: 2.2.23 | exactResidual | A licensed compound receives bahuvrīhi exactly in the absence of any independent designation for that analysis.
-- reading: 2.2.23 | exactResidual | Kāśikā on śeṣa, excluding constructions already covered by another compound name. | Upstream licenses and non-bahuvrīhi classifications are supplied on occurrence sequences for the same readings. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactResidual : RuleExact "2.2.23" residualRun residualSpec := by
  constructor
  · intro q
    simp only [residualRun, List.contains_iff, List.mem_map, List.mem_filter,
      unused_iff, residualSpec, and_assoc]
    exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => eq_comm
  · exact ⟨⟨⟨[[1,2]],[(.tatpurusa,[1,3])]⟩,.join .bahuvrihi [1,2]⟩,rfl⟩
  · exact ⟨⟨⟨[[1,2]],[(.avyayibhava,[1,2])]⟩,.join .bahuvrihi [1,2]⟩,rfl⟩

structure Description (α : Type) where
  words : Pair
  prior : Record
  reading : α

def describe {α : Type} (test : Pair → α → Bool) (q : Query (Description α)) :=
  related q.input.words && unused q.input.prior q.input.words.ids &&
    test q.input.words q.input.reading &&
    issue .bahuvrihi q.input.words.ids .optional q.result

def Contextual {α : Type} (d : Description α) : Prop :=
  Supported d.words ∧ Residual d.prior d.words.ids

theorem describe_iff {α : Type} (test : Pair → α → Bool) (q : Query (Description α)) :
    describe test q = true ↔ Contextual q.input ∧
      test q.input.words q.input.reading = true ∧ Choice .bahuvrihi q.input.words.ids q.result := by
  simp only [describe, Bool.and_eq_true, related_iff, unused_iff, optional_iff,
    Contextual, and_assoc]

inductive Denotation where
  | counted | abstractNumber | other
  deriving DecidableEq

/-- Numeral and indeclinable designations apply to occurrences, including
derived ones. There is no fixed sample of number words or particles. -/
structure Counted where
  numerals : List Nat
  indeclinables : List Nat
  useOfSecond : Denotation

def countable (p : Pair) (u : Counted) :=
  u.useOfSecond == .counted && u.numerals.contains p.y.id &&
  (u.indeclinables.contains p.x.id || ["āsanna","adūra","adhika"].contains p.x.key ||
    u.numerals.contains p.x.id)

def countedSpec (q : Query (Description Counted)) : Prop :=
  let p := q.input.words
  let u := q.input.reading
  Contextual q.input ∧
  (u.useOfSecond = .counted ∧ p.y.id ∈ u.numerals ∧
   (p.x.id ∈ u.indeclinables ∨ p.x.key = "āsanna" ∨ p.x.key = "adūra" ∨
    p.x.key = "adhika" ∨ p.x.id ∈ u.numerals)) ∧ Choice .bahuvrihi p.ids q.result

private def countSample (d : Denotation) : Description Counted :=
  ⟨pair "adhika" "viṃśati" .nom .nom, [], ⟨[2],[],d⟩⟩

private def bahu := Plan.join .bahuvrihi [1,2]

-- coverage: 2.2.25 | exactCounted | A number denoting counted objects optionally combines as bahuvrīhi with an indeclinable, āsanna, adūra, adhika or another number.
-- reading: 2.2.25 | exactCounted | Kāśikā on saṃkhyeya as counted things. A numeral referring to the abstract number fails. | Supplied numeral and indeclinable classes, denotation, connected suP analyses and independent compound classifications. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactCounted : RuleExact "2.2.25" (describe countable) countedSpec := by
  constructor
  · intro q
    simp [describe_iff, countable, countedSpec, and_assoc, or_assoc]
  · exact ⟨⟨countSample .counted, bahu⟩, rfl⟩
  · exact ⟨⟨countSample .abstractNumber, bahu⟩, rfl⟩

/-- A conventional name of a direction and a relational epithet can
refer to the same bearing. A requested interval supplies its two
bounding directions. The geographic analysis of bounds comes from
outside the formation rule. -/
inductive Direction where
  | conventional (bearing : Nat)
  | epithet (bearing : Nat)
  | other
  deriving DecidableEq

structure Interval where
  first : Direction
  second : Direction
  between : Option (Nat × Nat)

def intermediate (_ : Pair) (i : Interval) : Bool :=
  match i.first, i.second, i.between with
  | .conventional a, .conventional b, some (u,v) =>
    a != b && ((a == u && b == v) || (a == v && b == u))
  | _, _, _ => false

def Between (i : Interval) : Prop :=
  ∃ a b, i.first = .conventional a ∧ i.second = .conventional b ∧ a ≠ b ∧
      (i.between = some (a,b) ∨ i.between = some (b,a))

def intervalSpec (q : Query (Description Interval)) : Prop :=
  Contextual q.input ∧ Between q.input.reading ∧ Choice .bahuvrihi q.input.words.ids q.result

theorem bearings_iff (p : Pair) (i : Interval) : intermediate p i = true ↔ Between i := by
  rcases i with ⟨x,y,t⟩
  cases x <;> cases y <;> simp [intermediate, Between]
  cases t with
  | none => simp
  | some uv =>
    rcases uv with ⟨u,v⟩
    simp
    intro _
    exact or_congr (and_congr eq_comm eq_comm)
      ((and_congr eq_comm eq_comm).trans and_comm)

private def compass (i : Interval) : Description Interval :=
  ⟨pair "dakṣiṇa" "pūrva" .nom .nom, [], i⟩

-- coverage: 2.2.26 | exactInterval | Two conventional direction names optionally form a bahuvrīhi for the interval between their referents in either orientation.
-- reading: 2.2.26 | exactInterval | Kāśikā on nāman requiring conventional usage. Referentially equivalent epithets such as aindrī are insufficient. | Each term has a lexical analysis and bearing. The requested interval has independently given bounds. The suP and residual conditions apply. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactInterval : RuleExact "2.2.26" (describe intermediate) intervalSpec := by
  constructor
  · intro q
    simp only [describe_iff, bearings_iff, intervalSpec]
  · exact ⟨⟨compass ⟨.conventional 3,.conventional 1,some (1,3)⟩, bahu⟩, rfl⟩
  · exact ⟨⟨compass ⟨.conventional 3,.epithet 1,some (1,3)⟩, bahu⟩, rfl⟩

/-- For the conventional combat meaning, sarūpa compares the actual
subanta forms, retaining accent and segment distinctions as encoded by
the caller. The two actions must run between the combatants in opposite
directions. The samāsānta and lengthening are subsequent operations. -/
inductive Action where
  | grasp | strike | other
  deriving DecidableEq

inductive EventKind where
  | battle | other
  deriving DecidableEq

structure Combat where
  leftForm : String
  rightForm : String
  event : EventKind
  action : Action
  actors : Nat × Nat
  responders : Nat × Nat

def fight (p : Pair) (c : Combat) : Bool :=
  c.leftForm == c.rightForm && c.event == .battle &&
    c.actors.1 != c.actors.2 && c.actors.swap == c.responders &&
    p.x.vibhakti == p.y.vibhakti &&
    match c.action with
    | .grasp => p.x.vibhakti == some .loc
    | .strike => p.x.vibhakti == some .ins
    | .other => false

def Reciprocal (p : Pair) (c : Combat) : Prop :=
  c.leftForm = c.rightForm ∧ c.event = .battle ∧
    c.actors.1 ≠ c.actors.2 ∧ c.actors.2 = c.responders.1 ∧ c.actors.1 = c.responders.2 ∧
    ((c.action = .grasp ∧ p.x.vibhakti = some .loc ∧ p.y.vibhakti = some .loc) ∨
     (c.action = .strike ∧ p.x.vibhakti = some .ins ∧ p.y.vibhakti = some .ins))

theorem fight_iff (p : Pair) (c : Combat) : fight p c = true ↔ Reciprocal p c := by
  have he (a b : Option Vibhakti) (v : Vibhakti) :
      a = b ∧ a = some v ↔ a = some v ∧ b = some v := by
    constructor
    · rintro ⟨rfl,h⟩
      exact ⟨h,h⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
  cases h : c.action <;>
    simp [fight, Reciprocal, h, Prod.ext_iff, and_assoc, he]

def combatSpec (q : Query (Description Combat)) : Prop :=
  Contextual q.input ∧ Reciprocal q.input.words q.input.reading ∧
    Choice .bahuvrihi q.input.words.ids q.result

private def hair : Description Combat :=
  ⟨pair "keśa" "keśa" .loc .loc, [],
    ⟨"keśeṣu","keśeṣu",.battle,.grasp,(7,8),(8,7)⟩⟩

-- coverage: 2.2.27 | exactCombat | An optional reciprocal combat bahuvrīhi requires identical forms, two locatives for grasping or two instrumentals for striking.
-- reading: 2.2.27 | exactCombat | Kāśikā on the conventional battle reading of iti, including karmavyatihāra. | Supplied full forms and suP analyses, action and event senses, participant pairs and prior classifications. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactCombat : RuleExact "2.2.27" (describe fight) combatSpec := by
  constructor
  · intro q
    simp only [describe_iff, fight_iff, combatSpec]
  · exact ⟨⟨hair, bahu⟩, rfl⟩
  · exact ⟨⟨{hair with reading := {hair.reading with responders := (7,8)}}, bahu⟩, rfl⟩

/-- The ca reading is the semantic analysis of the entire series. The
two other ca readings lack the requisite joint syntactic connection.
A non-ca expression has no such reading. No arity bound is imposed. -/
structure Coordination where
  members : List Word
  conjunctive : Option Ca

def manySup (xs : List Word) : Bool :=
  2 ≤ xs.length && xs.all (fun x => x.vibhakti.isSome)

def Many (xs : List Word) : Prop :=
  (∃ x y more, xs = x :: y :: more) ∧ ∀ x ∈ xs, ∃ slot, x.vibhakti = some slot

theorem many_iff (xs : List Word) : manySup xs = true ↔ Many xs := by
  have len : 2 ≤ xs.length ↔ ∃ x y more, xs = x :: y :: more := by
    match xs with
    | [] | [_] | _ :: _ :: _ => simp
  simp [manySup, len, Many, Option.isSome_iff_exists]

def coordinate (q : Query Coordination) :=
  manySup q.input.members &&
    q.input.conjunctive.any (fun c => ![Ca.samuccaya, .anvacaya].contains c) &&
    issue .dvandva (q.input.members.map Word.id) .optional q.result

def coordinateSpec (q : Query Coordination) : Prop :=
  Many q.input.members ∧
    (q.input.conjunctive = some .itaretara ∨ q.input.conjunctive = some .samahara) ∧
    Choice .dvandva (q.input.members.map Word.id) q.result

private def trees (c : Ca) : Coordination :=
  ⟨[⟨1,"dhava",some .nom⟩,⟨2,"khadira",some .nom⟩,⟨3,"palāśa",some .nom⟩], some c⟩

-- coverage: 2.2.29 | exactCoordination | At least two suP words can form a dvandva or remain separate precisely on mutual or collective readings of ca.
-- reading: 2.2.29 | exactCoordination | Kāśikā with all four ca senses, excluding samuccaya and anvācaya for lack of the required joint relation. | The full sequence, nominal slots and the semantic analysis of their conjunction are supplied. Number and order are separate. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactCoordination : RuleExact "2.2.29" coordinate coordinateSpec := by
  constructor
  · intro q
    cases h : q.input.conjunctive with
    | none => simp [coordinate, coordinateSpec, h]
    | some c => cases c <;> simp [coordinate, coordinateSpec, h, many_iff, optional_iff, and_assoc]
  · exact ⟨⟨trees .itaretara, .join .dvandva [1,2,3]⟩, rfl⟩
  · exact ⟨⟨trees .anvacaya, .join .dvandva [1,2,3]⟩, rfl⟩


/-! ## Local ordering directives

The output in this section is a complete proposed permutation. A front
placement is tested once per compound. In a multiple match one bearer
heads the sequence and the remaining order is unconstrained by that
instruction. The Nyāsa expressly extends this interpretation to the
following rules at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.32.htm .

We first isolate each directive before priority. Thus a successful test of
the ghi directive does not override a competing 2.2.33 or 2.2.34. A
separate comparison below resolves those three. Special gaṇa orders and
supplementary vārttikas such as the senior brother preference of the
commentary on 2.2.34 are independent of these local claims.
-/

/-- Inputs here are the members of an analysed compound. Their segment
sequences are normalized SLP1, one code per sound, including diphthongs
and aspirates. The short a code excludes long and protracted vowels.
For protracted vowels use the long family code. The last kṛt, if
present, is its original suffix identity. -/
structure Member where
  id : Nat
  sounds : List Char
  slot : Option Vibhakti := none
  lastKrt : Option String := none
  deriving DecidableEq

structure Ordering where
  kind : Class
  members : List Member
  proposed : List Member
  ghi : List Nat := []
  subordinate : List Nat := []
  adjectives : List Nat := []

def permutation (o : Ordering) : Bool :=
  2 ≤ o.members.length && decide (o.members.Perm o.proposed)

def Preserves (o : Ordering) : Prop :=
  (∃ x y more, o.members = x :: y :: more) ∧
    ∀ member, o.members.count member = o.proposed.count member

theorem permutation_iff (o : Ordering) : permutation o = true ↔ Preserves o := by
  simp only [permutation, Bool.and_eq_true, decide_eq_true_eq, List.perm_iff_count, Preserves]
  apply and_congr_left
  intro _
  match o.members with
  | [] | [_] | _ :: _ :: _ => simp

def lead (test : Member → Bool) (o : Ordering) :=
  permutation o && o.proposed.head?.any test

def First (condition : Member → Prop) (o : Ordering) : Prop :=
  Preserves o ∧ ∃ x rest, o.proposed = x :: rest ∧ condition x

theorem lead_iff (test : Member → Bool) (o : Ordering) (p : Member → Prop)
    (h : ∀ m, test m = true ↔ p m) :
    lead test o = true ↔ First p o := by
  simp only [lead, Bool.and_eq_true, permutation_iff, First]
  cases o.proposed <;> simp [h]

private def term (i : Nat) (key : String) : Member := {id := i, sounds := key.toList}

private def pairing (k : Class) (a b : String) : Ordering :=
  {kind := k, members := [term 1 a, term 2 b], proposed := [term 1 a, term 2 b]}

def subordinateFirst (o : Ordering) := lead (fun m => o.subordinate.contains m.id) o

def subordinateSpec (o : Ordering) := First (fun m => m.id ∈ o.subordinate) o

-- coverage: 2.2.30 | exactSubordinate | The basic upasarjana directive places a designated subordinate first, with the entire multiset of members preserved.
-- reading: 2.2.30 | exactSubordinate | Kāśikā on first placement in a compound before applying more specific ordering directives. An all-subordinate bahuvrīhi has no preference from this alone. | Analysed compound with occurrence identifiers, upstream upasarjana designations and proposed permutation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactSubordinate : RuleExact "2.2.30" subordinateFirst subordinateSpec := by
  constructor
  · intro o
    exact lead_iff _ _ _ (fun _ => by simp)
  · exact ⟨{pairing .tatpurusa "rAjan" "puruza" with subordinate := [1]},by decide⟩
  · exact ⟨{pairing .tatpurusa "puruza" "rAjan" with subordinate := [2]},by decide⟩

def ghiFirst (o : Ordering) :=
  o.kind == .dvandva && lead (fun m => o.ghi.contains m.id) o

def ghiSpec (o : Ordering) : Prop :=
  o.kind = .dvandva ∧ First (fun m => m.id ∈ o.ghi) o

-- coverage: 2.2.32 | exactGhi | The ghi directive permits precisely all dvandva permutations beginning with one ghi member.
-- reading: 2.2.32 | exactGhi | Kāśikā on one application even with several ghi members, before conflict resolution with the next two rules. | Supplied compound analysis, membership in the independent ghi designation and proposed order. No short-vowel heuristic. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactGhi : RuleExact "2.2.32" ghiFirst ghiSpec := by
  constructor
  · intro o
    rw [ghiFirst, Bool.and_eq_true, beq_iff_eq, ghiSpec]
    exact and_congr Iff.rfl (lead_iff _ _ _ (fun _ => by simp))
  · exact ⟨{pairing .dvandva "pawu" "gupta" with ghi := [1]},by decide⟩
  · exact ⟨{pairing .tatpurusa "pawu" "gupta" with ghi := [1]},by decide⟩

def acA (m : Member) :=
  m.sounds.head?.any B004.vowel && m.sounds.getLast? == some 'a'

def VowelA (m : Member) : Prop :=
  (∃ v rest, m.sounds = v :: rest ∧ v ∈ "aAiIuUfFxXeEoO".toList) ∧
  (∃ init, m.sounds = init ++ ['a'])

theorem acA_iff (m : Member) : acA m = true ↔ VowelA m := by
  rw [acA, Bool.and_eq_true, beq_iff_eq, List.getLast?_eq_some_iff, VowelA]
  apply and_congr_left
  intro _
  cases m.sounds <;> simp [B004.vowel]

def acAFirst (o : Ordering) := o.kind == .dvandva && lead acA o

def acASpec (o : Ordering) : Prop := o.kind = .dvandva ∧ First VowelA o

-- coverage: 2.2.33 | exactAcA | The ajādyadanta directive permits precisely all dvandva permutations led by a vowel-initial, short-a-final member.
-- reading: 2.2.33 | exactAcA | Kāśikā including multiple matches. The duration restriction excludes long ā and a first position chosen by this rule takes priority over ghi. | A compound, its complete members in normalized segment codes and the proposed order. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactAcA : RuleExact "2.2.33" acAFirst acASpec := by
  constructor
  · intro o
    rw [acAFirst, Bool.and_eq_true, beq_iff_eq, acASpec, lead_iff acA o VowelA acA_iff]
  · exact ⟨pairing .dvandva "indra" "agni",by decide⟩
  · exact ⟨pairing .dvandva "aSvA" "vfza",by decide⟩

def countAc (m : Member) := m.sounds.countP B004.vowel

def syllables (m : Member) :=
  (m.sounds.filter (fun c => "aAiIuUfFxXeEoO".toList.contains c)).length

theorem count_iff (m : Member) : countAc m = syllables m := by
  exact List.countP_eq_length_filter

/-- A comparative has work to do only if there is some strict difference.
Among tied minima the remaining members can follow in either order. -/
def shortest (members : List Member) (first : Member) :=
  members.all (fun m => decide (countAc first ≤ countAc m)) &&
  members.any (fun m => decide (countAc first < countAc m))

def Least (xs : List Member) (first : Member) : Prop :=
  (∀ m ∈ xs, syllables first ≤ syllables m) ∧ ∃ m ∈ xs, syllables first < syllables m

theorem shortest_iff (xs : List Member) (m : Member) :
    shortest xs m = true ↔ Least xs m := by
  simp [shortest, Least, List.all_eq_true, List.any_eq_true, count_iff]

def shortFirst (o : Ordering) :=
  o.kind == .dvandva && lead (shortest o.members) o

def shortSpec (o : Ordering) : Prop := o.kind = .dvandva ∧ First (Least o.members) o

-- coverage: 2.2.34 | exactFewest | With unequal vowel counts a dvandva may be led by any member having the minimum count. The remainder is unrestricted by this rule.
-- reading: 2.2.34 | exactFewest | Kāśikā on alpāctaram, including multiple candidates. This is the comparative rule itself before separate supplementary preferences. | Full sound sequences for every compound member, compound type and proposed order. Equal counts throughout produce no comparative directive. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactFewest : RuleExact "2.2.34" shortFirst shortSpec := by
  constructor
  · intro o
    rw [shortFirst, Bool.and_eq_true, beq_iff_eq, shortSpec]
    exact and_congr Iff.rfl (lead_iff _ _ _ (shortest_iff _))
  · exact ⟨pairing .dvandva "plakza" "nyagroDa",by decide⟩
  · exact ⟨pairing .dvandva "nyagroDa" "plakza",by decide⟩

/-- Priority among the three sūtras. The candidate order is checked
against the first effective directive. Failure of that check cannot
categorically license fall-through to a competing lower preference.
Compare the Nyāsa on 2.2.33 and the Bālamanoramā on 2.2.34 at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.33.htm and
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.34.htm . -/
def orderedDvandva (o : Ordering) : Bool :=
  if o.members.any (shortest o.members) then shortFirst o
  else if o.members.any acA then acAFirst o
  else if o.members.any (fun m => o.ghi.contains m.id) then ghiFirst o
  else o.kind == .dvandva && permutation o

theorem vowel_over_ghi (o : Ordering)
    (equal : ¬∃ m ∈ o.members, Least o.members m)
    (has : ∃ m ∈ o.members, VowelA m) :
    orderedDvandva o = true ↔ acASpec o := by
  have he : o.members.any (shortest o.members) ≠ true := by
    intro h
    rw [List.any_eq_true] at h
    exact equal (by simpa only [shortest_iff] using h)
  have ha : o.members.any acA = true := by
    rw [List.any_eq_true]
    simpa only [acA_iff] using has
  rw [orderedDvandva, if_neg he, if_pos ha, exactAcA.iff_spec]

theorem comparative_over_both (o : Ordering) (has : ∃ m ∈ o.members, Least o.members m) :
    orderedDvandva o = true ↔ shortSpec o := by
  have hh : o.members.any (shortest o.members) = true := by
    rw [List.any_eq_true]
    simpa only [shortest_iff] using has
  rw [orderedDvandva, if_pos hh, exactFewest.iff_spec]

example :
    let o := {pairing .dvandva "indra" "agni" with ghi := [2]}
    orderedDvandva o = true ∧ orderedDvandva {o with proposed := o.proposed.reverse} = false := by
  decide


/-! ## Bahuvrīhi and karmadhāraya order

These first two directives are the sūtras proper. We keep their local
preference distinct from the later optional gaṇa of 2.2.37 and from the
commentarial additions concerning pronouns, numbers, priya and the special
postpositions. The qualification relation is supplied independently of
participial morphology.
-/

def locOrQualifier (o : Ordering) :=
  o.kind == .bahuvrihi &&
    lead (fun m => m.slot == some .loc || o.adjectives.contains m.id) o

def locSpec (o : Ordering) : Prop :=
  o.kind = .bahuvrihi ∧ First (fun m => m.slot = some .loc ∨ m.id ∈ o.adjectives) o

-- coverage: 2.2.35 | exactLocative | In a bahuvrīhi the locative member or a qualifier receives first position under this directive.
-- reading: 2.2.35 | exactLocative | Kāśikā on the two independent alternatives of the sūtra before later preferences and supplementary order rules. | Supplied compound class, syntactic slots and qualifier occurrences, and a complete proposed ordering. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactLocative : RuleExact "2.2.35" locOrQualifier locSpec := by
  constructor
  · intro o
    rw [locOrQualifier, Bool.and_eq_true, beq_iff_eq, locSpec]
    exact and_congr Iff.rfl (lead_iff _ _ _ (fun _ => by simp))
  · exact ⟨{pairing .bahuvrihi "citra" "go" with adjectives := [1]},by decide⟩
  · exact ⟨{pairing .bahuvrihi "go" "citra" with adjectives := [2]},by decide⟩

def participleFirst (o : Ordering) :=
  o.kind == .bahuvrihi &&
    lead (fun m => m.lastKrt.any (["kta","ktavatu"].contains ·)) o

def participleSpec (o : Ordering) : Prop :=
  o.kind = .bahuvrihi ∧ First
    (fun m => m.lastKrt = some "kta" ∨ m.lastKrt = some "ktavatu") o

private def made (k : String) : Ordering :=
  let a := {term 1 "kfta" with lastKrt := some k}
  let b := term 2 "kawa"
  {kind := .bahuvrihi, members := [a,b], proposed := [a,b]}

-- coverage: 2.2.36 | exactParticiple | The niṣṭhā preference selects bahuvrīhi orders led by a kta or ktavatu formation without requiring adjective status.
-- reading: 2.2.36 | exactParticiple | Kāśikā on niṣṭhā independently of 2.2.35. This is the first-position directive prior to optional 2.2.37 and special postpositions. | Supplied compound analysis with the underlying final kṛt identity of each member and a proposed ordering. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactParticiple : RuleExact "2.2.36" participleFirst participleSpec := by
  constructor
  · intro o
    rw [participleFirst, Bool.and_eq_true, beq_iff_eq, participleSpec]
    apply and_congr Iff.rfl
    apply lead_iff
    intro m
    cases m.lastKrt <;> simp
  · exact ⟨made "kta",by decide⟩
  · exact ⟨{made "kta" with proposed := (made "kta").proposed.reverse},by decide⟩

/-- Take the thirteen words of the Puṣpā text, including gaḍula and
vaṭara. The Sanskrit Documents recension reads guḍula instead of
gaḍula at this point. The query concerns the immediate modifier and
qualified member of one karmadhāraya, each of which may itself be
complex. Qualifier-first is the original orientation.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.38.htm -/
inductive Construction where
  | karmadharaya | otherTatpurusa | bahuvrihi | other
  deriving DecidableEq

structure QualityOrder where
  kind : Construction
  modifier : Word
  qualified : Word
  order : List Nat

def kadara : List String :=
  ["kaḍāra","gaḍula","kāṇa","khañja","kuṇṭha","khañjara","khalati",
   "gaura","vṛddha","bhikṣuka","piṅgala","tanu","vaṭara"]

def exchange (q : QualityOrder) :=
  let base := [q.modifier.id, q.qualified.id]
  q.kind == .karmadharaya && kadara.contains q.modifier.key &&
    [base,base.reverse].contains q.order

def exchangeSpec (q : QualityOrder) : Prop :=
  q.kind = .karmadharaya ∧
  (q.modifier.key = "kaḍāra" ∨ q.modifier.key = "gaḍula" ∨ q.modifier.key = "kāṇa" ∨
   q.modifier.key = "khañja" ∨ q.modifier.key = "kuṇṭha" ∨ q.modifier.key = "khañjara" ∨
   q.modifier.key = "khalati" ∨ q.modifier.key = "gaura" ∨ q.modifier.key = "vṛddha" ∨
   q.modifier.key = "bhikṣuka" ∨ q.modifier.key = "piṅgala" ∨ q.modifier.key = "tanu" ∨
   q.modifier.key = "vaṭara") ∧ q.order.Perm [q.modifier.id,q.qualified.id]

theorem twoOrders (xs : List Nat) (x y : Nat) :
    xs.Perm [x,y] ↔ xs = [x,y] ∨ xs = [y,x] := by
  constructor
  · intro h
    have len : xs.length = 2 := h.length_eq
    match xs with
    | [] | [_] | _ :: _ :: _ :: _ => simp at len
    | [u,v] =>
      have hm : u ∈ [x,y] := h.mem_iff.mp (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact .inl (by simpa using (List.Perm.cons_inv h))
      · have hh := h.trans (List.Perm.swap _ _ [])
        exact .inr (by simpa using (List.Perm.cons_inv hh))
  · rintro (rfl | rfl)
    · exact .refl _
    · exact .swap _ _ _

-- coverage: 2.2.38 | exactKadara | Each of the thirteen kaḍārādi modifiers permits both member orders only in a karmadhāraya.
-- reading: 2.2.38 | exactKadara | Kāśikā Puṣpā text reading gaḍula, with the inherited optionality. The alternative recension guḍula is distinguished. | The immediate binary construction, qualifier and qualified occurrence identities and lexical keys are given. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactKadara : RuleExact "2.2.38" exchange exchangeSpec := by
  constructor
  · intro q
    simp [exchange, exchangeSpec, kadara, twoOrders, and_assoc]
  · exact ⟨⟨.karmadharaya,⟨1,"kaḍāra",some .nom⟩,⟨2,"jaimini",some .nom⟩,[2,1]⟩,rfl⟩
  · exact ⟨⟨.bahuvrihi,⟨1,"kaḍāra",some .nom⟩,⟨2,"puruṣa",some .nom⟩,[2,1]⟩,rfl⟩


/-! ## Compounding before case endings

The Kāśikā explicitly suspends the two-suP requirement of 2.1.4 for
2.2.18–19. On this reading an atiṅ compound contains no finite member.
The Nyāsa discusses the relation of the two instructions at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.19.htm .
A pair with absent case slots may consequently qualify. Semantic
connection and the upstream designations remain necessary.
-/

structure Early where
  words : Pair
  finite : List Nat

def connected (e : Early) : Bool :=
  let p := e.words
  p.x.id != p.y.id &&
  (p.dependencies.contains (p.x.id,p.y.id) || p.dependencies.contains (p.y.id,p.x.id)) &&
  !p.ids.any (e.finite.contains ·)

def Compatible (e : Early) : Prop :=
  let p := e.words
  p.x.id ≠ p.y.id ∧ ((p.x.id,p.y.id) ∈ p.dependencies ∨ (p.y.id,p.x.id) ∈ p.dependencies) ∧
    p.x.id ∉ e.finite ∧ p.y.id ∉ e.finite

theorem connected_iff (e : Early) : connected e = true ↔ Compatible e := by
  simp [connected, Compatible, Pair.ids, and_assoc]

theorem must_iff (p : Plan) (ids : List Nat) :
    issue .tatpurusa ids .obligatory p = true ↔ p = .join .tatpurusa ids := by
  simp [issue, offers]

/-- The particle classes and karmapravacanīya status belong to the
particular use. The lexical inventory of prādi is supplied independently.
The indicated frequent meanings of ku, dus etc. do not exhaust the
possibilities in the commentary. Its separate iva supplement is not a
member of the three classes by this rule. -/
structure Particle where
  context : Early
  indeclinables : List Nat
  gati : List Nat
  pradi : List String
  karmapravacaniya : List Nat

def particleRun (q : Query Particle) :=
  let d := q.input
  let p := d.context.words
  connected d.context &&
    ((p.x.key == "ku" && d.indeclinables.contains p.x.id) ||
     d.gati.contains p.x.id ||
     (d.pradi.contains p.x.key && !d.karmapravacaniya.contains p.x.id)) &&
  issue .tatpurusa p.ids .obligatory q.result

def particleSpec (q : Query Particle) : Prop :=
  let d := q.input
  let p := d.context.words
  Compatible d.context ∧
    ((p.x.key = "ku" ∧ p.x.id ∈ d.indeclinables) ∨ p.x.id ∈ d.gati ∨
     (p.x.key ∈ d.pradi ∧ p.x.id ∉ d.karmapravacaniya)) ∧
    q.result = .join .tatpurusa p.ids

private def early (x y : String) : Early :=
  ⟨⟨⟨1,x,none⟩,⟨2,y,none⟩,[(1,2)]⟩,[]⟩

-- coverage: 2.2.18 | exactParticles | Indeclinable ku, a gati, or a prādi item outside its karmapravacanīya use requires a connected nonfinite tatpuruṣa.
-- reading: 2.2.18 | exactParticles | Kāśikā including the karmapravacanīya exclusion and suspension of suP requirements. Ku as a substance does not qualify. | The upstream prādi inventory, indeclinable, gati, finite and karmapravacanīya occurrences and semantic links are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactParticles : RuleExact "2.2.18" particleRun particleSpec := by
  constructor
  · intro q
    simp [particleRun, particleSpec, connected_iff, must_iff, and_assoc, or_assoc]
  · exact ⟨⟨⟨early "ku" "puruṣa",[1],[],[],[]⟩,direct⟩,rfl⟩
  · exact ⟨⟨⟨early "ku" "puruṣa",[],[],[],[]⟩,direct⟩,rfl⟩

/-- The upstream upapada designation associates a conditioning word
with a specific governed occurrence. A control pair can be semantically
connected without this grammatical link. -/
structure Governor where
  context : Early
  upapadaOf : List (Nat × Nat)

def upa (d : Governor) :=
  let p := d.context.words
  connected d.context && d.upapadaOf.contains (p.x.id,p.y.id)

def Upapada (d : Governor) : Prop :=
  Compatible d.context ∧
  (d.context.words.x.id,d.context.words.y.id) ∈ d.upapadaOf

theorem upa_iff (d : Governor) : upa d = true ↔ Upapada d := by
  simp [upa, Upapada, connected_iff]

def regular (q : Query Governor) :=
  upa q.input && issue .tatpurusa q.input.context.words.ids .obligatory q.result

def regularSpec (q : Query Governor) : Prop :=
  Upapada q.input ∧ q.result = .join .tatpurusa q.input.context.words.ids

private def govern (x y : String) : Governor := ⟨early x y,[(1,2)]⟩

-- coverage: 2.2.19 | exactUpapada | A connected upapada and its correlate must form a nonfinite tatpuruṣa by default, even before suP realization.
-- reading: 2.2.19 | exactUpapada | Kāśikā on the obligatory rule prior to the indeclinable restriction and the two subsequent options. Finite membership is excluded on either side. | A previously analysed upapada dependency, semantic links and the finite occurrences are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactUpapada : RuleExact "2.2.19" regular regularSpec := by
  constructor
  · intro q
    simp only [regular, Bool.and_eq_true, upa_iff, must_iff, regularSpec]
  · exact ⟨⟨govern "kumbha" "kāra",direct⟩,rfl⟩
  · exact ⟨⟨⟨{early "vrajati" "āhāraka" with finite := [1]},[(1,2)]⟩,direct⟩,rfl⟩

/-! ### The indeclinable restriction and two exceptions

We use the operative am of the suffix after it removal. This includes
ṇamul and the khamuñ of 3.4.25, and excludes tumun even though it
ends in m. The source is the prescription for the particular upapada,
so "joint" means authorized by that same prescription, before individual
choice among the alternatives. See the Nyāsa on eva and the Bālamanoramā
for the endpoints from upadaṃśa through anvac.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.20.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.25.htm
-/

structure Suffix where
  name : String
  audible : List Char
  deriving DecidableEq

inductive Origin where
  | thirdFourth (n : Nat)
  | elsewhere
  deriving DecidableEq

structure Gerund where
  frame : Governor
  indeclinables : List Nat
  source : Origin
  joint : List Suffix
  selected : Suffix

def gerundBase (d : Gerund) :=
  upa d.frame && d.indeclinables.contains d.frame.context.words.y.id &&
  d.joint.contains d.selected

def Bound (d : Gerund) : Prop :=
  Upapada d.frame ∧ d.frame.context.words.y.id ∈ d.indeclinables ∧ d.selected ∈ d.joint

theorem gerund_iff (d : Gerund) : gerundBase d = true ↔ Bound d := by
  simp [gerundBase, Bound, upa_iff, and_assoc]

def isAm (s : Suffix) : Bool := s.audible == ['a','m']

def restriction (q : Query Gerund) :=
  gerundBase q.input &&
  issue .tatpurusa q.input.frame.context.words.ids
    (if q.input.joint.all isAm then .obligatory else .prohibit) q.result

def restrictionSpec (q : Query Gerund) : Prop :=
  let ids := q.input.frame.context.words.ids
  Bound q.input ∧
    (((∀ k ∈ q.input.joint, k.audible = ['a','m']) ∧ q.result = .join .tatpurusa ids) ∨
     ((∃ k ∈ q.input.joint, k.audible ≠ ['a','m']) ∧ q.result = .exclude .tatpurusa ids))

private def am : Suffix := ⟨"ṇamul",['a','m']⟩
private def ktva : Suffix := ⟨"ktvā",['t','v','ā']⟩
private def paired : Gerund :=
  ⟨govern "uccais" "kṛ",[2],.thirdFourth 59,[ktva,am],am⟩

-- coverage: 2.2.20 | exactExclusive | With an indeclinable the obligatory upapada compound survives only an exclusively am prescription. Otherwise this restriction excludes the compound.
-- reading: 2.2.20 | exactExclusive | Kāśikā and Nyāsa on eva as restricting the co-prescription itself. This is the niyama before 2.2.21 and 2.2.22. | The upapada, prior indeclinable status, jointly prescribed suffixes with effective segments and chosen suffix are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactExclusive : RuleExact "2.2.20" restriction restrictionSpec := by
  constructor
  · intro q
    have good : (∀ k ∈ q.input.joint, k.audible = ['a','m']) ↔
        q.input.joint.all isAm = true := by
      rw [List.all_eq_true]
      simp [isAm]
    have bad : (∃ k ∈ q.input.joint, k.audible ≠ ['a','m']) ↔
        q.input.joint.all isAm = false := by
      rw [List.all_eq_false]
      simp [isAm]
    simp only [restriction, restrictionSpec, Bool.and_eq_true, gerund_iff, good, bad]
    cases q.input.joint.all isAm <;> simp [issue, offers]
  · exact ⟨⟨⟨govern "svādum" "kṛ",[2],.thirdFourth 26,[am],am⟩,direct⟩,rfl⟩
  · exact ⟨⟨{paired with frame := govern "agre" "bhuj", source := .thirdFourth 24},direct⟩,rfl⟩

def inSeries : Origin → Bool
  | .thirdFourth n => 47 ≤ n && n ≤ 64
  | _ => false

def Series (s : Origin) : Prop :=
  ∃ n, s = .thirdFourth n ∧ 46 < n ∧ n < 65

theorem series_iff (s : Origin) : inSeries s = true ↔ Series s := by
  cases s <;> simp [inSeries, Series] <;> omega

def optionStep (test : Suffix → Bool) (q : Query Gerund) :=
  gerundBase q.input && inSeries q.input.source && test q.input.selected &&
    issue .tatpurusa q.input.frame.context.words.ids .optional q.result

def amSpec (q : Query Gerund) : Prop :=
  Bound q.input ∧ Series q.input.source ∧ q.input.selected.audible = ['a','m'] ∧
  Choice .tatpurusa q.input.frame.context.words.ids q.result

-- coverage: 2.2.21 | exactAmOption | The upapadas of 3.4.47–64 allow a tatpuruṣa or separate construction with am, including a jointly prescribed am.
-- reading: 2.2.21 | exactAmOption | Kāśikā on ubhayatra-vibhāṣā, with the Bālamanoramā endpoint at 3.4.64. Neither prior obligation nor prior exclusion suppresses this option. | Supplied licensing prescription, upapada dependency, indeclinable occurrences, available suffixes and selection. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactAmOption : RuleExact "2.2.21" (optionStep isAm) amSpec := by
  constructor
  · intro q
    simp [optionStep, gerund_iff, series_iff, optional_iff, isAm, amSpec, and_assoc]
  · exact ⟨⟨paired,direct⟩,rfl⟩
  · exact ⟨⟨{paired with source := .thirdFourth 24},direct⟩,rfl⟩

def ktvaSpec (q : Query Gerund) : Prop :=
  Bound q.input ∧ Series q.input.source ∧ q.input.selected.name = "ktvā" ∧
  Choice .tatpurusa q.input.frame.context.words.ids q.result

def selectedKtva (s : Suffix) := s.name == "ktvā"

-- coverage: 2.2.22 | exactKtvaOption | The same series also permits both structures with licensed ktvā, excluding its earlier prescriptions.
-- reading: 2.2.22 | exactKtvaOption | Kāśikā on ktvā with tṛtīyāprabhṛti retained. The later lyap replacement in a compound is separate from this structural choice. | Supplied prescription and available suffixes, selected underlying identity, upapada dependency and indeclinable occurrences. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactKtvaOption : RuleExact "2.2.22" (optionStep selectedKtva) ktvaSpec := by
  constructor
  · intro q
    simp [optionStep, gerund_iff, series_iff, optional_iff, selectedKtva, ktvaSpec, and_assoc]
  · exact ⟨⟨{paired with selected := ktva},.separate [1,2]⟩,rfl⟩
  · exact ⟨⟨⟨govern "alam" "kṛ",[2],.thirdFourth 18,[ktva],ktva⟩,direct⟩,rfl⟩


/-! ## Joint application of 2.2.19–22

Priority is decided from the analysis before testing the proposed
outcome. A failed proposal cannot reinstate the lower-priority rule.
A head without the indeclinable designation remains in the regular
case. For a designated indeclinable, an unavailable suffix never
yields an event. In particular the series confers no new suffixes.
-/

def upapadaDecision (q : Query Gerund) : Bool :=
  let d := q.input
  if d.indeclinables.contains d.frame.context.words.y.id then
    if inSeries d.source && (isAm d.selected || selectedKtva d.selected) then
      optionStep isAm q || optionStep selectedKtva q
    else restriction q
  else regular ⟨d.frame, q.result⟩

theorem regular_only (q : Query Gerund)
    (h : q.input.frame.context.words.y.id ∉ q.input.indeclinables) :
    upapadaDecision q = true ↔ regularSpec ⟨q.input.frame,q.result⟩ := by
  simp [upapadaDecision, h, exactUpapada.iff_spec]

theorem before_series (q : Query Gerund)
    (h : q.input.frame.context.words.y.id ∈ q.input.indeclinables)
    (s : ¬ Series q.input.source) :
    upapadaDecision q = true ↔ restrictionSpec q := by
  simp [upapadaDecision, h, series_iff, s, exactExclusive.iff_spec]

theorem both_in_series (q : Query Gerund)
    (h : q.input.frame.context.words.y.id ∈ q.input.indeclinables)
    (s : Series q.input.source)
    (k : q.input.selected.audible = ['a','m'] ∨ q.input.selected.name = "ktvā") :
    upapadaDecision q = true ↔ Bound q.input ∧
      Choice .tatpurusa q.input.frame.context.words.ids q.result := by
  have e : (isAm q.input.selected || selectedKtva q.input.selected) = true := by
    simpa [isAm, selectedKtva] using k
  simp only [upapadaDecision, List.contains_iff, if_pos h, Bool.and_eq_true,
    series_iff, s, e, and_self, if_true, Bool.or_eq_true, exactAmOption.iff_spec,
    exactKtvaOption.iff_spec, amSpec, ktvaSpec]
  rcases k with k | k <;> simp [k] <;> exact fun hb _ hc => ⟨hb,hc⟩

theorem selected_required (q : Query Gerund)
    (h : q.input.frame.context.words.y.id ∈ q.input.indeclinables)
    (absent : q.input.selected ∉ q.input.joint) : upapadaDecision q = false := by
  simp [upapadaDecision, h, optionStep, gerundBase, absent, restriction]

example :
    restriction ⟨paired,.exclude .tatpurusa [1,2]⟩ = true ∧
    upapadaDecision ⟨paired,.exclude .tatpurusa [1,2]⟩ = false ∧
    upapadaDecision ⟨paired,direct⟩ = true ∧
    upapadaDecision ⟨paired,.separate [1,2]⟩ = true ∧
    upapadaDecision ⟨{paired with selected := ktva},direct⟩ = true ∧
    upapadaDecision ⟨{paired with selected := ktva},.separate [1,2]⟩ = true := by
  decide


end Panini.Certified.Coordination
