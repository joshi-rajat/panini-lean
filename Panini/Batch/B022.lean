import Std

/-!
# Tatpuruṣa members and the genitive exception sequence

Rules 2.1.70–72 and 2.2.1–17, numbered as in the project's pinned
ashtadhyayi-com data. The interpretations and examples follow the Kāśikā
and occasionally the Nyāsa in Sanskrit Documents. For the first three
rules the Kāśikā headings agree with the project but the page numbers
are one lower.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.69.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.1.htm
  through 2.2.17.htm in the same directory.

The inputs are analysed words in construction, with sense, derivation,
and referent identifiers supplied by the caller. A pair gives the ordered
members of one tatpuruṣa analysis, before phonological operations. Lists
of pairs contain only the compounds licensed by the indicated fragment.
Rejection concerns that route alone. We do not derive inflection, accents,
sandhi, other samāsa types, or the semantic analysis of running Sanskrit.
-/

namespace Panini.Batch.B022

abbrev Members := String × String

inductive Gender where
  | masculine | feminine | neuter
  deriving DecidableEq, Repr

/-! ## Same-referent combinations and fixed groups -/

/-- Dictionary headwords for two sublists of śramaṇādi. In the second
sublist we allow corresponding feminine forms under the same headword. -/
def women := ["śramaṇā", "pravrajitā", "kulaṭā", "garbhiṇī", "tāpasī", "dāsī"]
def shared := ["adhyāpaka", "abhirūpaka", "paṇḍita", "paṭu", "mṛdu", "kuśala"]

/-- The two co-referential terms agree in gender. The first is kumāra
or kumārī. The compound member is normalized to kumāra in both cases. -/
def youth (g : Gender) (head : String) (i j : Nat) : List Members :=
  if i = j ∧ ((g = .feminine ∧ head ∈ women) ∨
      ((g = .masculine ∨ g = .feminine) ∧ head ∈ shared)) then
    [("kumāra", head)]
  else []

-- coverage: 2.1.70 | youth_agreement | Two slices of śramaṇādi with gender and co-reference checks.
theorem youth_agreement (g : Gender) (i j : Nat) :
    (youth g "śramaṇā" i j ≠ [] ↔ i = j ∧ g = .feminine) ∧
    (youth g "paṇḍita" i j ≠ [] ↔ i = j ∧ g ≠ .neuter) := by
  cases g <;> by_cases h : i = j <;> simp [youth, women, shared, h] <;> decide

/-- The jāti qualification in the Kāśikā excludes a proper name even
when its bearer has four legs. The second term is fixed. -/
def pregnant (name : String) (legs : Nat) (species : Bool) (i j : Nat) : List Members :=
  if i = j ∧ legs = 4 ∧ species then [(name, "garbhiṇī")] else []

-- coverage: 2.1.71 | pregnant_iff | Only a co-referential quadruped species precedes garbhiṇī here.
theorem pregnant_iff (s : String) (n i j : Nat) (b : Bool) :
    (s, "garbhiṇī") ∈ pregnant s n b i j ↔ i = j ∧ n = 4 ∧ b = true := by
  unfold pregnant
  split <;> simp_all

example : pregnant "go" 4 true 2 2 = [("go", "garbhiṇī")] ∧
    pregnant "kālākṣī" 4 false 2 2 = [] ∧ pregnant "brāhmaṇī" 2 true 2 2 = [] := by
  decide

/-- Exact groups only, including three Vedic items with retained locatives.
This is a small closed slice of the open mayūravyaṃsakādi list. -/
def fixedGroup (vedic : Bool) : List String → Bool
  | [x, y] => decide (
      (x ∈ ["mayūra", "chātra"] ∧ y = "vyaṃsaka") ∨
      (x ∈ ["kāmboja", "yavana"] ∧ y = "muṇḍa") ∨
      (vedic = true ∧ x ∈ ["haste", "pāde", "lāṅgale"] ∧ y = "gṛhya"))
  | _ => false

-- coverage: 2.1.72 | fixed_boundaries | Seven fixed groups, Vedic restriction and exclusion of extensions.
theorem fixed_boundaries (v : Bool) (z : String) :
    fixedGroup v ["mayūra", "vyaṃsaka"] = true ∧
    fixedGroup v ["chātra", "vyaṃsaka"] = true ∧
    fixedGroup v ["kāmboja", "muṇḍa"] = true ∧
    fixedGroup v ["yavana", "muṇḍa"] = true ∧
    fixedGroup v [z, "mayūra", "vyaṃsaka"] = false ∧
    fixedGroup v ["mayūra", "muṇḍa"] = false ∧
    fixedGroup v ["haste", "gṛhya"] = v ∧
    fixedGroup v ["pāde", "gṛhya"] = v ∧
    fixedGroup v ["lāṅgale", "gṛhya"] = v := by
  cases v <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The genitive construction, 2.2.8–17

The fragment uses the Kāśikā's division of 2.2.15 and 2.2.16. The former
tests the genitive's role, the latter the sense of the derivative. The
Nyāsa distinguishes the relational bhartṛ 'husband' from 'bearer'. For
2.2.14 the object genitive is restricted to the case of 2.3.66. The two
special contexts in 2.2.17 follow the examples of an action noun naming
a game and an agent noun denoting a livelihood. No combinations of
independent exceptional analyses are assumed for a single token.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.17.htm
-/

inductive Form where
  | simple | avyaya | satr | sanac | ktva | tavya | tavyat | kta | trc | aka | otherKrt
  deriving DecidableEq, Repr

inductive Sense where
  | ordinary | qualityAdjective | abstractQuality | ordinal | satiation
  | opinion | understanding | esteem | location | action | agent | spouse
  deriving DecidableEq, Repr

structure Nom where
  stem : String
  referent : Nat
  form : Form := .simple
  sense : Sense := .ordinary
  deriving Repr

inductive Criterion where
  | kind | quality | activity
  deriving DecidableEq, Repr

inductive Relation where
  | possession
  | fromGroup (byWhat : Criterion)
  | agent
  /-- Both agent and patient competing for the genitive under 2.3.66. -/
  | patient (bothEligible : Bool)
  deriving DecidableEq, Repr

inductive Use where
  | usual | game | livelihood
  deriving DecidableEq, Repr

inductive Policy where
  | blocked | optional | required
  deriving DecidableEq, Repr

def yajakaList := ["yājaka", "pūjaka", "paricāraka", "pariṣecaka", "adhyāpaka"]

/-- Only selected yājakādi items, read with their lexical senses. -/
def agentPolicy (h : Nom) : Policy :=
  if h.form = .trc then
    if h.stem = "bhartṛ" ∧ h.sense = .spouse then .optional else .blocked
  else if h.form = .aka ∧ h.sense = .agent then
    if h.stem ∈ yajakaList then .optional else .blocked
  else .optional

def headRestriction (h : Nom) : Bool :=
  decide (h.sense ∈ [Sense.ordinal, .abstractQuality, .satiation] ∨
    h.form ∈ [Form.satr, .sanac, .avyaya, .ktva, .tavya] ∨
    (h.form = .kta ∧ h.sense ∈ [Sense.opinion, .understanding, .esteem, .location]))

/-- The genitive is the dependent d. The caller supplies the licensing
relation, including the distinction between a group and a possessor. -/
def genitive (d h : Nom) (r : Relation) (u : Use := .usual) : Policy :=
  match r with
  | .fromGroup _ | .patient true => .blocked
  | _ =>
    if d.referent = h.referent ∨ headRestriction h then .blocked
    else if r = .agent ∧ h.form ∈ [Form.aka, .trc] then .blocked
    else if h.form = .aka ∧ r = .patient false ∧
        ((u = .game ∧ h.sense = .action) ∨ (u = .livelihood ∧ h.sense = .agent))
      then .required
    else agentPolicy h

/-- None retains separate words. An empty list means the two words do
not even constitute a related input to this fragment. -/
def readings (d h : Nom) (r : Relation) (u : Use := .usual)
    (related : Bool := true) : List (Option Members) :=
  if related then
    match genitive d h r u with
    | .blocked => [none]
    | .optional => [none, some (d.stem, h.stem)]
    | .required => [some (d.stem, h.stem)]
  else []

def basic (x : String) (i : Nat) : Nom := { stem := x, referent := i }

-- coverage: 2.2.8 | ordinary_genitive | Related distinct referents allow an optional genitive-first compound of simple nouns.
theorem ordinary_genitive (x y : String) (i j : Nat) (diff : i ≠ j) (b : Bool) :
    readings (basic x i) (basic y j) .possession .usual b =
      if b then [none, some (x, y)] else [] := by
  cases b <;> simp [readings, genitive, basic, diff, headRestriction, agentPolicy]

/-- Ordinary genitives combine only across distinct referents in this
route. Co-referential descriptions can have an independent analysis. -/
theorem simple_genitive_iff (x y : String) (i j : Nat) (b : Bool) :
    some (x, y) ∈ readings (basic x i) (basic y j) .possession .usual b ↔
      b = true ∧ i ≠ j := by
  by_cases eq : i = j
  · cases b <;> simp [readings, genitive, basic, eq]
  · rw [ordinary_genitive x y i j eq b]
    cases b <;> simp [eq]

/-- Convenient for examples with two distinct referents. -/
def pairReadings (x y : String) (f : Form) (s : Sense) (r : Relation)
    (u : Use := .usual) : List (Option Members) :=
  readings (basic x 0) ⟨y, 1, f, s⟩ r u

-- coverage: 2.2.9 | yajaka_exception | Five lexical agent nouns regain both alternatives despite agentive aka.
theorem yajaka_exception (x y : String) (listed : y ∈ yajakaList) :
    pairReadings x y .aka .agent (.patient false) = [none, some (x, y)] := by
  simp [pairReadings, readings, basic, genitive, headRestriction, agentPolicy, listed]

-- coverage: 2.2.10 | group_selection | Selection by kind, quality or activity blocks this route even for an otherwise eligible pair.
theorem group_selection (x y : String) (k : Criterion) :
    pairReadings x y .simple .ordinary (.fromGroup k) = [none] ∧
    pairReadings x y .simple .ordinary .possession = [none, some (x, y)] := by
  exact ⟨rfl, rfl⟩

-- coverage: 2.2.11 | excluded_heads | Selected semantic and suffix classes and co-reference block genitive compounding, with a tavyat control.
theorem excluded_heads (x y : String) :
    (∀ s ∈ [Sense.ordinal, .abstractQuality, .satiation],
      pairReadings x y .simple s .possession = [none]) ∧
    (∀ f ∈ [Form.satr, .sanac, .avyaya, .ktva, .tavya],
      pairReadings x y f .ordinary .possession = [none]) ∧
    (∀ i, readings (basic x i) (basic y i) .possession = [none]) ∧
    pairReadings x y .tavyat .ordinary .possession = [none, some (x, y)] := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> rfl
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro i
    simp [readings, genitive, basic]

-- coverage: 2.2.12 | present_kta | Three senses of present kta contrast with an event noun in kta.
theorem present_kta (x y : String) :
    pairReadings x y .kta .esteem .agent = [none] ∧
    pairReadings x y .kta .opinion .agent = [none] ∧
    pairReadings x y .kta .understanding .agent = [none] ∧
    pairReadings x y .kta .action .possession = [none, some (x, y)] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 2.2.13 | location_kta | The location sense blocks a kta derivative with an agent genitive.
theorem location_kta (x y : String) :
    pairReadings x y .kta .location .agent = [none] ∧
    pairReadings x y .simple .location .possession = [none, some (x, y)] := by
  exact ⟨rfl, rfl⟩

-- coverage: 2.2.14 | competing_genitive | For ordinary action nouns the object restriction tracks competition under 2.3.66.
theorem competing_genitive (x y : String) (both : Bool) :
    some (x, y) ∈ pairReadings x y .otherKrt .action (.patient both) ↔ both = false := by
  cases both <;> simp [pairReadings, readings, basic, genitive, headRestriction, agentPolicy]

-- coverage: 2.2.15 | genitive_agent | Agent and noncompeting object genitives with action-denoting aka in the Kāśikā reading.
theorem genitive_agent (x y : String) :
    pairReadings x y .aka .action .agent = [none] ∧
    pairReadings x y .aka .action (.patient false) = [none, some (x, y)] := by
  exact ⟨rfl, rfl⟩

-- coverage: 2.2.16 | head_agent | Agentive tṛc and unlisted agentive aka block an object genitive in ordinary use.
theorem head_agent (x y : String) (unlisted : y ∉ yajakaList) :
    pairReadings x y .aka .agent (.patient false) = [none] ∧
    pairReadings x y .trc .agent (.patient false) = [none] := by
  simp [pairReadings, readings, basic, genitive, headRestriction, agentPolicy, unlisted]

example : pairReadings "vajra" "bhartṛ" .trc .agent (.patient false) = [none] ∧
    pairReadings "sītā" "bhartṛ" .trc .spouse .possession =
      [none, some ("sītā", "bhartṛ")] := by decide

-- coverage: 2.2.17 | game_and_livelihood | Game and occupation force compound-only readings of two distinct aka constructions.
theorem game_and_livelihood (x y : String) (unlisted : y ∉ yajakaList) :
    pairReadings x y .aka .action (.patient false) .game = [some (x, y)] ∧
    pairReadings x y .aka .action (.patient false) .usual = [none, some (x, y)] ∧
    pairReadings x y .aka .agent (.patient false) .livelihood = [some (x, y)] ∧
    pairReadings x y .aka .agent (.patient false) .usual = [none] := by
  exact ⟨rfl, rfl, rfl, (head_agent x y unlisted).1⟩

example :
    pairReadings "uddālakapuṣpa" "bhañjikā" .aka .action (.patient false) .game =
      [some ("uddālakapuṣpa", "bhañjikā")] ∧
    pairReadings "danta" "lekhaka" .aka .agent (.patient false) .livelihood =
      [some ("danta", "lekhaka")] := by decide

/-- The lexical exceptions alone cannot force a compound. -/
theorem agentPolicy_ne_required (h : Nom) : agentPolicy h ≠ .required := by
  unfold agentPolicy
  split <;> split <;> simp
  split <;> simp

/-- An exhaustive necessary condition, even when callers supply
inconsistent feature combinations. -/
theorem required_origin (d h : Nom) (r : Relation) (u : Use)
    (force : genitive d h r u = .required) :
    d.referent ≠ h.referent ∧ h.form = .aka ∧ r = .patient false ∧
      ((u = .game ∧ h.sense = .action) ∨ (u = .livelihood ∧ h.sense = .agent)) := by
  have unforced := agentPolicy_ne_required h
  unfold genitive at force
  split at force <;> try contradiction
  split at force <;> try contradiction
  rename_i restrictions
  split at force <;> try contradiction
  split at force <;> try contradiction
  exact ⟨fun eq => restrictions (Or.inl eq), by assumption⟩

/-- Conversely, neither the ordinary ban on agentive aka nor the lexical
exception list changes an obligatory use into an optional one. -/
theorem required_iff (d h : Nom) (r : Relation) (u : Use) :
    genitive d h r u = .required ↔
    d.referent ≠ h.referent ∧ h.form = .aka ∧ r = .patient false ∧
      ((u = .game ∧ h.sense = .action) ∨ (u = .livelihood ∧ h.sense = .agent)) := by
  refine ⟨required_origin d h r u, ?_⟩
  rintro ⟨diff, form, rfl, ⟨rfl, sense⟩ | ⟨rfl, sense⟩⟩ <;>
    simp [genitive, diff, form, headRestriction, sense]

/-! ## Part first, part last, and case-dependent alternation

The part construction presupposes a part reading of the first word.
Its owner is identified independently of the proposed whole. The
number counts wholes, not portions. The commentary on 2.2.3 explicitly
restores the whole-first alternative despite 2.2.11. For 2.2.4 we keep
the inherited accusative-first order of 2.1.24 alongside the new one.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.23.htm
-/

def regions := ["pūrva", "apara", "adhara", "uttara"]
def fractions := ["dvitīya", "tṛtīya", "caturtha", "turya"]

def partOrders (name : String) (g : Gender) (owner count : Nat)
    (whole : Nom) : List Members :=
  if owner = whole.referent ∧ count = 1 then
    if name ∈ regions ∨ (name = "ardha" ∧ g = .neuter) then
      [(name, whole.stem)]
    else if name ∈ fractions then [(name, whole.stem), (whole.stem, name)]
    else []
  else []

-- coverage: 2.2.1 | region_order | The four region words precede a single matching whole in the part construction.
theorem region_order (name : String) (member : name ∈ regions)
    (g : Gender) (owner count : Nat) (whole : Nom) :
    partOrders name g owner count whole =
      if owner = whole.referent ∧ count = 1 then [(name, whole.stem)] else [] := by
  simp [partOrders, member]

-- coverage: 2.2.2 | half_order | Neuter ardha requires one matching whole, excluding other genders and mismatched owners.
theorem half_order (g : Gender) (owner count : Nat) (whole : Nom) :
    partOrders "ardha" g owner count whole ≠ [] ↔
      owner = whole.referent ∧ count = 1 ∧ g = .neuter := by
  have h₁ : "ardha" ∉ regions := by decide
  have h₂ : "ardha" ∉ fractions := by decide
  by_cases h : owner = whole.referent ∧ count = 1
  · simp [partOrders, h.1, h.2, h₁, h₂]
  · simp [partOrders, h, ← and_assoc]

-- coverage: 2.2.3 | fraction_override | Four fraction words give both orders with one whole despite the ordinary ordinal ban.
theorem fraction_override (p w : String) (mem : p ∈ fractions) :
    pairReadings w p .simple .ordinal .possession = [none] ∧
    partOrders p .neuter 0 1 (basic w 0) = [(p, w), (w, p)] ∧
    (∀ n, n ≠ 1 → partOrders p .neuter 0 n (basic w 0) = []) := by
  have separate : ∀ z ∈ fractions, z ∉ regions ∧ z ≠ "ardha" := by
    simp [fractions, regions]
  have facts := separate p mem
  refine ⟨rfl, ?_, ?_⟩
  · simp [partOrders, mem, facts.1, facts.2, basic]
  · intro n hn
    simp [partOrders, hn]

example : partOrders "pūrva" .neuter 4 1 (basic "kāya" 4) = [("pūrva", "kāya")] ∧
    partOrders "ardha" .neuter 4 1 (basic "pippalī" 4) = [("ardha", "pippalī")] ∧
    partOrders "turya" .neuter 4 1 (basic "bhikṣā" 4) =
      [("turya", "bhikṣā"), ("bhikṣā", "turya")] := by decide

inductive Ending where
  | accusative | genitive | other
  deriving DecidableEq, Repr

def attained (predicate arg : String) (e : Ending) : List Members :=
  if e = .accusative ∧ predicate ∈ ["śrita", "atīta", "patita", "gata",
      "atyasta", "prāpta", "āpanna"] then
    (arg, predicate) :: (if predicate ∈ ["prāpta", "āpanna"] then [(predicate, arg)] else [])
  else []

-- coverage: 2.2.4 | attainment_order | Precisely prāpta and āpanna among the seven predicates add a second order with an accusative.
theorem attainment_order (p x : String) (e : Ending) :
    (attained p x e).length = 2 ↔ e = .accusative ∧ (p = "prāpta" ∨ p = "āpanna") := by
  unfold attained
  split
  · split <;> simp_all
  · simp_all

example : attained "prāpta" "jīvikā" .accusative =
    [("jīvikā", "prāpta"), ("prāpta", "jīvikā")] ∧
    attained "āpanna" "jīvikā" .accusative =
      [("jīvikā", "āpanna"), ("āpanna", "jīvikā")] ∧
    attained "prāpta" "jīvikā" .genitive = [] ∧
    attained "gata" "grāma" .accusative = [("grāma", "gata")] := by decide

/-! ## Time and modifiers

For 2.2.5 the measured term is restricted to jāta as in the Kāśikā.
For 2.2.7 we follow the Nyāsa in requiring a quality word as well as a
non-kṛt analysis. The nañ member is represented by its grammatical name.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.7.htm
-/

def durations := ["māsa", "saṃvatsara", "dvyaha", "tryaha"]

def ageOrders (duration : String) (measured : Nat) (born : Nom) : List Members :=
  if duration ∈ durations ∧ measured = born.referent ∧ born.stem = "jāta" then
    [(duration, born.stem)]
  else []

-- coverage: 2.2.5 | age_order | Four temporal measures precede jāta exactly when they measure its referent.
theorem age_order (t : String) (m i : Nat) :
    ageOrders t m (basic "jāta" i) = [(t, "jāta")] ↔ t ∈ durations ∧ m = i := by
  simp [ageOrders, basic]

example : ageOrders "māsa" 1 (basic "jāta" 1) = [("māsa", "jāta")] ∧
    ageOrders "droṇa" 1 (basic "jāta" 1) = [] ∧
    ageOrders "māsa" 2 (basic "jāta" 1) = [] := by decide

inductive Host where
  | subanta (word : Nom)
  | finiteVerb (word : String)

/-- In this inventory the avyaya constructor represents a lexical
indeclinable. Derived ktvā forms have their own constructor. -/
def isKrt : Form → Bool
  | .simple | .avyaya => false
  | _ => true

def modify (particle : String) (related : Bool) : Host → List Members
  | .finiteVerb _ => []
  | .subanta h =>
    if related = true ∧ (particle = "nañ" ∨
      (particle = "īṣat" ∧ isKrt h.form = false ∧ h.sense = .qualityAdjective))
    then [(particle, h.stem)] else []

-- coverage: 2.2.6 | negative_modifier | Nañ precedes a related nominal of any represented derivation, excluding finite verbs here.
theorem negative_modifier (h : Nom) (b : Bool) (v : String) :
    modify "nañ" b (.subanta h) = (if b then [("nañ", h.stem)] else []) ∧
    modify "nañ" b (.finiteVerb v) = [] := by
  cases b <;> exact ⟨rfl, rfl⟩

-- coverage: 2.2.7 | degree_modifier | Īṣat requires a related non-kṛt quality adjective under the Nyāsa reading.
theorem degree_modifier (h : Nom) (b : Bool) :
    modify "īṣat" b (.subanta h) ≠ [] ↔
      b = true ∧ isKrt h.form = false ∧ h.sense = .qualityAdjective := by
  have ne : "īṣat" ≠ "nañ" := by decide
  simp [modify, ne]

/- The Nyāsa takes pīta as an underived quality word here. The final
test changes just the derivation to exhibit why that reading matters. -/
example :
    modify "īṣat" true (.subanta ⟨"piṅgala", 0, .simple, .qualityAdjective⟩) =
      [("īṣat", "piṅgala")] ∧
    modify "īṣat" true (.subanta (basic "gārgya" 0)) = [] ∧
    modify "īṣat" true (.subanta ⟨"pīta", 0, .simple, .qualityAdjective⟩) =
      [("īṣat", "pīta")] ∧
    modify "īṣat" true (.subanta ⟨"pīta", 0, .kta, .qualityAdjective⟩) = [] := by
  decide

end Panini.Batch.B022
