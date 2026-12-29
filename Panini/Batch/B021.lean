import Std

/-!
# Ordering co-predicated nominals in Aṣṭādhyāyī 2.1.50–69

The Kāśikāvṛtti at 2.1.49–50 explains sāmānādhikaraṇya and carries it
through the end of the pāda. The readings, sample lexemes, competing
orders and controls below follow its notes at the individual rules.
* https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/प्रथमः_पादः
* Numbering follows https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Inputs are analysed subantas in a semantically connected construction.
The caller supplies the sense, relevant morphology, and the index of
the entity each term predicates something of *in this construction*.
For a simile this includes predication by transfer. The physical objects
in the comparison need not coincide. Independent grounds of application
are presupposed. Spellings are lexical keys before compounding.

Each operation queries a local license for a tatpuruṣa. Success records
the ordered constituents and, for the numeral rules, the additional
designation dvigu. Failure means no result via that route in this sample.
The lexical lists are finite selections, especially for open gaṇas. The
model omits sandhi, case deletion, derivation after compounding, and
competition with rules outside the described routes.
-/

namespace Panini.Batch.B021

inductive Sense where
  | genus | individual | quality | other
  deriving DecidableEq, Repr

/-- The base shared by affirmative and negative kta forms, before nañ.
In this fragment a root and an ordered list of preverbs identify it. -/
structure Base where
  root : String
  preverbs : List String
  deriving DecidableEq, Repr

inductive Origin where
  | kta (base : Base) (negated : Bool)
  | cvi | yat | nyat | kyap | aniyar | tavya | tavyat | other
  deriving DecidableEq, Repr

structure Nominal where
  key : String
  locus : Nat
  sense : Sense := .other
  origin : Origin := .other
  deriving DecidableEq, Repr

def word (key : String) (locus : Nat) (sense : Sense := .other) : Nominal :=
  { key, locus, sense }

structure Analysis where
  first : Nominal
  last : Nominal
  dvigu : Bool := false
  deriving DecidableEq, Repr

/-- The shared reference check applies after determining the order. -/
def offer (eligible : Bool) (x y : Nominal) (dvigu : Bool := false) : Option Analysis :=
  if eligible && x.locus == y.locus then some ⟨x, y, dvigu⟩ else none

theorem offer_iff (b d : Bool) (x y : Nominal) (a : Analysis) :
    offer b x y d = some a ↔ b = true ∧ x.locus = y.locus ∧ ⟨x, y, d⟩ = a := by
  simp [offer, and_assoc]

theorem offer_exists (b d : Bool) (x y : Nominal) :
    (offer b x y d).isSome = true ↔ b = true ∧ x.locus = y.locus := by
  simp [offer]

theorem offer_marked (b d : Bool) (x y : Nominal) :
    (offer b x y d).map Analysis.dvigu = some true ↔
      b = true ∧ x.locus = y.locus ∧ d = true := by
  simp [offer, and_assoc]

/-! ## Direction and number

The three special environments of 2.1.51 are represented separately
from naming alone. The Kāśikā excludes direction in a collection, and
at 2.1.52 confines dvigu to numeral compounds made under 2.1.51.
-/

inductive Purpose where
  | ordinary | name | taddhita | beforeFurtherMember | aggregate
  deriving DecidableEq, Repr

def directions := ["pūrva", "apara", "uttara"]
def numerals := ["pañca", "sapta", "daśa"]

def directionNumber (p : Purpose) (m n : Nominal) : Option Analysis :=
  let num := numerals.contains m.key
  let both := num || directions.contains m.key
  match p with
  | .ordinary => none
  | .name => offer both m n
  | .taddhita | .beforeFurtherMember => offer both m n num
  | .aggregate => offer num m n true

-- coverage: 2.1.50 | name_iff | Direction or numeral first in naming alone, including the absence of dvigu.
theorem name_iff (m n : Nominal) (a : Analysis) :
    directionNumber .name m n = some a ↔
      (m.key ∈ numerals ∨ m.key ∈ directions) ∧
      m.locus = n.locus ∧ ⟨m, n, false⟩ = a := by
  simp [directionNumber, offer_iff]

-- coverage: 2.1.51 | extended_environments | Both classes in two environments, only numerals in aggregates.
theorem extended_environments (p : Purpose) (m n : Nominal)
    (hp : p ≠ .ordinary) (hn : p ≠ .name) :
    (directionNumber p m n).isSome = true ↔
      (m.key ∈ numerals ∨ (m.key ∈ directions ∧ p ≠ .aggregate)) ∧
      m.locus = n.locus := by
  cases p <;> simp_all [directionNumber, offer_exists]

-- coverage: 2.1.52 | dvigu_iff | Exact dvigu criterion across all five purposes in the model.
theorem dvigu_iff (p : Purpose) (m n : Nominal) :
    (directionNumber p m n).map Analysis.dvigu = some true ↔
      m.key ∈ numerals ∧ m.locus = n.locus ∧
        (p = .taddhita ∨ p = .beforeFurtherMember ∨ p = .aggregate) := by
  cases p <;> simp only [directionNumber, offer_marked] <;>
    by_cases h : m.key ∈ numerals <;> simp [h]

example :
    (directionNumber .name (word "sapta" 0) (word "ṛṣi" 0)).map Analysis.dvigu = some false ∧
    (directionNumber .taddhita (word "pañca" 1) (word "kapāla" 1)).map Analysis.dvigu = some true ∧
    directionNumber .ordinary (word "pañca" 1) (word "brāhmaṇa" 1) = none ∧
    directionNumber .aggregate (word "pūrva" 1) (word "śālā" 1) = none ∧
    directionNumber .name (word "sapta" 0) (word "ṛṣi" 1) = none := by decide

/-! ## Censure and simile

In 2.1.53 the relevant defect concerns the very capacity in which the
subject is described. Criticising a grammarian for theft is a control.
The two words of 2.1.54 reverse the usual order of these constituents.
-/

inductive Focus where
  | asDescribed | unrelated
  deriving DecidableEq, Repr

def ordinaryCensure := ["khasūci", "kitava", "durdurūṭa"]
def initialCensure := ["pāpa", "aṇaka"]

def censure (who term : Nominal) (f : Focus) : Option Analysis :=
  if initialCensure.contains term.key then offer (f == .asDescribed) term who
  else offer (f == .asDescribed && ordinaryCensure.contains term.key) who term

-- coverage: 2.1.53 | censured_first | Role-specific criticism with the censured party first outside the two exceptions.
theorem censured_first (who term : Nominal) (f : Focus) (a : Analysis)
    (h : term.key ∉ initialCensure) :
    censure who term f = some a ↔
      f = .asDescribed ∧ term.key ∈ ordinaryCensure ∧
      who.locus = term.locus ∧ ⟨who, term, false⟩ = a := by
  simp [censure, offer_iff, h, and_assoc]

-- coverage: 2.1.54 | censure_first | Pāpa and aṇaka precede the censured party for the same focus of censure.
theorem censure_first (who term : Nominal) (f : Focus) (a : Analysis)
    (h : term.key = "pāpa" ∨ term.key = "aṇaka") :
    censure who term f = some a ↔
      f = .asDescribed ∧ term.locus = who.locus ∧ ⟨term, who, false⟩ = a := by
  simp [censure, initialCensure, h, offer_iff]

example :
    (censure (word "vaiyākaraṇa" 0) (word "khasūci" 0) .asDescribed).map
      (fun a => a.first.key) = some "vaiyākaraṇa" ∧
    censure (word "vaiyākaraṇa" 0) (word "khasūci" 0) .unrelated = none ∧
    (censure (word "nāpita" 0) (word "pāpa" 0) .asDescribed).map
      (fun a => a.first.key) = some "pāpa" := by decide

def standards := ["vyāghra", "siṃha", "ṛṣabha", "kuñjara", "padma", "kamala"]

/-- An intended comparison. The two property lists describe the target
and standard independently. With an overt quality only the standard and
quality enter the compound. Otherwise the quality is recovered by overlap. -/
def simile (target standard : Nominal) (ofTarget ofStandard : List String) :
    Option Nominal → Option Analysis
  | some q => offer (ofTarget.contains q.key && ofStandard.contains q.key &&
        target.locus == q.locus) standard q
  | none => offer (standards.contains standard.key &&
        ofTarget.any (fun k => ofStandard.contains k)) target standard

-- coverage: 2.1.55 | explicit_comparison | An overt property must occur on both sides, yielding standard plus property.
theorem explicit_comparison (x s q : Nominal) (u v : List String) (a : Analysis) :
    simile x s u v (some q) = some a ↔
      q.key ∈ u ∧ q.key ∈ v ∧ x.locus = q.locus ∧ s.locus = q.locus ∧
      ⟨s, q, false⟩ = a := by
  simp [simile, offer_iff, and_assoc]

-- coverage: 2.1.56 | implicit_comparison | With no quality uttered, a shared property and sampled vyāghrādi standard yield target first.
theorem implicit_comparison (x s : Nominal) (u v : List String) (a : Analysis) :
    simile x s u v none = some a ↔
      s.key ∈ standards ∧ (∃ k, k ∈ u ∧ k ∈ v) ∧
      x.locus = s.locus ∧ ⟨x, s, false⟩ = a := by
  simp [simile, offer_iff, and_assoc]

/-- Between the two eligible readings the standard changes position. -/
theorem comparison_switch (x s q : Nominal) (u v : List String) (a b : Analysis)
    (h : simile x s u v none = some a) (k : simile x s u v (some q) = some b) :
    a.last = b.first ∧ a.first = x ∧ b.last = q := by
  rw [← ((implicit_comparison x s u v a).mp h).2.2.2,
      ← ((explicit_comparison x s q u v b).mp k).2.2.2.2]
  exact ⟨rfl, rfl, rfl⟩

example :
    (simile (word "devadattā" 1) (word "śastrī" 1) ["śyāmā"] ["śyāmā"]
        (some (word "śyāmā" 1))).map (fun a => a.first.key) = some "śastrī" ∧
    (simile (word "puruṣa" 1) (word "vyāghra" 1) ["śūra"] ["śūra"] none).map
        (fun a => a.first.key) = some "puruṣa" ∧
    simile (word "puruṣa" 1) (word "vyāghra" 1) ["śūra"] ["śyāma"] none = none := by
  decide

/-! ## Modification, change of state and opposition -/

/-- For the sampled readings of bahulam, independently record the
compound and the availability of the uncombined phrase. The pair of
negative answers is used outside this small table. -/
structure Choices where
  compound : Option Analysis
  phrase : Bool
  deriving DecidableEq, Repr

def fixedPairs := [("kṛṣṇa", "sarpa"), ("lohita", "śāli")]
def optionalPairs := [("nīla", "utpala")]
def freePairs := [("jāmadagnya", "rāma"), ("kārtavīrya", "arjuna")]

def adjective (m n : Nominal) : Choices :=
  let k := (m.key, n.key)
  let opt := optionalPairs.contains k
  ⟨offer (fixedPairs.contains k || opt) m n,
   (m.locus == n.locus) && (freePairs.contains k || opt)⟩

-- coverage: 2.1.57 | bahulam_alternatives | Joint availability of modifier-first compound and free phrase on three sampled usage patterns.
theorem bahulam_alternatives (m n : Nominal) :
    ((adjective m n).compound.isSome = true ↔
      ((m.key, n.key) ∈ fixedPairs ∨ (m.key, n.key) ∈ optionalPairs) ∧
      m.locus = n.locus) ∧
    ((adjective m n).phrase = true ↔ m.locus = n.locus ∧
      ((m.key, n.key) ∈ freePairs ∨ (m.key, n.key) ∈ optionalPairs)) := by
  simp [adjective, offer_exists]

example :
    adjective (word "kṛṣṇa" 1) (word "sarpa" 1) =
      ⟨some ⟨word "kṛṣṇa" 1, word "sarpa" 1, false⟩, false⟩ ∧
    adjective (word "nīla" 1) (word "utpala" 1) =
      ⟨some ⟨word "nīla" 1, word "utpala" 1, false⟩, true⟩ ∧
    adjective (word "jāmadagnya" 1) (word "rāma" 1) = ⟨none, true⟩ := by decide

def initialModifiers :=
  ["pūrva", "apara", "prathama", "carama", "jaghanya", "samāna", "madhya", "madhyama", "vīra"]

/-- Here pūrva and apara have the non-directional modifier reading. -/
def specialModifier (m n : Nominal) := offer (initialModifiers.contains m.key) m n

-- coverage: 2.1.58 | modifier_first | The nine modifiers in their modifying senses precede a co-predicated nominal.
theorem modifier_first (m n : Nominal) (a : Analysis) :
    specialModifier m n = some a ↔ m.key ∈ initialModifiers ∧
      m.locus = n.locus ∧ ⟨m, n, false⟩ = a := by
  simp [specialModifier, offer_iff]

example :
    let m := word "pūrva" 0
    let n := word "puruṣa" 0
    specialModifier m n = some ⟨m, n, false⟩ ∧ directionNumber .ordinary m n = none ∧
    specialModifier m (word "puruṣa" 1) = none := by decide

def states := ["śreṇi", "eka", "pūga", "rāśi", "paṇḍita", "kuśala"]
def effects := ["kṛta", "mita", "mata", "bhūta", "ukta"]

/-- The prior-state list is complete for the predicates under discussion.
At 2.1.59 the Kāśikā distinguishes a transition to a previously absent
state (cvi sense) from overt cvi derivation, which has a separate route. -/
def transition (state effect : Nominal) (before : List String) :=
  offer (states.contains state.key && effects.contains effect.key &&
    !before.contains state.key && state.origin != .cvi) state effect

-- coverage: 2.1.59 | transition_iff | Sample śreṇyādi and kṛtādi pairs with a new state and no overt cvi on the first member.
theorem transition_iff (x y : Nominal) (before : List String) (a : Analysis) :
    transition x y before = some a ↔
      x.key ∈ states ∧ y.key ∈ effects ∧ x.key ∉ before ∧ x.origin ≠ .cvi ∧
      x.locus = y.locus ∧ ⟨x, y, false⟩ = a := by
  simp [transition, offer_iff, and_assoc]

example :
    (transition (word "śreṇi" 1) (word "kṛta" 1) ["pūga"]).isSome = true ∧
    transition (word "śreṇi" 1) (word "kṛta" 1) ["śreṇi"] = none ∧
    transition { word "śreṇi" 1 with origin := .cvi } (word "kṛta" 1) [] = none := by
  decide

/-- Identity uses the analysed base. Surface differences due to the
negative prefix or augments do not enter this comparison. -/
def ktaOpposition (x y : Nominal) : Option Analysis :=
  match x.origin, y.origin with
  | .kta a false, .kta b true => offer (a == b) x y
  | _, _ => none

-- coverage: 2.1.60 | kta_iff | Exact common root and preverbs, with affirmative kta before its nañ counterpart.
theorem kta_iff (x y : Nominal) (a : Analysis) :
    ktaOpposition x y = some a ↔
      (∃ b, x.origin = .kta b false ∧ y.origin = .kta b true) ∧
      x.locus = y.locus ∧ ⟨x, y, false⟩ = a := by
  unfold ktaOpposition
  cases x.origin with
  | kta b neg =>
    cases neg <;> cases y.origin <;> simp [offer_iff]
    rename_i other flagged
    cases flagged <;> simp [offer_iff] <;> simp [eq_comm]
  | _ => simp

def participle (key root : String) (preverbs : List String) (neg : Bool) (i : Nat) : Nominal :=
  { key, locus := i, origin := .kta ⟨root, preverbs⟩ neg }

example :
    let pos := participle "kṛta" "kṛ" [] false 1
    let neg := participle "akṛta" "kṛ" [] true 1
    ktaOpposition pos neg = some ⟨pos, neg, false⟩ ∧
    ktaOpposition neg pos = none ∧
    ktaOpposition pos (participle "abhukta" "bhuj" [] true 1) = none ∧
    ktaOpposition pos (participle "asaṃskṛta" "kṛ" ["sam"] true 1) = none := by
  decide

/-! ## Two positions for praise and two uses of interrogatives -/

inductive Evaluation where
  | neutral | praise | reproach
  deriving DecidableEq, Repr

def initialHonor := ["sat", "mahat", "parama", "uttama", "utkṛṣṭa"]
def finalHonor := ["vṛndāraka", "nāga", "kuñjara"]

def honor (who epithet : Nominal) (e : Evaluation) : Option Analysis :=
  if initialHonor.contains epithet.key then offer (e == .praise) epithet who
  else offer (e == .praise && finalHonor.contains epithet.key) who epithet

-- coverage: 2.1.61 | initial_honor_iff | Sat and four others before the honoree in a laudatory reading.
theorem initial_honor_iff (x m : Nominal) (e : Evaluation) (a : Analysis)
    (h : m.key ∈ initialHonor) :
    honor x m e = some a ↔
      e = .praise ∧ m.locus = x.locus ∧ ⟨m, x, false⟩ = a := by
  simp [honor, offer_iff, h]

theorem honor_lists_disjoint (k : String) (h : k ∈ finalHonor) : k ∉ initialHonor := by
  simp [finalHonor] at h
  rcases h with rfl | rfl | rfl <;> decide

-- coverage: 2.1.62 | final_honor_iff | The honoree precedes vṛndāraka, nāga or kuñjara in laudatory use.
theorem final_honor_iff (x m : Nominal) (e : Evaluation) (a : Analysis)
    (h : m.key ∈ finalHonor) :
    honor x m e = some a ↔
      e = .praise ∧ x.locus = m.locus ∧ ⟨x, m, false⟩ = a := by
  simp [honor, offer_iff, honor_lists_disjoint _ h, h]

example :
    (honor (word "puruṣa" 1) (word "mahat" 1) .praise).map
        (fun a => a.first.key) = some "mahat" ∧
    (honor (word "go" 0) (word "nāga" 0) .praise).map
        (fun a => a.first.key) = some "go" ∧
    honor (word "suṣīma" 1) (word "nāga" 1) .neutral = none ∧
    honor (word "go" 1) (word "utkṛṣṭa" 1) .neutral = none := by decide

inductive Speech where
  | question | taunt
  deriving DecidableEq, Repr

/-- The queried category comes from the nominal's intended denotation.
Presuppose an appropriate set of alternatives for katara or katama. -/
def interrogative (q n : Nominal) : Speech → Option Analysis
  | .question => offer ((q.key == "katara" || q.key == "katama") &&
      n.sense == .genus) q n
  | .taunt => offer (q.key == "kim") q n

-- coverage: 2.1.63 | inquiry_iff | Katara or katama in a question about a kind, excluding individual names.
theorem inquiry_iff (q n : Nominal) (a : Analysis) :
    interrogative q n .question = some a ↔
      (q.key = "katara" ∨ q.key = "katama") ∧ n.sense = .genus ∧
      q.locus = n.locus ∧ ⟨q, n, false⟩ = a := by
  simp [interrogative, offer_iff, and_assoc]

-- coverage: 2.1.64 | taunt_iff | Kim first in a taunt with co-predication, contrasting an ordinary question.
theorem taunt_iff (q n : Nominal) (a : Analysis) :
    interrogative q n .taunt = some a ↔
      q.key = "kim" ∧ q.locus = n.locus ∧ ⟨q, n, false⟩ = a := by
  simp [interrogative, offer_iff]

example :
    (interrogative (word "katara" 0) (word "kaṭha" 0 .genus) .question).isSome = true ∧
    interrogative (word "katama" 0) (word "devadatta" 0 .individual) .question = none ∧
    (interrogative (word "kim" 0) (word "rājan" 0 .genus) .taunt).isSome = true ∧
    interrogative (word "kim" 0) (word "rājan" 0 .genus) .question = none := by decide

/-! ## Jāti, youth, gerundives and colour

For 2.1.65 we take neutral descriptions, including the explicitly
non-derogatory use of dhūrta. In 2.1.66 the Kāśikā singles out
conventional praise words, whose gender need not match that of the
class noun. This route does not impose a gender comparison.
-/

def potadi :=
  ["poṭā", "yuvati", "stoka", "katipaya", "gṛṣṭi", "dhenu", "vaśā", "vehat",
    "baṣkayaṇī", "pravaktṛ", "śrotriya", "adhyāpaka", "dhūrta"]
def conventionalPraise := ["prakāṇḍa", "matallikā", "macarcikā"]

def kindDescription (n m : Nominal) (e : Evaluation) :=
  let desc := match e with
    | .neutral => potadi.contains m.key
    | .praise => conventionalPraise.contains m.key
    | .reproach => false
  offer (n.sense == .genus && desc) n m

-- coverage: 2.1.65 | class_first | Neutral poṭādi descriptions follow a class noun, excluding names of individuals.
theorem class_first (n m : Nominal) (a : Analysis) :
    kindDescription n m .neutral = some a ↔
      n.sense = .genus ∧ m.key ∈ potadi ∧ n.locus = m.locus ∧ ⟨n, m, false⟩ = a := by
  simp [kindDescription, offer_iff, and_assoc]

-- coverage: 2.1.66 | class_praise | The same class restriction persists with three conventional terms of praise.
theorem class_praise (n m : Nominal) (a : Analysis) :
    kindDescription n m .praise = some a ↔
      n.sense = .genus ∧ m.key ∈ conventionalPraise ∧
      n.locus = m.locus ∧ ⟨n, m, false⟩ = a := by
  simp [kindDescription, offer_iff, and_assoc]

example :
    (kindDescription (word "kaṭha" 0 .genus) (word "pravaktṛ" 0) .neutral).isSome = true ∧
    kindDescription (word "devadatta" 0 .individual) (word "pravaktṛ" 0) .neutral = none ∧
    kindDescription (word "kaṭha" 0 .genus) (word "dhūrta" 0) .reproach = none ∧
    (kindDescription (word "go" 0 .genus) (word "matallikā" 0) .praise).isSome = true ∧
    kindDescription (word "kumārī" 0 .individual) (word "matallikā" 0) .praise = none := by
  decide

/-- Masculine and feminine analyses of the four age descriptions.
As elsewhere the first member is recorded before any stem adjustment. -/
def masculineAge := ["khalati", "palita", "valina", "jarat"]
def feminineAge := ["khalatī", "palitā", "valinā", "jaratī"]

def youth (x m : Nominal) :=
  offer ((x.key == "yuvan" && masculineAge.contains m.key) ||
         (x.key == "yuvati" && feminineAge.contains m.key)) x m

-- coverage: 2.1.67 | youth_iff | Yuvan and yuvati first with the matching gender forms of four age descriptions.
theorem youth_iff (x m : Nominal) (a : Analysis) :
    youth x m = some a ↔
      ((x.key = "yuvan" ∧ m.key ∈ masculineAge) ∨
       (x.key = "yuvati" ∧ m.key ∈ feminineAge)) ∧
      x.locus = m.locus ∧ ⟨x, m, false⟩ = a := by
  simp [youth, offer_iff]

example :
    (youth (word "yuvan" 1) (word "jarat" 1)).isSome = true ∧
    (youth (word "yuvati" 1) (word "jaratī" 1)).isSome = true ∧
    youth (word "yuvati" 1) (word "palita" 1) = none := by decide

/-- The six suffixes are taken from the kṛtya section at 3.1.95–132.
See https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
Only the lexical senses of tulya and sadṛśa denoting similarity are used. -/
def krtya : List Origin := [.tavya, .tavyat, .aniyar, .yat, .nyat, .kyap]

def nonClassModifier (m n : Nominal) :=
  offer ((krtya.contains m.origin || m.key == "tulya" || m.key == "sadṛśa") &&
    n.sense != .genus) m n

-- coverage: 2.1.68 | nonclass_iff | A kṛtya derivative or either of two words for similarity before a non-class nominal.
theorem nonclass_iff (m n : Nominal) (a : Analysis) :
    nonClassModifier m n = some a ↔
      (m.origin ∈ krtya ∨ m.key = "tulya" ∨ m.key = "sadṛśa") ∧
      n.sense ≠ .genus ∧ m.locus = n.locus ∧ ⟨m, n, false⟩ = a := by
  simp [nonClassModifier, offer_iff, and_assoc, or_assoc]

/-- Even with different modifiers, the same reading of n cannot
occupy the jāti slot of 2.1.65–66 and the ajāti slot of 2.1.68. -/
theorem class_exclusion (n m k : Nominal) (e : Evaluation) :
    ¬ ((kindDescription n m e).isSome = true ∧
       (nonClassModifier k n).isSome = true) := by
  by_cases h : n.sense = .genus
  · simp [nonClassModifier, offer_exists, h]
  · simp [kindDescription, offer_exists, h]

example :
    let water := { word "pānīya" 1 with origin := .aniyar }
    (nonClassModifier water (word "śīta" 1 .quality)).isSome = true ∧
    (nonClassModifier (word "tulya" 1) (word "śveta" 1 .quality)).isSome = true ∧
    nonClassModifier (word "tulya" 1) (word "go" 1 .genus) = none ∧
    nonClassModifier (word "pānīya" 1) (word "śīta" 1 .quality) = none := by decide

/-- At 2.1.69 a colour predicated of a part can describe the whole.
Supply directed part-to-whole edges. Only direct transfer to the locus
of the second term is considered. -/
def colours (x y : Nominal) (parts : List (Nat × Nat)) :=
  let first := if parts.contains (x.locus, y.locus) then { x with locus := y.locus } else x
  offer (x.sense == .quality && y.sense == .quality &&
    ["kṛṣṇa", "lohita"].contains x.key && ["sāraṅga", "śabala"].contains y.key) first y

-- coverage: 2.1.69 | colour_iff | Two hues and two patterns with direct co-predication or licensed part-to-whole transfer.
theorem colour_iff (x y : Nominal) (parts : List (Nat × Nat)) :
    (colours x y parts).isSome = true ↔
      x.sense = .quality ∧ y.sense = .quality ∧
      (x.key = "kṛṣṇa" ∨ x.key = "lohita") ∧
      (y.key = "sāraṅga" ∨ y.key = "śabala") ∧
      (x.locus = y.locus ∨ (x.locus, y.locus) ∈ parts) := by
  by_cases h : (x.locus, y.locus) ∈ parts <;>
    simp [colours, offer_exists, h, and_assoc]

example :
    let x := word "kṛṣṇa" 7 .quality
    let y := word "sāraṅga" 9 .quality
    colours x y [(7, 9)] = some ⟨{ x with locus := 9 }, y, false⟩ ∧
    colours x y [(9, 7)] = none ∧ colours x y [] = none ∧
    colours x (word "sāraṅga" 9 .individual) [(7, 9)] = none := by decide

end Panini.Batch.B021
