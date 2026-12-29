import Std

/-!
# Local choices of case and agreement, Aṣṭādhyāyī 2.3.60–73 and 2.4.1–6

The sūtra text is indexed by rows 521–540 of the pinned inventory
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt .
The functions start after lexical analysis and identification of relations.
They predict case categories or agreement, without inflecting stems. A list
contains the local alternatives. An empty list or `none` makes no prescription
in this fragment. Failure here says nothing about other senses or rules.
-/

namespace Panini.Batch.B027

inductive Vibhakti where
  | acc | instr | dat | gen
  deriving DecidableEq, Repr

/-- One fixed choice, with a possible second choice. -/
def choices (base extra : Vibhakti) (enabled : Bool) : List Vibhakti :=
  base :: if enabled then [extra] else []

theorem choice_criterion (base extra c : Vibhakti) (enabled : Bool) :
    c ∈ choices base extra enabled ↔ c = base ∨ enabled = true ∧ c = extra := by
  cases enabled <;> simp [choices]

/-! ## 2.3.60–64

Kāśikāvṛtti on these sūtras, especially the contrasts for the unprefixed
gambling sense of div, the two second-person singular commands, and the
explicit expression of repetition. For 2.3.61 we also use the Mahābhāṣya's
aprasthita proviso. For bahulam we model the attested pairs of alternatives
in two specific frames only. There is no general freely optional Vedic rule.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.59.htm
* https://avg-sanskrit.org/sutras/2-3-60.html
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.61.htm
* https://sanskritvidya.com/hi/panini/2/3/61
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.62.htm
* https://avg-sanskrit.org/sutras/2-3-63.html
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.64.htm
-/

inductive Register where
  | ordinary | brahmana | mantra
  deriving DecidableEq

inductive PredicateForm where
  | presya | anubruhi | presyati
  deriving DecidableEq

inductive Offering where
  | awaitingPresentation | presented | nonOffering
  deriving DecidableEq

inductive Recipient where
  | deity | human
  deriving DecidableEq

/-- The Kāśikā's two pairs of variants and two dative controls.
Each name in the list identifies the thing allocated. The case being
assigned is that of its recipient. -/
inductive Allocation where
  | purusamrga | godhaGroup | krsna | hasti
  deriving DecidableEq

/-- The first frame compares ordinary language and Brāhmaṇa usage. The
comparison with prefixed div uses 2.3.59 and its Vedic restriction as
discussed under 2.3.60. -/
inductive Use where
  | stakeOfDiv (prefixed : Bool)
  | sentObject (verb : PredicateForm) (what : Offering) (toWhom : Recipient)
  | allocatedTo (item : Allocation)
  | gheeAsInstrument (withYaj : Bool)

def contextualCases (reg : Register) : Use → List Vibhakti
  | .stakeOfDiv prefixed =>
    match reg with
    | .ordinary => choices .gen .acc prefixed
    | .brahmana => [.acc]
    | .mantra => []
  | .sentObject verb what toWhom =>
    if verb ∈ [PredicateForm.presya, .anubruhi] ∧
       what = .awaitingPresentation ∧ toWhom = .deity then [.gen] else [.acc]
  | .allocatedTo item =>
    choices .dat .gen (reg != .ordinary && [Allocation.purusamrga, .godhaGroup].contains item)
  | .gheeAsInstrument withYaj => choices .instr .gen (withYaj && reg != .ordinary)

-- coverage: 2.3.60 | gambling_stake | Brāhmaṇa accusative for unprefixed div in the gambling frame, against the ordinary genitive.
theorem gambling_stake (r : Register) (p : Bool) :
    (.acc ∈ contextualCases r (.stakeOfDiv p) ↔
      r = .brahmana ∨ r = .ordinary ∧ p = true) ∧
    (.gen ∈ contextualCases r (.stakeOfDiv p) ↔ r = .ordinary) := by
  cases r <;> cases p <;> decide

-- coverage: 2.3.61 | oblation_object | Genitive of an unpresented oblation with preṣya or anubrūhi and a deity recipient, including the prasthita exclusion.
theorem oblation_object (r : Register) (v : PredicateForm) (o : Offering) (d : Recipient) :
    contextualCases r (.sentObject v o d) = [.gen] ↔
      (v = .presya ∨ v = .anubruhi) ∧ o = .awaitingPresentation ∧ d = .deity := by
  simp [contextualCases]

theorem presented_keeps_accusative (r : Register) :
    contextualCases r (.sentObject .presya .presented .deity) = [.acc] := by
  rfl

-- coverage: 2.3.62 | allocation_variants | Vedic genitive beside dative for candramas and vanaspati, excluding the Kāśikā's rātri and himavat controls.
theorem allocation_variants (r : Register) (item : Allocation) (c : Vibhakti) :
    c ∈ contextualCases r (.allocatedTo item) ↔
      c = .dat ∨ (r = .brahmana ∨ r = .mantra) ∧
        (item = .purusamrga ∨ item = .godhaGroup) ∧ c = .gen := by
  cases r <;> cases item <;> simp [contextualCases, choice_criterion]

-- coverage: 2.3.63 | ghee_instrument | Vedic instrumental and genitive for ghṛta with yaj, preserving the ordinary instrumental outside the trigger.
theorem ghee_instrument (r : Register) (yaj : Bool) (c : Vibhakti) :
    c ∈ contextualCases r (.gheeAsInstrument yaj) ↔
      c = .instr ∨ (yaj = true ∧ (r = .brahmana ∨ r = .mantra)) ∧ c = .gen := by
  cases r <;> cases yaj <;> simp [contextualCases, choice_criterion]

inductive Locus where
  | time | place | duration
  deriving DecidableEq

/-- A pre-sandhi frequency adverb, if overt, is supplied separately from
the temporal relation. An inferred repetition has no such token. -/
def frequencyCase (token : Option String) (l : Locus) (residual : Bool) : List Vibhakti :=
  if token ∈ [some "dvis", some "tris", some "pañcakṛtvas"] ∧
     l = .time ∧ residual = true then [.gen] else []

-- coverage: 2.3.64 | explicit_frequency | Genitive of a temporal locus under śeṣa for three overt repetition adverbs, excluding duration and implicit counts.
theorem explicit_frequency (t : Option String) (l : Locus) (s : Bool) :
    .gen ∈ frequencyCase t l s ↔
      (t = some "dvis" ∨ t = some "tris" ∨ t = some "pañcakṛtvas") ∧
        l = .time ∧ s = true := by
  simp [frequencyCase]

theorem frequency_boundaries (l : Locus) (t : Option String) :
    frequencyCase none l true = [] ∧ frequencyCase t l false = [] ∧
    frequencyCase (some "dvis") .duration true = [] ∧
    frequencyCase (some "dvis") .time true = [.gen] := by
  simp [frequencyCase]

/-! ## 2.3.65–71

The Kāśikāvṛtti and Nyāsa distinguish a single governing word from two
different action nouns in 2.3.66. The examples of 2.3.67–68 are exceptions
to the niṣṭhā prohibition. The scope of 2.3.70 comes from the derivation
of the suffix, even if a general formation happens to refer to future time.

* https://sanskritdocuments.org/~sanskrit/learning_tools/sarvanisutrani/2.3.65.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/sarvanisutrani/2.3.66.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/sarvanisutrani/2.3.67.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/sarvanisutrani/2.3.68.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/sarvanisutrani/2.3.69.htm
* https://sanskritvidya.com/panini/2/3/70
* https://sanskritdocuments.org/~sanskrit/learning_tools/sarvanisutrani/2.3.71.htm

Each governor has at most one agent and one object in this fragment.
We consider ordinary action nouns such as bhojana, excluding the special
feminine suffixes discussed under 2.3.66. For kta use the patient reading
of kṛta, the present patient reading of mata and its peers, and intransitive
place nouns such as āsita. For 2.3.69 use representative formations only,
including u as in bubhukṣu and uka as in āgamuka, excluding the dviṣ
and kāmuka exceptions. The agent of ktvā is controlled by the main
predicate. For kṛtya use passive tavya and the agent
reading of geya. Ditransitives and general śeṣa constructions are outside
the model. In particular a blocked genitive refers to the kāraka reading.
-/

inductive Role where
  | agent | object | instrument
  deriving DecidableEq

inductive KtaReading where
  | pastPatient | presentPatient | intransitivePlace
  deriving DecidableEq

inductive InSource where
  | future | debt | necessity
  deriving DecidableEq

inductive Head where
  | action | trc | satr | sanac | u | uka | ktva | ktavatu | khal | trn
  | kta (reading : KtaReading)
  | aka (futureDomain : Bool)
  | inSuffix (source : InSource)
  | tavya | geya
  deriving DecidableEq

/-- Compute the participant slots that can still take dependent marking.
Thus the kṛt agent noun sraṣṭṛ has no further agent slot, but does have
an object slot. An intransitive locus noun has no object. -/
def openRole (h : Head) : Role → Bool
  | .instrument => true
  | .agent =>
    match h with
    | .action | .khal | .kta _ | .tavya => true
    | _ => false
  | .object =>
    match h with
    | .khal | .kta _ | .tavya => false
    | _ => true

/-- A potential genitive after the prohibitions, before considering the
other dependents of this governor. -/
def candidate (h : Head) (role : Role) : Bool :=
  openRole h role && role != .instrument &&
    match h with
    | .satr | .sanac | .u | .uka | .ktva | .ktavatu | .khal | .trn => false
    | .kta reading => reading != .pastPatient
    | .aka futureDomain => !futureDomain
    | .inSuffix source => source == .necessity
    | _ => true

/-- Each link names its governor token, independently of word order. -/
structure Link where
  governor : Nat
  role : Role
  deriving DecidableEq

def competingObject (h : Head) (j : Nat) (links : List Link) : Bool :=
  candidate h .object && links.contains ⟨j, .object⟩

/-- Mark the queried link relative to its siblings. An already expressed
role receives no new kāraka case. Instrumental and accusative are the
ordinary fallbacks of 2.3.18 and 2.3.2 in the frames considered. -/
def markKrt (h : Head) (q : Link) (siblings : List Link) : List Vibhakti :=
  if !openRole h q.role then []
  else
    match q.role with
    | .instrument => [.instr]
    | .object => if candidate h .object then [.gen] else [.acc]
    | .agent =>
      if !candidate h .agent || competingObject h q.governor siblings then [.instr]
      else choices .gen .instr (h == .tavya)

-- coverage: 2.3.65 | krt_dependents | Isolated action-noun agent and object get genitive, with agent-noun and instrument controls.
theorem krt_dependents (i : Nat) (links : List Link) :
    markKrt .action ⟨i, .agent⟩ [] = [.gen] ∧
    markKrt .action ⟨i, .object⟩ links = [.gen] ∧
    markKrt .trc ⟨i, .object⟩ links = [.gen] ∧
    markKrt .trc ⟨i, .agent⟩ links = [] ∧
    markKrt .trc ⟨i, .instrument⟩ links = [.instr] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 2.3.66 | local_competition | Among dependents of ordinary action nouns, only an object of the same token displaces the agent genitive.
theorem local_competition (i : Nat) (links : List Link) :
    (markKrt .action ⟨i, .agent⟩ links = [.instr] ↔
      (⟨i, .object⟩ : Link) ∈ links) ∧
    markKrt .action ⟨i, .object⟩ (⟨i, .agent⟩ :: links) = [.gen] := by
  simp [markKrt, candidate, openRole, competingObject, choices]

theorem unrelated_object (i j : Nat) (different : i ≠ j) :
    markKrt .action ⟨i, .agent⟩ [⟨j, .object⟩] = [.gen] := by
  simp [markKrt, candidate, openRole, competingObject, choices, different]

theorem agent_genitive_if_unopposed (i : Nat) (links : List Link) :
    markKrt .action ⟨i, .agent⟩ links = [.gen] ↔
      (⟨i, .object⟩ : Link) ∉ links := by
  simp [markKrt, candidate, openRole, competingObject, choices]

/-- The local restriction is compatible with every subsequent exception
in this fragment. No single head can put both dependents in the genitive. -/
theorem no_double_genitive (h : Head) (i : Nat) (links : List Link) :
    .gen ∈ markKrt h ⟨i, .object⟩ (⟨i, .agent⟩ :: links) →
    .gen ∉ markKrt h ⟨i, .agent⟩ (⟨i, .object⟩ :: links) := by
  cases ho : openRole h .object <;> cases ha : openRole h .agent <;>
    cases hc : candidate h .object <;> simp [markKrt, competingObject, ho, ha, hc]

-- coverage: 2.3.67 | present_kta | The agent of present patient kta gets genitive where ordinary past patient kta has instrumental.
theorem present_kta (i : Nat) (links : List Link) :
    markKrt (.kta .presentPatient) ⟨i, .agent⟩ links = [.gen] ∧
    markKrt (.kta .presentPatient) ⟨i, .object⟩ links = [] ∧
    markKrt (.kta .pastPatient) ⟨i, .agent⟩ links = [.instr] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 2.3.68 | locus_kta | Intransitive locus kta restores genitive for its agent and leaves the instrument alone.
theorem locus_kta (i : Nat) (links : List Link) (r : Role) :
    .gen ∈ markKrt (.kta .intransitivePlace) ⟨i, r⟩ links ↔ r = .agent := by
  cases r <;> simp [markKrt, openRole, candidate, competingObject, choices]

/-- Representative excluded derivations. In particular tṛn and tṛc
are distinct despite their similar surface forms. -/
def excludedHeads : List Head :=
  [.satr, .sanac, .u, .uka, .ktva, .ktavatu, .khal, .trn, .kta .pastPatient]

-- coverage: 2.3.69 | blocked_genitive | Nine representative heads bar kāraka genitive, including ordinary niṣṭhā but excluding its two restorations.
theorem blocked_genitive (i : Nat) (links : List Link) (r : Role)
    (h : Head) (hh : h ∈ excludedHeads) :
    .gen ∉ markKrt h ⟨i, r⟩ links := by
  simp [excludedHeads] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases r <;> simp [markKrt, openRole, candidate]

theorem two_agent_suffixes (i : Nat) (links : List Link) :
    markKrt .trc ⟨i, .object⟩ links = [.gen] ∧
    markKrt .trn ⟨i, .object⟩ links = [.acc] := by
  exact ⟨rfl, rfl⟩

-- coverage: 2.3.70 | future_and_debt | Accusative objects for future-domain aka and for in of futurity or debt, contrasted with ordinary aka and necessity in.
theorem future_and_debt (i : Nat) (links : List Link) (f : Bool) (s : InSource) :
    (markKrt (.aka f) ⟨i, .object⟩ links = [.acc] ↔ f = true) ∧
    (markKrt (.inSuffix s) ⟨i, .object⟩ links = [.acc] ↔ s = .future ∨ s = .debt) ∧
    markKrt (.aka false) ⟨i, .object⟩ links = [.gen] ∧
    markKrt (.inSuffix .necessity) ⟨i, .object⟩ links = [.gen] := by
  cases f <;> cases s <;> simp [markKrt, openRole, candidate]

-- coverage: 2.3.71 | krtya_variation | Passive tavya permits both genitive and instrumental agent, while agentive geya has only genitive for its object.
theorem krtya_variation (i : Nat) (links : List Link) (c : Vibhakti) :
    (c ∈ markKrt .tavya ⟨i, .agent⟩ links ↔ c = .gen ∨ c = .instr) ∧
    (c ∈ markKrt .geya ⟨i, .object⟩ links ↔ c = .gen) ∧
    markKrt .tavya ⟨i, .object⟩ links = [] := by
  simp [markKrt, openRole, candidate, competingObject, choices]

/-! ## 2.3.72–73

See the Kāśikāvṛtti at
https://sanskritdocuments.org/~sanskrit/learning_tools/sarvanisutrani/2.3.72.htm
and https://sanskritdocuments.org/~sanskrit/learning_tools/sarvanisutrani/2.3.73.htm .
The input is a śeṣa relation. Only the sample similarity words and seven
literal blessing stems are recognized, without their full synonym sets.
The shared option in 2.3.73 does not carry forward the instrumental.
-/

def comparisons := ["tulya", "sadṛśa", "tulā", "upamā"]
def comparisonExceptions := ["tulā", "upamā"]
def blessingStems := ["āyuṣya", "madra", "bhadra", "kuśala", "sukha", "artha", "hita"]

def residualCases (w : String) (wish : Bool) : List Vibhakti :=
  let compare := comparisons.contains w && !comparisonExceptions.contains w
  choices .gen .instr compare ++ if wish && blessingStems.contains w then [.dat] else []

-- coverage: 2.3.72 | similarity_options | Genitive retained and instrumental available for tulya and sadṛśa only among four similarity expressions.
theorem similarity_options (w : String) (wish : Bool) :
    .gen ∈ residualCases w wish ∧
    (.instr ∈ residualCases w wish ↔ w = "tulya" ∨ w = "sadṛśa") := by
  by_cases h : w ∈ comparisons
  · simp [comparisons] at h
    rcases h with rfl | rfl | rfl | rfl <;> cases wish <;> decide
  · have ht : w ≠ "tulya" := fun e => h (e ▸ by decide)
    have hs : w ≠ "sadṛśa" := fun e => h (e ▸ by decide)
    simp [residualCases, h, choice_criterion, ht, hs]

-- coverage: 2.3.73 | blessing_options | Optional dative beside genitive for the seven named stems in a blessing, with no instrumental carryover.
theorem blessing_options (w : String) (hw : w ∈ blessingStems) (wish : Bool) :
    residualCases w wish = choices .gen .dat wish := by
  simp [blessingStems] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases wish <;> decide

theorem dative_criterion (w : String) (wish : Bool) :
    .dat ∈ residualCases w wish ↔ wish = true ∧ w ∈ blessingStems := by
  simp [residualCases, choice_criterion]

/-! ## 2.4.1–6

The Kāśikāvṛtti on 2.4.1 distinguishes inner plurality from the single
unit used for agreement. The reading of 2.4.3 includes the vārttika on
the aorist of sthā or iṇ. The Yajurveda examples are read in their stated
genders. In 2.4.6 we use the distinction between substance kinds and
particulars. See the examples and exclusions in Siddhāntakaumudī 906–910.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.1.htm
* https://avg-sanskrit.org/sutras/2-4-1.html
* https://sanskritdocuments.org/~sanskrit/learning_tools/sarvanisutrani/2.4.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.5.htm
* https://www.premabase.com/siddhanta-kaumudi/p20/textbook/index.html

The domain consists of collective dvigus, a taddhita control and already
formed binary dvandvas. The fragment addresses the one-unit reading only, prior to
subsequent rules including 2.4.12 and 2.4.14. It makes no gender prediction.
The lexical entries refer to the specific uses in the commentaries.
In particular rājasūya and vājapeya here are their neuter uses.
-/

inductive Family where
  | body | ensemble | army
  deriving DecidableEq

inductive Canon where
  | yajur | sama
  deriving DecidableEq

inductive Gender where
  | masculine | neuter
  deriving DecidableEq

inductive Study where
  | pada | krama | vrtti | yajna | grammar
  deriving DecidableEq

inductive Denotation where
  | inanimateSubstance | animateSubstance | quality | action
  deriving DecidableEq

inductive Member where
  | part (ofWhat : Family)
  | school
  | rite (canon : Canon) (gender : Gender)
  | student (text : Study)
  | classTerm (denotes : Denotation)
  | unknown
  deriving DecidableEq

def lexicalEntry : String → Member
  | "pāṇi" | "pāda" => .part .body
  | "mārdaṅgika" | "pāṇavika" => .part .ensemble
  | "rathika" | "aśvāroha" => .part .army
  | "kaṭha" | "kālāpa" | "kauthuma" => .school
  | "arka" | "aśvamedha" => .rite .yajur .masculine
  | "rājasūya" | "vājapeya" => .rite .yajur .neuter
  | "iṣu" | "vajra" => .rite .sama .masculine
  | "padaka" => .student .pada
  | "kramaka" => .student .krama
  | "vārtika" => .student .vrtti
  | "yājñika" => .student .yajna
  | "vaiyākaraṇa" => .student .grammar
  | "badara" | "āmalaka" => .classTerm .inanimateSubstance
  | "viś" | "śūdra" => .classTerm .animateSubstance
  | "rūpa" | "rasa" => .classTerm .quality
  | "gamana" | "ākuñcana" => .classTerm .action
  | _ => .unknown

structure Context where
  alreadyKnown : Bool := false
  aorist : Bool := false
  predicate : String := ""
  kinds : Bool := false

/-- Encode the two attested links by adjacency in a three-item sample.
The ritual and grammar designations in the counterexample are outside it.
This does not posit a universal curriculum or prescribe word order. -/
def studyRank : Study → Option Nat
  | .pada => some 0
  | .krama => some 1
  | .vrtti => some 2
  | .yajna | .grammar => none

def adjacentStudy (a b : Study) : Bool :=
  match studyRank a, studyRank b with
  | some m, some n => m + 1 == n || n + 1 == m
  | _, _ => false

def pairAsOne (ctx : Context) : Member → Member → Bool
  | .part x, .part y => x == y
  | .school, .school =>
    ctx.alreadyKnown && ctx.aorist && ["sthā", "iṇ"].contains ctx.predicate
  | .rite x g, .rite y h =>
    x == .yajur && y == .yajur && g != .neuter && h != .neuter
  | .student a, .student b => adjacentStudy a b
  | .classTerm a, .classTerm b =>
    ctx.kinds && a == .inanimateSubstance && b == .inanimateSubstance
  | _, _ => false

inductive Compound where
  | dvigu (cardinal : Nat)
  | taddhitaDvigu (cardinal : Nat)
  | dvandva (first second : Member)

def pair (a b : String) : Compound := .dvandva (lexicalEntry a) (lexicalEntry b)

inductive Number where
  | singular | dual | plural
  deriving DecidableEq

/-- The cardinal of a dvigu counts its constituents. The two constituents
of a dvandva are the two coordinated terms. We deliberately distinguish
both from the number of occurrences of the resulting group. -/
def groupSize (ctx : Context) : Compound → Option Nat
  | .dvigu n => if 2 ≤ n then some n else none
  | .taddhitaDvigu _ => none
  | .dvandva a b => if pairAsOne ctx a b then some 2 else none

def numberOf : Nat → Option Number
  | 0 => none
  | 1 => some .singular
  | 2 => some .dual
  | _ + 3 => some .plural

/-- Interpret a positive total in whole groups of the given size.
Non-integral grouping leaves agreement unspecified. -/
def agreement (ctx : Context) (c : Compound) (total : Nat) : Option Number := do
  let n ← groupSize ctx c
  if total % n == 0 then numberOf (total / n) else none

-- coverage: 2.4.1 | collective_count | For collective dvigus of size at least two, agreement counts whole groups independently of the inner cardinal.
theorem collective_count (ctx : Context) (n copies : Nat) (hn : 2 ≤ n) :
    agreement ctx (.dvigu n) (copies * n) = numberOf copies := by
  have hn' : 0 < n := by omega
  simp [agreement, groupSize, hn, Nat.mul_div_cancel _ hn']

theorem collective_contrast (ctx : Context) (n : Nat) (hn : 2 ≤ n) :
    agreement ctx (.dvigu n) n = some .singular ∧
    agreement ctx (.taddhitaDvigu n) n = none := by
  have h := collective_count ctx n 1 hn
  rw [Nat.one_mul] at h
  exact ⟨h, rfl⟩

theorem fivefold_groups (ctx : Context) :
    agreement ctx (.dvigu 5) 5 = some .singular ∧
    agreement ctx (.dvigu 5) 10 = some .dual ∧
    agreement ctx (.dvigu 5) 15 = some .plural ∧
    agreement ctx (.dvigu 5) 6 = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem pair_criterion (ctx : Context) (a b : Member) :
    agreement ctx (.dvandva a b) 2 = some .singular ↔ pairAsOne ctx a b = true := by
  cases h : pairAsOne ctx a b <;> simp [agreement, groupSize, h, numberOf]

-- coverage: 2.4.2 | parts_by_family | Two parts receive unit agreement exactly within a common body, ensemble or army category.
theorem parts_by_family (ctx : Context) (x y : Family) :
    agreement ctx (.dvandva (.part x) (.part y)) 2 = some .singular ↔ x = y := by
  rw [pair_criterion]
  simp [pairAsOne]

theorem parts_examples (ctx : Context) :
    agreement ctx (pair "pāṇi" "pāda") 2 = some .singular ∧
    agreement ctx (pair "mārdaṅgika" "pāṇavika") 2 = some .singular ∧
    agreement ctx (pair "rathika" "aśvāroha") 2 = some .singular ∧
    agreement ctx (pair "pāṇi" "rathika") 2 = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 2.4.3 | school_restatement | In the Kaṭha and Kālāpa example, restatement and aorist of sthā or iṇ jointly control unit agreement.
theorem school_restatement (ctx : Context) :
    agreement ctx (pair "kaṭha" "kālāpa") 2 = some .singular ↔
      ctx.alreadyKnown = true ∧ ctx.aorist = true ∧
        (ctx.predicate = "sthā" ∨ ctx.predicate = "iṇ") := by
  change agreement ctx (.dvandva .school .school) 2 = some .singular ↔ _
  rw [pair_criterion]
  simp [pairAsOne, and_assoc]

-- coverage: 2.4.4 | sacrifice_pair | A binary kratu pair requires two Yajurveda designations and excludes either neuter use.
theorem sacrifice_pair (ctx : Context) (v w : Canon) (g h : Gender) :
    agreement ctx (.dvandva (.rite v g) (.rite w h)) 2 = some .singular ↔
      v = .yajur ∧ w = .yajur ∧ g ≠ .neuter ∧ h ≠ .neuter := by
  rw [pair_criterion]
  simp [pairAsOne, and_assoc]

theorem sacrifice_examples (ctx : Context) :
    agreement ctx (pair "arka" "aśvamedha") 2 = some .singular ∧
    agreement ctx (pair "iṣu" "vajra") 2 = none ∧
    agreement ctx (pair "rājasūya" "vājapeya") 2 = none := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 2.4.5 | adjacent_students | Student pairs linked through krama in a five-name sample, excluding the Kāśikā's ritual and grammar pair.
theorem adjacent_students (ctx : Context) (a b : Study) :
    (agreement ctx (.dvandva (.student a) (.student b)) 2 = some .singular ↔
      (a = .krama ∧ (b = .pada ∨ b = .vrtti)) ∨
      (b = .krama ∧ (a = .pada ∨ a = .vrtti))) ∧
    agreement ctx (.dvandva (.student a) (.classTerm .inanimateSubstance)) 2 = none := by
  refine ⟨?_, rfl⟩
  rw [pair_criterion]
  cases a <;> cases b <;> simp [pairAsOne, adjacentStudy, studyRank]

theorem student_examples (ctx : Context) :
    agreement ctx (pair "padaka" "kramaka") 2 = some .singular ∧
    agreement ctx (pair "kramaka" "vārtika") 2 = some .singular ∧
    agreement ctx (pair "yājñika" "vaiyākaraṇa") 2 = none := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 2.4.6 | substance_kinds | Unit agreement requires both terms to denote inanimate substances with a kind reading.
theorem substance_kinds (ctx : Context) (a b : Denotation) :
    agreement ctx (.dvandva (.classTerm a) (.classTerm b)) 2 = some .singular ↔
      ctx.kinds = true ∧ a = .inanimateSubstance ∧ b = .inanimateSubstance := by
  rw [pair_criterion]
  simp [pairAsOne, and_assoc]

theorem fruit_and_controls :
    agreement { kinds := true } (pair "badara" "āmalaka") 2 = some .singular ∧
    agreement { kinds := false } (pair "badara" "āmalaka") 2 = none ∧
    agreement { kinds := true } (pair "viś" "śūdra") 2 = none ∧
    agreement { kinds := true } (pair "rūpa" "rasa") 2 = none ∧
    agreement { kinds := true } (pair "gamana" "ākuñcana") 2 = none := by
  decide

end Panini.Batch.B027
