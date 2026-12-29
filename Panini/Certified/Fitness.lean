import Panini.RuleExact
import Panini.Batch.B092
import Panini.Batch.B093
import Panini.Batch.B094
import Panini.Batch.B095

/-!
# Conventional designations, fitness and Vedic taddhitas

The source case is that of the first supporting expression in the
analysed paraphrase, before suffixation. The derivation branch of
4.1.82 is under consideration. General grants are queried before
lexical exceptions unless the individual reading specifies otherwise.
Negative results concern only the local operation under test.

Following Bālamanoramā at 4.4.89, saṃjñā here means an established
designation (rūḍhi) through the end of the pāda. The analyst supplies
the distinction between conventional designation and new description.
Specific restrictions on the denoted thing are checked separately.
From 4.4.110 the register must also be Vedic. We use normalized IAST
lexical keys, preserving the technical affix even where later spelling
coincides. The keys refer to the lexical entries in context. The analyst supplies compound
membership and case independently of spelling.

Numbering follows tools/sutras.tsv. We use the Kāśikā, Puṣpā edition,
and the commentaries under the corresponding *text* on Sanskrit Documents,
where some headings differ by one. Scope references include the
following passages.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.89.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.110.htm
-/

namespace Panini.Certified.Fitness
open Batch
open B092 (Case)
open B093 (Register)

structure Query (X Y : Type) where
  input : X
  result : Y

variable {X Y : Type}

def run [DecidableEq Y] (build : X → List Y) (q : Query X Y) :=
  (build q.input).contains q.result

theorem run_iff [DecidableEq Y] (build : X → List Y) (q : Query X Y) :
    run build q ↔ q.result ∈ build q.input := by simp [run]

def give (b : Bool) (ys : List Y) := if b then ys else []

theorem give_iff (b : Bool) (ys : List Y) (y : Y) :
    y ∈ give b ys ↔ b ∧ y ∈ ys := by cases b <;> simp [give]

inductive Use where
  | designation | description
  deriving DecidableEq

structure Base where
  word : String
  role : Case
  use : Use := .designation
  register : Register := .ordinary
  lastMember : Option String := none

def nameAt (c : Case) (x : Base) := x.use == .designation && x.role == c
def Named (c : Case) (x : Base) : Prop := x.use = .designation ∧ x.role = c

def vedicAt (c : Case) (x : Base) := x.register == .vedic && nameAt c x
def Vedic (c : Case) (x : Base) : Prop := x.register = .vedic ∧ Named c x

theorem named_iff (c : Case) (x : Base) : nameAt c x ↔ Named c x := by simp [nameAt,Named]
theorem vedic_iff (c : Case) (x : Base) : vedicAt c x ↔ Vedic c x := by
  simp [vedicAt,Vedic,named_iff]

def term (w : String) (c : Case) : Base := {word := w,role := c}
def hymn (w : String) (c : Case) : Base := {term w c with register := .vedic}

/-!
## Relations before the naming condition

The first two suffixes modify the acquirer of food and the person
subject to another's will. The next two depend on what is possible.
A footprint can be seen by its impression on the locus. The crop
can be gathered only by uprooting. These are modal readings.
-/

inductive Activity where
  | acquires
  | obeys (agent master : Nat)
  | imprint (canLeave canSee : Bool)
  | gather (byRoots withoutRoots : Bool)
  | other
  deriving DecidableEq

structure Situation where
  base : Base
  mode : Activity
  target : Case := .citation

abbrev Early := Query Situation B092.Suffix

def prior (w : String) (c : Case) (p : Situation → Bool) (a : B092.Suffix) (x : Situation) :=
  give (x.base.word == w && x.base.role == c && p x) [a]

theorem prior_iff (w : String) (c : Case) (p : Situation → Bool) (a : B092.Suffix) (q : Early) :
    run (prior w c p a) q ↔ q.input.base.word = w ∧ q.input.base.role = c ∧
      p q.input ∧ q.result = a := by
  simp [run_iff,prior,give_iff,and_assoc]

def food := prior "anna" .acc (fun x => x.mode == .acquires) .Na

def foodSpec (q : Early) : Prop :=
  q.input.base.word = "anna" ∧ q.input.base.role = .acc ∧
    q.input.mode = .acquires ∧ q.result = .Na

-- coverage: 4.4.85 | exactFood | Give ṇa on accusative anna to denote its acquirer.
-- reading: 4.4.85 | exactFood | Kāśikā carrying labdhā and the accusative from 4.4.84 | Lexical identity, source case and acquisition relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactFood : RuleExact "4.4.85" (run food) foodSpec := by
  refine ⟨?_,⟨⟨{base := term "anna" .acc,mode := .acquires},.Na⟩,by decide⟩,
    ⟨⟨{base := term "anna" .gen,mode := .acquires},.Na⟩,by decide⟩⟩
  intro q
  simp [food,prior_iff,foodSpec]

def control := prior "vaśa" .acc (fun x => match x.mode with
  | .obeys a b => a != b
  | _ => false) .yat

def controlSpec (q : Early) : Prop :=
  q.input.base.word = "vaśa" ∧ q.input.base.role = .acc ∧
    (∃ a b, q.input.mode = .obeys a b ∧ a ≠ b) ∧ q.result = .yat

-- coverage: 4.4.86 | exactControl | Give yat in vaśaṃ gataḥ for one subject to another's will.
-- reading: 4.4.86 | exactControl | Kāśikā with Bālamanoramā on dependence on the will of another | Accusative support and identity of the agent and person obeyed | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.86.htm
theorem exactControl : RuleExact "4.4.86" (run control) controlSpec := by
  refine ⟨?_,⟨⟨{base := term "vaśa" .acc,mode := .obeys 1 2},.yat⟩,by decide⟩,
    ⟨⟨{base := term "vaśa" .acc,mode := .obeys 1 1},.yat⟩,by decide⟩⟩
  intro q
  cases h : q.input.mode <;> simp [control,prior_iff,controlSpec,h,and_assoc]

def footprint := prior "pada" .nom (fun x =>
  x.target == .loc && x.mode == .imprint true true) .yat

def footprintSpec (q : Early) : Prop :=
  q.input.base.word = "pada" ∧ q.input.base.role = .nom ∧ q.input.target = .loc ∧
    q.input.mode = .imprint true true ∧ q.result = .yat

-- coverage: 4.4.87 | exactFootprint | Give yat on nominative pada for a locus capable of showing its impression.
-- reading: 4.4.87 | exactFootprint | Kāśikā interpreting dṛśya as possibility of seeing the impression | Lexical pada as footprint, cases, ability to take and show the print | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactFootprint : RuleExact "4.4.87" (run footprint) footprintSpec := by
  refine ⟨?_,⟨⟨⟨term "pada" .nom,.imprint true true,.loc⟩,.yat⟩,by decide⟩,
    ⟨⟨⟨term "pada" .nom,.imprint false true,.loc⟩,.yat⟩,by decide⟩⟩
  intro q
  simp [footprint,prior_iff,footprintSpec,and_assoc]

def roots := prior "mūla" .nom (fun x =>
  x.target == .gen && x.mode == .gather true false) .yat

def rootsSpec (q : Early) : Prop :=
  q.input.base.word = "mūla" ∧ q.input.base.role = .nom ∧ q.input.target = .gen ∧
    q.input.mode = .gather true false ∧ q.result = .yat

-- coverage: 4.4.88 | exactRoots | Give yat on nominative mūla for a crop that must be uprooted to gather it.
-- reading: 4.4.88 | exactRoots | Kāśikā taking ābarhi as requiring uprooting and asya as genitive | Lexical mūla, both roles and feasibility of harvest with and without roots | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactRoots : RuleExact "4.4.88" (run roots) rootsSpec := by
  refine ⟨?_,⟨⟨⟨term "mūla" .nom,.gather true false,.gen⟩,.yat⟩,by decide⟩,
    ⟨⟨⟨term "mūla" .nom,.gather true true,.gen⟩,.yat⟩,by decide⟩⟩
  intro q
  simp [roots,prior_iff,rootsSpec,and_assoc]

/-- The pledge is given to the creditor by the debtor. The milking
right extends until repayment. The fixed output contains ṣuk, ya and
the feminine stem with its prescribed final udātta. -/
structure Pledge where
  base : Base
  debtor : Nat
  creditor : Nat
  giver : Nat
  recipient : Nat
  forMilking : Bool
  untilRepaid : Bool

structure Fixed where
  augment : String
  suffix : B093.Affix
  stem : String
  accent : B093.Accent
  deriving DecidableEq

def pledged (x : Pledge) : List Fixed :=
  give (nameAt .citation x.base && x.base.word == "dhenu" &&
    x.debtor == x.giver && x.creditor == x.recipient && x.debtor != x.creditor &&
    x.forMilking && x.untilRepaid)
    [⟨"ṣuk",.ya,x.base.word ++ "ṣyā",.finalHigh⟩]

def pledgedSpec (q : Query Pledge Fixed) : Prop :=
  let x := q.input
  Named .citation x.base ∧ x.base.word = "dhenu" ∧ x.debtor = x.giver ∧
    x.creditor = x.recipient ∧ x.debtor ≠ x.creditor ∧ x.forMilking ∧ x.untilRepaid ∧
      q.result = ⟨"ṣuk",.ya,"dhenuṣyā",.finalHigh⟩

def cow : Pledge := ⟨term "dhenu" .citation,1,2,1,2,true,true⟩

-- coverage: 4.4.89 | exactPledge | Prescribe dhenuṣyā with ṣuk, ya and final udātta for the cow pledged for milking until repayment.
-- reading: 4.4.89 | exactPledge | Puṣpā Kāśikā on ṣuk with Nyāsa on ya and Bālamanoramā on the security given to the creditor | Dhenu citation, established designation, debt and transfer parties, purpose and duration | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactPledge : RuleExact "4.4.89" (run pledged) pledgedSpec := by
  refine ⟨?_,⟨⟨cow,⟨"ṣuk",.ya,"dhenuṣyā",.finalHigh⟩⟩,by decide⟩,
    ⟨⟨{cow with recipient := 3},⟨"ṣuk",.ya,"dhenuṣyā",.finalHigh⟩⟩,by decide⟩⟩
  intro q
  by_cases h : q.input.base.word = "dhenu" <;>
    simp [run_iff,pledged,give_iff,named_iff,pledgedSpec,h,and_assoc]

/-!
## Conventional referents and ordered distributions

The enumerations classify the relation and its relata in the
paraphrase. A residual category covers any unlisted interpretation.
The referent test on hṛdya excludes the dear son of the counterexample.
Other conventional uses are supplied as such, without imposing a
closed list of natural settings on the strength of the examples.
-/

inductive Relation where
  | associated | follows | produced | dear | bindsAnotherHeart | other
  deriving DecidableEq

inductive Reading where
  | prescribedPath | will | ordinary
  deriving DecidableEq

inductive Target where
  | householdFire | southernFire | offeringFire | son | vedicMantra | other
  deriving DecidableEq

structure Phrase where
  base : Base
  sense : Relation
  lexical : Reading := .ordinary
  denotes : Target := .other

abbrev Designation := Query Phrase B092.Suffix

def under (c : Case) (rel : Relation) (p : Phrase → Bool)
    (as_ : List B092.Suffix) (x : Phrase) :=
  give (nameAt c x.base && x.sense == rel && p x) as_

theorem under_iff (c : Case) (r : Relation) (p : Phrase → Bool) (ys : List B092.Suffix)
    (q : Designation) :
    run (under c r p ys) q ↔ Named c q.input.base ∧ q.input.sense = r ∧
      p q.input ∧ q.result ∈ ys := by
  simp [run_iff,under,give_iff,named_iff,and_assoc]

def household := under .ins .associated
  (fun x => x.base.word == "gṛhapati" && x.denotes == .householdFire) [.nya]

def householdSpec (q : Designation) : Prop :=
  let x := q.input
  Named .ins x.base ∧ x.sense = .associated ∧ x.base.word = "gṛhapati" ∧
    x.denotes = .householdFire ∧ q.result = .nya

def hearth (d : Target) : Phrase :=
  {base := term "gṛhapati" .ins,sense := .associated,denotes := d}

-- coverage: 4.4.90 | exactHearth | Give ñya on instrumental gṛhapati for the conventionally associated household fire.
-- reading: 4.4.90 | exactHearth | Kāśikā and Nyāsa excluding the other fires despite an association with the householder | Lexical identity, established use, relation and fire identity | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.90.htm
theorem exactHearth : RuleExact "4.4.90" (run household) householdSpec := by
  refine ⟨?_,⟨⟨hearth .householdFire,.nya⟩,by decide⟩,
    ⟨⟨hearth .offeringFire,.nya⟩,by decide⟩⟩
  intro q
  simp [household,under_iff,householdSpec,and_assoc]

/- The eight instrumental relations distinguish ability to cross,
equality in age with a friend, attainment through dharma, deserving
death by poison, subordination to original cost, equality of value,
conjunction with a furrow and equivalence in measure. The B092
pairing repeats mūla to keep its two senses distinct. The final-member
extension arises only on sītā here. -/

abbrev Pairing := Query (Base × Option B092.By) B092.Suffix

def eight (x : Base × Option B092.By) : List B092.Suffix :=
  give (nameAt .ins x.1 &&
    (x.2.any (fun r => B092.pairs91.contains (x.1.word,r)) ||
      (x.1.lastMember == some "sītā" && x.2 == some .joined))) [.yat]

def eightSpec (q : Pairing) : Prop :=
  let b := q.input.1
  let r := q.input.2
  Named .ins b ∧
    ((b.word = "nau" ∧ r = some .crossable) ∨
     (b.word = "vayas" ∧ r = some .friendSameAge) ∨
     (b.word = "dharma" ∧ r = some .attainable) ∨
     (b.word = "viṣa" ∧ r = some .punishable) ∨
     (b.word = "mūla" ∧ r = some .subordinated) ∨
     (b.word = "mūla" ∧ r = some .equalValue) ∨
     (b.word = "sītā" ∧ r = some .joined) ∨
     (b.word = "tulā" ∧ r = some .comparable) ∨
     (b.lastMember = some "sītā" ∧ r = some .joined)) ∧ q.result = .yat

-- coverage: 4.4.91 | exactEight | Assign yat to the eight ordered instrumental pairings, including both mūla senses and sītā-final compounds.
-- reading: 4.4.91 | exactEight | Kāśikā on saṃjñā, single and repeated bases and the sītā extension, requiring friendship for the equal-age comparison | Source identity and case, conventional usage, final member and intended relation or other reading | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.91.htm
theorem exactEight : RuleExact "4.4.91" (run eight) eightSpec := by
  refine ⟨?_,⟨⟨(term "mūla" .ins,some .equalValue),.yat⟩,by decide⟩,
    ⟨⟨(term "vayas" .ins,some .enemySameAge),.yat⟩,by decide⟩⟩
  intro q
  cases h : q.input.2 <;>
    simp [run_iff,eight,give_iff,named_iff,eightSpec,B092.pairs91,h,Option.any,or_assoc,and_assoc]

def adheres := under .abl .follows (fun x =>
  ["dharma","artha","nyāya"].contains x.base.word ||
  (x.base.word == "pathin" && x.lexical == .prescribedPath)) [.yat]

def adheresSpec (q : Designation) : Prop :=
  let x := q.input
  Named .abl x.base ∧ x.sense = .follows ∧
    (x.base.word = "dharma" ∨ x.base.word = "artha" ∨ x.base.word = "nyāya" ∨
     (x.base.word = "pathin" ∧ x.lexical = .prescribedPath)) ∧ q.result = .yat

-- coverage: 4.4.92 | exactFollows | Give yat on the four ablatives for adherence, with pathin denoting the prescribed course.
-- reading: 4.4.92 | exactFollows | Kāśikā and Tattvabodhinī limiting pathya to the śāstric path | Established designation, lexeme with path sense, ablative and adherence relation | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.92.htm
theorem exactFollows : RuleExact "4.4.92" (run adheres) adheresSpec := by
  refine ⟨?_,⟨⟨{base := term "dharma" .abl,sense := .follows},.yat⟩,by decide⟩,
    ⟨⟨{base := term "pathin" .abl,sense := .follows},.yat⟩,by decide⟩⟩
  intro q
  simp [adheres,under_iff,adheresSpec,or_assoc]

def will := under .ins .produced
  (fun x => x.base.word == "chandas" && x.lexical == .will) [.yat]
def born := under .ins .produced
  (fun x => x.base.word == "uras" && x.denotes == .son) [.aN,.yat]

def willSpec (q : Designation) : Prop :=
  let x := q.input
  Named .ins x.base ∧ x.sense = .produced ∧ x.base.word = "chandas" ∧
    x.lexical = .will ∧ q.result = .yat
def bornSpec (q : Designation) : Prop :=
  let x := q.input
  Named .ins x.base ∧ x.sense = .produced ∧ x.base.word = "uras" ∧
    x.denotes = .son ∧ (q.result = .aN ∨ q.result = .yat)

-- coverage: 4.4.93 | exactWill | Give yat for production by instrumental chandas taken in the sense of will.
-- reading: 4.4.93 | exactWill | Kāśikā and Nyāsa distinguishing desire from metre or Vedic text | Conventional usage, instrumental role, interpretation and production relation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.93.htm
theorem exactWill : RuleExact "4.4.93" (run will) willSpec := by
  refine ⟨?_,⟨⟨{base := term "chandas" .ins,sense := .produced,lexical := .will},.yat⟩,by decide⟩,
    ⟨⟨{base := term "chandas" .ins,sense := .produced},.yat⟩,by decide⟩⟩
  intro q
  simp [will,under_iff,willSpec,and_assoc]

-- coverage: 4.4.94 | exactSon | Give aṇ and yat on instrumental uras for the conventional son designation.
-- reading: 4.4.94 | exactSon | Kāśikā on ca retaining yat in the nirmita sense, excluding pleasure and other products | Conventional designation, lexical identity, source role, production relation and referent | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.94.htm
theorem exactSon : RuleExact "4.4.94" (run born) bornSpec := by
  refine ⟨?_,⟨⟨{base := term "uras" .ins,sense := .produced,denotes := .son},.aN⟩,by decide⟩,
    ⟨⟨{base := term "uras" .ins,sense := .produced},.yat⟩,by decide⟩⟩
  intro q
  simp [born,under_iff,bornSpec,and_assoc]

def dear := under .gen .dear
  (fun x => x.base.word == "hṛdaya" && x.denotes != .son) [.yat]
def captivates := under .gen .bindsAnotherHeart
  (fun x => x.base.word == "hṛdaya" && x.denotes == .vedicMantra) [.yat]

def dearSpec (q : Designation) : Prop :=
  let x := q.input
  Named .gen x.base ∧ x.sense = .dear ∧ x.base.word = "hṛdaya" ∧
    x.denotes ≠ .son ∧ q.result = .yat
def captivatesSpec (q : Designation) : Prop :=
  let x := q.input
  Named .gen x.base ∧ x.sense = .bindsAnotherHeart ∧ x.base.word = "hṛdaya" ∧
    x.denotes = .vedicMantra ∧ q.result = .yat

-- coverage: 4.4.95 | exactDear | Give yat on genitive hṛdaya in established pleasing-to-the-heart uses, excluding the dear son.
-- reading: 4.4.95 | exactDear | Kāśikā on priya and the conventional restriction, treating country and forest as examples | Conventional designation in actual usage, source case, intended relation and referent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactDear : RuleExact "4.4.95" (run dear) dearSpec := by
  refine ⟨?_,⟨⟨{base := term "hṛdaya" .gen,sense := .dear},.yat⟩,by decide⟩,
    ⟨⟨{base := term "hṛdaya" .gen,sense := .dear,denotes := .son},.yat⟩,by decide⟩⟩
  intro q
  simp [dear,under_iff,dearSpec,and_assoc]

-- coverage: 4.4.96 | exactMantra | Give yat for a Vedic mantra that binds another's heart on genitive hṛdaya.
-- reading: 4.4.96 | exactMantra | Kāśikā and Nyāsa on ṛṣi as Vedic text and bandhana as instrument | Case and lexical support, designation, means of captivating and mantra identity | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.96.htm
theorem exactMantra : RuleExact "4.4.96" (run captivates) captivatesSpec := by
  refine ⟨?_,⟨⟨{base := term "hṛdaya" .gen,sense := .bindsAnotherHeart,denotes := .vedicMantra},.yat⟩,by decide⟩,
    ⟨⟨{base := term "hṛdaya" .gen,sense := .bindsAnotherHeart},.yat⟩,by decide⟩⟩
  intro q
  simp [captivates,under_iff,captivatesSpec,and_assoc]

inductive Effect where
  | generateKnowledge | meansOfKnowledge | chatter | ploughing | ploughingMeans | other
  deriving DecidableEq

abbrev Generation := Query (Base × Effect) B092.Suffix

def tasks (input : Base × Effect) : List B092.Suffix :=
  let b := input.1
  give (nameAt .gen b && match input.2 with
    | .generateKnowledge | .meansOfKnowledge => b.word == "mata"
    | .chatter => b.word == "jana"
    | .ploughing | .ploughingMeans => b.word == "hala" || b.lastMember == some "hala"
    | _ => false) [.yat]

def tasksSpec (q : Generation) : Prop :=
  let b := q.input.1
  let e := q.input.2
  Named .gen b ∧
    ((b.word = "mata" ∧ (e = .generateKnowledge ∨ e = .meansOfKnowledge)) ∨
     (b.word = "jana" ∧ e = .chatter) ∨
     ((b.word = "hala" ∨ b.lastMember = some "hala") ∧
       (e = .ploughing ∨ e = .ploughingMeans))) ∧ q.result = .yat

-- coverage: 4.4.97 | exactTasks | Give yat in the ordered genitive constructions for mata, jana and hala, extending the last to compounds.
-- reading: 4.4.97 | exactTasks | Kāśikā and Nyāsa with action or instrument under karaṇa and karṣa, excluding a weight reading | Conventional designation, lexical identity, case, final member and effect in the paraphrase | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.97.htm
theorem exactTasks : RuleExact "4.4.97" (run tasks) tasksSpec := by
  refine ⟨?_,⟨⟨({term "dvihala" .gen with lastMember := some "hala"},.ploughing),.yat⟩,by decide⟩,
    ⟨⟨(term "jana" .gen,.ploughing),.yat⟩,by decide⟩⟩
  intro q
  cases h : q.input.2 <;> simp [run_iff,tasks,give_iff,named_iff,tasksSpec,h,and_assoc]

/-!
## Sādhu in a locative construction

Skill and suitability fall under the general prescription. Merely
benefiting something belongs with hita in 5.1.5. There is a specific
qualification for pratijanādi. Nyāsa identifies pratijana and sarvajana
among those where benefit is the only reading. For other entries
the analyst supplies the inventory of conventional senses of sādhu
for that use. When only the sense of benefit is available, 4.4.99
displaces the later hita prescriptions. The lexical lists below
follow the Puṣpā text, keeping the aluk forms parasyakula and
amuṣyakula distinct from parakula.
-/

inductive FitnessSense where
  | skilled | suitable | beneficial | other
  deriving DecidableEq

structure Assessment where
  base : Base
  sense : FitnessSense
  readings : List FitnessSense := [.skilled,.suitable]

def assess (w : String) (s : FitnessSense) (r := Register.ordinary) : Assessment :=
  {base := {term w .loc with register := r},sense := s}

def qualified (x : Assessment) :=
  nameAt .loc x.base && [FitnessSense.skilled,.suitable].contains x.sense

def Qualified (x : Assessment) : Prop :=
  Named .loc x.base ∧ (x.sense = .skilled ∨ x.sense = .suitable)

theorem qualified_iff (x : Assessment) : qualified x ↔ Qualified x := by
  simp [qualified,named_iff,Qualified]

def regular (x : Assessment) : List B092.Suffix := give (qualified x) [.yat]

def regularSpec (q : Query Assessment B092.Suffix) : Prop :=
  Qualified q.input ∧ q.result = .yat

-- coverage: 4.4.98 | exactFitness | Give the general locative yat for proficiency or suitability, excluding mere benefit.
-- reading: 4.4.98 | exactFitness | Kāśikā distinguishing the hita construction, before the lexical exceptions | Conventional use, locative support and intended sense of sādhu | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.98.htm
theorem exactFitness : RuleExact "4.4.98" (run regular) regularSpec := by
  refine ⟨?_,⟨⟨assess "sāman" .skilled,.yat⟩,by decide⟩,
    ⟨⟨assess "sāman" .beneficial,.yat⟩,by decide⟩⟩
  intro q
  simp [run_iff,regular,give_iff,qualified_iff,regularSpec]

def perPerson := ["pratijana","idaṃyuga","saṃyuga","samayuga","parayuga","parakula",
  "parasyakula","amuṣyakula","sarvajana","viśvajana","pañcajana","mahājana"]

def acceptedReadings (x : Assessment) : List FitnessSense :=
  if ["pratijana","sarvajana"].contains x.base.word then [.beneficial] else x.readings

def perPersonGrant (x : Assessment) : List B092.Suffix :=
  let rs := acceptedReadings x
  give (nameAt .loc x.base && perPerson.contains x.base.word && rs.contains x.sense &&
    (if rs.all (· == .beneficial) then x.sense == .beneficial else qualified x)) [.khanj]

def perPersonSpec (q : Query Assessment B092.Suffix) : Prop :=
  let x := q.input
  let rs := acceptedReadings x
  Named .loc x.base ∧ x.base.word ∈ perPerson ∧ x.sense ∈ rs ∧
    ((x.sense = .skilled ∨ x.sense = .suitable) ∨
      (x.sense = .beneficial ∧ ∀ s ∈ rs, s = .beneficial)) ∧ q.result = .khanj

-- coverage: 4.4.99 | exactEach | Replace yat by khañ for pratijanādi, applying the specific benefit-only interpretation when required.
-- reading: 4.4.99 | exactEach | Kāśikā gaṇa with Nyāsa on pratijana, sarvajana and displacement of the hita prescription | Established designation, case, lexical key and inventory of senses in that usage for the remaining members | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.99.htm
theorem exactEach : RuleExact "4.4.99" (run perPersonGrant) perPersonSpec := by
  refine ⟨?_,⟨⟨assess "pratijana" .beneficial,.khanj⟩,by decide⟩,
    ⟨⟨assess "pratijana" .skilled,.khanj⟩,by decide⟩⟩
  intro q
  by_cases h : (acceptedReadings q.input).all (· == .beneficial) = true
  · have hall : ∀ s ∈ acceptedReadings q.input, s = .beneficial := by
      simpa using h
    simp [run_iff,perPersonGrant,give_iff,h,named_iff,perPersonSpec,hall,and_assoc]
    intro _ _ hm
    simp [hall _ hm]
    exact fun _ => hall
  · have no : ¬ ∀ s ∈ acceptedReadings q.input, s = .beneficial := by
      simpa using h
    simp [run_iff,perPersonGrant,give_iff,h,named_iff,perPersonSpec,no,qualified_iff,
      Qualified,and_assoc]
    exact fun hx _ _ _ _ => hx

open B093 (Affix)
abbrev FitQuery := Query Assessment Affix

def exceptional (keys : List String) (as_ : List Affix) (x : Assessment) :=
  give (qualified x && keys.contains x.base.word) as_

theorem exceptional_iff (keys : List String) (as_ : List Affix) (q : FitQuery) :
    run (exceptional keys as_) q ↔
    Qualified q.input ∧ q.input.base.word ∈ keys ∧ q.result ∈ as_ := by
  simp [run_iff,exceptional,give_iff,qualified_iff,and_assoc]

def riceSpec (q : FitQuery) : Prop :=
  Qualified q.input ∧ q.input.base.word = "bhakta" ∧ q.result = .«ṇa»

-- coverage: 4.4.100 | exactRice | Give ṇa for fitness in the locative bhakta construction.
-- reading: 4.4.100 | exactRice | Kāśikā overriding yat on bhakta in the meal sense | Lexical citation, established designation and locative sādhu analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactRice :
    RuleExact "4.4.100" (run (exceptional ["bhakta"] [.«ṇa»])) riceSpec := by
  refine ⟨?_,⟨⟨assess "bhakta" .suitable,.«ṇa»⟩,by decide⟩,
    ⟨⟨assess "bhakta" .suitable,.yat⟩,by decide⟩⟩
  intro q
  simp [exceptional_iff,riceSpec]

def councilSpec (q : FitQuery) : Prop :=
  Qualified q.input ∧ q.input.base.word = "pariṣad" ∧
    (q.result = .«ṇya» ∨ q.result = .«ṇa»)

-- coverage: 4.4.101 | exactCouncil | Give both ṇya and ṇa on locative pariṣad for proficiency or suitability.
-- reading: 4.4.101 | exactCouncil | Kāśikā's yogavibhāga admitting ṇa from the preceding rule as well | Lexical citation, conventional designation and locative sādhu analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactCouncil :
    RuleExact "4.4.101" (run (exceptional ["pariṣad"] [.«ṇya»,.«ṇa»])) councilSpec := by
  refine ⟨?_,⟨⟨assess "pariṣad" .skilled,.«ṇa»⟩,by decide⟩,
    ⟨⟨assess "pariṣad" .skilled,.yat⟩,by decide⟩⟩
  intro q
  simp [exceptional_iff,councilSpec]

def stories := ["kathā","vikathā","vitaṇḍā","kuṣṭacit","janavāda","janevāda",
  "vṛtti","sadgṛha","guṇa","gaṇa","āyurveda"]
def sugarList := ["guḍa","kulmāṣa","saktu","apūpa","māṃsaudana","ikṣu","veṇu",
  "saṃgrāma","saṃghāta","pravāsa","nivāsa","upavāsa"]

def storiesSpec (q : FitQuery) : Prop :=
  Qualified q.input ∧ q.input.base.word ∈ stories ∧ q.result = .«ṭhak»
def sugarSpec (q : FitQuery) : Prop :=
  Qualified q.input ∧ q.input.base.word ∈ sugarList ∧ q.result = .«ṭhañ»

-- coverage: 4.4.102 | exactStories | Give ṭhak to the eleven kathādi entries in the fitness relation.
-- reading: 4.4.102 | exactStories | Puṣpā Kāśikā list including both janavāda and janevāda | Lexical citation, conventional designation and locative sādhu analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactStories :
    RuleExact "4.4.102" (run (exceptional stories [.«ṭhak»])) storiesSpec := by
  refine ⟨?_,⟨⟨assess "janevāda" .skilled,.«ṭhak»⟩,by decide⟩,
    ⟨⟨assess "kathā" .skilled,.«ṭhañ»⟩,by decide⟩⟩
  intro q
  simp [exceptional_iff,storiesSpec]

-- coverage: 4.4.103 | exactSugar | Give ṭhañ to the twelve guḍādi entries in the fitness relation.
-- reading: 4.4.103 | exactSugar | Puṣpā Kāśikā list with māṃsaudana as a single item | Lexical citation, conventional designation and locative sādhu analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactSugar :
    RuleExact "4.4.103" (run (exceptional sugarList [.«ṭhañ»])) sugarSpec := by
  refine ⟨?_,⟨⟨assess "guḍa" .suitable,.«ṭhañ»⟩,by decide⟩,
    ⟨⟨assess "guḍa" .suitable,.«ṭhak»⟩,by decide⟩⟩
  intro q
  simp [exceptional_iff,sugarSpec]

def provisions := exceptional ["pathin","atithi","vasati","svapati"] [.«ḍhañ»]

def provisionsSpec (q : FitQuery) : Prop :=
  let w := q.input.base.word
  Qualified q.input ∧ (w = "pathin" ∨ w = "atithi" ∨ w = "vasati" ∨ w = "svapati") ∧
    q.result = .«ḍhañ»

-- coverage: 4.4.104 | exactProvisions | Give ḍhañ on pathin, atithi, vasati and svapati in the fitness relation.
-- reading: 4.4.104 | exactProvisions | Kāśikā retaining tatra sādhuḥ on four separate supports | Normalized lexical key including pathin for pathi, conventional designation, locative and intended relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactProvisions : RuleExact "4.4.104" (run provisions) provisionsSpec := by
  refine ⟨?_,⟨⟨assess "atithi" .suitable,.«ḍhañ»⟩,by decide⟩,
    ⟨⟨assess "atithi" .suitable,.«ḍha»⟩,by decide⟩⟩
  intro q
  simp [provisions,exceptional_iff,provisionsSpec]

def assembly (r : Register) (x : Assessment) :=
  give (x.base.register == r)
    (exceptional ["sabhā"] [if r = .vedic then .«ḍha» else .ya] x)

def assemblySpec (q : FitQuery) : Prop :=
  q.input.base.register = .ordinary ∧ Qualified q.input ∧
    q.input.base.word = "sabhā" ∧ q.result = .ya

def vedicAssemblySpec (q : FitQuery) : Prop :=
  q.input.base.register = .vedic ∧ Qualified q.input ∧
    q.input.base.word = "sabhā" ∧ q.result = .«ḍha»

-- coverage: 4.4.105 | exactAssembly | Give ya in the sabhā fitness construction outside the Vedic exception.
-- reading: 4.4.105 | exactAssembly | Kāśikā on ya after application of the following register restriction | Conventional designation, locative sabhā, sādhu sense and register | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactAssembly : RuleExact "4.4.105" (run (assembly .ordinary)) assemblySpec := by
  refine ⟨?_,⟨⟨assess "sabhā" .skilled,.ya⟩,by decide⟩,
    ⟨⟨assess "sabhā" .skilled .vedic,.ya⟩,by decide⟩⟩
  intro q
  simp [run_iff,assembly,exceptional,give_iff,qualified_iff,assemblySpec,and_assoc]

-- coverage: 4.4.106 | exactVedicAssembly | Vedic ḍha displaces ya on sabhā in the same fitness relation.
-- reading: 4.4.106 | exactVedicAssembly | Kāśikā treating ḍha as an exception to ya in chandas | Conventional designation, locative sabhā, sādhu sense and register | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactVedicAssembly :
    RuleExact "4.4.106" (run (assembly .vedic)) vedicAssemblySpec := by
  refine ⟨?_,⟨⟨assess "sabhā" .skilled .vedic,.«ḍha»⟩,by decide⟩,
    ⟨⟨assess "sabhā" .skilled,.«ḍha»⟩,by decide⟩⟩
  intro q
  simp [run_iff,assembly,exceptional,give_iff,qualified_iff,vedicAssemblySpec,and_assoc]

/-!
## The same teacher, the same womb

The analysis of tīrtha as teacher is crucial. The two bases for
uterine kinship here are the alternatives after the optional
abbreviation before a y-suffix under 6.3.88. The abbreviated
reading has ya with its own accent, the full one yat with the
o of the base high. We check the resulting stem, too.
-/

inductive Shared where
  | residence (referent : B093.Tirtha)
  | gestation
  | other
  deriving DecidableEq

abbrev SharedQuery := Query (Base × Shared) B093.Form

def common (key : String) (s : Shared) (a : Affix) (x : Base × Shared) :=
  give (nameAt .loc x.1 && x.1.word == key && x.2 == s) [B093.realize x.1.word a]

theorem common_iff (w : String) (s : Shared) (a : Affix) (q : SharedQuery) :
    run (common w s a) q ↔ Named .loc q.input.1 ∧ q.input.1.word = w ∧
      q.input.2 = s ∧ q.result = B093.realize w a := by
  by_cases h : q.input.1.word = w <;> simp [run_iff,common,give_iff,named_iff,h,and_assoc]

def studentSpec (q : SharedQuery) : Prop :=
  Named .loc q.input.1 ∧ q.input.1.word = "samānatīrtha" ∧
    q.input.2 = .residence .teacher ∧ q.result = ⟨.yat,"satīrthya",.unspecified⟩

-- coverage: 4.4.107 | exactStudent | Give yat yielding satīrthya for residence with the same teacher.
-- reading: 4.4.107 | exactStudent | Kāśikā taking tīrtha as guru, dropping sādhu and retaining the locative | Conventional designation, lexical support and residence analysis, with 6.3.87 shortening as implemented in B093 | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactStudent :
    RuleExact "4.4.107" (run (common "samānatīrtha" (.residence .teacher) .yat)) studentSpec := by
  refine ⟨?_,⟨⟨(term "samānatīrtha" .loc,.residence .teacher),⟨.yat,"satīrthya",.unspecified⟩⟩,by decide⟩,
    ⟨⟨(term "samānatīrtha" .loc,.residence .ford),⟨.yat,"satīrthya",.unspecified⟩⟩,by decide⟩⟩
  intro q
  have h : B093.realize "samānatīrtha" .yat = ⟨.yat,"satīrthya",.unspecified⟩ := by decide
  simp [common_iff,studentSpec,h]

def fullSpec (q : SharedQuery) : Prop :=
  Named .loc q.input.1 ∧ q.input.1.word = "samānodara" ∧
    q.input.2 = .gestation ∧ q.result = ⟨.yat,"samānodarya",.highOnO⟩

def shortSpec (q : SharedQuery) : Prop :=
  Named .loc q.input.1 ∧ q.input.1.word = "sodara" ∧
    q.input.2 = .gestation ∧ q.result = ⟨.ya,"sodarya",.finalHigh⟩

-- coverage: 4.4.108 | exactFull | Give yat yielding samānodarya with udātta on o for gestation in the same womb.
-- reading: 4.4.108 | exactFull | Kāśikā interpreting śayita as having been situated there, with the full base | Conventional designation, locative, gestation reading and full branch of 6.3.88 | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactFull :
    RuleExact "4.4.108" (run (common "samānodara" .gestation .yat)) fullSpec := by
  refine ⟨?_,⟨⟨(term "samānodara" .loc,.gestation),⟨.yat,"samānodarya",.highOnO⟩⟩,by decide⟩,
    ⟨⟨(term "samānodara" .loc,.gestation),⟨.yat,"samānodarya",.finalHigh⟩⟩,by decide⟩⟩
  intro q
  have h : B093.realize "samānodara" .yat = ⟨.yat,"samānodarya",.highOnO⟩ := by decide
  simp [common_iff,fullSpec,h]

-- coverage: 4.4.109 | exactShort | Give ya yielding sodarya with suffixal udātta on the shortened branch.
-- reading: 4.4.109 | exactShort | Kāśikā taking sodara after optional 6.3.88 and ending the special accent on o | Conventional designation, locative, gestation reading and shortened branch | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactShort :
    RuleExact "4.4.109" (run (common "sodara" .gestation .ya)) shortSpec := by
  refine ⟨?_,⟨⟨(term "sodara" .loc,.gestation),⟨.ya,"sodarya",.finalHigh⟩⟩,by decide⟩,
    ⟨⟨(term "sodara" .loc,.gestation),⟨.ya,"sodarya",.highOnO⟩⟩,by decide⟩⟩
  intro q
  have h : B093.realize "sodara" .ya = ⟨.ya,"sodarya",.finalHigh⟩ := by decide
  simp [common_iff,shortSpec,h]

/-!
## Occurrence in Vedic usage

Bhava lasts through 4.4.118. This section certifies the general
yat prescription and individual grants in its lexical exceptions.
At 4.4.110 Kāśikā also observes that attested Vedic uses can retain
older bhava affixes. Those arise under the older prescriptions.
No claim about all attested forms follows
from the general operation. In the sanuta series the analysis
identifies the sa- as the abbreviated form of samāna. Here the
lexical keys denote precisely those Vedic entries.
-/

inductive Value where
  | middleSpace | food | sky | sacrifice | foremost | other
  deriving DecidableEq

structure Location where
  base : Base
  sense : B093.Sense := .occurring
  value : Value := .other

abbrev PlaceQuery := Query Location Affix

def inPlace (w : String) (v := Value.other) : Location :=
  {base := hymn w .loc,value := v}

def located (x : Location) := vedicAt .loc x.base && x.sense == .occurring
def Located (x : Location) : Prop := Vedic .loc x.base ∧ x.sense = .occurring

theorem located_iff (x : Location) : located x ↔ Located x := by
  simp [located,Located,vedic_iff]

def localGrant (p : Location → Bool) (ys : List Affix) (x : Location) :=
  give (located x && p x) ys

theorem local_iff (p : Location → Bool) (ys : List Affix) (q : PlaceQuery) :
    run (localGrant p ys) q ↔ Located q.input ∧ p q.input ∧ q.result ∈ ys := by
  simp [run_iff,localGrant,give_iff,located_iff,and_assoc]

def onTerms (ws : List String) := localGrant (fun x => ws.contains x.base.word)

theorem terms_iff (ws : List String) (as_ : List Affix) (q : PlaceQuery) :
    run (onTerms ws as_) q ↔ Located q.input ∧ q.input.base.word ∈ ws ∧
      q.result ∈ as_ := by simp [onTerms,local_iff]

def generalSpec (q : PlaceQuery) : Prop := Located q.input ∧ q.result = .yat

-- coverage: 4.4.110 | exactBhava | Grant general yat for occurrence in a Vedic locative construction.
-- reading: 4.4.110 | exactBhava | Kāśikā on the default before lexical exceptions, leaving witnessed continuations of older prescriptions to those rules | Conventional usage, Vedic register, locative support and intended bhava relation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.110.htm
theorem exactBhava :
    RuleExact "4.4.110" (run (localGrant (fun _ => true) [.yat])) generalSpec := by
  refine ⟨?_,⟨⟨inPlace "megha",.yat⟩,by decide⟩,
    ⟨⟨{base := term "megha" .loc},.yat⟩,by decide⟩⟩
  intro q
  simp [local_iff,generalSpec]

def atmosphere := localGrant (fun x =>
  (x.base.word == "pāthas" && x.value == .middleSpace) || x.base.word == "nadī") [.«ḍyaṇ»]

def atmosphereSpec (q : PlaceQuery) : Prop :=
  let x := q.input
  Located x ∧ ((x.base.word = "pāthas" ∧ x.value = .middleSpace) ∨ x.base.word = "nadī") ∧
    q.result = .«ḍyaṇ»

-- coverage: 4.4.111 | exactAtmosphere | Give ḍyaṇ for Vedic occurrence in pāthas as the middle space or nadī.
-- reading: 4.4.111 | exactAtmosphere | Kāśikā on pāthas as antarikṣa and ḍyaṇ displacing yat | Lexical value, designation, Vedic register and locative bhava relation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.111.htm
theorem exactAtmosphere : RuleExact "4.4.111" (run atmosphere) atmosphereSpec := by
  refine ⟨?_,⟨⟨inPlace "pāthas" .middleSpace,.«ḍyaṇ»⟩,by decide⟩,
    ⟨⟨inPlace "pāthas",.«ḍyaṇ»⟩,by decide⟩⟩
  intro q
  simp [atmosphere,local_iff,atmosphereSpec]

def mountainSpec (q : PlaceQuery) : Prop :=
  Located q.input ∧ (q.input.base.word = "veśanta" ∨ q.input.base.word = "himavat") ∧
    q.result = .«aṇ»

-- coverage: 4.4.112 | exactMountain | Replace locative bhava yat by aṇ on veśanta and himavat.
-- reading: 4.4.112 | exactMountain | Kāśikā's two lexical supports in the inherited Vedic construction | Lexical identity, designation, register and occurrence in the locative support | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactMountain :
    RuleExact "4.4.112" (run (onTerms ["veśanta","himavat"] [.«aṇ»])) mountainSpec := by
  refine ⟨?_,⟨⟨inPlace "himavat",.«aṇ»⟩,by decide⟩,⟨⟨inPlace "veśanta",.yat⟩,by decide⟩⟩
  intro q
  simp [terms_iff,mountainSpec]

def streamSpec (q : PlaceQuery) : Prop :=
  Located q.input ∧ q.input.base.word = "srotas" ∧
    (q.result = .«ḍyat» ∨ q.result = .«ḍya» ∨ q.result = .yat)

-- coverage: 4.4.113 | exactStream | Permit ḍyat, ḍya and the inherited yat on srotas in the Vedic occurrence reading.
-- reading: 4.4.113 | exactStream | Kāśikā on vibhāṣā preserving yat and distinguishing the marked alternatives by accent | Lexeme, designation, Vedic register, locative and bhava interpretation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactStream :
    RuleExact "4.4.113" (run (onTerms ["srotas"] [.«ḍyat»,.«ḍya»,.yat])) streamSpec := by
  refine ⟨?_,⟨⟨inPlace "srotas",.yat⟩,by decide⟩,⟨⟨inPlace "srotas",.«ḍyaṇ»⟩,by decide⟩⟩
  intro q
  simp [terms_iff,streamSpec]

example : (onTerms ["srotas"] [.«ḍyat»,.«ḍya»,.yat] (inPlace "srotas")).map
    (B093.realize "srotas") =
    [⟨.«ḍyat»,"srotya",.finalSvarita⟩,⟨.«ḍya»,"srotya",.finalHigh⟩,
      ⟨.yat,"srotasya",.unspecified⟩] := by decide

def sharedSpec (q : PlaceQuery) : Prop :=
  let w := q.input.base.word
  Located q.input ∧ (w = "sagarbha" ∨ w = "sayūtha" ∨ w = "sanuta") ∧ q.result = .yan

-- coverage: 4.4.114 | exactShared | Give yan for locative bhava on sagarbha, sayūtha and sanuta in Vedic use.
-- reading: 4.4.114 | exactShared | Kāśikā and Nyāsa on the three abbreviated samāna compounds and yan in place of yat | Source lexical analysis after 6.3.84, designation, register and locative meaning | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.114.htm
theorem exactShared :
    RuleExact "4.4.114" (run (onTerms ["sagarbha","sayūtha","sanuta"] [.yan])) sharedSpec := by
  refine ⟨?_,⟨⟨inPlace "sanuta",.yan⟩,by decide⟩,⟨⟨inPlace "sayūtha",.yat⟩,by decide⟩⟩
  intro q
  simp [terms_iff,sharedSpec]

def tugra := localGrant (fun x => x.base.word == "tugra" &&
  [Value.food,.sky,.sacrifice,.foremost].contains x.value) [.ghan]

def tugraSpec (q : PlaceQuery) : Prop :=
  let v := q.input.value
  Located q.input ∧ q.input.base.word = "tugra" ∧
    (v = .food ∨ v = .sky ∨ v = .sacrifice ∨ v = .foremost) ∧ q.result = .ghan

-- coverage: 4.4.115 | exactTugra | Give ghan on tugra in the four senses stated for Vedic occurrence.
-- reading: 4.4.115 | exactTugra | Puṣpā Kāśikā reading anna, ākāśa, yajña and variṣṭha | Lexical sense of tugra, designation, register and locative bhava relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactTugra : RuleExact "4.4.115" (run tugra) tugraSpec := by
  refine ⟨?_,⟨⟨inPlace "tugra" .food,.ghan⟩,by decide⟩,⟨⟨inPlace "tugra" .sky,.gha⟩,by decide⟩⟩
  intro q
  simp [tugra,local_iff,tugraSpec,and_assoc]

def foremostSpec (q : PlaceQuery) : Prop :=
  Located q.input ∧ q.input.base.word = "agra" ∧ q.result = .yat

-- coverage: 4.4.116 | exactFront | Explicitly retain yat on Vedic agra in the bhava sense.
-- reading: 4.4.116 | exactFront | Kāśikā taking the renewed prescription to preserve yat beside the next affixes | Lexical identity, designation, register and locative occurrence | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactFront :
    RuleExact "4.4.116" (run (onTerms ["agra"] [.yat])) foremostSpec := by
  refine ⟨?_,⟨⟨inPlace "agra",.yat⟩,by decide⟩,⟨⟨inPlace "abhra",.yat⟩,by decide⟩⟩
  intro q
  simp [terms_iff,foremostSpec]

def agra := onTerms ["agra"] [.yat,.gha,.cha,.ghan]

def agraSpec (q : PlaceQuery) : Prop :=
  Located q.input ∧ q.input.base.word = "agra" ∧
    (q.result = .yat ∨ q.result = .gha ∨ q.result = .cha ∨ q.result = .ghan)

-- coverage: 4.4.117 | exactFrontChoices | Combine gha and cha with retained yat and ghan from 4.4.115 on agra.
-- reading: 4.4.117 | exactFrontChoices | Kāśikā and Nyāsa taking ca to carry ghan with distinct accent | Lexical identity, designation, Vedic register and locative bhava relation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.117.htm
theorem exactFrontChoices : RuleExact "4.4.117" (run agra) agraSpec := by
  refine ⟨?_,⟨⟨inPlace "agra",.ghan⟩,by decide⟩,⟨⟨inPlace "abhra",.ghan⟩,by decide⟩⟩
  intro q
  simp [agra,terms_iff,agraSpec]

theorem retains (q : PlaceQuery) (h : run (onTerms ["agra"] [.yat]) q) : run agra q := by
  obtain ⟨c,w,r⟩ := (exactFront.iff_spec q).mp h
  exact (exactFrontChoices.iff_spec q).mpr ⟨c,w,.inl r⟩

example : (agra (inPlace "agra")).map (B093.realize "agra") =
    [⟨.yat,"agrya",.unspecified⟩,⟨.gha,"agriya",.finalHigh⟩,
     ⟨.cha,"agrīya",.unspecified⟩,⟨.ghan,"agriya",.initialHigh⟩] := by decide

def oceanSpec (q : PlaceQuery) : Prop :=
  Located q.input ∧ (q.input.base.word = "samudra" ∨ q.input.base.word = "abhra") ∧
    q.result = .gha

-- coverage: 4.4.118 | exactOcean | Give gha on samudra and abhra at the end of the Vedic bhava section.
-- reading: 4.4.118 | exactOcean | Kāśikā on gha alone as the local exception to yat | Conventional designation, lexical citation, Vedic register and locative occurrence | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactOcean :
    RuleExact "4.4.118" (run (onTerms ["samudra","abhra"] [.gha])) oceanSpec := by
  refine ⟨?_,⟨⟨inPlace "abhra",.gha⟩,by decide⟩,⟨⟨inPlace "samudra",.cha⟩,by decide⟩⟩
  intro q
  simp [terms_iff,oceanSpec]

def grass (x : Location) : List Affix :=
  give (vedicAt .loc x.base && x.sense == .given && x.base.word == "barhis") [.yat]

def grassSpec (q : PlaceQuery) : Prop :=
  Vedic .loc q.input.base ∧ q.input.sense = .given ∧
    q.input.base.word = "barhis" ∧ q.result = .yat

-- coverage: 4.4.119 | exactGrass | Give yat on barhis for something given on the ritual grass.
-- reading: 4.4.119 | exactGrass | Kāśikā ending occurrence and retaining the Vedic locative in the new datta sense | Conventional designation, register, lexical support, case and gift relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactGrass : RuleExact "4.4.119" (run grass) grassSpec := by
  refine ⟨?_,⟨⟨{inPlace "barhis" with sense := .given},.yat⟩,by decide⟩,
    ⟨⟨inPlace "barhis",.yat⟩,by decide⟩⟩
  intro q
  simp [run_iff,grass,give_iff,vedic_iff,grassSpec,and_assoc]

/-!
## Vedic genitives

Here and below `aN` represents aṇ and `nya` represents ña.
Karman at 4.4.120 is an activity. The plural in 4.4.121 expresses
the praised capacity to destroy many. Hananī denotes a means and
does not require a completed event. At 4.4.122 praśasya is the act
of praising. Māyā then forms a special branch within possession.
-/

inductive Count where
  | one | two | many
  deriving DecidableEq

structure VedicWord where
  base : Base
  meaning : B094.Sense
  count : Count := .one

abbrev VQuery := Query VedicWord B094.Affix

def vword (w : String) (c : Case) (m : B094.Sense) (n := Count.one) : VedicWord :=
  ⟨hymn w c,m,n⟩

def forWords (ws : List String) (c : Case) (p : VedicWord → Bool)
    (as_ : List B094.Affix) (x : VedicWord) :=
  give (vedicAt c x.base && ws.contains x.base.word && p x) as_

theorem forWords_iff (ws : List String) (c : Case) (p : VedicWord → Bool)
    (as_ : List B094.Affix) (q : VQuery) :
    run (forWords ws c p as_) q ↔ Vedic c q.input.base ∧ q.input.base.word ∈ ws ∧
      p q.input ∧ q.result ∈ as_ := by
  simp [run_iff,forWords,give_iff,vedic_iff,and_assoc]

def envoy := forWords ["dūta"] .gen
  (fun x => [B094.Sense.share,.activity].contains x.meaning) [.yat]

def envoySpec (q : VQuery) : Prop :=
  Vedic .gen q.input.base ∧ q.input.base.word = "dūta" ∧
    (q.input.meaning = .share ∨ q.input.meaning = .activity) ∧ q.result = .yat

-- coverage: 4.4.120 | exactEnvoy | Give yat on genitive dūta for the messenger's share or activity.
-- reading: 4.4.120 | exactEnvoy | Kāśikā taking bhāga and karman separately with karman as action | Conventional Vedic designation, source identity, case and intended relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactEnvoy : RuleExact "4.4.120" (run envoy) envoySpec := by
  refine ⟨?_,⟨⟨vword "dūta" .gen .share,.yat⟩,by decide⟩,
    ⟨⟨vword "dūta" .gen .praise,.yat⟩,by decide⟩⟩
  intro q
  simp [envoy,forWords_iff,envoySpec]

def slaying := forWords ["rakṣas","yātu"] .gen
  (fun x => x.meaning == .meansOfSlaying && x.count == .many) [.yat]

def slayingSpec (q : VQuery) : Prop :=
  Vedic .gen q.input.base ∧ (q.input.base.word = "rakṣas" ∨ q.input.base.word = "yātu") ∧
    q.input.meaning = .meansOfSlaying ∧ q.input.count = .many ∧ q.result = .yat

-- coverage: 4.4.121 | exactSlaying | Give yat on plural genitive rakṣas or yātu to denote a means capable of destroying many.
-- reading: 4.4.121 | exactSlaying | Kāśikā and Nyāsa on instrumental hananī and the laudatory force of plurality | Lexical demons, conventional Vedic designation, case, number and interpretation as means | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.121.htm
theorem exactSlaying : RuleExact "4.4.121" (run slaying) slayingSpec := by
  refine ⟨?_,⟨⟨vword "rakṣas" .gen .meansOfSlaying .many,.yat⟩,by decide⟩,
    ⟨⟨vword "yātu" .gen .meansOfSlaying .one,.yat⟩,by decide⟩⟩
  intro q
  simp [slaying,forWords_iff,slayingSpec,and_assoc]

def praise := forWords ["revatī","jagatī","haviṣyā"] .gen (fun x => x.meaning == .praise) [.yat]

def praiseSpec (q : VQuery) : Prop :=
  let w := q.input.base.word
  Vedic .gen q.input.base ∧ (w = "revatī" ∨ w = "jagatī" ∨ w = "haviṣyā") ∧
    q.input.meaning = .praise ∧ q.result = .yat

-- coverage: 4.4.122 | exactPraise | Give yat in the sense of praising on genitive revatī, jagatī or haviṣyā.
-- reading: 4.4.122 | exactPraise | Kāśikā and Nyāsa taking praśasya as the action, with haviṣyā denoting what suits the offering | Lexical identity, Vedic designation, genitive and praise relation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.122.htm
theorem exactPraise : RuleExact "4.4.122" (run praise) praiseSpec := by
  refine ⟨?_,⟨⟨vword "haviṣyā" .gen .praise .many,.yat⟩,by decide⟩,
    ⟨⟨vword "revatī" .loc .praise,.yat⟩,by decide⟩⟩
  intro q
  simp [praise,forWords_iff,praiseSpec]

def property (magic : Bool) := forWords ["asura"] .gen
  (fun x => x.meaning == .property magic) [if magic then .aN else .yat]

def propertySpec (q : VQuery) : Prop :=
  Vedic .gen q.input.base ∧ q.input.base.word = "asura" ∧
    q.input.meaning = .property false ∧ q.result = .yat
def magicSpec (q : VQuery) : Prop :=
  Vedic .gen q.input.base ∧ q.input.base.word = "asura" ∧
    q.input.meaning = .property true ∧ q.result = .aN

-- coverage: 4.4.123 | exactProperty | Give yat on Vedic genitive asura for property other than māyā.
-- reading: 4.4.123 | exactProperty | Kāśikā on svam after the special prescription of 4.4.124 | Lexical identity, Vedic designation, case and kind of property | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactProperty : RuleExact "4.4.123" (run (property false)) propertySpec := by
  refine ⟨?_,⟨⟨vword "asura" .gen (.property false),.yat⟩,by decide⟩,
    ⟨⟨vword "asura" .gen (.property true),.yat⟩,by decide⟩⟩
  intro q
  simp [property,forWords_iff,propertySpec]

-- coverage: 4.4.124 | exactMagic | Substitute aṇ in the special case of māyā belonging to the asura.
-- reading: 4.4.124 | exactMagic | Kāśikā retaining the genitive asura and specializing svam | Lexical identity, Vedic designation, case and kind of property | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactMagic : RuleExact "4.4.124" (run (property true)) magicSpec := by
  refine ⟨?_,⟨⟨vword "asura" .gen (.property true),.aN⟩,by decide⟩,
    ⟨⟨vword "asura" .gen (.property false),.aN⟩,by decide⟩⟩
  intro q
  simp [property,forWords_iff,magicSpec]

/-!
## Brick names from the laying mantra

The matup host names a mantra through a constituent. Under iti
the intended index is fixed for this use. Some other word can occur
in the same mantra without being the word that identifies it.
The key is the underlying lemma before matup, including the n of
aśvin. An affix already present *inside* such a lemma survives.
The output preserves the inner luk event, so that putting on a fresh
outer matup differs from simply keeping the old one.
-/

structure Laying where
  base : Base
  prior : Option B094.Affix := some .matup
  mantra : Bool := true
  placement : Bool := true
  bricks : Bool := true
  possessor : Case := .gen
  number : Count := .many
  words : List String
  focus : Option Nat

structure Layer where
  stem : B094.Stem
  deleted : Option B094.Affix
  deriving DecidableEq

abbrev BrickQuery := Query Laying Layer

def constituent (x : Laying) := x.focus.bind fun i => x.words[i]?

def mantraFrame (x : Laying) :=
  vedicAt .nom x.base && x.prior == some .matup && x.mantra && x.placement &&
  x.bricks && x.possessor == .gen && x.number == .many &&
  constituent x == some x.base.word

def MantraFrame (x : Laying) : Prop :=
  Vedic .nom x.base ∧ x.prior = some .matup ∧ x.mantra ∧ x.placement ∧
    x.bricks ∧ x.possessor = .gen ∧ x.number = .many ∧
    ∃ i, x.focus = some i ∧ x.words[i]? = some x.base.word

theorem mantra_iff (x : Laying) : mantraFrame x ↔ MantraFrame x := by
  cases h : x.focus <;>
    simp [mantraFrame,MantraFrame,vedic_iff,constituent,h,and_assoc]

def layer (p : Laying → Bool) (a : B094.Affix) (x : Laying) : List Layer :=
  give (mantraFrame x && p x)
    [⟨⟨x.base.word,x.prior.toList.dropLast ++ [a]⟩,x.prior⟩]

def Outer (a : B094.Affix) (q : BrickQuery) : Prop :=
  q.result = ⟨⟨q.input.base.word,[a]⟩,some .matup⟩

theorem layer_iff (p : Laying → Bool) (a : B094.Affix) (q : BrickQuery) :
    run (layer p a) q ↔ MantraFrame q.input ∧ p q.input ∧ Outer a q := by
  rw [run_iff,layer,give_iff,Bool.and_eq_true,mantra_iff,and_assoc]
  exact and_congr_right fun h => by simp [h.2.1,Outer]

def layWord (w : String) (ws : List String) (i : Nat) : Laying :=
  {base := hymn w .nom,words := ws,focus := some i}

def onBrick (w : String) (a : B094.Affix) : Layer := ⟨⟨w,[a]⟩,some .matup⟩

def genericBrick := layer (fun x => x.base.word != "aśvin" &&
  !(x.base.word == "mūrdhan" && x.words.contains "vayas")) .yat

def genericSpec (q : BrickQuery) : Prop :=
  let x := q.input
  MantraFrame x ∧ x.base.word ≠ "aśvin" ∧
    (x.base.word ≠ "mūrdhan" ∨ "vayas" ∉ x.words) ∧ Outer .yat q

-- coverage: 4.4.125 | exactBrick | Give yat and delete the inner matup of the selected mantra constituent in a brick designation after the lexical exceptions.
-- reading: 4.4.125 | exactBrick | Kāśikā and Nyāsa taking iti to restrict the identifying constituent, requiring the laying mantra and bricks | Conventional Vedic analysis, prior suffix, cases, brick plurality, mantra words and intended identifying index | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.125.htm
theorem exactBrick : RuleExact "4.4.125" (run genericBrick) genericSpec := by
  refine ⟨?_,⟨⟨layWord "varcas" ["varcas","tejas"] 0,onBrick "varcas" .yat⟩,by decide⟩,
    ⟨⟨layWord "tejas" ["varcas","tejas"] 0,onBrick "tejas" .yat⟩,by decide⟩⟩
  intro q
  simp [genericBrick,layer_iff,genericSpec,and_assoc]

def twins := layer (fun x => x.base.word == "aśvin") .aN

def twinsSpec (q : BrickQuery) : Prop :=
  MantraFrame q.input ∧ q.input.base.word = "aśvin" ∧ Outer .aN q

-- coverage: 4.4.126 | exactTwins | Substitute aṇ for yat on the chosen aśvin component and delete only its following matup.
-- reading: 4.4.126 | exactTwins | Kāśikā on aśvimān with the preserved in stem and inherited matup luk | Vedic brick designation, lexical focus, prior affix and analysed laying-mantra frame | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.126.htm
theorem exactTwins : RuleExact "4.4.126" (run twins) twinsSpec := by
  refine ⟨?_,⟨⟨layWord "aśvin" ["aśvin"] 0,onBrick "aśvin" .aN⟩,by decide⟩,
    ⟨⟨layWord "aśvin" ["aśvin"] 0,onBrick "aśvin" .yat⟩,by decide⟩⟩
  intro q
  simp [twins,layer_iff,twinsSpec]

def headBrick := layer (fun x => x.base.word == "mūrdhan" && x.words.contains "vayas") .matup

def headSpec (q : BrickQuery) : Prop :=
  MantraFrame q.input ∧ q.input.base.word = "mūrdhan" ∧ "vayas" ∈ q.input.words ∧ Outer .matup q

-- coverage: 4.4.127 | exactHead | Give a fresh matup and delete the inner matup for mūrdhan in the vayas brick construction.
-- reading: 4.4.127 | exactHead | Kāśikā and Nyāsa requiring vayas in the same mantra and identification through mūrdhan | Conventional Vedic brick designation, prior matup, source cases, selected index and full mantra words | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.127.htm
theorem exactHead : RuleExact "4.4.127" (run headBrick) headSpec := by
  refine ⟨?_,⟨⟨layWord "mūrdhan" ["mūrdhan","vayas"] 0,onBrick "mūrdhan" .matup⟩,by decide⟩,
    ⟨⟨layWord "mūrdhan" ["mūrdhan"] 0,onBrick "mūrdhan" .matup⟩,by decide⟩⟩
  intro q
  simp [headBrick,layer_iff,headSpec,and_assoc]

/-!
## The matup sense

The thing that exists is nominative, and the bearer has genitive
or locative force. 4.4.128–129 specialize the bearer, then 4.4.130
switches it to a day. The local suffix grants here exclude the
supplementary extensions to immediate succession and to luk,
a, i or r recorded separately in the Kāśikā. In particular the
luk alternative on madhu is expressly attributed to upasaṃkhyāna.
-/

structure Possession where
  base : Base
  present : Bool
  bearer : Case
  category : B094.Referent
  firstMember : Option String := none
  strength : Bool := false
  fortune : String := ""

abbrev PossQuery := Query Possession B094.Affix

def possessive (x : Possession) :=
  vedicAt .nom x.base && x.present && [Case.gen,.loc].contains x.bearer
def Possessive (x : Possession) : Prop :=
  Vedic .nom x.base ∧ x.present ∧ (x.bearer = .gen ∨ x.bearer = .loc)

theorem possessive_iff (x : Possession) : possessive x ↔ Possessive x := by
  simp [possessive,Possessive,vedic_iff,and_assoc]

def possess (p : Possession → Bool) (as_ : List B094.Affix) (x : Possession) :=
  give (possessive x && p x) as_

theorem possess_iff (p : Possession → Bool) (as_ : List B094.Affix) (q : PossQuery) :
    run (possess p as_) q ↔ Possessive q.input ∧ p q.input ∧ q.result ∈ as_ := by
  simp [run_iff,possess,give_iff,possessive_iff,and_assoc]

def presentIn (w : String) (r : B094.Referent) : Possession :=
  {base := hymn w .nom,present := true,bearer := .loc,category := r}

def bodyMonth (x : Possession) := [B094.Referent.month,.body].contains x.category

def monthSpec (q : PossQuery) : Prop :=
  Possessive q.input ∧ (q.input.category = .month ∨ q.input.category = .body) ∧
    q.result = .yat

-- coverage: 4.4.128 | exactBearer | Grant Vedic possessive yat to denote a month or a body.
-- reading: 4.4.128 | exactBearer | Kāśikā on the matup relation before supplements for succession or additional exponents | Vedic designation, nominative support, presence, genitive or locative bearer and its class | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.128.htm
theorem exactBearer : RuleExact "4.4.128" (run (possess bodyMonth [.yat])) monthSpec := by
  refine ⟨?_,⟨⟨presentIn "nabhas" .month,.yat⟩,by decide⟩,
    ⟨⟨presentIn "madhu" .other,.yat⟩,by decide⟩⟩
  intro q
  simp [possess_iff,bodyMonth,monthSpec]

def honey := possess (fun x => bodyMonth x && x.base.word == "madhu") [.nya,.yat]

def honeySpec (q : PossQuery) : Prop :=
  Possessive q.input ∧ (q.input.category = .month ∨ q.input.category = .body) ∧
    q.input.base.word = "madhu" ∧ (q.result = .nya ∨ q.result = .yat)

-- coverage: 4.4.129 | exactHoney | On madhu give ña together with yat for a month or body in the possessive sense.
-- reading: 4.4.129 | exactHoney | Kāśikā on ca preserving yat, separating luk under the additional upasaṃkhyāna | Vedic designation, lexical support, presence, roles and referent class | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.129.htm
theorem exactHoney : RuleExact "4.4.129" (run honey) honeySpec := by
  refine ⟨?_,⟨⟨presentIn "madhu" .body,.nya⟩,by decide⟩,
    ⟨⟨presentIn "madhu" .other,.nya⟩,by decide⟩⟩
  intro q
  simp [honey,possess_iff,bodyMonth,honeySpec,and_assoc]

def day := possess (fun x => x.category == .day && x.base.word == "ojas") [.yat,.kha]
def daySpec (q : PossQuery) : Prop :=
  Possessive q.input ∧ q.input.category = .day ∧ q.input.base.word = "ojas" ∧
    (q.result = .yat ∨ q.result = .kha)

-- coverage: 4.4.130 | exactDay | On ojas permit yat and kha for the day bearing it.
-- reading: 4.4.130 | exactDay | Kāśikā and Nyāsa on express yat with kha and change of bearer to day | Vedic designation, lexical source, case roles, presence and day referent | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.130.htm
theorem exactDay : RuleExact "4.4.130" (run day) daySpec := by
  refine ⟨?_,⟨⟨presentIn "ojas" .day,.kha⟩,by decide⟩,
    ⟨⟨presentIn "ojas" .body,.kha⟩,by decide⟩⟩
  intro q
  simp [day,possess_iff,daySpec,and_assoc]

/- The compound boundary is morphological. The bhaga readings are
the Kāśikā's six senses. Strength is the reading of veśas. Use yal
at both steps following the pinned anuvṛtti at 4.4.132 and Nyāsa's
discussion of the hypothetical single rule. The Puṣpā transcription
at 4.4.132 instead reads yat in the explanation of ca. -/
def fortune (x : Possession) :=
  ((x.firstMember == some "veśas" && x.strength) || x.firstMember == some "yaśas") &&
  x.base.lastMember == some "bhaga" &&
  ["śrī","kāma","prayatna","māhātmya","vīrya","yaśas"].contains x.fortune

def Fortune (x : Possession) : Prop :=
  ((x.firstMember = some "veśas" ∧ x.strength) ∨ x.firstMember = some "yaśas") ∧
    x.base.lastMember = some "bhaga" ∧
    (x.fortune = "śrī" ∨ x.fortune = "kāma" ∨ x.fortune = "prayatna" ∨
     x.fortune = "māhātmya" ∨ x.fortune = "vīrya" ∨ x.fortune = "yaśas")

theorem fortune_iff (x : Possession) : fortune x ↔ Fortune x := by
  simp [fortune,Fortune,and_assoc]

def glory : Possession :=
  {base := {hymn "yaśobhaga" .nom with lastMember := some "bhaga"},
   present := true,bearer := .gen,category := .other,firstMember := some "yaśas",fortune := "śrī"}

def fortuneSpec (q : PossQuery) : Prop :=
  Possessive q.input ∧ Fortune q.input ∧ q.result = .yal
def fortuneBothSpec (q : PossQuery) : Prop :=
  Possessive q.input ∧ Fortune q.input ∧ (q.result = .yal ∨ q.result = .kha)

-- coverage: 4.4.131 | exactFortune | Give yal to the Vedic possessive compound beginning in veśas or yaśas and ending in bhaga.
-- reading: 4.4.131 | exactFortune | Kāśikā on the two boundaries, strength for veśas and six readings of bhaga | Morphological members and lexical senses, Vedic designation, case roles and presence | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.131.htm
theorem exactFortune : RuleExact "4.4.131" (run (possess fortune [.yal])) fortuneSpec := by
  refine ⟨?_,⟨⟨glory,.yal⟩,by decide⟩,
    ⟨⟨{glory with firstMember := none},.yal⟩,by decide⟩⟩
  intro q
  simp [possess_iff,fortune_iff,fortuneSpec]

-- coverage: 4.4.132 | exactFortuneChoices | Add kha beside yal for both kinds of bhaga compound without ordered pairing.
-- reading: 4.4.132 | exactFortuneChoices | Pinned continuation of yal with Nyāsa on yogavibhāga, distinct from the printed yat gloss | Initial and final members and senses, Vedic designation, presence and cases | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.132.htm
theorem exactFortuneChoices :
    RuleExact "4.4.132" (run (possess fortune [.yal,.kha])) fortuneBothSpec := by
  refine ⟨?_,⟨⟨glory,.kha⟩,by decide⟩,
    ⟨⟨{glory with fortune := "other"},.kha⟩,by decide⟩⟩
  intro q
  simp [possess_iff,fortune_iff,fortuneBothSpec]

def previous := forWords ["pūrva"] .ins
  (fun x => x.meaning == .made && x.count == .many) [.ina,.ya,.kha]

def previousSpec (q : VQuery) : Prop :=
  Vedic .ins q.input.base ∧ q.input.base.word = "pūrva" ∧ q.input.meaning = .made ∧
    q.input.count = .many ∧ (q.result = .ina ∨ q.result = .ya ∨ q.result = .kha)

-- coverage: 4.4.133 | exactAncestors | Give ina, ya and kha for something made by predecessors with pūrva in the instrumental plural.
-- reading: 4.4.133 | exactAncestors | Kāśikā and Nyāsa on former people, ending matvartha and retaining kha alone from the preceding pair | Lexical pūrva referring to predecessors, Vedic designation, source number and case and manufacturing relation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.133.htm
theorem exactAncestors : RuleExact "4.4.133" (run previous) previousSpec := by
  refine ⟨?_,⟨⟨vword "pūrva" .ins .made .many,.kha⟩,by decide⟩,
    ⟨⟨vword "pūrva" .ins .made .many,.yal⟩,by decide⟩⟩
  intro q
  simp [previous,forWords_iff,previousSpec,and_assoc]

def water := forWords ["ap"] .ins
  (fun x => x.meaning == .prepared && x.count == .many) [.yat]

def waterSpec (q : VQuery) : Prop :=
  Vedic .ins q.input.base ∧ q.input.base.word = "ap" ∧ q.input.meaning = .prepared ∧
    q.input.count = .many ∧ q.result = .yat

-- coverage: 4.4.134 | exactWater | Give yat for something prepared with the waters, ap in the instrumental plural.
-- reading: 4.4.134 | exactWater | Kāśikā taking the directly specified adbhiḥ in the saṃskṛta sense | Vedic designation, lexical identity, case, number and preparation relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactWater : RuleExact "4.4.134" (run water) waterSpec := by
  refine ⟨?_,⟨⟨vword "ap" .ins .prepared .many,.yat⟩,by decide⟩,
    ⟨⟨vword "ap" .ins .made .many,.yat⟩,by decide⟩⟩
  intro q
  simp [water,forWords_iff,waterSpec,and_assoc]

def thousand := forWords ["sahasra"] .ins
  (fun x => x.meaning == .equal && x.count == .one) [.gha]

def thousandSpec (q : VQuery) : Prop :=
  Vedic .ins q.input.base ∧ q.input.base.word = "sahasra" ∧ q.input.meaning = .equal ∧
    q.input.count = .one ∧ q.result = .gha

-- coverage: 4.4.135 | exactThousand | Give gha on instrumental singular sahasra for equality with a thousand.
-- reading: 4.4.135 | exactThousand | Kāśikā taking saṃmiti as equivalence or resemblance | Vedic designation, lexical identity, number, case and comparison | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactThousand : RuleExact "4.4.135" (run thousand) thousandSpec := by
  refine ⟨?_,⟨⟨vword "sahasra" .ins .equal,.gha⟩,by decide⟩,
    ⟨⟨vword "sahasra" .nom .equal,.gha⟩,by decide⟩⟩
  intro q
  simp [thousand,forWords_iff,thousandSpec,and_assoc]

def multitudeSpec (q : PossQuery) : Prop :=
  Possessive q.input ∧ q.input.base.word = "sahasra" ∧ q.result = .gha

-- coverage: 4.4.136 | exactMultitude | Extend gha to the possessive sense of nominative sahasra.
-- reading: 4.4.136 | exactMultitude | Nyāsa on matvartha recovering the nominative and existence condition, retaining the previous comparison independently | Vedic designation, presence, lexical identity and both cases | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.136.htm
theorem exactMultitude :
    RuleExact "4.4.136" (run (possess (fun x => x.base.word == "sahasra") [.gha])) multitudeSpec := by
  refine ⟨?_,⟨⟨presentIn "sahasra" .other,.gha⟩,by decide⟩,
    ⟨⟨{presentIn "sahasra" .other with present := false},.gha⟩,by decide⟩⟩
  intro q
  simp [possess_iff,multitudeSpec]

def worthy := forWords ["soma"] .acc (fun x => x.meaning == .deserves) [.ya]

def worthySpec (q : VQuery) : Prop :=
  Vedic .acc q.input.base ∧ q.input.base.word = "soma" ∧ q.input.meaning = .deserves ∧
    q.result = .ya

-- coverage: 4.4.137 | exactSoma | Give ya on accusative soma for one deserving it.
-- reading: 4.4.137 | exactSoma | Kāśikā on eligibility for the sacrifice with explicit ya distinct from yat | Conventional Vedic usage, lexical soma, case and deserving relation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.137.htm
theorem exactSoma : RuleExact "4.4.137" (run worthy) worthySpec := by
  refine ⟨?_,⟨⟨vword "soma" .acc .deserves,.ya⟩,by decide⟩,
    ⟨⟨vword "soma" .acc .deserves,.yat⟩,by decide⟩⟩
  intro q
  simp [worthy,forWords_iff,worthySpec]

/- The four mayaṭ readings are distinguished as in Nyāsa, including
their three different case frames. The group extension for vasu
uses the genitive. Later supplementary svārtha prescriptions for
chandas and vasu are distinct. -/
inductive Material where
  | comingFrom | modification | part | predominant | group | other
  deriving DecidableEq

abbrev Matter := Query (Base × Material) B094.Affix

def maya (x : Base × Material) : Bool :=
  match x.2 with
  | .comingFrom => vedicAt .abl x.1
  | .modification | .part => vedicAt .gen x.1
  | .predominant => vedicAt .nom x.1
  | _ => false

def Maya (x : Base × Material) : Prop :=
  (x.2 = .comingFrom ∧ Vedic .abl x.1) ∨
  ((x.2 = .modification ∨ x.2 = .part) ∧ Vedic .gen x.1) ∨
  (x.2 = .predominant ∧ Vedic .nom x.1)

theorem maya_iff (x : Base × Material) : maya x ↔ Maya x := by
  cases h : x.2 <;> simp [maya,Maya,h,vedic_iff]

def matter (w : String) (a : B094.Affix) (x : Base × Material) :=
  give (x.1.word == w && maya x) [a]

def somaSpec (q : Matter) : Prop :=
  q.input.1.word = "soma" ∧ Maya q.input ∧ q.result = .ya
def madhuSpec (q : Matter) : Prop :=
  q.input.1.word = "madhu" ∧ Maya q.input ∧ q.result = .yat

-- coverage: 4.4.138 | exactSomaMatter | Extend ya on soma to the four mayaṭ readings with their respective cases.
-- reading: 4.4.138 | exactSomaMatter | Kāśikā and Nyāsa assigning ablative for origin, genitive for modification or part and nominative for predominance | Vedic designation, lexical identity, source case and intended relation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.138.htm
theorem exactSomaMatter : RuleExact "4.4.138" (run (matter "soma" .ya)) somaSpec := by
  refine ⟨?_,⟨⟨(hymn "soma" .abl,.comingFrom),.ya⟩,by decide⟩,
    ⟨⟨(hymn "soma" .acc,.comingFrom),.ya⟩,by decide⟩⟩
  intro q
  simp [run_iff,matter,give_iff,maya_iff,somaSpec,and_assoc]

-- coverage: 4.4.139 | exactHoneyMatter | Give yat on madhu in the mayaṭ readings with the inherited case distribution.
-- reading: 4.4.139 | exactHoneyMatter | Kāśikā ending the ya prescription and retaining mayaṭ meanings as interpreted at 4.4.138 | Vedic designation, lexical identity, source case and intended relation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.139.htm
theorem exactHoneyMatter : RuleExact "4.4.139" (run (matter "madhu" .yat)) madhuSpec := by
  refine ⟨?_,⟨⟨(hymn "madhu" .gen,.part),.yat⟩,by decide⟩,
    ⟨⟨(hymn "madhu" .gen,.part),.ya⟩,by decide⟩⟩
  intro q
  simp [run_iff,matter,give_iff,maya_iff,madhuSpec,and_assoc]

def vasu (x : Base × Material) : List B094.Affix :=
  give (x.1.word == "vasu" && (maya x || (x.2 == .group && vedicAt .gen x.1))) [.yat]

def vasuSpec (q : Matter) : Prop :=
  q.input.1.word = "vasu" ∧ (Maya q.input ∨ (q.input.2 = .group ∧ Vedic .gen q.input.1)) ∧
    q.result = .yat

-- coverage: 4.4.140 | exactVasu | Give yat on vasu for a collection and in all four retained mayaṭ relations.
-- reading: 4.4.140 | exactVasu | Kāśikā on ca retaining mayaṭ with appropriate cases, separating the svārtha supplements | Vedic designation, lexical identity, source case and intended relation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.140.htm
theorem exactVasu : RuleExact "4.4.140" (run vasu) vasuSpec := by
  refine ⟨?_,⟨⟨(hymn "vasu" .gen,.group),.yat⟩,by decide⟩,
    ⟨⟨(hymn "vasu" .nom,.group),.yat⟩,by decide⟩⟩
  intro q
  simp [run_iff,vasu,give_iff,maya_iff,vedic_iff,vasuSpec,and_assoc]

/- The svārtha operations take the uninflected source as a citation.
The two sense IDs belong to the analysis of the base and the requested
designation. The subsequent operations resume genitive support. -/
structure SameSense where
  base : Base
  original : Nat
  intended : Nat

abbrev Own := Query SameSense B095.Affix

def self (keys : List String) (a : B095.Affix) (x : SameSense) :=
  give (vedicAt .citation x.base && x.original == x.intended && keys.contains x.base.word) [a]

def starSpec (q : Own) : Prop :=
  Vedic .citation q.input.base ∧ q.input.original = q.input.intended ∧
    q.input.base.word = "nakṣatra" ∧ q.result = .gha

def allSpec (q : Own) : Prop :=
  Vedic .citation q.input.base ∧ q.input.original = q.input.intended ∧
    (q.input.base.word = "sarva" ∨ q.input.base.word = "deva") ∧ q.result = .tatil

-- coverage: 4.4.141 | exactStar | Grant gha on the word nakṣatra in its own sense.
-- reading: 4.4.141 | exactStar | Kāśikā on svārtha ending the collection reading | Vedic designation, lexical citation and independent sense identities | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactStar : RuleExact "4.4.141" (run (self ["nakṣatra"] .gha)) starSpec := by
  refine ⟨?_,⟨⟨⟨hymn "nakṣatra" .citation,1,1⟩,.gha⟩,by decide⟩,
    ⟨⟨⟨hymn "nakṣatra" .citation,1,2⟩,.gha⟩,by decide⟩⟩
  intro q
  simp [run_iff,self,give_iff,vedic_iff,starSpec,and_assoc]

-- coverage: 4.4.142 | exactAll | Grant tātil separately on sarva and deva in the stem's own sense.
-- reading: 4.4.142 | exactAll | Kāśikā on two independent sources in svārtha | Vedic designation, lexical citation and sense identities | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactAll : RuleExact "4.4.142" (run (self ["sarva","deva"] .tatil)) allSpec := by
  refine ⟨?_,⟨⟨⟨hymn "deva" .citation,2,2⟩,.tatil⟩,by decide⟩,
    ⟨⟨⟨hymn "sarvadeva" .citation,2,2⟩,.tatil⟩,by decide⟩⟩
  intro q
  simp [run_iff,self,give_iff,vedic_iff,allSpec,and_assoc]

abbrev Result := Query (Base × B095.VedicSense) B095.Affix

def wellBeing (s : B095.VedicSense) (x : Base × B095.VedicSense) :=
  give (vedicAt .gen x.1 && x.2 == s) (B095.vedic .vedic x.1.word s)

def GoodTerm (b : Base) := b.word = "śiva" ∨ b.word = "śam" ∨ b.word = "ariṣṭa"

def makerSpec (q : Result) : Prop :=
  Vedic .gen q.input.1 ∧ q.input.2 = .maker ∧ GoodTerm q.input.1 ∧ q.result = .tatil
def stateSpec (q : Result) : Prop :=
  Vedic .gen q.input.1 ∧ q.input.2 = .state ∧ GoodTerm q.input.1 ∧ q.result = .tatil

theorem choose_iff (p : Prop) [Decidable p] (a : B095.Affix) :
    a ∈ (if p then [B095.Affix.tatil] else []) ↔ p ∧ a = .tatil := by
  by_cases h : p <;> simp [h]

-- coverage: 4.4.143 | exactMaker | Give tātil on śiva, śam and ariṣṭa for the producer of the denoted good.
-- reading: 4.4.143 | exactMaker | Kāśikā taking kara as the maker and recovering the genitive from the relation | Vedic designation, lexical citation, genitive support and intended agent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactMaker : RuleExact "4.4.143" (run (wellBeing .maker)) makerSpec := by
  refine ⟨?_,⟨⟨(hymn "śam" .gen,.maker),.tatil⟩,by decide⟩,
    ⟨⟨(hymn "śam" .acc,.maker),.tatil⟩,by decide⟩⟩
  intro q
  simp [run_iff,wellBeing,give_iff,vedic_iff,B095.vedic,choose_iff,makerSpec,GoodTerm,and_assoc]

-- coverage: 4.4.144 | exactState | Extend tātil to the abstract state on the same three genitives.
-- reading: 4.4.144 | exactState | Kāśikā on bhāva at the end of the Vedic section with the agent use still licensed independently | Vedic designation, lexical identity, genitive case and intended abstraction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactState : RuleExact "4.4.144" (run (wellBeing .state)) stateSpec := by
  refine ⟨?_,⟨⟨(hymn "ariṣṭa" .gen,.state),.tatil⟩,by decide⟩,
    ⟨⟨(term "ariṣṭa" .gen,.state),.tatil⟩,by decide⟩⟩
  intro q
  simp [run_iff,wellBeing,give_iff,vedic_iff,B095.vedic,choose_iff,stateSpec,GoodTerm,and_assoc]

end Panini.Certified.Fitness
