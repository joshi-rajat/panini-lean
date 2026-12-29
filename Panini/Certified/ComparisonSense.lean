import Panini.RuleExact
import Panini.Batch.B100
import Panini.Batch.B101

/-!
# Meaning and case in the last part of 5.1

These certificates test individual taddhita operations. They assume
an analysed paraphrase and query the derivative branch (4.1.82).
The first supporting expression is supplied in its cited sense.
The case is its role in that paraphrase. Intended relations are part of
the analysis, as are lexical classes and compound constituents. Lexical
keys use normalized IAST. Operations give the actual marked suffix,
including any local replacement. Inflection of the result is separate.
General proposals are visible before narrower prescriptions. Where the
operation itself blocks an alternative, the exclusion is explicit.

References use the numbering of tools/sutras.tsv and the Kāśikā in the
Puṣpā edition. In the Sanskrit Documents collection the Kāśikā subheading
often has our numbering even where the displayed sūtra number differs.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.118.htm
-/

namespace Panini.Certified.ComparisonSense
open Batch
open B101 (Case Source Proposal)

structure Query (X Y : Type) where
  input : X
  result : Y

variable {X Y : Type}

def run [DecidableEq Y] (build : X → List Y) (q : Query X Y) :=
  (build q.input).contains q.result

theorem run_iff [DecidableEq Y] (build : X → List Y) (q : Query X Y) :
    run build q ↔ q.result ∈ build q.input := by simp [run]

def give (b : Bool) (options : List Y) := if b then options else []

theorem give_iff (b : Bool) (ys : List Y) (y : Y) :
    y ∈ give b ys ↔ b ∧ y ∈ ys := by cases b <;> simp [give]

/-!
## The four vati rules

Nodes distinguish actions, qualities and entities in the interpretation.
The model node is the correlate evoked in context by the support,
including an activity inferred through an agent (the brahmin's study)
or a thing through a place or owner (Mathurā's wall, Devadatta's cows).
The target is what is compared, or what merits the object. An edge
represents a relation in the intended paraphrase. In particular two
actions need not be literally identical to stand in comparison.
A nominally presented result counts as an entity when the action
itself is not at issue, following the Nyāsa on 5.1.115.

For 5.1.117 arha is predicated of the action. The preceding rule
interrupts the action restriction, which returns here. For 5.1.118
the upasarga has independent verbal force including a participant.
The predicate is understood, with no separate verb expressing it
in that construction. Unrelated verbs in the sentence are immaterial.
-/

inductive Node where
  | act (id : Nat)
  | quality (id : Nat)
  | entity (id : Nat)
  deriving DecidableEq

def acting : Node → Bool
  | .act _ => true
  | _ => false

def Action (n : Node) := ∃ i, n = .act i

theorem acting_iff (n : Node) : acting n ↔ Action n := by
  cases n <;> simp [acting,Action]

inductive Edge where
  | tulya | iva | merits
  deriving DecidableEq

structure Reading where
  word : String
  support : Source
  model : Node
  target : Node
  relations : List (Edge × Node × Node) := []
  vedic : Bool := false
  separatePredicate : Bool := false
  participants : List (Node × Nat) := []

abbrev VatiQuery := Query Reading Proposal

def matchesEdge (r : Edge) (x : Reading) :=
  x.relations.contains (r,x.target,x.model)

def Linked (r : Edge) (x : Reading) := (r,x.target,x.model) ∈ x.relations

def tulya (x : Reading) : List Proposal :=
  give (x.support == .nominal .instr && matchesEdge .tulya x &&
    acting x.model && acting x.target) [(x.word,.vati)]

def tulyaSpec (q : VatiQuery) : Prop :=
  let x := q.input
  x.support = .nominal .instr ∧ Linked .tulya x ∧ Action x.model ∧
    Action x.target ∧ q.result = (x.word,.vati)

def link (w : String) (c : Case) (r : Edge) (m t : Node) : Reading :=
  {word := w, support := .nominal c, model := m, target := t, relations := [(r,t,m)]}

-- coverage: 5.1.115 | exactAction | Vati requires instrumental support and an intended tulya comparison between actions.
-- reading: 5.1.115 | exactAction | Kāśikā and Nyāsa including activity inferred through the standard, excluding mere qualities and possessions | Case, semantic nodes evoked by both sides and relation in the paraphrase | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.115.htm
theorem exactAction : RuleExact "5.1.115" (run tulya) tulyaSpec := by
  refine ⟨?_,⟨⟨link "brāhmaṇa" .instr .tulya (.act 1) (.act 2),("brāhmaṇa",.vati)⟩,by decide⟩,
    ⟨⟨link "putra" .instr .tulya (.quality 1) (.quality 2),("putra",.vati)⟩,by decide⟩⟩
  intro q
  simp [run_iff,tulya,give_iff,tulyaSpec,matchesEdge,Linked,acting_iff,and_assoc]

def similar (x : Reading) :=
  give (matchesEdge .iva x) (B101.compareVati x.word x.support .iva x.vedic).toList

def similarSpec (q : VatiQuery) : Prop :=
  let x := q.input
  Linked .iva x ∧ (x.support = .nominal .loc ∨ x.support = .nominal .gen) ∧
    q.result = (x.word,.vati)

-- coverage: 5.1.116 | exactIva | Vati applies in the iva relation to locative and genitive supports without an action requirement.
-- reading: 5.1.116 | exactIva | Kāśikā and Bālamanoramā on the wall and cattle constructions, suspending kriyā cet | Support identified with its case in the comparison and contextual correlate | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.116.htm
theorem exactIva : RuleExact "5.1.116" (run similar) similarSpec := by
  refine ⟨?_,⟨⟨link "mathurā" .loc .iva (.entity 1) (.entity 2),("mathurā",.vati)⟩,by decide⟩,
    ⟨⟨link "mathurā" .instr .iva (.entity 1) (.entity 2),("mathurā",.vati)⟩,by decide⟩⟩
  intro q
  cases h : q.input.support with
  | nominal c => cases c <;>
      simp [run_iff,similar,give_iff,similarSpec,matchesEdge,Linked,h,B101.compareVati]
  | upasarga => simp [run_iff,similar,give_iff,similarSpec,h,B101.compareVati]

def deserving (x : Reading) :=
  give (matchesEdge .merits x)
    (B101.compareVati x.word x.support (.worthy (acting x.target)) x.vedic).toList

def deservingSpec (q : VatiQuery) : Prop :=
  let x := q.input
  Linked .merits x ∧ x.support = .nominal .acc ∧ Action x.target ∧
    q.result = (x.word,.vati)

-- coverage: 5.1.117 | exactArha | Vati requires an accusative object and an action deserving that object.
-- reading: 5.1.117 | exactArha | Nyāsa and Bālamanoramā resuming the action condition for the subject of arhati | Case in the paraphrase, intended object and deserving subject | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.117.htm
theorem exactArha : RuleExact "5.1.117" (run deserving) deservingSpec := by
  refine ⟨?_,⟨⟨link "rājan" .acc .merits (.entity 1) (.act 2),("rājan",.vati)⟩,by decide⟩,
    ⟨⟨link "rājan" .acc .merits (.entity 1) (.entity 2),("rājan",.vati)⟩,by decide⟩⟩
  intro q
  simp only [run_iff,deserving,give_iff,deservingSpec,← acting_iff]
  cases h : q.input.support with
  | nominal c => cases c <;> cases acting q.input.target <;>
      simp [h,matchesEdge,Linked,B101.compareVati]
  | upasarga => simp [h,matchesEdge,Linked,B101.compareVati]

def independent (x : Reading) :=
  give (x.target == x.model && acting x.model && !x.separatePredicate)
    (B101.compareVati x.word x.support
      (.rootMeaning (x.participants.any fun p => p.1 == x.model)) x.vedic).toList

def independentSpec (q : VatiQuery) : Prop :=
  let x := q.input
  x.target = x.model ∧ Action x.model ∧ x.separatePredicate = false ∧
    x.support = .upasarga ∧ x.vedic ∧ (∃ i, (x.model,i) ∈ x.participants) ∧
    q.result = (x.word,.vati)

def ud : Reading :=
  {word := "ud", support := .upasarga, model := .act 0, target := .act 0,
   vedic := true, participants := [(.act 0,1)]}

theorem free_vati (w : String) (s : Source) (p v : Bool) (y : Proposal) :
    y ∈ (B101.compareVati w s (.rootMeaning p) v).toList ↔
      s = .upasarga ∧ v ∧ p ∧ y = (w,.vati) := by
  cases s <;> cases p <;> cases v <;> simp [B101.compareVati]

-- coverage: 5.1.118 | exactPreverb | Grant svārtha vati on a Vedic upasarga independently expressing verbal meaning with a participant.
-- reading: 5.1.118 | exactPreverb | Kāśikā and Nyāsa on sasādhana dhātvartha with the action word unexpressed | Upasarga status, register, interpretation with participant links and whether that predicate is overt | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.118.htm
theorem exactPreverb : RuleExact "5.1.118" (run independent) independentSpec := by
  refine ⟨?_,⟨⟨ud,("ud",.vati)⟩,by decide⟩,
    ⟨⟨{ud with participants := [(.act 2,1)]},("ud",.vati)⟩,by decide⟩⟩
  intro q
  rw [run_iff,independent,give_iff,free_vati]
  simp [acting_iff,independentSpec,List.any_eq_true,Prod.exists,and_assoc]


/-!
## Offerings, suitability, time and purpose

The relation in each paraphrase is directed from the referent of
the derivative to the supporting expression. For example the bow
is capable of the work, and the face is enhanced by the earrings.
The latter sense requires guṇotkarṣa, a positive improvement.
Relations label semantic facts. The same relation can occur with
different cases and in different lexical prescriptions.

For 5.1.96 we transfer the actual suffix proposals from a prior
tatra-bhava analysis, keyed by the relevant temporal term. Thus the
helper accepts arbitrary marked suffixes, including all the alternatives
in that analysis. Kāśikā and Nyāsa at 5.1.20 restrict the use of a
numeral compound's final time word to a base free of prior terminal luk.
This concerns tadantavidhi. A direct temporal reading for the whole
stem has its own key and must have its own supporting grant. Later,
Nyāsa at 5.1.96 transfers the suffix alone. In particular subsequent
dvigu luk in a source derivation is not transferred.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.20.htm

Kāśikā's yogavibhāga additionally retains the grant
on sacrifice names for what is given there. This differs from the
reading requiring the gift itself to be made there.
-/

open B100 (Referent Relation Precedent)

inductive Sense where
  | fee | given | obligation | improvement | ability
  | arrived | extendedDuration | purpose | other
  deriving DecidableEq

structure Clause where
  word : String
  role : Relation
  meaning : Sense
  bearer : Relation := .genitive
  denotes : Referent := .other
  ritualName : Bool := false
  temporal : Bool := false
  numeralFinalTime : Option String := none
  baseEndsInLuk : Bool := false
  bhava : List (String × String) := []
  disregard : Bool := false
  vedic : Bool := false
  preceding : Precedent := .bare

abbrev AffixQuery := Query Clause String

def under (c : Relation) (s : Sense) (x : Clause) :=
  x.role == c && x.meaning == s

def bill (x : Clause) :=
  give (under .genitive .fee x && x.ritualName) ["ṭhañ"]

def billSpec (q : AffixQuery) : Prop :=
  q.input.role = .genitive ∧ q.input.meaning = .fee ∧ q.input.ritualName ∧ q.result = "ṭhañ"

-- coverage: 5.1.95 | exactFee | Ṭhañ expresses the sacrificial fee on a genitive sacrifice name, including nontemporal names.
-- reading: 5.1.95 | exactFee | Kāśikā taking ākhyā to include names independent of duration | Sacrifice designation, case and fee interpretation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactFee : RuleExact "5.1.95" (run bill) billSpec := by
  refine ⟨?_,⟨⟨{word := "agniṣṭoma",role := .genitive,meaning := .fee,ritualName := true},
      "ṭhañ"⟩,by decide⟩,
    ⟨⟨{word := "māsa",role := .genitive,meaning := .fee,temporal := true},"ṭhañ"⟩,by decide⟩⟩
  intro q
  simp [run_iff,bill,give_iff,under,billSpec,and_assoc]

def event (x : Clause) := [Sense.given,.obligation].contains x.meaning
def Event (x : Clause) : Prop := x.meaning = .given ∨ x.meaning = .obligation

theorem event_iff (x : Clause) : event x ↔ Event x := by simp [event,Event]

def transfer (x : Clause) :=
  let times := give x.temporal [x.word] ++ give (!x.baseEndsInLuk) x.numeralFinalTime.toList
  let inherited := (x.bhava.filter fun p => times.contains p.1).map Prod.snd
  give (x.role == .locative) (give (event x) inherited ++
    give (x.ritualName && x.meaning == .given) ["ṭhañ"])

def transferSpec (q : AffixQuery) : Prop :=
  let x := q.input
  x.role = .locative ∧
    ((Event x ∧ ∃ w, (w,q.result) ∈ x.bhava ∧
        ((x.temporal ∧ w = x.word) ∨ (x.baseEndsInLuk = false ∧ x.numeralFinalTime = some w))) ∨
     (x.ritualName ∧ x.meaning = .given ∧ q.result = "ṭhañ"))

def spring : Clause :=
  {word := "vasanta", role := .locative, meaning := .obligation, temporal := true,
   bhava := [("vasanta","aṇ"),("vasanta","ṭhañ"),("prāvṛṣ","eṇya")]}

-- coverage: 5.1.96 | exactTransfer | Transfer corresponding temporal bhava suffixes for gifts or duties and give ṭhañ on a sacrifice name for gifts there.
-- reading: 5.1.96 | exactTransfer | Kāśikā with yogavibhāga and 5.1.20 aluki, Nyāsa transferring the suffix alone | Locative relation, time or sacrifice analysis, final time term of a numeral compound, terminal luk history on the base and independent bhava proposals before deletion | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.96.htm
theorem exactTransfer : RuleExact "5.1.96" (run transfer) transferSpec := by
  refine ⟨?_,⟨⟨spring,"aṇ"⟩,by decide⟩,⟨⟨spring,"eṇya"⟩,by decide⟩⟩
  intro q
  simp [run_iff,transfer,transferSpec,event_iff,give_iff,Prod.exists,and_assoc]

example : transfer spring = ["aṇ","ṭhañ"] := by decide

def twoMonths : Clause :=
  {word := "dvimāsa", role := .locative, meaning := .given, numeralFinalTime := some "māsa",
   bhava := [("māsa","ṭhañ")]}

theorem priorDeletionControl :
    transfer twoMonths = ["ṭhañ"] ∧ transfer {twoMonths with baseEndsInLuk := true} = [] ∧
    transfer {twoMonths with role := .instrumental} = [] := by decide

theorem noBorrowingAfterLuk (x : Clause) (h : x.baseEndsInLuk) :
    transfer x = transfer {x with numeralFinalTime := none} := by
  simp [transfer,h,give,event]

def dawnList := ["vyuṣṭa","nitya","niṣkramaṇa","praveśana","tīrtha","saṃbhrama",
  "āstaraṇa","saṃgrāma","saṃghāta","agnipada","pīlumūla","pravāsa","upasaṃkramaṇa"]

def atEvent (x : Clause) :=
  give (event x && x.role == .locative && dawnList.contains x.word) ["aṇ"]

def atEventSpec (q : AffixQuery) : Prop :=
  Event q.input ∧ q.input.role = .locative ∧ q.input.word ∈ dawnList ∧ q.result = "aṇ"

-- coverage: 5.1.97 | exactDawn | Aṇ on the locative vyuṣṭādi series for either a gift or a duty.
-- reading: 5.1.97 | exactDawn | Kāśikā including agnipada and pīlumūla in the gaṇa and ending the time restriction | Citation in that sense, case and gift or duty relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactDawn : RuleExact "5.1.97" (run atEvent) atEventSpec := by
  refine ⟨?_,⟨⟨{word := "agnipada",role := .locative,meaning := .given},"aṇ"⟩,by decide⟩,
    ⟨⟨{word := "nitya",role := .instrumental,meaning := .obligation},"aṇ"⟩,by decide⟩⟩
  intro q
  simp [run_iff,atEvent,give_iff,event_iff,atEventSpec,and_assoc]

def means (x : Clause) :=
  give (event x)
    (give (x.role == .manner && x.word == "yathākathāca" && x.disregard) ["ṇa"] ++
     give (x.role == .instrumental && x.word == "hasta") ["yat"])

def meansSpec (q : AffixQuery) : Prop :=
  let x := q.input
  Event x ∧
   ((x.role = .manner ∧ x.word = "yathākathāca" ∧ x.disregard ∧ q.result = "ṇa") ∨
    (x.role = .instrumental ∧ x.word = "hasta" ∧ q.result = "yat"))

-- coverage: 5.1.98 | exactMeans | Pair ṇa with yathākathāca in disregard and yat with instrumental hasta in each gift and duty reading.
-- reading: 5.1.98 | exactMeans | Kāśikā and Nyāsa with instrumental force on the indeclinable phrase and ordered distribution by base alone | Manner role denotes uninflected instrumental force, lexical identity and intended relation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.98.htm
theorem exactMeans : RuleExact "5.1.98" (run means) meansSpec := by
  refine ⟨?_,⟨⟨{word := "hasta",role := .instrumental,meaning := .given},"yat"⟩,by decide⟩,
    ⟨⟨{word := "yathākathāca",role := .manner,meaning := .given},"ṇa"⟩,by decide⟩⟩
  intro q
  simp [run_iff,means,give_iff,event_iff,meansSpec,and_assoc]

/-- Case and relation control an offer made by a lexical rule. -/
def offer (role : Relation) (sense : Sense) (test : Clause → Bool) (suffixes : List String)
    (x : Clause) := give (under role sense x && test x) suffixes

theorem offer_iff (c : Relation) (s : Sense) (t : Clause → Bool) (as_ : List String)
    (q : AffixQuery) :
    run (offer c s t as_) q ↔
      q.input.role = c ∧ q.input.meaning = s ∧ t q.input ∧ q.result ∈ as_ := by
  simp [run_iff,offer,give_iff,under,and_assoc]

def improved := offer .instrumental .improvement (fun _ => true) ["ṭhañ"]
def special := offer .instrumental .improvement (fun x => ["karman","veṣa"].contains x.word) ["yat"]

def improvedSpec (q : AffixQuery) : Prop :=
  q.input.role = .instrumental ∧ q.input.meaning = .improvement ∧ q.result = "ṭhañ"

def specialSpec (q : AffixQuery) : Prop :=
  q.input.role = .instrumental ∧ q.input.meaning = .improvement ∧
    (q.input.word = "karman" ∨ q.input.word = "veṣa") ∧ q.result = "yat"

-- coverage: 5.1.99 | exactImproved | Give the general ṭhañ proposal on instrumental support in the enhancement sense.
-- reading: 5.1.99 | exactImproved | Kāśikā taking sampatti as increase in excellence, before the lexical replacement | Instrumental relation and contextual enhancement of the referent by its support | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactImproved : RuleExact "5.1.99" (run improved) improvedSpec := by
  refine ⟨?_,⟨⟨{word := "vastrayuga",role := .instrumental,meaning := .improvement},"ṭhañ"⟩,by decide⟩,
    ⟨⟨{word := "vastrayuga",role := .instrumental,meaning := .given},"ṭhañ"⟩,by decide⟩⟩
  intro q
  simp [improved,offer_iff,improvedSpec]

-- coverage: 5.1.100 | exactGarment | Replace the enhancement suffix by yat on instrumental karman or veṣa.
-- reading: 5.1.100 | exactGarment | Kāśikā retaining sampādini for both words with either word separately | Lexical identities, instrumental support and enhancement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactGarment : RuleExact "5.1.100" (run special) specialSpec := by
  refine ⟨?_,⟨⟨{word := "veṣa",role := .instrumental,meaning := .improvement},"yat"⟩,by decide⟩,
    ⟨⟨{word := "karman",role := .instrumental,meaning := .improvement},"ṭhañ"⟩,by decide⟩⟩
  intro q
  simp [special,offer_iff,specialSpec]

def suffering := ["saṃtāpa","saṃnāha","saṃgrāma","saṃyoga","saṃparāya","saṃpeṣa",
  "niṣpeṣa","nisarga","asarga","visarga","upasarga","upavāsa","pravāsa","saṃghāta",
  "saṃmodana"]
def foods := ["saktu","māṃsa","odana","saktumāṃsaudana"]

def capable := offer .dative .ability (fun x => (suffering ++ foods).contains x.word) ["ṭhañ"]
def yoga := offer .dative .ability (fun x => x.word == "yoga") ["yat","ṭhañ"]
def bow := offer .dative .ability (fun x => x.word == "karman" && x.denotes == .bow) ["ukañ"]

def capableSpec (q : AffixQuery) : Prop :=
  let w := q.input.word
  q.input.role = .dative ∧ q.input.meaning = .ability ∧
    (w ∈ suffering ∨ w = "saktu" ∨ w = "māṃsa" ∨ w = "odana" ∨ w = "saktumāṃsaudana") ∧
      q.result = "ṭhañ"

def yogaSpec (q : AffixQuery) : Prop :=
  q.input.role = .dative ∧ q.input.meaning = .ability ∧ q.input.word = "yoga" ∧
    (q.result = "yat" ∨ q.result = "ṭhañ")

def bowSpec (q : AffixQuery) : Prop :=
  q.input.role = .dative ∧ q.input.meaning = .ability ∧ q.input.word = "karman" ∧
    q.input.denotes = .bow ∧ q.result = "ukañ"

-- coverage: 5.1.101 | exactCapable | Give ṭhañ for capacity towards a dative saṃtāpādi object including the joint and separate food terms.
-- reading: 5.1.101 | exactCapable | Kāśikā with Nyāsa on the gaṇasūtra admitting saktumāṃsaudana whole and each of its three components | Lexical identity with normalized anusvāra, ability relation and case | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.101.htm
theorem exactCapable : RuleExact "5.1.101" (run capable) capableSpec := by
  refine ⟨?_,⟨⟨{word := "odana",role := .dative,meaning := .ability},"ṭhañ"⟩,by decide⟩,
    ⟨⟨{word := "saktumāṃsaudana",role := .instrumental,meaning := .ability},"ṭhañ"⟩,by decide⟩⟩
  intro q
  simp [capable,offer_iff,capableSpec,foods]

-- coverage: 5.1.102 | exactYoga | Give yat and ṭhañ on dative yoga with the capacity interpretation.
-- reading: 5.1.102 | exactYoga | Kāśikā on ca retaining ṭhañ alongside the newly specified yat | Source identity, case and ability relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactYoga : RuleExact "5.1.102" (run yoga) yogaSpec := by
  refine ⟨?_,⟨⟨{word := "yoga",role := .dative,meaning := .ability},"ṭhañ"⟩,by decide⟩,
    ⟨⟨{word := "yoga",role := .dative,meaning := .purpose},"yat"⟩,by decide⟩⟩
  intro q
  simp [yoga,offer_iff,yogaSpec]

-- coverage: 5.1.103 | exactBow | Ukañ on dative karman in the capacity sense requires a bow as referent.
-- reading: 5.1.103 | exactBow | Kāśikā following conventional signification, excluding a nonbow bearer | Lexical identity, case, ability and actual kind of referent | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.103.htm
theorem exactBow : RuleExact "5.1.103" (run bow) bowSpec := by
  refine ⟨?_,⟨⟨{word := "karman",role := .dative,meaning := .ability,denotes := .bow},"ukañ"⟩,by decide⟩,
    ⟨⟨{word := "karman",role := .dative,meaning := .ability},"ukañ"⟩,by decide⟩⟩
  intro q
  simp [bow,offer_iff,bowSpec,and_assoc]

/-!
## A time that has arrived, long duration, and purpose

The temporal constructions use a common decision between five branches.
The proposal on ṛtu is observed after the Vedic exception. The other
branches have no register restriction. The rule on ṛtu concerns that
very lexical item. The separate upavastṛ supplement lies outside it.
-/

def tadAsya (x : Clause) := x.role == .nominative && x.bearer == .genitive
def Frame (x : Clause) := x.role = .nominative ∧ x.bearer = .genitive

theorem frame_iff (x : Clause) : tadAsya x ↔ Frame x := by
  simp [tadAsya,Frame]

def reading (s : Sense) : B100.Reading :=
  if s == .arrived then .arrived else
  if s == .extendedDuration then .longDuration else .other

def register (v : Bool) : B100.Register := if v then .vedic else .ordinary

theorem reading_arrived (s : Sense) : reading s = .arrived ↔ s = .arrived := by
  cases s <;> decide

theorem reading_long (s : Sense) :
    reading s = .longDuration ↔ s = .extendedDuration := by cases s <;> decide

open B100 (Plan Suffix)

/-- Extract a branch from the common procedure, preserving the actual
output. The two lexical keys are the IAST and Devanagari citations. -/
def time (key lemma : String) (a : Suffix) (x : Clause) : List Plan :=
  let out := B100.timeOf lemma x.role x.bearer (reading x.meaning) (register x.vedic)
  give (x.word == key && out == [.attach a]) out

abbrev PlanQuery := Query Clause Plan

theorem time_iff (k w : String) (a : Suffix) (q : PlanQuery) :
    run (time k w a) q ↔ q.input.word = k ∧
      B100.timeOf w q.input.role q.input.bearer (reading q.input.meaning)
        (register q.input.vedic) = [.attach a] ∧ q.result = .attach a := by
  rw [run_iff,time]
  rw [give_iff,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun h => by simp [h]

def timelySpec (q : PlanQuery) : Prop :=
  q.input.word = "samaya" ∧ Frame q.input ∧ q.input.meaning = .arrived ∧
    q.result = .attach .than

def atTime (w : String) (v : Bool := false) : Clause :=
  {word := w,role := .nominative,meaning := .arrived,vedic := v}

-- coverage: 5.1.104 | exactSamaya | Samaya takes ṭhañ when the time has come for a genitive bearer.
-- reading: 5.1.104 | exactSamaya | Kāśikā with nominative samaya and the time-arrival relation to asya | Lexeme, both paraphrase cases and intended relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactSamaya : RuleExact "5.1.104" (run (time "samaya" "समय" .than)) timelySpec := by
  refine ⟨?_,⟨⟨atTime "samaya",.attach .than⟩,by decide⟩,
    ⟨⟨{atTime "samaya" with bearer := .dative},.attach .than⟩,by decide⟩⟩
  intro q
  simp [time_iff,B100.samayaArrival,reading_arrived,timelySpec,Frame,and_assoc]

def seasonSpec (q : PlanQuery) : Prop :=
  q.input.word = "ṛtu" ∧ Frame q.input ∧ q.input.meaning = .arrived ∧
    q.input.vedic = false ∧ q.result = .attach .an

def vedicSpec (q : PlanQuery) : Prop :=
  q.input.word = "ṛtu" ∧ Frame q.input ∧ q.input.meaning = .arrived ∧
    q.input.vedic ∧ q.result = .attach .ghas

-- coverage: 5.1.105 | exactSeason | Aṇ on ṛtu for the season's arrival outside the Vedic replacement.
-- reading: 5.1.105 | exactSeason | Kāśikā after the exception in 5.1.106, excluding the separate upavastṛ supplement | Lexeme, both cases of tad asya, arrival relation and register | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactSeason : RuleExact "5.1.105" (run (time "ṛtu" "ऋतु" .an)) seasonSpec := by
  refine ⟨?_,⟨⟨atTime "ṛtu",.attach .an⟩,by decide⟩,
    ⟨⟨atTime "ṛtu" true,.attach .an⟩,by decide⟩⟩
  intro q
  cases h : q.input.vedic <;>
    simp [time_iff,B100.ordinarySeason,reading_arrived,seasonSpec,Frame,and_assoc,register,h]

-- coverage: 5.1.106 | exactVedicSeason | Replace aṇ by ghas on ṛtu for arrival in Vedic use.
-- reading: 5.1.106 | exactVedicSeason | Kāśikā retaining the lexical source and the two cases from tad asya prāptam | Lexeme, cases, arrival relation and Vedic register | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactVedicSeason : RuleExact "5.1.106" (run (time "ṛtu" "ऋतु" .ghas)) vedicSpec := by
  refine ⟨?_,⟨⟨atTime "ṛtu" true,.attach .ghas⟩,by decide⟩,
    ⟨⟨atTime "ṛtu",.attach .ghas⟩,by decide⟩⟩
  intro q
  cases h : q.input.vedic <;>
    simp [time_iff,B100.vedicSeason,reading_arrived,vedicSpec,Frame,and_assoc,register,h]

def arrivalSpec (q : PlanQuery) : Prop :=
  q.input.word = "kāla" ∧ Frame q.input ∧ q.input.meaning = .arrived ∧
    q.result = .attach .yat

def durationSpec (q : PlanQuery) : Prop :=
  q.input.word = "kāla" ∧ Frame q.input ∧ q.input.meaning = .extendedDuration ∧
    q.result = .attach .than

def longDebt : Clause := {atTime "kāla" with meaning := .extendedDuration}

-- coverage: 5.1.107 | exactKala | Give yat on the word kāla in the time-arrival construction.
-- reading: 5.1.107 | exactKala | Kāśikā taking kāla lexically in tad asya prāptam | Lexeme, nominative and genitive roles, arrival reading | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactKala : RuleExact "5.1.107" (run (time "kāla" "काल" .yat)) arrivalSpec := by
  refine ⟨?_,⟨⟨atTime "kāla",.attach .yat⟩,by decide⟩,⟨⟨longDebt,.attach .yat⟩,by decide⟩⟩
  intro q
  simp [time_iff,B100.kalaArrival,reading_arrived,arrivalSpec,Frame,and_assoc]

-- coverage: 5.1.108 | exactDuration | Give ṭhañ for a bearer characterized by an extended kāla.
-- reading: 5.1.108 | exactDuration | Kāśikā making prakṛṣṭa qualify the time, retaining tad asya and dropping the arrival condition | Lexical kāla, both roles and the long duration reading | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactDuration : RuleExact "5.1.108" (run (time "kāla" "काल" .than)) durationSpec := by
  refine ⟨?_,⟨⟨longDebt,.attach .than⟩,by decide⟩,⟨⟨atTime "kāla",.attach .than⟩,by decide⟩⟩
  intro q
  simp [time_iff,B100.kalaDuration,reading_long,durationSpec,Frame,and_assoc]

def forPurpose (test : Clause → Bool) (a : String) (x : Clause) :=
  give (tadAsya x && x.meaning == .purpose && test x) [a]

def Purpose (x : Clause) : Prop := Frame x ∧ x.meaning = .purpose

theorem purpose_iff (t : Clause → Bool) (a : String) (q : AffixQuery) :
    run (forPurpose t a) q ↔ Purpose q.input ∧ t q.input ∧ q.result = a := by
  simp [run_iff,give_iff,forPurpose,frame_iff,Purpose,and_assoc]

def aim (w : String) (d : Referent := .other) : Clause :=
  {word := w,role := .nominative,meaning := .purpose,denotes := d}

def generalSpec (q : AffixQuery) : Prop := Purpose q.input ∧ q.result = "ṭhañ"

-- coverage: 5.1.109 | exactPurpose | Give default ṭhañ when the nominative support is the purpose of the genitive bearer.
-- reading: 5.1.109 | exactPurpose | Kāśikā taking prayojanam in the continuing tad asya construction before its specializations | Both cases and actual purpose relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactPurpose :
    RuleExact "5.1.109" (run (forPurpose (fun _ => true) "ṭhañ")) generalSpec := by
  refine ⟨?_,⟨⟨aim "indramaha","ṭhañ"⟩,by decide⟩,⟨⟨longDebt,"ṭhañ"⟩,by decide⟩⟩
  intro q
  simp [purpose_iff,generalSpec]

def churning := forPurpose (fun x =>
    [("viśākhā",Referent.mantha),("āṣāḍhā",.danda)].contains (x.word,x.denotes)) "aṇ"

def churningSpec (q : AffixQuery) : Prop :=
  let x := q.input
  Purpose x ∧ ((x.word = "viśākhā" ∧ x.denotes = .mantha) ∨
    (x.word = "āṣāḍhā" ∧ x.denotes = .danda)) ∧ q.result = "aṇ"

-- coverage: 5.1.110 | exactChurning | In the purpose construction give aṇ on viśākhā for mantha and āṣāḍhā for daṇḍa.
-- reading: 5.1.110 | exactChurning | Kāśikā and Bālamanoramā taking the conventional pairs in order, separate from the cūḍādi supplement | Lexical identity, referent class, cases and purpose reading | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.110.htm
theorem exactChurning : RuleExact "5.1.110" (run churning) churningSpec := by
  refine ⟨?_,⟨⟨aim "viśākhā" .mantha,"aṇ"⟩,by decide⟩,
    ⟨⟨aim "viśākhā" .danda,"aṇ"⟩,by decide⟩⟩
  intro q
  simp [churning,purpose_iff,churningSpec]

def studyList := ["anupravacana","utthāpana","praveśana","anupraveśana","upasthāpana",
  "saṃveśana","anuveśana","anuvacana","anuvādana","anuvāsana","ārambhaṇa",
  "ārohaṇa","prarohaṇa","anvārohaṇa"]

def study := forPurpose (fun x => studyList.contains x.word) "cha"
def studySpec (q : AffixQuery) : Prop :=
  Purpose q.input ∧ q.input.word ∈ studyList ∧ q.result = "cha"

-- coverage: 5.1.111 | exactStudy | Give cha on the fourteen anupravacanādi purpose terms.
-- reading: 5.1.111 | exactStudy | Kāśikā gaṇa with normalized utthāpana and saṃveśana, keeping separately reported vārttikas outside this prescription | Lexical identity, both cases and purpose relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactStudy : RuleExact "5.1.111" (run study) studySpec := by
  refine ⟨?_,⟨⟨aim "anvārohaṇa","cha"⟩,by decide⟩,
    ⟨⟨aim "samāpana","cha"⟩,by decide⟩⟩
  intro q
  simp [study,purpose_iff,studySpec]

/-- Here the queried word is the right member of the analysed base.
Precedent records any constituent before that member, discriminating
the affix bahuc from a pada. -/
def completion := forPurpose (fun x =>
  x.word == "samāpana" && match x.preceding with
    | .pada _ => true
    | _ => false) "cha"

def completionSpec (q : AffixQuery) : Prop :=
  Purpose q.input ∧ q.input.word = "samāpana" ∧
    (∃ w, q.input.preceding = .pada w) ∧ q.result = "cha"

-- coverage: 5.1.112 | exactCompletion | Give cha in the purpose sense when samāpana has an actual preceding pada.
-- reading: 5.1.112 | exactCompletion | Kāśikā and Nyāsa retaining the preceding cha and excluding a mere bahuc prefix | Samāpana as final unit, preceding constituent analysis, cases and purpose | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.112.htm
theorem exactCompletion : RuleExact "5.1.112" (run completion) completionSpec := by
  refine ⟨?_,⟨⟨{aim "samāpana" with preceding := .pada "vyākaraṇa"},"cha"⟩,by decide⟩,
    ⟨⟨{aim "samāpana" with preceding := .bahuc},"cha"⟩,by decide⟩⟩
  intro q
  cases h : q.input.preceding <;> simp [completion,purpose_iff,completionSpec,h,and_assoc]

/-- For the alternative analysis of aikāgārikaṭ we retain ikaṭ itself
and the specially strengthened base. The ṭ marker remains available
to the feminine formation. The key ekāgāra denotes an isolated house. -/
def robbery (x : Clause) : List Plan :=
  give (tadAsya x && x.meaning == .purpose && x.word == "ekāgāra" && x.denotes == .thief)
    [.replaceAndAttach "aikāgāra" .ikat]

def robberySpec (q : PlanQuery) : Prop :=
  Purpose q.input ∧ q.input.word = "ekāgāra" ∧ q.input.denotes = .thief ∧
    q.result = .replaceAndAttach "aikāgāra" .ikat

-- coverage: 5.1.113 | exactThief | Restrict the ekāgāra purpose derivation to a thief, giving aikāgāra with ikaṭ.
-- reading: 5.1.113 | exactThief | Kāśikā's reported ikaṭ plus stipulated vṛddhi analysis with the thief restriction and eka meaning isolated | Lexeme in that sense, referent class and both roles in the purpose relation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.113.htm
theorem exactThief : RuleExact "5.1.113" (run robbery) robberySpec := by
  refine ⟨?_,⟨⟨aim "ekāgāra" .thief,.replaceAndAttach "aikāgāra" .ikat⟩,by decide⟩,
    ⟨⟨aim "ekāgāra" .mendicant,.replaceAndAttach "aikāgāra" .ikat⟩,by decide⟩⟩
  intro q
  simp [run_iff,robbery,give_iff,frame_iff,robberySpec,Purpose,and_assoc]

/-- The two ordinal positions represent birth and disappearance of
the bearer. Adjacent positions express immediate loss. -/
structure Endpoints where
  key : String
  bearer : Case
  birth : Nat
  disappearance : Nat

def instant (x : Endpoints) : List Plan :=
  give (x.key == "samānakāla" && x.bearer == .gen && x.disappearance == x.birth + 1)
    [.replaceAndAttach "ākāla" .ikat]

def instantSpec (q : Query Endpoints Plan) : Prop :=
  let x := q.input
  x.key = "samānakāla" ∧ x.bearer = .gen ∧ x.birth < x.disappearance ∧
    (¬ ∃ t : Nat, x.birth < t ∧ t < x.disappearance) ∧
    q.result = .replaceAndAttach "ākāla" .ikat

-- coverage: 5.1.114 | exactInstant | Replace samānakāla by ākāla and attach ikaṭ when disappearance immediately follows birth.
-- reading: 5.1.114 | exactInstant | Nyāsa on consecutive endpoints and Tattvabodhinī on asya, separate from the vārttika on underlying ākāla | Underlying word describing the endpoints, genitive bearer and discrete event order | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.114.htm
theorem exactInstant : RuleExact "5.1.114" (run instant) instantSpec := by
  refine ⟨?_,⟨⟨⟨"samānakāla",.gen,2,3⟩,.replaceAndAttach "ākāla" .ikat⟩,by decide⟩,
    ⟨⟨⟨"samānakāla",.gen,2,4⟩,.replaceAndAttach "ākāla" .ikat⟩,by decide⟩⟩
  intro q
  have step (a b : Nat) : b = a+1 ↔ a < b ∧ ¬ ∃ t, a < t ∧ t < b := by
    constructor
    · rintro rfl
      exact ⟨by omega,by rintro ⟨_,_,_⟩; omega⟩
    · rintro ⟨h,k⟩
      have z : ¬a+1 < b := fun ht => k ⟨a+1,by omega,ht⟩
      omega
  simp [run_iff,instant,give_iff,instantSpec,and_assoc,step]

/-!
## Abstract states and associated activities

Bhāva denotes the ground for applying the source term to something.
Karman here is the associated *activity*. The readings are alternatives,
without assigning different senses in order to the different bases.

We take the prohibition in 5.1.121 to govern the class of special
affixes introduced after it. The genitive construction continues
throughout. The new karman sense joins bhāva at 5.1.124. The exception
list uses yudha, as in the pinned text and Bālamanoramā. The Puṣpā text
of the Kāśikā has budha. A nañ-initial bahuvrīhi is a different formation
even if the input looks like a negative tatpuruṣa.

Each following special prescription contributes its own operation.
The general tva and tal choices survive independently under 5.1.120
except where expressly displaced. Only the imanic rule explicitly takes a
list of prior competing grants as well, to make its vā effect observable.
The Gana type represents independent lexical analyses, with
the gaṇasūtras included in those analyses. No membership in one list
excludes another. In particular the brāhmaṇādi class is open.
-/

open B101 (Affix Formation Weight)

inductive Interpretation where
  | ground | activity | other
  deriving DecidableEq

inductive Gana where
  | drdhadi | brahmanadi | purohitadi | yuvadi
  deriving DecidableEq

inductive Social where
  | gotra | carana | other
  deriving DecidableEq

structure Abstract where
  word : String
  role : Case := .gen
  reading : Interpretation := .ground
  formation : Formation := .single
  ending : Option String := none
  lists : List Gana := []
  color : Bool := false
  quality : Bool := false
  age : Bool := false
  livingKind : Bool := false
  mantra : Bool := false
  inCompound : Bool := false
  soundsRev : List String := []
  syllablesRev : List Weight := []
  social : Social := .other
  occasion : B101.Occasion := .ordinary
  priestlyOffice : Bool := false
  rivals : List Affix := []

abbrev AbstractQuery := Query Abstract Affix

/-- The two fields for compounding serve distinct purposes.
The formation records the actual morphology, including nañ.
The field inCompound records use of the current item in a
compound context, including prospective compounding under
the ase conditions. The ending is a morphological final member.
The social occasion is understood with reference to the very state
or activity being expressed. -/
def basic (x : Abstract) : List Affix :=
  give (x.role == .gen && x.reading == .ground) [.tva,.tal]

def basicSpec (q : AbstractQuery) : Prop :=
  q.input.role = .gen ∧ q.input.reading = .ground ∧ (q.result = .tva ∨ q.result = .tal)

-- coverage: 5.1.119 | exactGround | Offer tva and tal to express the ground of application of a genitive stem.
-- reading: 5.1.119 | exactGround | Kāśikā and Nyāsa explaining bhāva as pravṛttinimitta, before karman is added | Case and intended abstraction, distinct from unrelated meanings of bhāva | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.119.htm
theorem exactGround : RuleExact "5.1.119" (run basic) basicSpec := by
  refine ⟨?_,⟨⟨{word := "go"},.tal⟩,by decide⟩,
    ⟨⟨{word := "go",reading := .activity},.tal⟩,by decide⟩⟩
  intro q
  simp [run_iff,basic,give_iff,basicSpec,and_assoc]

def extension (x : Abstract) :=
  x.role == .gen && [Interpretation.ground,.activity].contains x.reading

def Both (x : Abstract) : Prop :=
  x.role = .gen ∧ (x.reading = .ground ∨ x.reading = .activity)

theorem extension_iff (x : Abstract) : extension x ↔ Both x := by
  simp [extension,Both]

def exceptions := ["acatura","asaṃgata","alavaṇa","avaṭa","ayudha","akata","arasa","alasa"]

def barred (x : Abstract) :=
  x.formation == .tatpurusa true && !exceptions.contains x.word

def Allowed (x : Abstract) : Prop :=
  x.formation = .tatpurusa true → x.word ∈ exceptions

theorem permitted (x : Abstract) : (!barred x) = true ↔ Allowed x := by
  by_cases h : x.formation = .tatpurusa true <;> simp [barred,Allowed,h]

/-- This is a filter for the *special* proposals of the ensuing
abstract series before a more specific prescription such as the named
negative grants of 5.1.124. It leaves the parallel tva and tal stream untouched. -/
def screened (x : Abstract) :=
  give (!barred x) x.rivals

def screenSpec (q : AbstractQuery) : Prop :=
  let w := q.input.word
  (q.input.formation = .tatpurusa true →
    w = "acatura" ∨ w = "asaṃgata" ∨ w = "alavaṇa" ∨ w = "avaṭa" ∨
    w = "ayudha" ∨ w = "akata" ∨ w = "arasa" ∨ w = "alasa") ∧ q.result ∈ q.input.rivals

-- coverage: 5.1.121 | exactScreen | Filter later abstract affix proposals on negative tatpuruṣas with exactly the eight stated exceptions.
-- reading: 5.1.121 | exactScreen | Bālamanoramā's yudha with Nyāsa on the forward restriction to the following special affixes | Actual compound analysis and competing grants of the following abstract series, excluding general tva and tal | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.121.htm
theorem exactScreen : RuleExact "5.1.121" (run screened) screenSpec := by
  refine ⟨?_,⟨⟨{word := "ayudha",formation := .tatpurusa true,rivals := [.syan]},.syan⟩,by decide⟩,
    ⟨⟨{word := "apaṭu",formation := .tatpurusa true,rivals := [.an]},.an⟩,by decide⟩⟩
  intro q
  rw [run_iff,screened,give_iff,permitted]
  simp [screenSpec,Allowed,exceptions]

def groundOnly (x : Abstract) := x.role == .gen && x.reading == .ground && !barred x

def Ground (x : Abstract) : Prop :=
  x.role = .gen ∧ x.reading = .ground ∧ Allowed x

theorem ground_iff (x : Abstract) : groundOnly x ↔ Ground x := by
  simp only [groundOnly,Bool.and_eq_true,beq_iff_eq,permitted,Ground,and_assoc]

def wide := ["pṛthu","mṛdu","mahat","paṭu","tanu","laghu","bahu","sādhu","veṇu","āśu",
  "bahula","guru","daṇḍa","ūru","khaṇḍa","caṇḍa","bāla","akiṃcana","hoḍa","pāka",
  "vatsa","manda","svādu","hrasva","dīrgha","priya","vṛṣa","ṛju","kṣipra","kṣudra"]

def optionalImanic (x : Abstract) :=
  give (groundOnly x && wide.contains x.word) (.imanic :: x.rivals)

def imanicSpec (q : AbstractQuery) : Prop :=
  Ground q.input ∧ q.input.word ∈ wide ∧ (q.result = .imanic ∨ q.result ∈ q.input.rivals)

-- coverage: 5.1.122 | exactWide | For pṛthvādi abstract states add imanic while preserving the other applicable affix choices.
-- reading: 5.1.122 | exactWide | Kāśikā Puṣpā list and Nyāsa taking vā to retain aṇ and other competitors | Genitive and bhāva analysis, lexical key, compound type and prior competing grants | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactWide : RuleExact "5.1.122" (run optionalImanic) imanicSpec := by
  refine ⟨?_,⟨⟨{word := "pṛthu",rivals := [.an]},.an⟩,by decide⟩,
    ⟨⟨{word := "mṛdu",reading := .activity},.imanic⟩,by decide⟩⟩
  intro q
  simp [run_iff,optionalImanic,give_iff,ground_iff,imanicSpec,and_assoc]

def colorOrFirm (x : Abstract) : List Affix :=
  give (groundOnly x && (x.color || x.lists.contains .drdhadi)) [.syan,.imanic]

def colorSpec (q : AbstractQuery) : Prop :=
  Ground q.input ∧ (q.input.color ∨ .drdhadi ∈ q.input.lists) ∧
    (q.result = .syan ∨ q.result = .imanic)

-- coverage: 5.1.123 | exactColor | Grant ṣyañ and imanic on specific color terms and dṛḍhādi in the bhāva sense.
-- reading: 5.1.123 | exactColor | Kāśikā taking ca to keep imanic before the extension to karman | Specific color designation or contextual dṛḍhādi membership including its gaṇasūtras, case, compound type and intended meaning | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.123.htm
theorem exactColor : RuleExact "5.1.123" (run colorOrFirm) colorSpec := by
  refine ⟨?_,⟨⟨{word := "śukla",color := true},.imanic⟩,by decide⟩,
    ⟨⟨{word := "dṛḍha",lists := [.drdhadi],reading := .activity},.imanic⟩,by decide⟩⟩
  intro q
  simp [run_iff,colorOrFirm,give_iff,ground_iff,colorSpec,and_assoc]

def scope (x : Abstract) := extension x && !barred x
def Scope (x : Abstract) := Both x ∧ Allowed x

theorem scope_iff (x : Abstract) : scope x ↔ Scope x := by
  simp only [scope,Scope,Bool.and_eq_true,extension_iff,permitted]

def assign (test : Abstract → Bool) (a : Affix) (x : Abstract) :=
  give (scope x && test x) [a]

theorem assign_iff (t : Abstract → Bool) (a : Affix) (q : AbstractQuery) :
    run (assign t a) q ↔ Scope q.input ∧ t q.input ∧ q.result = a := by
  simp [run_iff,assign,give_iff,scope_iff,and_assoc]

/- Nyāsa explains why akṣetrajña and anīśvara occur in brāhmaṇādi.
The negative-compound prohibition would otherwise apply. Use the
three express overrides identified in the Sūtrārtha commentary,
which reads apiśuna in the extended gaṇa. Each independently names
a member. This more specific step does not change the earlier list
of eight in 5.1.121. Ordinary membership by extension of the open
class is still subject to that filter. We retain the Bālamanoramā
reading of alasa already specified under 5.1.121.

https://www.ashtadhyayi.com/sutraani/5/1/124
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.124.htm
-/
def namedNegatives := ["anīśvara","akṣetrajña","apiśuna"]

def trait (x : Abstract) : List Affix :=
  give (extension x && (namedNegatives.contains x.word ||
    (!barred x && (x.quality || x.lists.contains .brahmanadi)))) [.syan]

def traitSpec (q : AbstractQuery) : Prop :=
  let x := q.input
  Both x ∧ ((x.word = "anīśvara" ∨ x.word = "akṣetrajña" ∨ x.word = "apiśuna") ∨
    (Allowed x ∧ (x.quality ∨ .brahmanadi ∈ x.lists))) ∧ q.result = .syan

-- coverage: 5.1.124 | exactTrait | Prescribe ṣyañ on quality terms and brāhmaṇādi in both bhāva and karman.
-- reading: 5.1.124 | exactTrait | Kāśikā with karman as activity, Nyāsa and the three explicit Sūtrārtha exceptions to 5.1.121, outside svārtha supplements | Quality or open brāhmaṇādi analysis, genitive, compound type and intended relation, before separate stem operations | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.124.htm
theorem exactTrait : RuleExact "5.1.124" (run trait) traitSpec := by
  refine ⟨?_,⟨⟨{word := "jaḍa",quality := true,reading := .activity},.syan⟩,by decide⟩,
    ⟨⟨{word := "brāhmaṇa",lists := [.brahmanadi],role := .loc},.syan⟩,by decide⟩⟩
  intro q
  simp only [run_iff,trait,give_iff,traitSpec,Bool.and_eq_true,Bool.or_eq_true,
    extension_iff,permitted]
  simp [namedNegatives,and_assoc]

def negative (w : String) : Abstract :=
  {word := w,formation := .tatpurusa true,lists := [.brahmanadi]}

theorem namedControls :
    trait (negative "akṣetrajña") = [.syan] ∧ trait (negative "anīśvara") = [.syan] ∧
    trait (negative "apiśuna") = [.syan] ∧
    trait {negative "akṣetrajña" with role := .loc} = [] ∧
    trait {negative "anīśvara" with reading := .other} = [] ∧
    trait {word := "apaṭu",formation := .tatpurusa true,quality := true} = [] := by decide

theorem namedOverride (x : Abstract) (h : Both x) (key : x.word ∈ namedNegatives) :
    trait x = [.syan] := by
  simp [trait,give,key,(extension_iff x).mpr h]

def theft (x : Abstract) : List Proposal :=
  (assign (fun y => y.word == "stena") .yat x).map fun a => (x.word.dropRight 2,a)

def theftSpec (q : Query Abstract Proposal) : Prop :=
  Scope q.input ∧ q.input.word = "stena" ∧ q.result = ("ste",.yat)

-- coverage: 5.1.125 | exactStena | Delete the final na unit of stena and attach yat in both abstract constructions.
-- reading: 5.1.125 | exactStena | Unsplit Kāśikā rule with Bālamanoramā on deletion of na as a unit, excluding the alternative split | Underlying lexeme, case, compound type and bhāva or activity reading | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.125.htm
theorem exactStena : RuleExact "5.1.125" (run theft) theftSpec := by
  refine ⟨?_,⟨⟨{word := "stena"},("ste",.yat)⟩,by decide⟩,
    ⟨⟨{word := "stena"},("stea",.yat)⟩,by decide⟩⟩
  intro q
  have cut : "stena".dropRight 2 = "ste" := by decide
  by_cases h : q.input.word = "stena" <;>
    simp [run_iff,theft,assign,give_iff,scope_iff,theftSpec,h,cut,List.mem_map,
      and_assoc,eq_comm (a := q.result)]

def friendSpec (q : AbstractQuery) : Prop :=
  Scope q.input ∧ q.input.word = "sakhi" ∧ q.result = .ya

-- coverage: 5.1.126 | exactFriend | Prescribe ya on sakhi for state or activity.
-- reading: 5.1.126 | exactFriend | Kāśikā prescription on sakhi, leaving the dūta and vaṇij supplement separate | Lexical, genitive, compound and semantic analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactFriend :
    RuleExact "5.1.126" (run (assign (fun x => x.word == "sakhi") .ya)) friendSpec := by
  refine ⟨?_,⟨⟨{word := "sakhi"},.ya⟩,by decide⟩,⟨⟨{word := "sakhi"},.yat⟩,by decide⟩⟩
  intro q
  simp [assign_iff,friendSpec]

def kin := assign (fun x => ["kapi","jñāti"].contains x.word) .dhak
def kinSpec (q : AbstractQuery) : Prop :=
  Scope q.input ∧ (q.input.word = "kapi" ∨ q.input.word = "jñāti") ∧ q.result = .dhak

-- coverage: 5.1.127 | exactKin | Give ḍhak separately to kapi and jñāti with either bhāva or activity.
-- reading: 5.1.127 | exactKin | Kāśikā rejecting ordered pairing of stems with meanings throughout this series | Lexical, case, compound and semantic analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactKin : RuleExact "5.1.127" (run kin) kinSpec := by
  refine ⟨?_,⟨⟨{word := "kapi",reading := .activity},.dhak⟩,by decide⟩,
    ⟨⟨{word := "jñāti",reading := .other},.dhak⟩,by decide⟩⟩
  intro q
  simp [kin,assign_iff,kinSpec]

def office := assign (fun x => x.ending == some "pati" ||
  (x.lists.contains .purohitadi && !(x.word == "rājan" && x.inCompound))) .yak

def officeSpec (q : AbstractQuery) : Prop :=
  let x := q.input
  Scope x ∧ (x.ending = some "pati" ∨
    (.purohitadi ∈ x.lists ∧ (x.word ≠ "rājan" ∨ x.inCompound = false))) ∧
    q.result = .yak

-- coverage: 5.1.128 | exactOffice | Give yak in either construction on pati-final stems and purohitādi with rājan restricted to noncompound use.
-- reading: 5.1.128 | exactOffice | Kāśikā with Nyāsa on rājāse and independent distribution to the two senses | Morphological ending, purohitādi membership, compound context including prospective compounding, sense and case | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.128.htm
theorem exactOffice : RuleExact "5.1.128" (run office) officeSpec := by
  refine ⟨?_,⟨⟨{word := "senāpati",ending := some "pati"},.yak⟩,by decide⟩,
    ⟨⟨{word := "rājan",lists := [.purohitadi],inCompound := true},.yak⟩,by decide⟩⟩
  intro q
  simp [office,assign_iff,officeSpec]

def songList := ["udgātṛ","unnetṛ","pratihartṛ","rathagaṇaka","pakṣigaṇaka",
  "suṣṭhu","duṣṭhu","adhvaryu","vadhū"]

def species := assign (fun x => x.livingKind || x.age || songList.contains x.word ||
  (x.word == "subhaga" && x.mantra)) .anj

def speciesSpec (q : AbstractQuery) : Prop :=
  let x := q.input
  Scope x ∧ (x.livingKind ∨ x.age ∨ x.word ∈ songList ∨ (x.word = "subhaga" ∧ x.mantra)) ∧
    q.result = .anj

-- coverage: 5.1.129 | exactSpecies | Give añ to living-kind and age terms and the udgātrādi list, restricting subhaga to mantra use.
-- reading: 5.1.129 | exactSpecies | Kāśikā gaṇa and its special mantra condition, admitting both state and activity | Living species or age designation, lexical citation, mantra context, case, formation and intended meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactSpecies : RuleExact "5.1.129" (run species) speciesSpec := by
  refine ⟨?_,⟨⟨{word := "subhaga",mantra := true},.anj⟩,by decide⟩,
    ⟨⟨{word := "subhaga"},.anj⟩,by decide⟩⟩
  intro q
  simp [species,assign_iff,speciesSpec,or_assoc]

def years := assign (fun x => x.ending == some "hāyana" ||
  (x.lists.contains .yuvadi && !(["puruṣa","hṛdaya"].contains x.word && x.inCompound))) .an

def yearsSpec (q : AbstractQuery) : Prop :=
  let x := q.input
  Scope x ∧ (x.ending = some "hāyana" ∨ (.yuvadi ∈ x.lists ∧
    ((x.word ≠ "puruṣa" ∧ x.word ≠ "hṛdaya") ∨ x.inCompound = false))) ∧ q.result = .an

-- coverage: 5.1.130 | exactYears | Give aṇ on hāyana-final stems and yuvādi including the two noncompound restrictions.
-- reading: 5.1.130 | exactYears | Nyāsa on puruṣa and hṛdaya when compounding is intended, separating the śrotriya supplement | Morphological ending, yuvādi membership, compound context, case and intended state or activity | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.130.htm
theorem exactYears : RuleExact "5.1.130" (run years) yearsSpec := by
  refine ⟨?_,⟨⟨{word := "dvihāyana",ending := some "hāyana"},.an⟩,by decide⟩,
    ⟨⟨{word := "puruṣa",lists := [.yuvadi],inCompound := true},.an⟩,by decide⟩⟩
  intro q
  simp [years,assign_iff,yearsSpec,not_or]

/- Prosodic analyses are supplied upstream. Sounds and syllable weights
are in order from the right edge. Sound labels here use the short
representative for each vowel family irrespective of length, accent
or nasalization. Thus ik includes the long counterparts. -/
def ikLight := assign (fun x =>
  x.soundsRev.head?.any (["i","u","ṛ","ḷ"].contains ·) &&
    x.syllablesRev[1]? == some .light) .an

def ikLightSpec (q : AbstractQuery) : Prop :=
  let x := q.input
  Scope x ∧ (x.soundsRev.head? = some "i" ∨ x.soundsRev.head? = some "u" ∨
      x.soundsRev.head? = some "ṛ" ∨ x.soundsRev.head? = some "ḷ") ∧
    x.syllablesRev[1]? = some .light ∧ q.result = .an

def patu : Abstract := {word := "paṭu",soundsRev := ["u","ṭ","a","p"], syllablesRev := [.light,.light]}

-- coverage: 5.1.131 | exactIk | Give aṇ on an ik-final stem with the preceding syllable light in either abstract sense.
-- reading: 5.1.131 | exactIk | Kāśikā on a light syllable before the final ik in the whole stem | Segment families and weights from phonological analysis, genitive role, formation and target meaning | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.131.htm
theorem exactIk : RuleExact "5.1.131" (run ikLight) ikLightSpec := by
  refine ⟨?_,⟨⟨patu,.an⟩,by decide⟩,
    ⟨⟨{word := "pāṇḍu",soundsRev := ["u","ḍ","ṇ","a","p"], syllablesRev := [.light,.heavy]},.an⟩,by decide⟩⟩
  intro q
  cases h : q.input.soundsRev.head? <;>
    simp [ikLight,assign_iff,ikLightSpec,h,Option.any,and_assoc]

def yHeavy := assign (fun x => x.soundsRev[1]? == some "y" &&
  x.syllablesRev[1]? == some .heavy && decide (3 ≤ x.syllablesRev.length)) .vun

def yHeavySpec (q : AbstractQuery) : Prop :=
  Scope q.input ∧ q.input.soundsRev[1]? = some "y" ∧
    (∃ last third rest, q.input.syllablesRev = last :: .heavy :: third :: rest) ∧
    q.result = .vun

theorem weight_test (ws : List Weight) :
    (ws[1]? = some .heavy ∧ 3 ≤ ws.length) ↔
    ∃ last third rest, ws = last :: .heavy :: third :: rest := by
  match ws with
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ => simp [and_comm]

def lovely : Abstract :=
  {word := "ramaṇīya",soundsRev := ["a","y","i","ṇ","a","m","a","r"],
   syllablesRev := [.light,.heavy,.light,.light]}

-- coverage: 5.1.132 | exactHeavy | Give vuñ to y-upadhā stems of at least three syllables with a heavy penultimate syllable.
-- reading: 5.1.132 | exactHeavy | Kāśikā on upottama counting from three, separating the sahāya supplement | Full segment and weight analysis, genitive, compound type and state or activity | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.132.htm
theorem exactHeavy : RuleExact "5.1.132" (run yHeavy) yHeavySpec := by
  refine ⟨?_,⟨⟨lovely,.vun⟩,by decide⟩,
    ⟨⟨{word := "kṣatriya",soundsRev := ["a","y","i","r","t","a","ṣ","k"], syllablesRev := [.light,.light,.heavy]},.vun⟩,by decide⟩⟩
  intro q
  simp [yHeavy,assign_iff,yHeavySpec,← weight_test,and_assoc]

def attractive := ["manojña","kalyāṇa","priyarūpa","chāndasa","chātra","medhāvin",
  "abhirūpa","āḍhya","kulaputra","śrotriya","cora","dhūrta","vaiśvadeva","yuvan",
  "grāmaputra","grāmakhaṇḍa","grāmakumāra","amuṣyaputra","amuṣyakula","śataputra","kuśala"]

def joint := assign (fun x => x.formation == .dvandva || attractive.contains x.word) .vun

def jointSpec (q : AbstractQuery) : Prop :=
  Scope q.input ∧ (q.input.formation = .dvandva ∨ q.input.word ∈ attractive) ∧
    q.result = .vun

-- coverage: 5.1.133 | exactJoint | Give vuñ in both senses on dvandvas and the manojñādi series without the previous shape tests.
-- reading: 5.1.133 | exactJoint | Kāśikā with both sources and its full manojñādi list | Actual compound classification, lexeme, case and intended state or activity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactJoint : RuleExact "5.1.133" (run joint) jointSpec := by
  refine ⟨?_,⟨⟨{word := "śiṣyopādhyāya",formation := .dvandva},.vun⟩,by decide⟩,
    ⟨⟨{word := "kuśala",role := .dat},.vun⟩,by decide⟩⟩
  intro q
  simp [joint,assign_iff,jointSpec]

def social := assign (fun x => x.social != .other && x.occasion != .ordinary) .vun

def socialSpec (q : AbstractQuery) : Prop :=
  let x := q.input
  Scope x ∧ (x.social = .gotra ∨ x.social = .carana) ∧
    (x.occasion = .boast ∨ x.occasion = .disparage ∨
     x.occasion = .attain ∨ x.occasion = .understand) ∧ q.result = .vun

-- coverage: 5.1.134 | exactSocial | Grant vuñ on gotra and caraṇa terms for boasting, disparaging another, attainment or knowledge of the state or practice.
-- reading: 5.1.134 | exactSocial | Kāśikā accepting both tadaveta readings and applying each occasion to bhāva and karman separately | Social category and speech situation about that very state or activity, formation and genitive role | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactSocial : RuleExact "5.1.134" (run social) socialSpec := by
  refine ⟨?_,⟨⟨{word := "gārgya",social := .gotra,occasion := .attain},.vun⟩,by decide⟩,
    ⟨⟨{word := "gārgya",social := .gotra},.vun⟩,by decide⟩⟩
  intro q
  cases h : q.input.social <;> cases k : q.input.occasion <;>
    simp [social,assign_iff,socialSpec,h,k]

def officiant := assign (fun x => x.priestlyOffice && x.word != "brahman") .cha
def supervisor := assign (fun x => x.priestlyOffice && x.word == "brahman") .tva

def officiantSpec (q : AbstractQuery) : Prop :=
  Scope q.input ∧ q.input.priestlyOffice ∧ q.input.word ≠ "brahman" ∧ q.result = .cha
def supervisorSpec (q : AbstractQuery) : Prop :=
  Scope q.input ∧ q.input.priestlyOffice ∧ q.input.word = "brahman" ∧ q.result = .tva

def priest : Abstract := {word := "brahman",priestlyOffice := true,reading := .activity}

-- coverage: 5.1.135 | exactOfficiant | Give cha to terms for hotrā officiants in either sense, after the brahman exception.
-- reading: 5.1.135 | exactOfficiant | Kāśikā taking hotrā as a specific ritual office class, after 5.1.136 | Independent hotrā classification, source term, compound, genitive and intended state or activity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactOfficiant : RuleExact "5.1.135" (run officiant) officiantSpec := by
  refine ⟨?_,⟨⟨{word := "acchāvāka",priestlyOffice := true},.cha⟩,by decide⟩,
    ⟨⟨priest,.cha⟩,by decide⟩⟩
  intro q
  simp [officiant,assign_iff,officiantSpec,and_assoc]

-- coverage: 5.1.136 | exactSupervisor | Give tva alone in place of cha and tal for the hotrā brahman, excluding the caste term.
-- reading: 5.1.136 | exactSupervisor | Kāśikā and Nyāsa limiting the tva prescription to the specific priest in both senses | Lexical and ritual-office identity, compound, genitive, bhāva or activity | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.136.htm
theorem exactSupervisor : RuleExact "5.1.136" (run supervisor) supervisorSpec := by
  refine ⟨?_,⟨⟨priest,.tva⟩,by decide⟩,
    ⟨⟨{word := "brahman"},.tva⟩,by decide⟩⟩
  intro q
  simp [supervisor,assign_iff,supervisorSpec,and_assoc]

/- The range of 5.1.120 is interpreted by its grammatical effect.
It preserves the two ordinary choices beside the specials, subject
to express displacement. We use the three lexical withdrawals
in Nyāsa at 5.1.124 and its specific displacement at kamaṇḍalu
at 5.1.130. We retain viśasti as printed in the Nyāsa. The Kāśikā
list has the distinct viśasi. These displacements leave the
special grants in place. The separate priestly brahman
rule supplies its own tva, outside this continuation.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.124.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.130.htm

The incoming special grants have already passed their own
conditions, including the negative compound filter with any
applicable override and competition among the specials. The two grants
of 4.1.87, made outside the section, are included explicitly for
bhāva. This operation does not reassess priority among the specials. -/

inductive Concurrent where
  | ordinary (a : Affix) | nanj | snanj
  deriving DecidableEq

def withdrawals := ["gaḍula","dāyāda","viśasti","kamaṇḍalu"]

def OpenPair (x : Abstract) : Prop :=
  x.word ≠ "gaḍula" ∧ x.word ≠ "dāyāda" ∧ x.word ≠ "viśasti" ∧ x.word ≠ "kamaṇḍalu"

def coexist (x : Abstract) : List Concurrent :=
  let rest := x.rivals.filter fun a => a != .tva && a != .tal
  give (extension x && !(x.priestlyOffice && x.word == "brahman"))
    (give (!withdrawals.contains x.word) [.ordinary .tva,.ordinary .tal] ++
      rest.map Concurrent.ordinary ++
      give (x.reading == .ground && x.word == "strī") [.nanj] ++
      give (x.reading == .ground && x.word == "puṃs") [.snanj])

def coexistSpec (q : Query Abstract Concurrent) : Prop :=
  let x := q.input
  Both x ∧ (x.priestlyOffice = false ∨ x.word ≠ "brahman") ∧
   ((OpenPair x ∧ (q.result = .ordinary .tva ∨ q.result = .ordinary .tal)) ∨
    (∃ a, a ∈ x.rivals ∧ a ≠ .tva ∧ a ≠ .tal ∧ q.result = .ordinary a) ∨
    (x.reading = .ground ∧ x.word = "strī" ∧ q.result = .nanj) ∨
    (x.reading = .ground ∧ x.word = "puṃs" ∧ q.result = .snanj))

-- coverage: 5.1.120 | exactCoexist | Continue tva and tal beside special grants with the four lexical withdrawals and the boundary before priestly brahman.
-- reading: 5.1.120 | exactCoexist | Kāśikā and Nyāsa including nañ and snañ by ca, karman from 5.1.124 and explicit withdrawals at 5.1.124 and 5.1.130 | Genitive abstraction or activity, lexical and office identity and the separate grants already licensed in this series | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.120.htm
theorem exactCoexist : RuleExact "5.1.120" (run coexist) coexistSpec := by
  refine ⟨?_,⟨⟨{word := "strī"},.nanj⟩,by decide⟩,⟨⟨priest,.ordinary .tal⟩,by decide⟩⟩
  intro q
  simp [run_iff,coexist,give_iff,extension_iff,coexistSpec,List.mem_map,
    and_assoc,or_assoc,eq_comm (a := q.result),withdrawals,OpenPair,not_or]

example : coexist {word := "pṛthu",rivals := [.imanic,.an]} =
    [.ordinary .tva,.ordinary .tal,.ordinary .imanic,.ordinary .an] := by decide

/-- The last prescription displaces both coexisting tal and the
ritual cha. The homonymous caste use has no such displacement. -/
theorem office_boundary (x : Abstract) (h : Scope x) (k : x.word = "brahman") :
    (x.priestlyOffice → coexist x = [] ∧ officiant x = [] ∧ supervisor x = [.tva]) ∧
    (x.priestlyOffice = false → .ordinary .tal ∈ coexist x ∧ supervisor x = []) := by
  have u := (scope_iff x).mpr h
  have v := (extension_iff x).mpr h.1
  constructor <;> intro p <;>
    simp [coexist,officiant,supervisor,assign,u,v,p,k,give,withdrawals]

def listedTrait (w : String) : Abstract := {word := w,lists := [.brahmanadi]}

def withTrait (w : String) : Abstract :=
  let x := listedTrait w
  {x with rivals := trait x}

def waterPot : Abstract := {word := "kamaṇḍalu",lists := [.yuvadi]}

theorem withdrawalControls :
    coexist (withTrait "gaḍula") = [.ordinary .syan] ∧
    coexist (withTrait "dāyāda") = [.ordinary .syan] ∧
    coexist (withTrait "viśasti") = [.ordinary .syan] ∧
    coexist {waterPot with rivals := years waterPot} = [.ordinary .an] ∧
    coexist (withTrait "brāhmaṇa") = [.ordinary .tva,.ordinary .tal,.ordinary .syan] ∧
    coexist {word := "puṃs"} = [.ordinary .tva,.ordinary .tal,.snanj] := by decide

theorem noPair (x : Abstract) (h : x.word ∈ withdrawals) :
    .ordinary .tva ∉ coexist x ∧ .ordinary .tal ∉ coexist x := by
  simp [coexist,give_iff,h,List.mem_map]

end Panini.Certified.ComparisonSense
