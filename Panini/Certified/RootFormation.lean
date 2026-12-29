import Panini.RuleExact
import Panini.Catalog
import Panini.Batch.B032

/-!
# Formation of verbal bases and the following affixes

We use the Kāśikā in the Puṣpā recension, checking the sūtra text
against tools/sutras.tsv. References below are in that numbering.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/

Each query concerns a single prescription on a grammatical analysis.
A positive answer gives its local output. The general prescriptions
are tested before subsequent exceptions. We distinguish refusing a
prescription from choosing its analytic alternative. Where the text
reports a supplement (vaktavya), the contribution of the sūtra itself
is tested first unless the reading expressly includes the supplement.
The lexical restrictions of the commentary on the intended meanings
are included. Strings naming entries identify those lexical entries,
including their traditional sense, independently of a current use.
Later marker deletion, accent changes, phonological adjustment and
inflection belong to their own rules.

Listed stems use precomposed IAST. Where syllable or segment counts
are needed, the input instead supplies individual analyzed sounds.
-/

namespace Panini.Certified.RootFormation

open Batch

structure Query (X Y : Type) where
  input : X
  output : Y

variable {X Y : Type}

def run [DecidableEq Y] (f : X → List Y) (q : Query X Y) : Bool :=
  (f q.input).contains q.output

theorem run_iff [DecidableEq Y] (f : X → List Y) (q : Query X Y) :
    run f q ↔ q.output ∈ f q.input := by simp [run]

def whenTrue (p : Bool) (xs : List Y) := if p then xs else []

theorem available (p : Bool) (xs : List Y) (y : Y) :
    y ∈ whenTrue p xs ↔ p ∧ y ∈ xs := by cases p <;> simp [whenTrue]

/-! ## The opening headings

The domain for the first heading consists of individual items
mentioned in a rule's analysis. An item may have several functions.
Check each of the five excluded functions independently, including a
change to the base (vikāra). An occurrence as a bare condition, for
instance, is distinguishable from the same material prescribed elsewhere.
For the next three headings an affix has already been identified.
The placement and initial accent are defaults before more specific
instructions such as the special position of an augment-like affix.
Pitch output records just the assignment made at this step. A wholly
consonantal affix carries no initial vowel to mark.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.4.htm
-/

inductive FunctionOfItem where
  | basis | upapada | condition | alteration | augment
  deriving DecidableEq

structure Mention where
  source : Catalog.Ref
  item : String
  uses : List FunctionOfItem

inductive Term where
  | pratyaya (text : String) | other
  deriving DecidableEq

def excluded := [FunctionOfItem.basis,.upapada,.condition,.alteration,.augment]

def designate (x : Mention) :=
  whenTrue (decide (Catalog.valid x.source) &&
    [3,4,5].contains x.source.a && x.source != ⟨3,1,1⟩ &&
    !(excluded.any x.uses.contains)) [Term.pratyaya x.item]

def designation (q : Query Mention Term) : Prop :=
  let x := q.input
  Catalog.valid x.source ∧ 3 ≤ x.source.a ∧ x.source.a ≤ 5 ∧
    x.source ≠ ⟨3,1,1⟩ ∧
    .basis ∉ x.uses ∧ .upapada ∉ x.uses ∧ .condition ∉ x.uses ∧
    .alteration ∉ x.uses ∧ .augment ∉ x.uses ∧ q.output = .pratyaya x.item

-- coverage: 3.1.1 | exactDesignation | Assign pratyaya to an enumerated item after this heading through chapter five subject to all five functional exclusions.
-- reading: 3.1.1 | exactDesignation | Kāśikā on the adhikāra with prakṛti, upapada, upādhi, vikāra and āgama excluded | Rule reference and actual functions of the individual item in its instruction | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.1.htm
theorem exactDesignation : RuleExact "3.1.1" (run designate) designation := by
  refine ⟨?_,⟨⟨⟨⟨3,1,5⟩,"san",[]⟩,.pratyaya "san"⟩,by decide⟩,
    ⟨⟨⟨⟨3,1,5⟩,"gup",[.basis]⟩,.pratyaya "gup"⟩,by decide⟩⟩
  intro q
  have range : (q.input.source.a = 3 ∨ q.input.source.a = 4 ∨ q.input.source.a = 5) ↔
      3 ≤ q.input.source.a ∧ q.input.source.a ≤ 5 := by omega
  simp [run_iff,designate,available,designation,excluded,range,and_assoc]

open B032 (Sound Pitch Marked plain markFirst)

structure Attachment where
  base : List Sound
  suffix : List Sound

def follow (x : Attachment) := [x.base ++ x.suffix]

def ordered (q : Query Attachment (List Sound)) : Prop :=
  q.output.take q.input.base.length = q.input.base ∧
  q.output.drop q.input.base.length = q.input.suffix

-- coverage: 3.1.2 | exactFollowing | Append an affix in order after the entire base without altering either.
-- reading: 3.1.2 | exactFollowing | Kāśikā's default postposition on every branch that takes an affix, including uṇādi | Analyzed base and chosen affix before individual placement overrides | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactFollowing : RuleExact "3.1.2" (run follow) ordered := by
  refine ⟨?_,⟨⟨⟨[.consonant 'k'],[.vowel 'a']⟩,[.consonant 'k',.vowel 'a']⟩,by decide⟩,
    ⟨⟨⟨[.consonant 'k'],[.vowel 'a']⟩,[.vowel 'a',.consonant 'k']⟩,by decide⟩⟩
  intro q
  simp only [run_iff,follow,List.mem_singleton,ordered]
  constructor
  · intro h
    simp [h]
  · rintro ⟨l,r⟩
    exact (List.take_append_drop q.input.base.length q.output).symm.trans (by rw [l,r])

structure Accent where
  sounds : List Sound
  sup : Bool
  pit : Bool

def marked (p : Pitch) (x : Accent) := [markFirst p x.sounds]

def Outcome (p : Pitch) (xs : List Sound) (ys : List Marked) : Prop :=
  (∃ cs : List Char, xs = cs.map Sound.consonant ∧ ys = xs.map plain) ∨
  ∃ cs : List Char, ∃ v tail, xs = cs.map Sound.consonant ++ .vowel v :: tail ∧
    ys = (cs.map Sound.consonant).map plain ++ (.vowel v,some p) :: tail.map plain

theorem mark_iff (p : Pitch) (xs : List Sound) (ys : List Marked) :
    ys = markFirst p xs ↔ Outcome p xs ys := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .inl ⟨[],rfl,rfl⟩
    | cons s ss ih =>
      cases s with
      | vowel v => exact .inr ⟨[],v,ss,rfl,rfl⟩
      | consonant c =>
        rcases ih with ⟨cs,e,h⟩ | ⟨cs,v,tail,e,h⟩
        · exact .inl ⟨c::cs,by simp [e],by simp [markFirst,h]⟩
        · exact .inr ⟨c::cs,v,tail,by simp [e],by simp [markFirst,h]⟩
  · rintro (⟨cs,rfl,rfl⟩|⟨cs,v,tail,rfl,rfl⟩)
    · induction cs with
      | nil => rfl
      | cons c cs ih => simp [markFirst,ih]
    · exact (B032.after_onset p cs v tail).symm

def acuteReading (q : Query Accent (List Marked)) :=
  Outcome .udatta q.input.sounds q.output

def lower (x : Accent) := whenTrue (x.sup || x.pit) (marked .anudatta x)

def lowReading (q : Query Accent (List Marked)) :=
  (q.input.sup ∨ q.input.pit) ∧ Outcome .anudatta q.input.sounds q.output

-- coverage: 3.1.3 | exactAcute | Mark the initial vowel of any affix udātta as the default before exceptions.
-- reading: 3.1.3 | exactAcute | Kāśikā with Nyāsa on the first vowel even for polysyllabic affixes, prior to 3.1.4 | Complete sound sequence of the identified affix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.3.htm
theorem exactAcute : RuleExact "3.1.3" (run (marked .udatta)) acuteReading := by
  refine ⟨?_,⟨⟨⟨[.vowel 'a'],false,false⟩,[(.vowel 'a',some .udatta)]⟩,by decide⟩,
    ⟨⟨⟨[.vowel 'a'],false,false⟩,[]⟩,by decide⟩⟩
  intro q
  simp only [run_iff,marked,List.mem_singleton,mark_iff,acuteReading]

-- coverage: 3.1.4 | exactLow | Assign initial anudātta in place of the preceding default on all sup or p-marked affixes.
-- reading: 3.1.4 | exactLow | Kāśikā on the exception with initial position retained as in the pinned expansion | Affix sounds, membership in sup and indicatory p | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.4.htm
theorem exactLow : RuleExact "3.1.4" (run lower) lowReading := by
  refine ⟨?_,⟨⟨⟨[.vowel 'a'],false,true⟩,[(.vowel 'a',some .anudatta)]⟩,by decide⟩,
    ⟨⟨⟨[.vowel 'a'],false,false⟩,[(.vowel 'a',some .anudatta)]⟩,by decide⟩⟩
  intro q
  simp [run_iff,lower,available,marked,mark_iff,lowReading]

/-! ## Lexical san

The four long-vowel outcomes include the local change to the
reduplicative i. In the first rule the short vowel is the ordinary
one supplied by B032. The sense restrictions are those in the
Kāśikā on the two rules. Thus absence of san in mānayati and similar
uses is explained by a different meaning. We ask for the lexical
grant in its sense and leave desiderative san to the following rule.
-/

open B032 (Root Sense)

abbrev Lexical := Query (Root × Sense) (B032.Affix × Char)

def lexical (long : Bool) (x : Root × Sense) :=
  (B032.lexicalSan x.1 x.2).toList.filter fun pair => (pair.2 == 'ī') == long

def plainSan (q : Lexical) : Prop :=
  let r := q.input.1
  let s := q.input.2
  ((r = .gup ∧ s = .ninda) ∨ (r = .tij ∧ s = .ksama) ∨
    (r = .kit ∧ s = .therapy)) ∧ q.output = (.san,B032.abhyasaVowel r)

def longSan (q : Lexical) : Prop :=
  let r := q.input.1
  let s := q.input.2
  ((r = .man ∧ s = .jijnasa) ∨ (r = .badh ∧ s = .vairupya) ∨
    (r = .dan ∧ s = .arjava) ∨ (r = .shan ∧ s = .nisana)) ∧
    q.output = (.san,'ī')

-- coverage: 3.1.5 | exactLexical | Grant lexical san for gup in censure, tij in endurance and kit in treating disease.
-- reading: 3.1.5 | exactLexical | Kāśikā's three sense pairings, prior to the separate desiderative prescription | Root identities with their respective citations and actual sense | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.5.htm
theorem exactLexical : RuleExact "3.1.5" (run (lexical false)) plainSan := by
  refine ⟨?_,⟨⟨(.gup,.ninda),.san,'u'⟩,by decide⟩,
    ⟨⟨(.gup,.therapy),.san,'u'⟩,by decide⟩⟩
  rintro ⟨⟨r,s⟩,y⟩
  cases r <;> simp +contextual [run_iff,lexical,plainSan,B032.lexicalSan,
    B032.sanSense,B032.abhyasaVowel,eq_comm (a := s), eq_comm (b := y), and_assoc]

-- coverage: 3.1.6 | exactLong | Grant san on the four corresponding senses and lengthen the reduplicant vowel to ī.
-- reading: 3.1.6 | exactLong | Kāśikā on the specific meanings jijñāsā, vairūpya, ārjava and niśāna with ordinary uses outside these pairings | Identities mān, badh, dān, śān and intended senses | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.6.htm
theorem exactLong : RuleExact "3.1.6" (run (lexical true)) longSan := by
  refine ⟨?_,⟨⟨(.man,.jijnasa),.san,'ī'⟩,by decide⟩,
    ⟨⟨(.man,.jijnasa),.san,'i'⟩,by decide⟩⟩
  rintro ⟨⟨r,s⟩,y⟩
  cases r <;> simp +contextual [run_iff,lexical,longSan,B032.lexicalSan,
    B032.sanSense,B032.abhyasaVowel,eq_comm (a := s), eq_comm (b := y), and_assoc]


/-! ## Optional san and denominatives

An analytic result leaves the underlying phrase to the syntax.
The other result assigns a marked suffix to the indicated host.
A root inside a prefixed verb is available as a root. The larger
unit containing the preverb cannot itself host desiderative san.

For 3.1.7 the prohibition on iterating the desiderative is included,
but āśaṅkā is a separate addition. Lexical san therefore remains
eligible. For 3.1.8–10 we distinguish the three sūtra contributions
before the supplements on m-final and indeclinable bases, Vedic
wishes for another, and extension to a locus. In particular the
grant of kāmyac is a second alternative in the same wish context.
-/

inductive Affix where
  | san | kyac | kamyac | kyan | kyas | nin | nic | yan | yak | aya | iyan
  deriving DecidableEq

inductive Step where
  | analytic
  | add (host : String) (suffix : Affix)
  deriving DecidableEq

def alternatives (w : String) (a : Affix) := [Step.analytic,.add w a]

def OptionOf (w : String) (a : Affix) (s : Step) : Prop :=
  s = .add w a ∨ s = .analytic

theorem alt_iff (w : String) (a : Affix) (s : Step) :
    s ∈ alternatives w a ↔ OptionOf w a s := by simp [alternatives,OptionOf,or_comm]

inductive UnitKind where
  | root | withPreverb | subanta | phrase | other
  deriving DecidableEq

inductive Relation where
  | object | agent | locus | instrument | dative | other
  deriving DecidableEq

inductive PredicateKind where
  | want | actLike | other
  deriving DecidableEq

inductive History where
  | desiderative | lexicalSan | other
  deriving DecidableEq

structure Context where
  word : String
  unit : UnitKind := .subanta
  relation : Relation := .object
  predicate : PredicateKind := .want
  agent : Nat := 0
  innerAgent : Nat := 0
  beneficiary : Nat := 0
  history : History := .other
  standard : Option Nat := none
  argument : Nat := 0

abbrev CQuery := Query Context Step

def desire (x : Context) :=
  whenTrue (x.unit == .root && x.predicate == .want && x.agent == x.innerAgent &&
    x.relation == .object && x.history != .desiderative) (alternatives x.word .san)

def verbalWish (q : CQuery) : Prop :=
  let x := q.input
  x.unit = .root ∧ x.predicate = .want ∧ x.agent = x.innerAgent ∧
    x.relation = .object ∧ x.history ≠ .desiderative ∧ OptionOf x.word .san q.output

-- coverage: 3.1.7 | exactDesire | Offer san or the analytic construction on a same-agent root expressing the object of desire, excluding a repeated desiderative.
-- reading: 3.1.7 | exactDesire | Kāśikā with the explicit prohibition on iterated desire san, before the distinct apprehension extension | Host unit and history, role, predicate and both agent identities | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.7.htm
theorem exactDesire : RuleExact "3.1.7" (run desire) verbalWish := by
  refine ⟨?_,⟨⟨{word := "kṛ",unit := .root},.add "kṛ" .san⟩,by decide⟩,
    ⟨⟨{word := "kṛ",unit := .root,agent := 1},.add "kṛ" .san⟩,by decide⟩⟩
  intro q
  simp [run_iff,desire,available,alt_iff,verbalWish,and_assoc]

def wantsOwn (x : Context) :=
  x.unit == .subanta && x.relation == .object && x.predicate == .want &&
    x.beneficiary == x.agent

def Own (x : Context) : Prop :=
  x.unit = .subanta ∧ x.relation = .object ∧ x.predicate = .want ∧ x.beneficiary = x.agent

def nominalWish (x : Context) := whenTrue (wantsOwn x) (alternatives x.word .kyac)
def alsoKamyac (x : Context) :=
  nominalWish x ++ whenTrue (wantsOwn x) [.add x.word .kamyac]

def ownKyac (q : CQuery) := Own q.input ∧ OptionOf q.input.word .kyac q.output

def ownAlternatives (q : CQuery) :=
  Own q.input ∧ (OptionOf q.input.word .kyac q.output ∨ q.output = .add q.input.word .kamyac)

theorem wants_iff (x : Context) : wantsOwn x ↔ Own x := by
  simp [wantsOwn,Own,and_assoc]

-- coverage: 3.1.8 | exactOwn | Offer kyac or the analytic branch for a single nominal object desired for oneself.
-- reading: 3.1.8 | exactOwn | Kāśikā on the sūtra's self-relation and subanta requirement before the separate vārttika restrictions and Vedic extension | Word unit, object relation, predicate, desirer and intended beneficiary | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.8.htm
theorem exactOwn : RuleExact "3.1.8" (run nominalWish) ownKyac := by
  refine ⟨?_,⟨⟨{word := "putra"},.add "putra" .kyac⟩,by decide⟩,
    ⟨⟨{word := "putra",beneficiary := 1},.add "putra" .kyac⟩,by decide⟩⟩
  intro q
  simp [run_iff,nominalWish,available,wants_iff,alt_iff,ownKyac]

-- coverage: 3.1.9 | exactKamyac | Add kāmyac to the alternatives of the preceding nominal wish.
-- reading: 3.1.9 | exactKamyac | Kāśikā on ca retaining the earlier option in the common sūtra context, before separate supplements | Word unit, roles, predicate, desirer and beneficiary | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.9.htm
theorem exactKamyac : RuleExact "3.1.9" (run alsoKamyac) ownAlternatives := by
  refine ⟨?_,⟨⟨{word := "vastra"},.add "vastra" .kamyac⟩,by decide⟩,
    ⟨⟨{word := "putra",unit := .phrase},.add "putra" .kamyac⟩,by decide⟩⟩
  intro q
  simp [run_iff,alsoKamyac,nominalWish,available,wants_iff,alt_iff,ownAlternatives,and_or_left]

def compareWith (r : Relation) (x : Context) :=
  x.unit == .subanta && x.predicate == .actLike && x.relation == r &&
    x.standard == some x.argument

def Compared (r : Relation) (x : Context) : Prop :=
  x.unit = .subanta ∧ x.predicate = .actLike ∧ x.relation = r ∧
    ∃ n, x.standard = some n ∧ x.argument = n

theorem compare_iff (r : Relation) (x : Context) : compareWith r x ↔ Compared r x := by
  simp [compareWith,Compared,and_assoc]

def objectLike (x : Context) := whenTrue (compareWith .object x) (alternatives x.word .kyac)

def objectLikeSpec (q : CQuery) :=
  Compared .object q.input ∧ OptionOf q.input.word .kyac q.output

-- coverage: 3.1.10 | exactObject | Use only kyac as the synthetic option when the nominal standard is an object of the conduct.
-- reading: 3.1.10 | exactObject | Kāśikā keeping kyac alone from the preceding rules, before the additional locus provision | Nominal unit, predicate, argument role and identity of the standard | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.10.htm
theorem exactObject : RuleExact "3.1.10" (run objectLike) objectLikeSpec := by
  let c : Context := {word := "putra",predicate := .actLike,standard := some 0}
  refine ⟨?_,⟨⟨c,.add "putra" .kyac⟩,by decide⟩,⟨⟨c,.add "putra" .kamyac⟩,by decide⟩⟩
  intro q
  simp [run_iff,objectLike,available,compare_iff,alt_iff,objectLikeSpec]

/-! For agent standards we use Bhaṭṭoji's explicit itareṣāṃ
vibhāṣayā. Every other s-final base thus has the two realizations
exemplified by payas. An internal s is left alone. The shorter
recitation with payasaḥ in the Kāśikā is discussed separately.
Kvip is an additional proposal outside this kyaṅ step.
-/

def trimS (w : String) : List String :=
  match w.toList.reverse with
  | 's' :: t => [String.mk t.reverse]
  | _ => []

def dropAlways (w : String) := ["ojas","apsaras"].contains w

def agentLike (x : Context) : List Step :=
  whenTrue (compareWith .agent x)
    (.analytic :: (trimS x.word ++ whenTrue (!dropAlways x.word) [x.word]).map
      (fun w => .add w .kyan))

def AgentStem (w y : String) : Prop :=
  (w.toList = y.toList ++ ['s']) ∨ (w ≠ "ojas" ∧ w ≠ "apsaras" ∧ y = w)

theorem trim_iff (w y : String) : y ∈ trimS w ↔ w.toList = y.toList ++ ['s'] := by
  have rev : w.toList = y.toList ++ ['s'] ↔ w.toList.reverse = 's' :: y.toList.reverse := by
    constructor
    · intro h
      rw [h]
      simp
    · intro h
      simpa using congrArg List.reverse h
  rw [rev,trimS]
  cases w.toList.reverse with
  | nil => simp
  | cons c t =>
    by_cases h : c = 's'
    · subst c
      cases y
      simp
      constructor <;> intro e <;> simp [e]
    · simp [h]

def agentLikeSpec (q : CQuery) : Prop :=
  Compared .agent q.input ∧ (q.output = .analytic ∨
    ∃ y, AgentStem q.input.word y ∧ q.output = .add y .kyan)

private def milk : Context :=
  {word := "payas",relation := .agent,predicate := .actLike,standard := some 0}

-- coverage: 3.1.11 | exactAgent | Grant kyaṅ on an agent standard with obligatory final s loss on ojas and apsaras and optional loss on other s-final bases.
-- reading: 3.1.11 | exactAgent | Siddhāntakaumudī 2665 with itareṣāṃ vibhāṣayā, including the analytic expression | Pre-suffix nominal stem, syntactic role, predicate and identity of the comparison standard | https://www.premabase.com/siddhanta-kaumudi/p58/textbook/index.html
theorem exactAgent : RuleExact "3.1.11" (run agentLike) agentLikeSpec := by
  refine ⟨?_,⟨⟨milk,.add "paya" .kyan⟩,by decide⟩,
    ⟨⟨{milk with word := "ojas"},.add "ojas" .kyan⟩,by decide⟩⟩
  intro q
  simp only [run_iff,agentLike,available,compare_iff,List.mem_cons,List.mem_map,
    List.mem_append,trim_iff,dropAlways,Bool.not_eq_true',Bool.eq_false_iff,List.contains_iff_mem,
    List.not_mem_nil,List.mem_singleton,not_or,or_false,agentLikeSpec,AgentStem,
    and_assoc,eq_comm (b := q.output)]
  simp [and_assoc]


/-! ## Becoming something one was not

The initial and final states are inventories of properties borne by
the same individual. A transition is judged for the property denoted
by this nominal in this use, including possession of a quality when
appropriate. The query distinguishes becoming from expressing the
state alone. We follow Nyāsa at 3.1.13 in transferring the printed
members after lohita into the preceding group. Manda already occurs
there. The remaining open class (including varman, nidrā, karuṇā and
kṛpā) has its membership supplied by the lexicon. The marked ḍāc
path is independent. See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.13.htm.

Stem decomposition into all but the final sound and that sound
allows an inflected-gender variant of a cited lexeme to be supplied
in its own shape. A consonant loses its place only in the kyaṅ rule.
-/

inductive Family where
  | openLohita | other
  deriving DecidableEq

structure Change where
  citation : String
  initial : List Char
  last : Sound
  prior : List Nat := []
  later : List Nat := [0]
  property : Nat := 0
  becoming : Bool := true
  cvi : Bool := false
  dac : Bool := false
  family : Family := .other

def Change.stem (x : Change) : String :=
  String.mk (x.initial ++ [match x.last with | .consonant c | .vowel c => c])

def newly (x : Change) := x.becoming && !x.cvi && !x.prior.contains x.property &&
  x.later.contains x.property

def NewProperty (x : Change) : Prop :=
  x.becoming ∧ x.cvi = false ∧ x.property ∉ x.prior ∧ x.property ∈ x.later

theorem newly_iff (x : Change) : newly x ↔ NewProperty x := by
  simp [newly,NewProperty,and_assoc]

def original := ["bhṛśa","śīghra","manda","capala","paṇḍita","utsuka","unmanas",
  "abhimanas","sumanas","durmanas","rahas","rehas","śaśvat","bṛhat","vehat",
  "nṛṣat","śudhi","adhara","ojas","varcas"]
def transferred := ["nīla","harita","pīta","madra","phena","manda"]

def cutFinal (x : Change) : String :=
  match x.last with
  | .consonant _ => String.mk x.initial
  | .vowel _ => x.stem

def changeKyan (x : Change) :=
  whenTrue (newly x && (original ++ transferred).contains x.citation)
    (alternatives (cutFinal x) .kyan)

def ChangeResult (x : Change) (w : String) : Prop :=
  (∃ c, x.last = .consonant c ∧ w.toList = x.initial) ∨
  (∃ v, x.last = .vowel v ∧ w.toList = x.initial ++ [v])

theorem cutFinal_iff (x : Change) (w : String) :
    ChangeResult x w ↔ w = cutFinal x := by
  cases w
  cases e : x.last <;> simp [ChangeResult,e,cutFinal,Change.stem]

def newKyan (q : Query Change Step) : Prop :=
  let x := q.input
  NewProperty x ∧ (x.citation ∈ original ∨ x.citation ∈ transferred) ∧
    (q.output = .analytic ∨ ∃ w, ChangeResult x w ∧ q.output = .add w .kyan)

private def glad : Change := ⟨"sumanas","sumana".toList,.consonant 's',[],[0],0,true,false,false,.other⟩

-- coverage: 3.1.12 | exactNew | For a non-cvi transition to a new property offer kyaṅ with final consonant deletion on the full corrected bhṛśādi group.
-- reading: 3.1.12 | exactNew | Kāśikā Puṣpā enumeration with Nyāsa at 3.1.13 transferring the printed entries after lohita | Lexical citation, actual stem and last sound, cvi status, temporal states and intended property | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.12.htm
theorem exactNew : RuleExact "3.1.12" (run changeKyan) newKyan := by
  refine ⟨?_,⟨⟨glad,.add "sumana" .kyan⟩,by decide⟩,
    ⟨⟨{glad with prior := [0]},.add "sumana" .kyan⟩,by decide⟩⟩
  intro q
  simp [run_iff,changeKyan,available,newly_iff,alternatives,newKyan,cutFinal_iff,and_assoc]

def changeKyas (x : Change) :=
  whenTrue (newly x && (x.dac || x.citation == "lohita" ||
    (x.family == .openLohita && !transferred.contains x.citation)))
    (alternatives x.stem .kyas)

def newKyas (q : Query Change Step) : Prop :=
  let x := q.input
  NewProperty x ∧ (x.dac ∨ x.citation = "lohita" ∨
    (x.family = .openLohita ∧ x.citation ∉ transferred)) ∧ OptionOf x.stem .kyas q.output

-- coverage: 3.1.13 | exactRed | Offer kyaṣ on the independent ḍāc branch and the open lohitādi group in the non-cvi new-state frame.
-- reading: 3.1.13 | exactRed | Kāśikā with Nyāsa shifting the other printed members to bhṛśādi and retaining the open class | Actual lexical entry, continued open-class membership, stem, final derivation and property transition | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.13.htm
theorem exactRed : RuleExact "3.1.13" (run changeKyas) newKyas := by
  refine ⟨?_,⟨⟨{glad with citation := "lohita",initial := "lohit".toList,last := .vowel 'a'},
      .add "lohita" .kyas⟩,by decide⟩,
    ⟨⟨{glad with citation := "nīla",initial := "nīl".toList,last := .vowel 'a'},
      .add "nīla" .kyas⟩,by decide⟩⟩
  intro q
  simp [run_iff,changeKyas,available,newly_iff,alt_iff,newKyas,and_assoc,or_assoc]

/-! ## Other nominal sources

Use the specific interpretations of the Kāśikā, keeping the
option of an analytic expression from 3.1.7. Inputs here are nominal
lexical bases with their semantic relation, including a dative of
purpose in 3.1.14. A scene records jaw motion independently of
turning, and separates the experiencer of a sensation from its owner.
Operations output the stem as cited, prior to marker removal. In
particular citraṅ keeps the marker for voice. Prefixes in the examples
of throwing, collecting and dressing express the respective actions.
At this stage the suffix is assigned to the nominal host.

We include the explanatory jaw restriction from the commentary,
keeping the separately proposed lexical additions such as phena
under emission outside the enumerations of the sūtras. The voice
assigned to tapasyati is a separate matter.
-/

inductive Act where
  | crookedEffort | walking | turning | practice | expel | make | experience
  | worship | attendance | astonishment
  | throwUp | throwAround | heap | acquire | wear
  | eat | abstain | cover | take | disentangle | other
  deriving DecidableEq

structure Scene where
  word : String
  action : Act
  role : Relation := .object
  jawMoves : Bool := false
  subject : Nat := 0
  owner : Nat := 0

abbrev SQuery := Query Scene Step

def fromNominal (r : Relation) (test : Scene → Bool) (a : Affix) (x : Scene) :=
  whenTrue (x.role == r && test x) (alternatives x.word a)

theorem from_iff (r : Relation) (test : Scene → Bool) (a : Affix) (q : SQuery) :
    run (fromNominal r test a) q ↔
      q.input.role = r ∧ test q.input ∧ OptionOf q.input.word a q.output := by
  simp [run_iff,fromNominal,available,alt_iff,and_assoc]

def difficult := fromNominal .dative (fun x =>
  x.word == "kaṣṭa" && x.action == .crookedEffort) .kyan

def difficulty (q : SQuery) : Prop :=
  q.input.role = .dative ∧ q.input.word = "kaṣṭa" ∧
    q.input.action = .crookedEffort ∧ OptionOf "kaṣṭa" .kyan q.output

-- coverage: 3.1.14 | exactDifficult | Grant kyaṅ on kaṣṭa in the dative of purpose for crooked effort, excluding ordinary walking.
-- reading: 3.1.14 | exactDifficult | Kāśikā and Nyāsa on anārjava and the resumed kyaṅ, before the separate proposal for five accusatives | Nominal stem, semantic dative and sense of kramaṇa | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.14.htm
theorem exactDifficult : RuleExact "3.1.14" (run difficult) difficulty := by
  refine ⟨?_,⟨⟨{word := "kaṣṭa",action := .crookedEffort,role := .dative},
    .add "kaṣṭa" .kyan⟩,by decide⟩,
    ⟨⟨{word := "kaṣṭa",action := .walking,role := .dative},.add "kaṣṭa" .kyan⟩,by decide⟩⟩
  intro q
  simp +contextual [difficult,from_iff,difficulty,and_assoc]

def chew := fromNominal .object (fun x =>
  (x.word == "romantha" && x.action == .turning && x.jawMoves) ||
    (x.word == "tapas" && x.action == .practice)) .kyan

def rumination (q : SQuery) : Prop :=
  let x := q.input
  x.role = .object ∧
    ((x.word = "romantha" ∧ x.action = .turning ∧ x.jawMoves) ∨
     (x.word = "tapas" ∧ x.action = .practice)) ∧ OptionOf x.word .kyan q.output

-- coverage: 3.1.15 | exactRumination | Offer kyaṅ on romantha for turning by jaw movement and on tapas for practice.
-- reading: 3.1.15 | exactRumination | Kāśikā's ordered object pairs including hanucalana for the first | Lexical object analysis, action and independently observed movement | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.15.htm
theorem exactRumination : RuleExact "3.1.15" (run chew) rumination := by
  refine ⟨?_,⟨⟨{word := "romantha",action := .turning,jawMoves := true},
    .add "romantha" .kyan⟩,by decide⟩,
    ⟨⟨{word := "romantha",action := .turning},.add "romantha" .kyan⟩,by decide⟩⟩
  intro q
  simp [chew,from_iff,rumination,and_assoc]

/- The short a in the dual ūṣmabhyām reflects ūṣman. For this
input stem see the learner edition of the Siddhāntakaumudī, 2672
(https://www.premabase.com/siddhanta-kaumudi/p58/textbook/index.html).
The n remains at suffix selection. Pada status under 1.4.15 and
n-loss under 8.2.7 account for the later absence of n in ūṣmāyate. -/
def emit := fromNominal .object (fun x =>
  ["bāṣpa","ūṣman"].contains x.word && x.action == .expel) .kyan

def emission (q : SQuery) : Prop :=
  let x := q.input
  x.role = .object ∧ (x.word = "bāṣpa" ∨ x.word = "ūṣman") ∧
    x.action = .expel ∧ OptionOf x.word .kyan q.output

-- coverage: 3.1.16 | exactEmission | Offer kyaṅ when bāṣpa or ūṣman is the object expelled.
-- reading: 3.1.16 | exactEmission | Kāśikā on udvamana with object inherited from the preceding rule and the ūṣman stem of SK 2672, prior to the phena extension | Nominal object before n-loss and action analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactEmission : RuleExact "3.1.16" (run emit) emission := by
  refine ⟨?_,⟨⟨{word := "bāṣpa",action := .expel},.add "bāṣpa" .kyan⟩,by decide⟩,
    ⟨⟨{word := "ūṣman",action := .make},.add "ūṣman" .kyan⟩,by decide⟩⟩
  intro q
  simp [emit,from_iff,emission,and_assoc]

theorem retainsFinalN :
    run emit ⟨{word := "ūṣman",action := .expel},.add "ūṣman" .kyan⟩ = true ∧
    run emit ⟨{word := "ūṣman",action := .expel},.add "ūṣma" .kyan⟩ = false ∧
    run emit ⟨{word := "ūṣma",action := .expel},.add "ūṣma" .kyan⟩ = false := by decide

def produce := fromNominal .object (fun x =>
  ["śabda","vaira","kalaha","abhra","kaṇva","megha"].contains x.word &&
    x.action == .make) .kyan

def production (q : SQuery) : Prop :=
  let x := q.input
  x.role = .object ∧ (x.word = "śabda" ∨ x.word = "vaira" ∨ x.word = "kalaha" ∨
    x.word = "abhra" ∨ x.word = "kaṇva" ∨ x.word = "megha") ∧
    x.action = .make ∧ OptionOf x.word .kyan q.output

-- coverage: 3.1.17 | exactProduction | Offer kyaṅ in making each of the six lexical objects from śabda through megha.
-- reading: 3.1.17 | exactProduction | Kāśikā's karoti interpretation and the preceding kyaṅ before the added lexical lists | Lexical object of the act and its sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactProduction : RuleExact "3.1.17" (run produce) production := by
  refine ⟨?_,⟨⟨{word := "megha",action := .make},.add "megha" .kyan⟩,by decide⟩,
    ⟨⟨{word := "megha",action := .make,role := .agent},.add "megha" .kyan⟩,by decide⟩⟩
  intro q
  simp [produce,from_iff,production,and_assoc]

def experience := fromNominal .object (fun x =>
  ["sukha","duḥkha","tṛpta","gahana","kṛcchra","asra","alīka","pratīpa",
    "karuṇa","kṛpaṇa","soḍha"].contains x.word && x.action == .experience &&
    x.subject == x.owner) .kyan

def experienceSpec (q : SQuery) : Prop :=
  let x := q.input
  x.role = .object ∧ (x.word = "sukha" ∨ x.word = "duḥkha" ∨ x.word = "tṛpta" ∨
    x.word = "gahana" ∨ x.word = "kṛcchra" ∨ x.word = "asra" ∨ x.word = "alīka" ∨
    x.word = "pratīpa" ∨ x.word = "karuṇa" ∨ x.word = "kṛpaṇa" ∨ x.word = "soḍha") ∧
    x.action = .experience ∧ x.subject = x.owner ∧ OptionOf x.word .kyan q.output

-- coverage: 3.1.18 | exactFeeling | Grant kyaṅ to the eleven sukhādi objects where the experience belongs to the agent.
-- reading: 3.1.18 | exactFeeling | Kāśikā Puṣpā list and explicit exclusion of another's experience | Lexical entry, action, role, experiencer and possessor | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactFeeling : RuleExact "3.1.18" (run experience) experienceSpec := by
  refine ⟨?_,⟨⟨{word := "sukha",action := .experience},.add "sukha" .kyan⟩,by decide⟩,
    ⟨⟨{word := "sukha",action := .experience,owner := 2},.add "sukha" .kyan⟩,by decide⟩⟩
  intro q
  simp [experience,from_iff,experienceSpec,and_assoc]

def respect := fromNominal .object (fun x =>
  [("namas",Act.worship),("varivas",.attendance),("citraṅ",.astonishment)].contains
    (x.word,x.action)) .kyac

def respectSpec (q : SQuery) : Prop :=
  let x := q.input
  x.role = .object ∧ ((x.word = "namas" ∧ x.action = .worship) ∨
    (x.word = "varivas" ∧ x.action = .attendance) ∨
    (x.word = "citraṅ" ∧ x.action = .astonishment)) ∧ OptionOf x.word .kyac q.output

-- coverage: 3.1.19 | exactRespect | Grant kyac for namas in worship, varivas in attendance and marked citraṅ in wonder.
-- reading: 3.1.19 | exactRespect | Kāśikā on the special making senses with the pinned object inheritance and citraṅ preserved | Marked lexical citation, role and intended act | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.19.htm
theorem exactRespect : RuleExact "3.1.19" (run respect) respectSpec := by
  refine ⟨?_,⟨⟨{word := "namas",action := .worship},.add "namas" .kyac⟩,by decide⟩,
    ⟨⟨{word := "namas",action := .attendance},.add "namas" .kyac⟩,by decide⟩⟩
  intro q
  simp [respect,from_iff,respectSpec]

def gather := fromNominal .object (fun x =>
  [("puccha",Act.throwUp),("puccha",.throwAround),("bhāṇḍa",.heap),
    ("cīvara",.acquire),("cīvara",.wear)].contains (x.word,x.action)) .nin

def gatherSpec (q : SQuery) : Prop :=
  let x := q.input
  x.role = .object ∧ ((x.word = "puccha" ∧ (x.action = .throwUp ∨ x.action = .throwAround)) ∨
    (x.word = "bhāṇḍa" ∧ x.action = .heap) ∨
    (x.word = "cīvara" ∧ (x.action = .acquire ∨ x.action = .wear))) ∧
    OptionOf x.word .nin q.output

-- coverage: 3.1.20 | exactGather | Offer ṇiṅ for two tail motions, gathering goods and acquiring or wearing a robe.
-- reading: 3.1.20 | exactGather | Kāśikā's udasana and paryasana reading for puccha and the accompanying sense pairs for bhāṇḍa and cīvara | Lexical object and action sense at the nominal suffix step | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.20.htm
theorem exactGather : RuleExact "3.1.20" (run gather) gatherSpec := by
  refine ⟨?_,⟨⟨{word := "cīvara",action := .acquire},.add "cīvara" .nin⟩,by decide⟩,
    ⟨⟨{word := "bhāṇḍa",action := .wear},.add "bhāṇḍa" .nin⟩,by decide⟩⟩
  intro q
  simp [gather,from_iff,gatherSpec,and_or_left,or_assoc]


/-! The reading of 3.1.21 specifies hali and kali taking the short
a-final shape for ṇic. We enact that change here. The literal
citations hala and kala in the sūtra are accounted for by those two
outputs. The nominal inputs already have the indicated relation
to their action, as with taking a plough, covering with a garment
or making something smooth. The object restriction of the preceding
rules is no longer general.
-/

def nicAction (x : Scene) : Bool :=
  match x.action with
  | .make => ["muṇḍa","miśra","ślakṣṇa","lavaṇa"].contains x.word
  | .eat | .abstain => x.word == "vrata"
  | .cover => x.word == "vastra"
  | .take => ["hali","kali","kṛta"].contains x.word
  | .disentangle => x.word == "tūsta"
  | _ => false

def prepare (s : String) :=
  if ["hali","kali"].contains s then String.mk (s.toList.dropLast ++ ['a']) else s

def makeNic (x : Scene) := whenTrue (nicAction x) (alternatives (prepare x.word) .nic)

def NicSource (x : Scene) : Prop :=
  ((x.word = "muṇḍa" ∨ x.word = "miśra" ∨ x.word = "ślakṣṇa" ∨ x.word = "lavaṇa") ∧
    x.action = .make) ∨ (x.word = "vrata" ∧ (x.action = .eat ∨ x.action = .abstain)) ∨
  (x.word = "vastra" ∧ x.action = .cover) ∨
  ((x.word = "hali" ∨ x.word = "kali" ∨ x.word = "kṛta") ∧ x.action = .take) ∨
  (x.word = "tūsta" ∧ x.action = .disentangle)

def nicSpec (q : SQuery) : Prop :=
  let w := q.input.word
  NicSource q.input ∧ OptionOf (if w = "hali" then "hala" else
    if w = "kali" then "kala" else w) .nic q.output

theorem prepared (w : String) :
    prepare w = if w = "hali" then "hala" else if w = "kali" then "kala" else w := by
  by_cases h : w = "hali"
  · subst w; rfl
  by_cases k : w = "kali"
  · subst w; rfl
  simp [prepare,h,k]

theorem action_iff (x : Scene) : nicAction x ↔ NicSource x := by
  cases e : x.action <;> simp [nicAction,NicSource,e]

-- coverage: 3.1.21 | exactMake | Offer ṇic on all ten prescribed action readings with a-final realization of hali and kali.
-- reading: 3.1.21 | exactMake | Kāśikā on the making, food, clothing and taking senses, reading tūsta of disentangling hair | Nominal lexical entry and intended action with its argument interpretation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.21.htm
theorem exactMake : RuleExact "3.1.21" (run makeNic) nicSpec := by
  refine ⟨?_,⟨⟨{word := "hali",action := .take},.add "hala" .nic⟩,by decide⟩,
    ⟨⟨{word := "kali",action := .take},.add "kali" .nic⟩,by decide⟩⟩
  intro q
  simp [run_iff,makeNic,available,alt_iff,action_iff,prepared,nicSpec]

/-! ## A restricted intensive

Nityam is taken as a restriction of domain. The eight roots used
below are the entries identified by Nyāsa at 3.1.24. We normalize
the biting root to daṃś, cited as daś in the pinned sūtra, and the
swallowing root to gṝ. The result is the affix-bearing analysis.
The subject of disapproval can be another event or a participant.
Neither suffices in place of the action denoted by the selected root.
-/

inductive Target where
  | event (id : Nat)
  | participant (id : Nat)
  deriving DecidableEq

structure Reproach where
  root : String
  event : Nat
  disapproved : List Target

def censured (x : Reproach) :=
  whenTrue (["lup","sad","car","jap","jabh","dah","daṃś","gṝ"].contains x.root &&
    x.disapproved.any (fun t => t == .event x.event)) [Step.add x.root .yan]

def censureSpec (q : Query Reproach Step) : Prop :=
  let x := q.input
  (x.root = "lup" ∨ x.root = "sad" ∨ x.root = "car" ∨ x.root = "jap" ∨ x.root = "jabh" ∨
    x.root = "dah" ∨ x.root = "daṃś" ∨ x.root = "gṝ") ∧
  .event x.event ∈ x.disapproved ∧ q.output = .add x.root .yan

-- coverage: 3.1.24 | exactCensure | Grant yaṅ on the eight roots only in censure of the very action denoted.
-- reading: 3.1.24 | exactCensure | Kāśikā's viṣayaniyama excluding mere repetition and censure of a participant, with Nyāsa on lexical identity | Root entry, event identity and targets of the expressed disapproval | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.24.htm
theorem exactCensure : RuleExact "3.1.24" (run censured) censureSpec := by
  refine ⟨?_,⟨⟨⟨"jap",1,[.event 1]⟩,.add "jap" .yan⟩,by decide⟩,
    ⟨⟨⟨"jap",1,[.participant 1]⟩,.add "jap" .yan⟩,by decide⟩⟩
  intro q
  simp [run_iff,censured,available,censureSpec,List.any_eq_true,and_assoc]

/-! ## Ṇic in a base sense and in causation

For the nominal enumeration the action descriptions include the
specific relation in which the nominal stands. For instance the
vīṇā accompanies singing, the tūla serves in rubbing and the śloka
in praise. The word for skin is the a-final tvaca of the commentary.
The augment of satya is reflected in its special host satyāp. The
supplement on artha and veda and the later proposal about narration
are outside these two prescriptions. The root class curādi comes
from the dhātupāṭha. Its own-sense use is distinguished from actual
causation even on a root belonging to this class.
-/

inductive Task where
  | tellTruth | releaseBond | seeForm | accompanySinging | rubWith | praiseWith
  | attackWith | strokeHair | takeSkin | armWith | takeColor | dustWith | other
  deriving DecidableEq

inductive Constituent where
  | noun (use : Task)
  | verb (curadi : Bool) (basicMeaning intendedMeaning : Nat)
  | other
  deriving DecidableEq

structure Construction where
  word : String
  source : Constituent

def tasks := [("satya",Task.tellTruth),("pāśa",.releaseBond),("rūpa",.seeForm),
  ("vīṇā",.accompanySinging),("tūla",.rubWith),("śloka",.praiseWith),
  ("senā",.attackWith),("loman",.strokeHair),("tvaca",.takeSkin),
  ("varman",.armWith),("varṇa",.takeColor),("cūrṇa",.dustWith)]

def inOwnSense (x : Construction) : List Step :=
  match x.source with
  | .noun a => whenTrue (tasks.contains (x.word,a))
      [.add (if x.word == "satya" then "satyāp" else x.word) .nic]
  | .verb cls m n => whenTrue (cls && m == n) [.add x.word .nic]
  | _ => []

def NominalTask (w : String) (a : Task) : Prop :=
  (w = "satya" ∧ a = .tellTruth) ∨ (w = "pāśa" ∧ a = .releaseBond) ∨
  (w = "rūpa" ∧ a = .seeForm) ∨ (w = "vīṇā" ∧ a = .accompanySinging) ∨
  (w = "tūla" ∧ a = .rubWith) ∨ (w = "śloka" ∧ a = .praiseWith) ∨
  (w = "senā" ∧ a = .attackWith) ∨ (w = "loman" ∧ a = .strokeHair) ∨
  (w = "tvaca" ∧ a = .takeSkin) ∨ (w = "varman" ∧ a = .armWith) ∨
  (w = "varṇa" ∧ a = .takeColor) ∨ (w = "cūrṇa" ∧ a = .dustWith)

def curadiSpec (q : Query Construction Step) : Prop :=
  let x := q.input
  ((∃ a, x.source = .noun a ∧ NominalTask x.word a) ∧
    q.output = .add (if x.word = "satya" then "satyāp" else x.word) .nic) ∨
  ((∃ m, x.source = .verb true m m) ∧ q.output = .add x.word .nic)

-- coverage: 3.1.25 | exactClassTen | Assign ṇic to all twelve nominal entries in their specified actions, with satyāp, and to curādi roots in their own sense.
-- reading: 3.1.25 | exactClassTen | Kāśikā on svārtha and the individual nominal uses with Nyāsa on satya and tvaca | Nominal use or root class and meaning identity at the initial grant, before separate class-internal exceptions | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.25.htm
theorem exactClassTen : RuleExact "3.1.25" (run inOwnSense) curadiSpec := by
  refine ⟨?_,⟨⟨⟨"satya",.noun .tellTruth⟩,.add "satyāp" .nic⟩,by decide⟩,
    ⟨⟨⟨"cur",.verb true 1 2⟩,.add "cur" .nic⟩,by decide⟩⟩
  intro q
  cases h : q.input.source <;>
    simp [run_iff,inOwnSense,available,curadiSpec,h,tasks,NominalTask,and_assoc]
  intros
  exact eq_comm

/-- The actor's independence concerns execution of the inner
action. The prompt (ordering, encouraging, etc.) is a different
relation, which must itself be intended in the description. -/
structure Causing where
  word : String
  unit : UnitKind
  innerActors : List Nat
  dependentOn : List (Nat × Nat)
  prompting : List (Nat × Nat)
  describedInitiator : Option Nat

def cause (x : Causing) :=
  whenTrue (x.unit == .root && x.prompting.any fun edge =>
    x.describedInitiator == some edge.1 && x.innerActors.contains edge.2 &&
      !(x.dependentOn.map Prod.fst).contains edge.2)
    [Step.add x.word .nic]

def causeSpec (q : Query Causing Step) : Prop :=
  let x := q.input
  x.unit = .root ∧ (∃ h a, (h,a) ∈ x.prompting ∧ x.describedInitiator = some h ∧
    a ∈ x.innerActors ∧ ∀ y, (a,y) ∉ x.dependentOn) ∧ q.output = .add x.word .nic

-- coverage: 3.1.26 | exactCause | Give ṇic for a root expressing inducement of an independent actor.
-- reading: 3.1.26 | exactCause | Kāśikā on the expressed prompting activity of a hetu, before the separate nominal additions | Root unit, inner actors and their execution dependencies, prompting edges and intended initiator | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactCause : RuleExact "3.1.26" (run cause) causeSpec := by
  refine ⟨?_,⟨⟨⟨"pac",.root,[1],[],[(2,1)],some 2⟩,.add "pac" .nic⟩,by decide⟩,
    ⟨⟨⟨"pac",.root,[1],[(1,3)],[(2,1)],some 2⟩,.add "pac" .nic⟩,by decide⟩⟩
  intro q
  simp [run_iff,cause,available,causeSpec,List.any_eq_true,List.mem_map,Prod.exists,and_assoc]

/-! ## Kaṇḍvādi and the three extensions

We retain markers in the kaṇḍvādi citation list. Leṭ, loṭ and liṭ
in this list are lexical forms, distinct from tense and mood labels.
The two occurrences of loṭ have the same licensing behavior. The
root analysis gives yak, while the nominal analysis has no such
suffix. This is the Nyāsa's explanation of the apparent option.
-/

def kandu := ["kaṇḍūñ","mantu","hṛṇīṅ","valgu","asmanas","mahīṅ","leṭ","loṭ",
  "iras","iraj","irañ","dravas","medhā","kuṣubha","magadha","tantas","pampas",
  "sukha","duḥkha","sapara","arara","bhiṣaj","bhiṣṇaj","iṣudha","caraṇa","curaṇa",
  "turaṇa","bhuraṇa","gadgada","elā","kelā","khelā","liṭ","loṭ"]

def grantYak (x : String × UnitKind) :=
  whenTrue (x.2 == .root && kandu.contains x.1) [Step.add x.1 .yak]

def yakSpec (q : Query (String × UnitKind) Step) : Prop :=
  let w := q.input.1
  q.input.2 = .root ∧
    (w = "kaṇḍūñ" ∨ w = "mantu" ∨ w = "hṛṇīṅ" ∨ w = "valgu" ∨ w = "asmanas" ∨
     w = "mahīṅ" ∨ w = "leṭ" ∨ w = "loṭ" ∨ w = "iras" ∨ w = "iraj" ∨ w = "irañ" ∨
     w = "dravas" ∨ w = "medhā" ∨ w = "kuṣubha" ∨ w = "magadha" ∨ w = "tantas" ∨
     w = "pampas" ∨ w = "sukha" ∨ w = "duḥkha" ∨ w = "sapara" ∨ w = "arara" ∨
     w = "bhiṣaj" ∨ w = "bhiṣṇaj" ∨ w = "iṣudha" ∨ w = "caraṇa" ∨ w = "curaṇa" ∨
     w = "turaṇa" ∨ w = "bhuraṇa" ∨ w = "gadgada" ∨ w = "elā" ∨ w = "kelā" ∨
     w = "khelā" ∨ w = "liṭ" ∨ w = "loṭ") ∧ q.output = .add w .yak

-- coverage: 3.1.27 | exactYak | Give yak for the verbal use of every member of kaṇḍvādi, excluding nominal homonyms.
-- reading: 3.1.27 | exactYak | Kāśikā with Nyāsa on the verbal and nominal analyses and the Puṣpā enumeration | Marked lexical citation and grammatical unit | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.27.htm
theorem exactYak : RuleExact "3.1.27" (run grantYak) yakSpec := by
  refine ⟨?_,⟨⟨("kaṇḍūñ",.root),.add "kaṇḍūñ" .yak⟩,by decide⟩,
    ⟨⟨("kaṇḍūñ",.subanta),.add "kaṇḍūñ" .yak⟩,by decide⟩⟩
  intro q
  simp [run_iff,grantYak,available,kandu,yakSpec,and_assoc]


/-! A lexical entry is paired with its actual meaning. Gupū is the
protecting entry, distinct from the earlier gup. Paṇ in commercial
use and pan in praise are distinguished. The last operation asks
about the two branches when an ārdhadhātuka is *intended*. In
particular absence of the extension is a choice before selecting the
following affix, never deletion from an already completed stem. -/

inductive Entry where
  | gupu | dhup | vicch | panRetroflex | panDental | rt | kam | other
  deriving DecidableEq

inductive Use where
  | guard | heat | motion | praise | commerce | aversion | desire | other
  deriving DecidableEq

structure Selection where
  root : Entry
  sense : Use
  ardhadhatuka : Bool := false

inductive Extension where
  | affixed (a : Affix)
  | bare
  deriving DecidableEq

def ayaGroup : List (Entry × Use) :=
  [(.gupu,.guard),(.dhup,.heat),(.vicch,.motion),
    (.panRetroflex,.praise),(.panDental,.praise)]

def choose (a : Affix) (x : Selection) : List Extension :=
  let matchesEntry := match a with
    | .aya => ayaGroup.contains (x.root,x.sense)
    | .iyan => x.root == .rt && x.sense == .aversion
    | .nin => x.root == .kam && x.sense == .desire
    | _ => false
  whenTrue matchesEntry [.affixed a]

def Aya (x : Selection) : Prop :=
  (x.root = .gupu ∧ x.sense = .guard) ∨ (x.root = .dhup ∧ x.sense = .heat) ∨
  (x.root = .vicch ∧ x.sense = .motion) ∨
  ((x.root = .panRetroflex ∨ x.root = .panDental) ∧ x.sense = .praise)

def Iyan (x : Selection) : Prop := x.root = .rt ∧ x.sense = .aversion
def Nin (x : Selection) : Prop := x.root = .kam ∧ x.sense = .desire

abbrev EQuery := Query Selection Extension

def ayaSpec (q : EQuery) := Aya q.input ∧ q.output = .affixed .aya
def iyanSpec (q : EQuery) := Iyan q.input ∧ q.output = .affixed .iyan
def ninSpec (q : EQuery) := Nin q.input ∧ q.output = .affixed .nin

-- coverage: 3.1.28 | exactAya | Give āya on all five lexical entries in the specified senses, restricting paṇ to praise.
-- reading: 3.1.28 | exactAya | Kāśikā and Nyāsa on both praise verbs and the trade exclusion, before optionality | Lexical entry and actual sense of the root | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.28.htm
theorem exactAya : RuleExact "3.1.28" (run (choose .aya)) ayaSpec := by
  refine ⟨?_,⟨⟨⟨.panRetroflex,.praise,false⟩,.affixed .aya⟩,by decide⟩,
    ⟨⟨⟨.panRetroflex,.commerce,false⟩,.affixed .aya⟩,by decide⟩⟩
  intro q
  simp [run_iff,choose,available,ayaGroup,ayaSpec,Aya,or_and_right]

-- coverage: 3.1.29 | exactIyan | Give īyaṅ on the sūtra root ṛt in aversion.
-- reading: 3.1.29 | exactIyan | Kāśikā with Nyāsa taking ghṛṇā as jugupsā, before optionality | Root identity and current semantic reading | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.29.htm
theorem exactIyan : RuleExact "3.1.29" (run (choose .iyan)) iyanSpec := by
  refine ⟨?_,⟨⟨⟨.rt,.aversion,false⟩,.affixed .iyan⟩,by decide⟩,
    ⟨⟨⟨.rt,.aversion,false⟩,.affixed .aya⟩,by decide⟩⟩
  intro q
  simp [run_iff,choose,available,iyanSpec,Iyan]

-- coverage: 3.1.30 | exactKam | Grant ṇiṅ to kam in its own desire sense.
-- reading: 3.1.30 | exactKam | Kāśikā on kam with ṇiṅ kept distinct from causative ṇic, before optionality | Root entry and intended use | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.30.htm
theorem exactKam : RuleExact "3.1.30" (run (choose .nin)) ninSpec := by
  refine ⟨?_,⟨⟨⟨.kam,.desire,false⟩,.affixed .nin⟩,by decide⟩,
    ⟨⟨⟨.kam,.desire,false⟩,.affixed .nic⟩,by decide⟩⟩
  intro q
  simp [run_iff,choose,available,ninSpec,Nin]

def alternativesBefore (x : Selection) : List Extension :=
  whenTrue x.ardhadhatuka
    ((choose .aya x ++ choose .iyan x ++ choose .nin x).flatMap fun y => [y,.bare])

def omissionSpec (q : EQuery) : Prop :=
  let x := q.input
  x.ardhadhatuka ∧ ((Aya x ∧ (q.output = .affixed .aya ∨ q.output = .bare)) ∨
    (Iyan x ∧ (q.output = .affixed .iyan ∨ q.output = .bare)) ∨
    (Nin x ∧ (q.output = .affixed .nin ∨ q.output = .bare)))

theorem branch (x : Selection) (a : Affix) (P : EQuery → Prop)
    {r : String} (h : RuleExact r (run (choose a)) P) (y : Extension) :
    y ∈ choose a x ↔ P ⟨x,y⟩ :=
  (run_iff (choose a) ⟨x,y⟩).symm.trans (h.iff_spec _)

-- coverage: 3.1.31 | exactOmission | Offer the bare root or the appropriate one of āya, īyaṅ and ṇiṅ when an ārdhadhātuka is intended.
-- reading: 3.1.31 | exactOmission | Kāśikā and Nyāsa on viṣayasaptamī before the choice of the actual following ending | Root entry, intended reading and class of prospective affix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.31.htm
theorem exactOmission : RuleExact "3.1.31" (run alternativesBefore) omissionSpec := by
  refine ⟨?_,⟨⟨⟨.rt,.aversion,true⟩,.bare⟩,by decide⟩,
    ⟨⟨⟨.gupu,.guard,false⟩,.bare⟩,by decide⟩⟩
  intro q
  simp [run_iff,alternativesBefore,available,List.mem_flatMap,branch _ _ _ exactAya,
    branch _ _ _ exactIyan,branch _ _ _ exactKam,ayaSpec,iyanSpec,ninSpec,omissionSpec,
    and_assoc,or_assoc]

/-! ## Root status and future markers

A base has a complete history of attachments in order. A suffix in
the range beginning with san and ending with the ṇiṅ of kam is
represented by its marked identity, regardless of later changes in
its sounds. Other attachments include homophonous elements with
different origins. The new root is the entire complex. We can feed
its status, or a prior independent designation, to the tense rules.
-/

inductive AttachmentKind where
  | localAffix (a : Affix)
  | unrelated (s : String)
  deriving DecidableEq

structure Complex where
  base : String
  history : List AttachmentKind
  deriving DecidableEq

inductive Status where
  | dhatu (word : Complex)
  | other
  deriving DecidableEq

def sanadi (w : Complex) : Bool :=
  match w.history.getLast? with
  | some (.localAffix _) => true
  | _ => false

def FinalSanadi (w : Complex) : Prop :=
  ∃ xs a, w.history = xs ++ [.localAffix a]

theorem final_iff (w : Complex) : sanadi w ↔ FinalSanadi w := by
  have h : FinalSanadi w ↔ ∃ a, w.history.getLast? = some (.localAffix a) := by
    simp only [FinalSanadi,List.getLast?_eq_some_iff]
    exact exists_comm
  rw [h,sanadi]
  cases w.history.getLast? with
  | none => simp
  | some a => cases a <;> simp

def giveStatus (w : Complex) := whenTrue (sanadi w) [Status.dhatu w]
def stateSpec (q : Query Complex Status) :=
  FinalSanadi q.input ∧ q.output = .dhatu q.input

private def son : Complex := ⟨"putra",[.localAffix .kyac]⟩

-- coverage: 3.1.32 | exactRoot | Assign dhātu to the entire base-plus-suffix complex precisely when its final attachment belongs to the sanādi series.
-- reading: 3.1.32 | exactRoot | Kāśikā and Nyāsa on membership through the ṇiṅ of kam and the designation of the complete complex | Original base with an arbitrary history of actual attachment identities, including the eleven marked sanādi affixes | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.32.htm
theorem exactRoot : RuleExact "3.1.32" (run giveStatus) stateSpec := by
  refine ⟨?_,⟨⟨son,.dhatu son⟩,by decide⟩,
    ⟨⟨son,.dhatu ⟨"putra",[]⟩⟩,by decide⟩⟩
  intro q
  simp [run_iff,giveStatus,available,final_iff,stateSpec]

inductive L where
  | lat | lit | lut | lrt | letVedic | lot | lan | lin | lun | lrn | other
  deriving DecidableEq

structure Frame where
  stem : Complex
  independentRoot : Bool
  ending : L
  deriving DecidableEq

def verbal (x : Frame) := x.independentRoot || sanadi x.stem
def Verbal (x : Frame) : Prop := x.independentRoot ∨ FinalSanadi x.stem

theorem verbal_iff (x : Frame) : verbal x ↔ Verbal x := by
  simp [verbal,Verbal,final_iff]

inductive Insert where
  | sya | tasi | cli | sic | ksa | can | an | am
  deriving DecidableEq

structure Formation where
  stem : Complex
  medial : Insert
  ending : L
  deriving DecidableEq

def between (x : Frame) (a : Insert) : Formation := ⟨x.stem,a,x.ending⟩

def future (x : Frame) : List Formation :=
  whenTrue (verbal x) (match x.ending with
    | .lrt | .lrn => [between x .sya]
    | .lut => [between x .tasi]
    | _ => [])

def futureSpec (q : Query Frame Formation) : Prop :=
  let x := q.input
  Verbal x ∧ q.output.stem = x.stem ∧ q.output.ending = x.ending ∧
    (((x.ending = .lrt ∨ x.ending = .lrn) ∧ q.output.medial = .sya) ∨
      (x.ending = .lut ∧ q.output.medial = .tasi))

-- coverage: 3.1.33 | exactFuture | Insert sya before lṛṭ and lṛṅ and tāsi before luṭ while retaining the complete root.
-- reading: 3.1.33 | exactFuture | Kāśikā on the common lṛ after removal of the indicators and ordered pairing | Independent root designation or sanādi history and intended lakāra | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactFuture : RuleExact "3.1.33" (run future) futureSpec := by
  refine ⟨?_,⟨⟨⟨son,false,.lrt⟩,son,.sya,.lrt⟩,by decide⟩,
    ⟨⟨⟨son,false,.lrn⟩,son,.tasi,.lrn⟩,by decide⟩⟩
  rintro ⟨x,⟨w,a,l⟩⟩
  cases h : x.ending <;> simp [run_iff,future,available,verbal_iff,between,futureSpec,h,
    and_assoc,and_comm,and_left_comm]


/-! ## The ām construction

A lexical tag is for the immediate root, including its meaning. It
does not project through a subsequent affix. The speech register is
tested at 3.1.35, where Nyāsa explicitly includes both ordinary and
brāhmaṇa uses. For 3.1.36–39 we follow the separate Kāśikā grants
and the pinned anuvṛtti of ām and liṭi. We do not carry amantre into
these independent grants. As at the opening of the file, these are
local analyses. They make no claim that a particular verse is attested.

At 3.1.35 we take pratyaya of the sanādi endings with Nyāsa,
before the proposal to replace this condition by vowel count.
At 3.1.36 we include the stated ūrṇu exception. Syllables are
supplied after preparation of the root and before perfect guṇa.
Each records its onset, the nucleus in single-letter SLP1 and the
immediately following consonant sequence. Thus an initial cluster
blocks ic, but the heavy vowel sought may be anywhere in the root.

The output distinguishes the ordinary route, where liṭ remains
on the root, from an ām route pending the auxiliary. A protected
vowel records the guṇa prohibition for vid. The optional syllable
is the reduplicant computed as under ślu on the latter route.
-/

inductive Recital where
  | speech | brahmana | mantra
  deriving DecidableEq

inductive PerfectEntry where
  | kasSound | rcch | urnu | day | ayMotion | asSeat | usBurn | vidKnow | jagrWake
  | bhiFear | hriShame | bhrBear | huOffer | other
  deriving DecidableEq

structure Syllable where
  onset : List Char
  vowel : Char
  cluster : List Char
  deriving DecidableEq

structure Perfect where
  frame : Frame
  entry : PerfectEntry
  register : Recital := .speech
  sounds : List Syllable := []

inductive PerfectRoute where
  | ordinary (x : Complex)
  | periphrastic (x : Complex) (protectI : Bool) (copy : Option String)
  deriving DecidableEq

abbrev PQuery := Query Perfect PerfectRoute

def activePerfect (x : Perfect) := verbal x.frame && x.frame.ending == .lit

def PerfectContext (x : Perfect) : Prop := Verbal x.frame ∧ x.frame.ending = .lit

theorem perfect_iff (x : Perfect) : activePerfect x ↔ PerfectContext x := by
  simp [activePerfect,verbal_iff,PerfectContext]

def obligatoryAm (p : Perfect → Bool) (x : Perfect) :=
  whenTrue (activePerfect x && p x)
    [PerfectRoute.periphrastic x.frame.stem false none]

theorem obligatory_iff (p : Perfect → Bool) (q : PQuery) :
    run (obligatoryAm p) q ↔ PerfectContext q.input ∧ p q.input ∧
      q.output = .periphrastic q.input.frame.stem false none := by
  simp [run_iff,obligatoryAm,available,perfect_iff,and_assoc]

def generalAm := obligatoryAm fun x =>
  x.register != .mantra && (x.entry == .kasSound || sanadi x.frame.stem)

def generalSpec (q : PQuery) : Prop :=
  let x := q.input
  PerfectContext x ∧ (x.register = .speech ∨ x.register = .brahmana) ∧
    (x.entry = .kasSound ∨ FinalSanadi x.frame.stem) ∧
    q.output = .periphrastic x.frame.stem false none

def plainRoot (w : String) : Complex := ⟨w,[]⟩
def citation (w : String) (r : PerfectEntry) : Perfect :=
  {frame := ⟨plainRoot w,true,.lit⟩,entry := r}

-- coverage: 3.1.35 | exactGeneralAm | Grant ām before liṭ on kās and all sanādi-final roots outside mantras.
-- reading: 3.1.35 | exactGeneralAm | Kāśikā and Nyāsa on kāsṛ and pratyayānta before the separate anekāc proposal | Immediate lexical entry, derivational history, root status, lakāra and register | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.35.htm
theorem exactGeneralAm : RuleExact "3.1.35" (run generalAm) generalSpec := by
  refine ⟨?_,⟨⟨{frame := ⟨son,false,.lit⟩,entry := .other},
    .periphrastic son false none⟩,by decide⟩,
    ⟨⟨{frame := ⟨son,false,.lit⟩,entry := .other,register := .mantra},
    .periphrastic son false none⟩,by decide⟩⟩
  intro q
  cases h : q.input.register <;>
    simp [generalAm,obligatory_iff,generalSpec,final_iff,h,and_assoc]

def startsIc (s : List Syllable) : Bool :=
  s.head?.any fun f => f.onset.isEmpty && "iIuUfFxXeEoO".toList.contains f.vowel

def isHeavy (s : Syllable) :=
  "AIUFXeEoO".toList.contains s.vowel || decide (2 ≤ s.cluster.length)

def heavyAm := obligatoryAm fun x =>
  startsIc x.sounds && x.sounds.any isHeavy &&
    ![PerfectEntry.rcch,.urnu].contains x.entry

def Heavy (s : Syllable) : Prop :=
  s.vowel ∈ "AIUFXeEoO".toList ∨ ∃ c d cs, s.cluster = c :: d :: cs

def heavySpec (q : PQuery) : Prop :=
  let x := q.input
  PerfectContext x ∧
    (∃ v cs tail, x.sounds = ⟨[],v,cs⟩ :: tail ∧ v ∈ "iIuUfFxXeEoO".toList) ∧
    (∃ s ∈ x.sounds, Heavy s) ∧ x.entry ≠ .rcch ∧ x.entry ≠ .urnu ∧
    q.output = .periphrastic x.frame.stem false none

theorem weight_iff (s : Syllable) : isHeavy s ↔ Heavy s := by
  cases h : s.cluster with
  | nil => simp [isHeavy,Heavy,h]
  | cons c t => cases t <;> simp [isHeavy,Heavy,h]

theorem start_iff (xs : List Syllable) :
    startsIc xs ↔ ∃ v cs tail, xs = ⟨[],v,cs⟩ :: tail ∧ v ∈ "iIuUfFxXeEoO".toList := by
  cases xs with
  | nil => simp [startsIc]
  | cons s t =>
    cases s
    simp [startsIc,and_assoc]

private def effort : Perfect :=
  {citation "īh" .other with sounds := [⟨[],'I',['h']⟩]}

-- coverage: 3.1.36 | exactHeavyAm | Grant ām on an ic-initial root containing a heavy syllable, excluding ṛcch and ūrṇu.
-- reading: 3.1.36 | exactHeavyAm | Kāśikā's independent liṭ grant with the explicit prohibition on ūrṇu | Complete syllable analysis, root identity and status and intended lakāra | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.36.htm
theorem exactHeavyAm : RuleExact "3.1.36" (run heavyAm) heavySpec := by
  refine ⟨?_,⟨⟨effort,.periphrastic (plainRoot "īh") false none⟩,by decide⟩,
    ⟨⟨{citation "ṛcch" .rcch with sounds := [⟨[],'f',['c','C']⟩]},
      .periphrastic (plainRoot "ṛcch") false none⟩,by decide⟩⟩
  intro q
  simp [heavyAm,obligatory_iff,start_iff,List.any_eq_true,weight_iff,heavySpec,and_assoc]

def namedAm := obligatoryAm fun x =>
  [PerfectEntry.day,.ayMotion,.asSeat].contains x.entry

def namedSpec (q : PQuery) : Prop :=
  let x := q.input
  PerfectContext x ∧
    (x.entry = .day ∨ x.entry = .ayMotion ∨ x.entry = .asSeat) ∧
    q.output = .periphrastic x.frame.stem false none

-- coverage: 3.1.37 | exactNamedAm | Grant ām before liṭ to day, ay and ās on the specified lexical readings independently of ic.
-- reading: 3.1.37 | exactNamedAm | Kāśikā on day giving, going or protecting, ay in motion and ās in sitting | Lexical identity including root sense, root status and lakāra | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactNamedAm : RuleExact "3.1.37" (run namedAm) namedSpec := by
  refine ⟨?_,⟨⟨citation "ās" .asSeat,.periphrastic (plainRoot "ās") false none⟩,by decide⟩,
    ⟨⟨citation "as" .other,.periphrastic (plainRoot "as") false none⟩,by decide⟩⟩
  intro q
  simp [namedAm,obligatory_iff,namedSpec]

def optionalAm (x : Perfect) : List PerfectRoute :=
  whenTrue (activePerfect x &&
    [PerfectEntry.usBurn,.vidKnow,.jagrWake].contains x.entry)
    [.ordinary x.frame.stem,.periphrastic x.frame.stem (x.entry == .vidKnow) none]

def optionalSpec (q : PQuery) : Prop :=
  let x := q.input
  PerfectContext x ∧ (x.entry = .usBurn ∨ x.entry = .vidKnow ∨ x.entry = .jagrWake) ∧
  (q.output = .ordinary x.frame.stem ∨
    (x.entry = .vidKnow ∧ q.output = .periphrastic x.frame.stem true none) ∨
    (x.entry ≠ .vidKnow ∧ q.output = .periphrastic x.frame.stem false none))

-- coverage: 3.1.38 | exactOptionalAm | Retain the simple perfect and grant ām for uṣ, vid and jāgṛ with protection against guṇa on vid.
-- reading: 3.1.38 | exactOptionalAm | Kāśikā's separate optional liṭ grant with vid in knowledge only | Root identity including meaning and intended lakāra | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactOptionalAm : RuleExact "3.1.38" (run optionalAm) optionalSpec := by
  refine ⟨?_,⟨⟨citation "vid" .vidKnow,.periphrastic (plainRoot "vid") true none⟩,by decide⟩,
    ⟨⟨citation "vid" .vidKnow,.periphrastic (plainRoot "vid") false none⟩,by decide⟩⟩
  intro q
  cases h : q.input.entry <;>
    simp [run_iff,optionalAm,available,perfect_iff,optionalSpec,h,and_assoc] <;> intro <;> rfl

def copySyllable (r : PerfectEntry) : String :=
  let onset := if [PerfectEntry.bhiFear,.bhrBear].contains r then 'b' else 'j'
  let vowel := if r == .huOffer then 'u' else 'i'
  String.mk [onset,vowel]

def copiedAm (x : Perfect) : List PerfectRoute :=
  whenTrue (activePerfect x &&
    [PerfectEntry.bhiFear,.hriShame,.bhrBear,.huOffer].contains x.entry)
    [.ordinary x.frame.stem,.periphrastic x.frame.stem false (some (copySyllable x.entry))]

def copiedSpec (q : PQuery) : Prop :=
  let x := q.input
  PerfectContext x ∧ ∃ c,
    (((x.entry = .bhiFear ∨ x.entry = .bhrBear) ∧ c = "bi") ∨
      (x.entry = .hriShame ∧ c = "ji") ∨ (x.entry = .huOffer ∧ c = "ju")) ∧
    (q.output = .ordinary x.frame.stem ∨ q.output = .periphrastic x.frame.stem false (some c))

-- coverage: 3.1.39 | exactCopiedAm | Offer a simple perfect or ām with the ślu-like reduplicant bi, ji, bi or ju on the four specified roots.
-- reading: 3.1.39 | exactCopiedAm | Kāśikā on optional ām with reduplication and the ślu vowel changes before later grade operations | Identity of the immediate root including bhṛ in bearing or nourishing and hu in giving or eating, intended lakāra | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactCopiedAm : RuleExact "3.1.39" (run copiedAm) copiedSpec := by
  refine ⟨?_,⟨⟨citation "bhṛ" .bhrBear,.periphrastic (plainRoot "bhṛ") false (some "bi")⟩,
    by decide⟩,⟨⟨citation "hu" .huOffer,.periphrastic (plainRoot "hu") false (some "ji")⟩,
    by decide⟩⟩
  intro q
  cases h : q.input.entry <;>
    simp [run_iff,copiedAm,available,perfect_iff,copiedSpec,h,copySyllable] <;> rfl

/-! The auxiliary stage appends a new root and its tense to an
already selected ām analysis. The lakāra of the main root has
disappeared by a separate operation. We retain the analytic
distinction between a periphrastic base and a simple perfect.
-/

structure Auxiliary where
  prior : PerfectRoute
  following : L
  deriving DecidableEq

inductive Piece where
  | base (b : PerfectRoute)
  | verb (root : String)
  | ending (l : L)
  deriving DecidableEq

def complete (x : Auxiliary) : List (List Piece) :=
  match x.prior with
  | .ordinary _ => []
  | .periphrastic .. =>
    whenTrue (x.following == .lit)
      (["kṛ","bhū","as"].map fun a => [.base x.prior,.verb a,.ending x.following])

def completeSpec (q : Query Auxiliary (List Piece)) : Prop :=
  q.input.following = .lit ∧
  (∃ w g c, q.input.prior = .periphrastic w g c) ∧
  ∃ a, (a = "kṛ" ∨ a = "bhū" ∨ a = "as") ∧
    q.output = [.base q.input.prior,.verb a,.ending .lit]

-- coverage: 3.1.40 | exactAuxiliary | Append kṛ, bhū or as with liṭ after a selected ām form, retaining as independently.
-- reading: 3.1.40 | exactAuxiliary | Kāśikā reading kṛñ as a pratyāhāra with three auxiliary roots | The previously selected route and the lakāra of the following auxiliary | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.40.htm
theorem exactAuxiliary : RuleExact "3.1.40" (run complete) completeSpec := by
  let b := PerfectRoute.periphrastic son false none
  refine ⟨?_,⟨⟨⟨b,.lit⟩,[.base b,.verb "as",.ending .lit]⟩,by decide⟩,
    ⟨⟨⟨b,.lit⟩,[.base b,.verb "as",.ending .lot]⟩,by decide⟩⟩
  intro q
  cases h : q.input.prior <;>
    simp only [run_iff,complete,h,completeSpec,available,List.mem_map,
      List.mem_cons,List.not_mem_nil,or_false,beq_iff_eq] <;> by_cases e : q.input.following = .lit <;>
    simp [e,eq_comm (b := q.output)]


end Panini.Certified.RootFormation
