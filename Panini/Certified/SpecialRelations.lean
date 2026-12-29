import Panini.RuleExact
import Panini.Certified.Taddhita
import Panini.Certified.CompoundsFinal

/-!
# Particular taddhita relations and fixed compound formations

The nominal bases are lexical stems in SLP1. Compound analysis,
case, semantic roles and lexical meanings come from the parse.
The rule numbers are those in the pinned text. Sources for 4.4 are
the Kāśikā in the Puṣpā edition and the Padamañjarī
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
* https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/चतुर्थोऽध्यायः/चतुर्थः_पादः

In 4.4 we use Taddhita's analysis of the supporting expression.
A proposal either leaves the paraphrase in place or adds a marked
suffix at the first dependent occurrence. Distinct suffixes remain
distinct even when both eventually give ika. Unless a rule explicitly
prescribes a change, the outcome precedes accent, it removal, vṛddhi,
feminine formation and inflection. The existence of competing
grounds elsewhere in the grammar is a different question.
-/

namespace Panini.Certified.SpecialRelations

open Taddhita (Phrase Query Proposal Suffix Support checkSource checkSource_iff
  Permit PermitTwo optional addition defaultRun default_iff Default)

private def thak := Suffix.marked .Wak
private def thanj := Suffix.marked .WaY
private def shthan := Suffix.marked .zWan
private def shthac := Suffix.other "zWac"

private def affix (x : String) (s : Suffix := thak) : Proposal :=
  .attach 1 x s

private def free : Proposal := .paraphrase [1,2]

/-- This is the inherited default offered to a recipient in the text.
It neither introduces an affix on its own nor obliges a heading such
as 4.4.75 to use it. A local replacement of the default in one sense
does not alter the default initially offered to the next sense.
The additional vārttikas on quotations, questions and so forth
supply independent occasions and are not scope instructions. -/
structure Heading where
  chapter : Nat
  quarter : Nat
  rule : Nat
  suffix : Suffix

def scope (q : Heading) :=
  (q.chapter,q.quarter) == (4,4) &&
    ((Batch.B088.ordinary q.rule).map Suffix.marked).contains q.suffix

def ScopeSpec (q : Heading) :=
  q.chapter = 4 ∧ q.quarter = 4 ∧ 1 < q.rule ∧ q.rule < 76 ∧
    q.suffix = .marked .Wak


-- coverage: 4.4.1 | exactScope | Supply ṭhak afresh as the default throughout the section ending immediately before 4.4.76.
-- reading: 4.4.1 | exactScope | Kāśikā and Nyāsa on prāk. The scope instruction passes the default before local exceptions and does not itself add a derivative. | Recipient address and proposed technical suffix in the inherited environment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.1.htm
theorem exactScope : RuleExact "4.4.1" scope ScopeSpec := by
  refine ⟨?_, ⟨⟨4,4,5,thak⟩, by decide⟩,
    ⟨⟨4,4,76,thak⟩, by decide⟩⟩
  intro q
  have e : q.suffix ∈ (Batch.B088.ordinary q.rule).map Suffix.marked ↔
      1 < q.rule ∧ q.rule < 76 ∧ q.suffix = .marked .Wak := by
    unfold Batch.B088.ordinary
    split
    · rename_i h
      simp [show 1 < q.rule by omega,h.2]
    · simp
      omega
  simp only [scope,ScopeSpec,Bool.and_eq_true,beq_iff_eq,Prod.mk.injEq,
    List.contains_iff_mem,e,and_assoc]

/-- The local introduction of one of the marked suffixes. The base
in the result can differ from the input under an explicit prescription.
Use the same relation and first-occurrence checks for every branch. -/
def choose (q : Query) (c : Batch.B089.Source) (r : Taddhita.Role)
    (condition : Bool) (base : String) (choices : List Suffix) :=
  checkSource q.phrase c r && condition &&
    optional q (choices.map (Proposal.attach q.phrase.occurrence base))

theorem one_iff (q : Query) (c : Batch.B089.Source) (r : Taddhita.Role)
    (b : Bool) (base : String) (s : Suffix) :
    choose q c r b base [s] = true ↔ Support q.phrase c r ∧ b = true ∧
      Permit q (.attach q.phrase.occurrence base s) := by
  simp [choose,checkSource_iff,Permit,Taddhita.optional,and_assoc]

theorem two_iff (q : Query) (c : Batch.B089.Source) (r : Taddhita.Role)
    (b : Bool) (base : String) (s t : Suffix) :
    choose q c r b base [s,t] = true ↔ Support q.phrase c r ∧ b = true ∧
      PermitTwo q (.attach q.phrase.occurrence base s) (.attach q.phrase.occurrence base t) := by
  simp [choose,checkSource_iff,PermitTwo,Taddhita.optional,and_assoc]

/-! ## 4.4.2

The more specific predicate types not present in Taddhita.Use
refine its other category. Play means gambling and win means
obtaining victory. The participle jita is construed in the passive.
The instrumental denotes a means even there. The entity denoted by
the derivative is distinct from the means. The same alternation is
built into the independent paraphrase and into the suffix reading.
Neither tense, person nor number selects a different suffix.

Kāśikā's explicit exclusion of digging with a finger is enforced
at the lexical level. This is the local prescription on analyzed
paraphrases, without a general algorithm for establishing Sanskrit
lexical usage (abhidhāna) from the world. The definition has no
whitelist of spades, dice or other attested examples.
See also https://ashtadhyayi.com/sutraani/4/4/2
-/

inductive Activity where | gamble | dig | win | won | other
  deriving DecidableEq

inductive Denotes where | agent | object | event | other
  deriving DecidableEq

structure Instrument where
  q : Query
  activity : Activity
  target : Denotes

def instrumental (x : Instrument) :=
  let p := x.q.phrase
  choose x.q .instr .means
    (p.relation == .other && x.activity != .other &&
      x.target == (if x.activity == .won then .object else .agent) &&
      !(x.activity == .dig && p.stem == "aNguli"))
    p.stem [thak]

def InstrumentalSpec (x : Instrument) :=
  Support x.q.phrase .instr .means ∧ x.q.phrase.relation = .other ∧
  (((x.activity = .gamble ∨ (x.activity = .dig ∧ x.q.phrase.stem ≠ "aNguli") ∨
     x.activity = .win) ∧ x.target = .agent) ∨
    (x.activity = .won ∧ x.target = .object)) ∧ Permit x.q (addition x.q .Wak)

private def means (s : String) : Query :=
  ⟨{stem := s,relation := .other},affix s⟩

-- coverage: 4.4.2 | exactInstrumental | Optionally attach ṭhak to the instrumental means in the four readings of play, dig, win and won, distinguishing the entity denoted.
-- reading: 4.4.2 | exactInstrumental | Kāśikā and Nyāsa require karaṇa even with jita and exclude aṅguli in digging. Agent in the three active senses and object in the passive, independent of personal inflection. | First occurrence, semantic links, lexical stem, case, instrumental role, predicate and intended denotation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.2.htm
theorem exactInstrumental : RuleExact "4.4.2" instrumental InstrumentalSpec := by
  refine ⟨?_, ⟨⟨means "akza",.won,.object⟩, by decide⟩,
    ⟨⟨means "aNguli",.dig,.agent⟩, by decide⟩⟩
  intro q
  cases e : q.activity <;>
    simp [instrumental,InstrumentalSpec,one_iff,e,addition,thak,and_assoc,and_comm,and_left_comm]

theorem meansControls :
    instrumental ⟨means "akza",.gamble,.agent⟩ = true ∧
    instrumental ⟨means "aBri",.dig,.agent⟩ = true ∧
    instrumental ⟨means "akza",.win,.agent⟩ = true ∧
    instrumental ⟨means "akza",.won,.agent⟩ = false ∧
    instrumental ⟨{means "akza" with answer := free},.won,.object⟩ = true ∧
    instrumental ⟨⟨{stem := "devadatta",relation := .other,role := .agent},
      affix "devadatta"⟩,.won,.object⟩ = false := by decide


/-! ## The accusative relations

The accusative with vartate expresses manner. Padamañjarī on
4.4.29 applies the two analyses to both parimukha and paripārśva.
For paripantha it similarly distinguishes the adverbial and path
interpretations at 36. A preverb compound is not accepted in place
of an adverbial one where the interpretation requires the latter. -/

inductive Compound where
  | avyayi | pradi | other
  deriving DecidableEq

inductive Direction where
  | excluding | around | other
  deriving DecidableEq

structure Pari where
  q : Query
  kind : Compound
  useAs : Direction

def alignment (x : Pari) :=
  match x.kind with
  | .avyayi => x.useAs == Direction.excluding
  | .pradi => x.useAs == Direction.around
  | .other => false

def Aligned (x : Pari) :=
  (x.kind = .avyayi ∧ x.useAs = .excluding) ∨
  (x.kind = .pradi ∧ x.useAs = .around)

theorem alignment_iff (x : Pari) : alignment x = true ↔ Aligned x := by
  cases h : x.kind <;> simp [alignment,Aligned,h]

private def obj (s : String) (u : Taddhita.Use := .other) : Phrase :=
  {stem := s,relation := u,source := .acc,role := .object}

private def side (r : String) : Query :=
  ⟨{obj ("pari" ++ r) .vartate with role := .manner,form := .compound "pari" r},
   affix ("pari" ++ r)⟩

def turn (x : Pari) :=
  defaultRun .acc .manner .vartate (fun p => alignment x &&
    [("parimuKa",Taddhita.Formation.compound "pari" "muKa"),
     ("paripArSva",.compound "pari" "pArSva")].contains (p.stem,p.form)) x.q

def TurnSpec (x : Pari) :=
  Default .acc .manner .vartate x.q ∧ Aligned x ∧
  ((x.q.phrase.stem = "parimuKa" ∧ x.q.phrase.form = .compound "pari" "muKa") ∨
   (x.q.phrase.stem = "paripArSva" ∧ x.q.phrase.form = .compound "pari" "pArSva"))

-- coverage: 4.4.29 | exactTurn | Permit ṭhak on adverbial accusative parimukha and paripārśva in the vartate construction.
-- reading: 4.4.29 | exactTurn | Kāśikā on the extension by ca and Padamañjarī on exclusion in avyayībhāva or surrounding disposition in a prādi compound. | Constituents, stem, compound class, understood relation of pari, grammatical case, order and predicate link. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/चतुर्थोऽध्यायः/चतुर्थः_पादः
theorem exactTurn : RuleExact "4.4.29" turn TurnSpec := by
  refine ⟨?_, ⟨⟨side "pArSva",.pradi,.around⟩, by decide⟩,
    ⟨⟨side "muKa",.pradi,.excluding⟩, by decide⟩⟩
  intro q
  simp [turn,TurnSpec,default_iff,alignment_iff]

/-! ### Reprehensible giving

Kāśikā states a general condition on what is given, with lending as
the example. To model garhya we supply the independent assessment of
the transaction. The interpretive difference between giving a double
amount back and advancing one amount for a double return is essential.
Neither repayment nor a lawful advance is the prohibited transaction.
The two exceptional loan bases denote what is advanced for interest. For daśaikādaśa the numbers refer to
the amounts in one unit of this contract. Its lexical key includes the
fixed final a also found in the unexpanded phrase. We adopt the stated
replacement of vṛddhi by vṛdhuṣi, as in Bālamanoramā ad 30. The
Nyāsa also discusses an independent-stem analysis.
-/

inductive Transaction where
  | advance (given due : Nat)
  | repayment
  | giveOther
  | notGiving
  deriving DecidableEq

structure Giving where
  q : Query
  act : Transaction
  censured : Bool

def tainted (x : Giving) :=
  x.q.phrase.relation == .other && x.censured &&
    match x.act with
    | .advance _ _ | .giveOther => true
    | _ => false

def Tainted (x : Giving) :=
  x.q.phrase.relation = .other ∧ x.censured = true ∧
    (x.act = .giveOther ∨ ∃ n m, x.act = .advance n m)

theorem tainted_iff (x : Giving) : tainted x = true ↔ Tainted x := by
  cases h : x.act <;> simp [tainted,Tainted,h,and_assoc]

def interestBase (s : String) := if s == "vfdDi" then "vfDuzi" else s

def give (x : Giving) :=
  let s := x.q.phrase.stem
  choose x.q .acc .object (tainted x && !["kusIda","daSEkAdaSa"].contains s)
    (interestBase s) [thak]

def GiveSpec (x : Giving) :=
  let p := x.q.phrase
  Support p .acc .object ∧ Tainted x ∧ p.stem ≠ "kusIda" ∧ p.stem ≠ "daSEkAdaSa" ∧
    (x.q.answer = .paraphrase p.analysis ∨
      (p.stem = "vfdDi" ∧ x.q.answer = .attach p.occurrence "vfDuzi" (.marked .Wak)) ∨
      (p.stem ≠ "vfdDi" ∧ x.q.answer = addition x.q .Wak))

private def objectQuery (s : String) (a : Suffix := thak) : Query := ⟨obj s,affix s a⟩

-- coverage: 4.4.30 | exactGive | Permit ṭhak for giving a blameworthy accusative object with vṛdhuṣi in place of vṛddhi, except for the two loan terms.
-- reading: 4.4.30 | exactGive | Kāśikā with Bālamanoramā's base replacement and the exceptions of 4.4.31. The condemned lending is distinct from payment by the debtor. | Grammatical source and dependencies, giving or repayment, censure of the transaction, lexical base and proposal. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.30.htm
theorem exactGive : RuleExact "4.4.30" give GiveSpec := by
  refine ⟨?_, ⟨⟨objectQuery "dviguRa",.advance 1 2,true⟩, by decide⟩,
    ⟨⟨objectQuery "dviguRa",.repayment,false⟩, by decide⟩⟩
  intro q
  by_cases h : q.q.phrase.stem = "vfdDi" <;>
    simp [give,GiveSpec,one_iff,tainted_iff,Permit,addition,interestBase,h,thak,and_assoc]

def loanAffixes (s : String) (t : Transaction) : List Suffix :=
  match t with
  | .advance n m =>
    if s == "kusIda" && decide (n < m) then [shthan]
    else if s == "daSEkAdaSa" && n == 10 && m == 11 then [shthac] else []
  | _ => []

def specialLoan (x : Giving) :=
  let s := x.q.phrase.stem
  let a := loanAffixes s x.act
  choose x.q .acc .object (tainted x && !a.isEmpty) s a

def SpecialLoanSpec (x : Giving) :=
  let p := x.q.phrase
  Support p .acc .object ∧ Tainted x ∧
    ((p.stem = "kusIda" ∧ (∃ n m, x.act = .advance n m ∧ n < m) ∧
      Permit x.q (.attach p.occurrence p.stem (.marked .zWan))) ∨
     (p.stem = "daSEkAdaSa" ∧ x.act = .advance 10 11 ∧
      Permit x.q (.attach p.occurrence p.stem (.other "zWac"))))

-- coverage: 4.4.31 | exactSpecialLoan | Replace ṭhak with ṣṭhan on kusīda and ṣṭhac on daśaikādaśa for the censured advance.
-- reading: 4.4.31 | exactSpecialLoan | Kāśikā and Bālamanoramā preserve garhya and prescribe the two suffixes in order. The second base names ten advanced for eleven. | The two loan designations, principal and return in the terms of the contract, valuation of the giving and accusative support. | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.31.htm
theorem exactSpecialLoan : RuleExact "4.4.31" specialLoan SpecialLoanSpec := by
  refine ⟨?_, ⟨⟨objectQuery "daSEkAdaSa" shthac,.advance 10 11,true⟩, by decide⟩,
    ⟨⟨objectQuery "daSEkAdaSa" shthan,.advance 10 11,true⟩, by decide⟩⟩
  intro q
  by_cases a : q.q.phrase.stem = "kusIda"
  · cases h : q.act <;> simp [specialLoan,SpecialLoanSpec,h,loanAffixes,a,choose,
      Taddhita.optional,checkSource_iff,tainted_iff,Tainted,Permit,shthan,and_assoc]
    intros
    simp_all [eq_comm (a := Proposal.attach _ _ _) (b := q.q.answer)]
  · cases h : q.act <;> simp [specialLoan,SpecialLoanSpec,h,loanAffixes,a,choose,
      Taddhita.optional,checkSource_iff,tainted_iff,Tainted,Permit,shthac,and_assoc]
    intros
    simp_all [eq_comm (a := Proposal.attach _ _ _) (b := q.q.answer)]


theorem exceptionsDisjoint (x : Giving) (h : specialLoan x = true) : give x = false := by
  obtain ⟨_,_,h'⟩ := (exactSpecialLoan.iff_spec x).mp h
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨_,_,h₁,h₂,_⟩ := (exactGive.iff_spec x).mp e
  rcases h' with ⟨a,_⟩ | ⟨a,_⟩
  · exact h₁ a
  · exact h₂ a

theorem creditorContrasts :
    give ⟨⟨obj "vfdDi",affix "vfDuzi"⟩,.advance 5 7,true⟩ = true ∧
    give ⟨objectQuery "vfdDi",.advance 5 7,true⟩ = false ∧
    give ⟨objectQuery "kusIda",.advance 1 2,true⟩ = false ∧
    specialLoan ⟨objectQuery "kusIda" shthan,.advance 1 2,true⟩ = true ∧
    specialLoan ⟨objectQuery "kusIda" shthan,.advance 1 2,false⟩ = false ∧
    specialLoan ⟨objectQuery "daSEkAdaSa" shthac,.advance 11 10,true⟩ = false ∧
    specialLoan ⟨⟨obj "daSEkAdaSa",free⟩,.advance 10 11,true⟩ = true := by decide

/-! ### Objects of karoti and hanti

For śabda take the analysis of words into their constituents.
For dardura take Padamañjarī's vessel interpretation, distinct
from the reported use of an imitative sound. A word denoting
a particular vessel is understood when the action is making
a vessel, not every use of the homonymous stem. -/

inductive Work where
  | analyseWord | manufactureVessel | makeNoise | other
  deriving DecidableEq

structure Making where
  q : Query
  activity : Work

def make (x : Making) :=
  defaultRun .acc .object .other (fun p =>
    [("Sabda",Work.analyseWord),("dardura",.manufactureVessel)].contains
      (p.stem,x.activity)) x.q

def MakeSpec (x : Making) :=
  Default .acc .object .other x.q ∧
    ((x.q.phrase.stem = "Sabda" ∧ x.activity = .analyseWord) ∨
     (x.q.phrase.stem = "dardura" ∧ x.activity = .manufactureVessel))

-- coverage: 4.4.34 | exactMake | Allow ṭhak on accusative śabda in grammatical analysis or dardura in making a vessel.
-- reading: 4.4.34 | exactMake | Padamañjarī on analysis into stem and affix and on the vessel interpretation of dardura. Producing a noise alone is excluded. | Lexical identity, action denoted by karoti, object case, grammatical ordering and link. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/चतुर्थोऽध्यायः/चतुर्थः_पादः
theorem exactMake : RuleExact "4.4.34" make MakeSpec := by
  refine ⟨?_, ⟨⟨objectQuery "Sabda",.analyseWord⟩, by decide⟩,
    ⟨⟨objectQuery "Sabda",.makeNoise⟩, by decide⟩⟩
  intro q
  simp [make,MakeSpec,default_iff]

/-- Lexical semantics of the accusative object of killing. A narrower
category includes every species in a domain, independently of the
spelling of the name. The synonym relation compares ordinary names
of the entire class, excluding descriptive epithets. For mṛga the
class includes wild quadrupeds. Bālamanoramā explicitly restricts
synonyms of matsya to mīna. Thus animiṣa cannot be rescued merely
by classifying it as a synonym of fish. -/
inductive Domain where | bird | fish | game | other
  deriving DecidableEq

inductive Extension where | cited | synonym | species | epithet | other
  deriving DecidableEq

structure Hunting where
  q : Query
  domain : Domain
  term : Extension

def cited : Domain → String
  | .bird => "pakzin"
  | .fish => "matsya"
  | .game => "mfga"
  | .other => ""

def quarry (x : Hunting) (p : Phrase) :=
  x.domain != .other &&
    match x.term with
    | .cited => p.stem == cited x.domain
    | .synonym => x.domain != Domain.fish || p.stem == "mIna"
    | .species => true
    | _ => false

def hunt (x : Hunting) := defaultRun .acc .object .strike (quarry x) x.q

def HuntSpec (x : Hunting) :=
  let s := x.q.phrase.stem
  Default .acc .object .strike x.q ∧
    ((x.domain = .bird ∧ ((x.term = .cited ∧ s = "pakzin") ∨
      x.term = .synonym ∨ x.term = .species)) ∨
     (x.domain = .fish ∧ ((x.term = .cited ∧ s = "matsya") ∨
      (x.term = .synonym ∧ s = "mIna") ∨ x.term = .species)) ∨
     (x.domain = .game ∧ ((x.term = .cited ∧ s = "mfga") ∨
      x.term = .synonym ∨ x.term = .species)))

private def killing (s : String) : Query := ⟨obj s .strike,affix s⟩

-- coverage: 4.4.35 | exactHunt | Attach ṭhak under hanti to the three class names, their ordinary synonyms or species terms, restricting the fish synonym to mīna.
-- reading: 4.4.35 | exactHunt | Kāśikā's three levels of designation with Bālamanoramā on matsya and Nyāsa on nonstandard epithets. | Object of killing, lexical stem, domain and semantic relation to the cited class, including species membership. Strike here is the killing use of han. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.35.htm
theorem exactHunt : RuleExact "4.4.35" hunt HuntSpec := by
  refine ⟨?_, ⟨⟨killing "mIna",.fish,.synonym⟩, by decide⟩,
    ⟨⟨killing "animiza",.fish,.synonym⟩, by decide⟩⟩
  intro q
  rw [hunt,default_iff]
  cases d : q.domain <;> cases e : q.term <;>
    simp [HuntSpec,quarry,cited,d,e]

def ambush (x : Pari) :=
  let p := x.q.phrase
  choose x.q .acc .manner (alignment x && p.stem == "paripanTa" &&
    p.form == .compound "pari" "panTa" && [Taddhita.Use.stand,.strike].contains p.relation)
    p.stem [thak]

def AmbushSpec (x : Pari) :=
  let p := x.q.phrase
  Support p .acc .manner ∧ Aligned x ∧ p.stem = "paripanTa" ∧
  p.form = .compound "pari" "panTa" ∧
  (p.relation = .stand ∨ p.relation = .strike) ∧ Permit x.q (addition x.q .Wak)

private def road (u : Taddhita.Use) : Query :=
  ⟨{obj "paripanTa" u with role := .manner,form := .compound "pari" "panTa"},affix "paripanTa"⟩

-- coverage: 4.4.36 | exactAmbush | Permit ṭhak on paripantha under both tiṣṭhati and hanti, for avoiding or occupying the path.
-- reading: 4.4.36 | exactAmbush | Kāśikā makes ca coordinate the two predicates. Bālamanoramā takes an adverbial accusative in both compound readings. Pantha is the compound allomorph. | Stem, compound members and type, meaning of pari, predicate and connected accusative modifier. | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.36.htm
theorem exactAmbush : RuleExact "4.4.36" ambush AmbushSpec := by
  refine ⟨?_, ⟨⟨road .strike,.avyayi,.excluding⟩, by decide⟩,
    ⟨⟨road .runTo,.avyayi,.excluding⟩, by decide⟩⟩
  intro q
  simp [ambush,AmbushSpec,one_iff,alignment_iff,thak,addition,and_assoc]

theorem mannerControls :
    turn ⟨side "muKa",.avyayi,.excluding⟩ = true ∧
    ambush ⟨road .stand,.pradi,.around⟩ = true ∧
    ambush ⟨road .strike,.pradi,.around⟩ = true ∧
    ambush ⟨road .stand,.pradi,.excluding⟩ = false ∧
    make ⟨objectQuery "dardura",.manufactureVessel⟩ = true ∧
    make ⟨objectQuery "Sabda",.manufactureVessel⟩ = false ∧
    hunt ⟨killing "mayUra",.bird,.species⟩ = true ∧
    hunt ⟨killing "sUkara",.game,.species⟩ = true ∧
    hunt ⟨killing "Sakuni",.bird,.synonym⟩ = true ∧
    hunt ⟨killing "ajiHva",.fish,.epithet⟩ = false := by decide


/-! ### Running towards a path, place or protection

A mātha component is the actual final member meaning path.
The spelling alone cannot establish that, and bare mātha is
insufficient. In anupada the intended relation follows behind
a step. Proximity and extension along something are independent
uses of anu. -/

inductive Anu where | behind | nearby | along | other
  deriving DecidableEq

structure Path where
  q : Query
  kind : Compound
  anu : Anu

def pathHead (x : Path) (p : Phrase) :=
  let endMatha := match p.form with
    | .compound _ r => r == "mATa"
    | _ => false
  (endMatha && p.sense == .path) || p.stem == "padavI" ||
    (p.stem == "anupada" && p.form == .compound "anu" "pada" &&
      x.kind == .avyayi && x.anu == .behind)

def runPath (x : Path) := defaultRun .acc .object .runTo (pathHead x) x.q

def RunPathSpec (x : Path) :=
  let p := x.q.phrase
  Default .acc .object .runTo x.q ∧
    (((∃ l, p.form = .compound l "mATa") ∧ p.sense = .path) ∨
     p.stem = "padavI" ∨ (p.stem = "anupada" ∧ p.form = .compound "anu" "pada" ∧
       x.kind = .avyayi ∧ x.anu = .behind))

private def step : Query :=
  ⟨{obj "anupada" .runTo with form := .compound "anu" "pada"},affix "anupada"⟩

-- coverage: 4.4.37 | exactRunPath | Permit ṭhak for running to a mātha-final compound, padavī or postpositional anupada.
-- reading: 4.4.37 | exactRunPath | Nyāsa requires mātha as a path and limits anupada to the following sense of the avyayībhāva, excluding the proximity and prādi readings. | First accusative motion object, lexical and compound analysis, motion predicate and meaning of anu. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.37.htm
theorem exactRunPath : RuleExact "4.4.37" runPath RunPathSpec := by
  refine ⟨?_, ⟨⟨step,.avyayi,.behind⟩, by decide⟩,
    ⟨⟨step,.avyayi,.nearby⟩, by decide⟩⟩
  intro q
  rw [runPath,default_iff]
  cases h : q.q.phrase.form <;>
    simp [pathHead,RunPathSpec,h,and_assoc,or_assoc]

def cry (q : Query) :=
  let p := q.phrase
  choose q .acc .object (p.relation == .runTo && p.stem == "Akranda" &&
    [Taddhita.Reading.placeOfCrying,.refuge].contains p.sense) p.stem [thanj,thak]

def CrySpec (q : Query) :=
  let p := q.phrase
  Support p .acc .object ∧ p.relation = .runTo ∧ p.stem = "Akranda" ∧
    (p.sense = .placeOfCrying ∨ p.sense = .refuge) ∧
    PermitTwo q (addition q .WaY) (addition q .Wak)

private def distress (r : Taddhita.Reading) (s : Suffix) : Query :=
  ⟨{obj "Akranda" .runTo with sense := r},affix "Akranda" s⟩

-- coverage: 4.4.38 | exactCry | Offer both ṭhañ and ṭhak with ākranda as the goal of running in either the place or refuge reading.
-- reading: 4.4.38 | exactCry | Kāśikā and Padamañjarī take ākranda as the place of crying out or the refuge of those calling for help. The two marked suffixes differ in later accent. | Motion predicate, connected accusative goal, lexical identity and reading, proposed attachment or free expression. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactCry : RuleExact "4.4.38" cry CrySpec := by
  refine ⟨?_, ⟨distress .refuge thanj, by decide⟩,
    ⟨distress .ordinary thak, by decide⟩⟩
  intro q
  simp [cry,CrySpec,two_iff,thanj,thak,addition,and_assoc]

inductive Prati where | distributed | facing | reached | other
  deriving DecidableEq

structure Taking where
  q : Query
  kind : Compound
  useAs : Prati

def takingBase (x : Taking) (p : Phrase) :=
  ["arTa","lalAma"].contains p.stem ||
    (p.stem == "pratikaRWa" && p.form == .compound "prati" "kaRWa" &&
      x.kind == .avyayi && [Prati.distributed,.facing].contains x.useAs)

def take (x : Taking) := defaultRun .acc .object .take (takingBase x) x.q

def TakeSpec (x : Taking) :=
  let p := x.q.phrase
  Default .acc .object .take x.q ∧
    (p.stem = "arTa" ∨ p.stem = "lalAma" ∨
     (p.stem = "pratikaRWa" ∧ p.form = .compound "prati" "kaRWa" ∧
      x.kind = .avyayi ∧ (x.useAs = .distributed ∨ x.useAs = .facing)))

private def throat : Query :=
  ⟨{obj "pratikaRWa" .take with form := .compound "prati" "kaRWa"},affix "pratikaRWa"⟩

-- coverage: 4.4.40 | exactTake | Allow ṭhak for accusative artha, lalāma or distributive or facing pratikaṇṭha in the taking sense.
-- reading: 4.4.40 | exactTake | Nyāsa accepts two avyayībhāva readings and excludes the identically spelled tatpuruṣa. The two other stems need no preceding prati. | Grammatical object of gṛhṇāti, lexical stem, compound analysis, meaning of prati and proposed suffix location. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.40.htm
theorem exactTake : RuleExact "4.4.40" take TakeSpec := by
  refine ⟨?_, ⟨⟨throat,.avyayi,.facing⟩, by decide⟩,
    ⟨⟨throat,.pradi,.reached⟩, by decide⟩⟩
  intro q
  simp [take,TakeSpec,default_iff,takingBase,and_assoc,or_assoc]

theorem pathControls :
    runPath ⟨⟨{obj "daRqamATa" .runTo with form := .compound "daRqa" "mATa",sense := .path},
      affix "daRqamATa"⟩,.other,.other⟩ = true ∧
    runPath ⟨⟨{obj "mATa" .runTo with sense := .path},affix "mATa"⟩,.other,.other⟩ = false ∧
    cry (distress .placeOfCrying thak) = true ∧
    cry (distress .placeOfCrying thanj) = true ∧
    cry {distress .refuge thak with answer := free} = true ∧
    take ⟨throat,.avyayi,.distributed⟩ = true ∧
    take ⟨⟨obj "lalAma" .take,affix "lalAma"⟩,.other,.other⟩ = true ∧
    take ⟨⟨obj "arTa" .take,.attach 2 "arTa" thak⟩,.other,.other⟩ = false := by decide


/-! ## Fixed ac compounds, 5.4.77

Kāśikā on 5.4.77
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
and Nyāsa on the restrictions of compound type and internal changes
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.77.htm

Here the whole expression is prescribed. Distinguish the actual
compound constituents from the material preceding the vowel of ac
in its stipulated stem. For instance the loss in aṣṭhīvat, pad
in place of pāda, the m ending after rātri, and śun instead of
the usual reduction of śvan in upaśuna are recorded by the fixed
bases. A stem is given without external inflection. The lexical
stipulation includes sucatura despite the earlier general ban
with laudatory su. The further proposal about tri and upa before
catur is a separate vārttika.

The relation is a semantic refinement of the compound analysis.
Coordination covers joint and aggregate reference. The three
expressions ending in divā have their own readings, including the
distributive force in ahardiva. The two dvigus collect lifetimes,
as distinct from the age belonging to two or three people.
-/

namespace Fixed

open CompoundsFinal (Kind Ends attach)

inductive Reading where
  | absentOrUnseen | departed | excellent | coordination
  | temporal | distributive | entirety | certain | genitive
  | collection | sameReferent | proximity | locative | other
  deriving DecidableEq

structure Item where
  kind : Kind
  useAs : Reading
  left : String
  right : String
  body : String

def items : List Item := [
  ⟨.bahu,.absentOrUnseen,"naY","catur","acatur"⟩,
  ⟨.bahu,.departed,"vi","catur","vicatur"⟩,
  ⟨.bahu,.excellent,"su","catur","sucatur"⟩,
  ⟨.dvandva,.coordination,"strI","puMs","strIpuMs"⟩,
  ⟨.dvandva,.coordination,"Denu","anaquh","Denvanaquh"⟩,
  ⟨.dvandva,.coordination,"fc","sAman","fksAm"⟩,
  ⟨.dvandva,.coordination,"vAc","manas","vANmanas"⟩,
  ⟨.dvandva,.coordination,"akzi","BrU","akziBruv"⟩,
  ⟨.dvandva,.coordination,"dAra","go","dAragav"⟩,
  ⟨.dvandva,.coordination,"Uru","azWIvat","UrvazWIv"⟩,
  ⟨.dvandva,.coordination,"pAda","azWIvat","padazWIv"⟩,
  ⟨.dvandva,.temporal,"naktam","divA","naktaMdiv"⟩,
  ⟨.dvandva,.temporal,"rAtri","divA","rAtriMdiv"⟩,
  ⟨.dvandva,.distributive,"ahan","divA","ahardiv"⟩,
  ⟨.avyayi,.entirety,"saha","rajas","sarajas"⟩,
  ⟨.tat,.certain,"nis","Sreyas","niHSreyas"⟩,
  ⟨.tat,.genitive,"puruza","Ayus","puruzAyuz"⟩,
  ⟨.dvigu,.collection,"dvi","Ayus","dvyAyuz"⟩,
  ⟨.dvigu,.collection,"tri","Ayus","tryAyuz"⟩,
  ⟨.dvandva,.coordination,"fc","yajus","fgyajuz"⟩,
  ⟨.tat,.sameReferent,"jAta","ukzan","jAtokz"⟩,
  ⟨.tat,.sameReferent,"mahat","ukzan","mahokz"⟩,
  ⟨.tat,.sameReferent,"vfdDa","ukzan","vfdDokz"⟩,
  ⟨.avyayi,.proximity,"upa","Svan","upaSun"⟩,
  ⟨.tat,.locative,"gozWa","Svan","gozWaSv"⟩]

structure Request where
  q : CompoundsFinal.Query
  useAs : Reading
  stem : List Char

def applicable (x : Request) (i : Item) :=
  let f := x.q.f
  (f.kind,x.useAs) == (i.kind,i.useAs) && f.earlier.isEmpty &&
    (f.left,f.right) == (i.left,i.right)

def fixedAc (x : Request) :=
  let licensed := items.filter (applicable x)
  let forms := licensed.map (fun i => (attach x.q.f .ac, i.body.toList ++ ['a']))
  forms.contains (x.q.result,x.stem)

def FixedAcSpec (x : Request) :=
  Ends x.q .ac ∧ ∃ i ∈ items, x.q.f.kind = i.kind ∧ x.useAs = i.useAs ∧
    x.q.f.earlier = [] ∧ x.q.f.left = i.left ∧ x.q.f.right = i.right ∧
    x.stem.reverse = 'a' :: i.body.toList.reverse

theorem insertion (q : CompoundsFinal.Query) :
    attach q.f .ac = q.result ↔ Ends q .ac := by
  rw [eq_comm,CompoundsFinal.Result.ext_iff,← List.reverse_inj]
  simp [attach,CompoundsFinal.bare,Ends,CompoundsFinal.members,List.map_reverse]

theorem spell (s t : List Char) : s ++ ['a'] = t ↔ t.reverse = 'a' :: s.reverse := by
  rw [eq_comm,← List.reverse_inj]
  simp

private def propose (k : Kind) (r : Reading) (l h s : String) : Request :=
  let f : CompoundsFinal.Frame := {kind := k,left := l,right := h}
  ⟨⟨f,attach f .ac⟩,r,s.toList⟩

-- coverage: 5.4.77 | exactFixedAc | For all 25 stipulated combinations, insert ac inside the specified compound and realize the prescribed stem.
-- reading: 5.4.77 | exactFixedAc | Kāśikā and Nyāsa on nipātana, including class and sense restrictions and fixed internal changes. The separate tri and upa supplement to catur is outside the transmitted list. | Analyzed compound node with citation stems, compound relation and semantic use. Both the marked formation and citation stem are tested. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactFixedAc : RuleExact "5.4.77" fixedAc FixedAcSpec := by
  refine ⟨?_, ⟨propose .avyayi .proximity "upa" "Svan" "upaSuna", by decide⟩,
    ⟨propose .dvandva .coordination "puruza" "Ayus" "puruzAyuza", by decide⟩⟩
  intro q
  simp only [fixedAc,List.contains_iff_mem,List.mem_map,List.mem_filter,
    applicable,Bool.and_eq_true,beq_iff_eq,Prod.mk.injEq,List.isEmpty_iff,
    insertion,spell,FixedAcSpec]
  constructor
  · rintro ⟨i,⟨hi,⟨⟨e1,e2⟩,h⟩,e3,e4⟩,a,b⟩
    exact ⟨a,i,hi,e1,e2,h,e3,e4,b⟩
  · rintro ⟨a,i,hi,e1,e2,h,e3,e4,b⟩
    exact ⟨i,⟨hi,⟨⟨e1,e2⟩,h⟩,e3,e4⟩,a,b⟩

theorem internalContrasts :
    fixedAc (propose .dvandva .temporal "rAtri" "divA" "rAtriMdiva") = true ∧
    fixedAc (propose .dvandva .temporal "rAtri" "divA" "rAtridiva") = false ∧
    fixedAc (propose .dvandva .coordination "ahan" "divA" "ahardiva") = false ∧
    fixedAc (propose .dvandva .distributive "ahan" "divA" "ahardiva") = true ∧
    fixedAc (propose .bahu .excellent "su" "catur" "sucatura") = true ∧
    fixedAc (propose .tat .genitive "dvi" "Ayus" "dvyAyuza") = false ∧
    fixedAc (propose .dvigu .collection "dvi" "Ayus" "dvyAyuza") = true := by decide

end Fixed


/-! ## The extent of trā, 5.4.56

Follow the five stems and unrestricted verb construction of Puṣpā
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
and Nyāsa's distinction between inherited choice and bahulam
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.56.htm.

Bahulam extends the inventory according to usage, not by making
every stem available. Keep independent textual citations for that
open extension, alongside the published bahutrā of Ṛgveda 10.164.2.
Bālamanoramā explains this by bahu in the locative or accusative.
The cited pada is an unsegmented string of sounds before external
sandhi, accompanied by its semantic nominal paraphrase. The proposed
answer distinguishes the nominal from the marked derivative.
No witness supplies an affix identity or whether the proposal passes.
The result is relative to the usage supplied, not a claim to possess
a complete corpus. There is no test for a particular governing verb,
a previous change of state, gift or transfer of control. -/

namespace Usage

inductive Case where | acc | loc | other
  deriving DecidableEq

structure Citation where
  nominal : String
  role : Case
  pada : List Char

inductive Result where
  | nominal (key : String) (role : Case)
  | derivative (base : String) (suffix : String)
  deriving DecidableEq

structure Request where
  stem : String
  role : Case
  corpus : List Citation
  answer : Result

def sources (x : Request) : List Citation :=
  ⟨"bahu",.loc,"bahutrA".toList⟩ :: ⟨"bahu",.acc,"bahutrA".toList⟩ :: x.corpus

def witnessed (x : Request) :=
  (sources x).any fun c => c.nominal == x.stem && c.role == x.role &&
    c.pada.reverse == ['A','r','t'] ++ x.stem.toList.reverse

def Witness (x : Request) :=
  ∃ c ∈ sources x, c.nominal = x.stem ∧ c.role = x.role ∧
    c.pada = x.stem.toList ++ ['t','r','A']

theorem witnessed_iff (x : Request) : witnessed x = true ↔ Witness x := by
  have aux (ys : List Char) : ys.reverse = ['A','r','t'] ++ x.stem.toList.reverse ↔
      ys = x.stem.toList ++ ['t','r','A'] := by
    conv => rhs; rw [← List.reverse_inj]
    simp
  simp only [witnessed,Witness,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,aux,and_assoc]

def tra (x : Request) :=
  x.role != .other &&
    (["deva","manuzya","puruza","puru","martya"].contains x.stem || witnessed x) &&
    [Result.nominal x.stem x.role,.derivative x.stem "trA"].contains x.answer

def TraSpec (x : Request) :=
  (x.role = .acc ∨ x.role = .loc) ∧
   (x.stem = "deva" ∨ x.stem = "manuzya" ∨ x.stem = "puruza" ∨
    x.stem = "puru" ∨ x.stem = "martya" ∨ Witness x) ∧
   (x.answer = .nominal x.stem x.role ∨ x.answer = .derivative x.stem "trA")

-- coverage: 5.4.56 | exactTra | Offer trā beside the accusative or locative nominal for the five named stems and the usage-based bahulam extension, including bahutrā.
-- reading: 5.4.56 | exactTra | Kāśikā and Nyāsa distinguish continuing optionality from extension by usage. No restriction of verb or dependence, and no sāti. | Lexical key, case in the equivalent paraphrase, proposed analysis and external citation corpus with nominal interpretations for additional usage. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.56.htm
theorem exactTra : RuleExact "5.4.56" tra TraSpec := by
  refine ⟨?_, ⟨⟨"bahu",.loc,[],.derivative "bahu" "trA"⟩, by decide⟩,
    ⟨⟨"deva",.loc,[],.derivative "deva" "sAti"⟩, by decide⟩⟩
  intro q
  cases e : q.role <;> simp [tra,TraSpec,e,witnessed_iff,and_assoc,or_assoc]

theorem usageControls :
    tra ⟨"deva",.acc,[],.derivative "deva" "trA"⟩ = true ∧
    tra ⟨"martya",.loc,[],.nominal "martya" .loc⟩ = true ∧
    tra ⟨"puru",.other,[],.derivative "puru" "trA"⟩ = false ∧
    tra ⟨"rAjan",.acc,[⟨"rAjan",.acc,"rAjasAt".toList⟩],.derivative "rAjan" "trA"⟩ = false :=
  by decide

end Usage

end Panini.Certified.SpecialRelations
