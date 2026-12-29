import Panini.RuleExact
import Panini.Certified.CompoundsFinal
import Panini.Certified.PrefixMeanings

/-!
# Taddhita operations and the compound boundary in 5.4

Jayāditya and Vāmana's Kāśikā in the Puṣpā edition is the main reading.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/

At 5.4.7 the commentary distinguishes the obligatory groups, among
them samāsāntas, from earlier vun and kan. At 5.4.23 and 5.4.39 it
reaffirms the general option of 4.1.82. In this chapter an unextended
expression can be a phrase. We preserve this choice separately from
a failure to contribute any output. The working inputs are grammatical
analyses. A nominal is a prātipadika or a stem extended by ṅī or āp.
All lexical keys designate entries, not merely terminal letters.
-/

namespace Panini.Certified.CompoundSuffixes

/-! ## A distributive expression, a fine or a gift

The output explicitly registers the deletion belonging to the vun step.
It does not wait for a vowel-initial affix to delete the a by 6.4.148.
This leaves room for pād to become pad independently under 6.4.130.
An unextended expression retains the original analysis.
-/

inductive Transfer where
  | penalty | donation | other
  deriving DecidableEq

structure Amount where
  earlier : List String
  final : String
  numeralFirst : Bool
  distributive : Bool
  transaction : Transfer

inductive Extension where
  | expression
  | vun (members : List String) (independentLoss : Bool) (feminine : Bool)
  deriving DecidableEq

structure Quantity where
  base : Amount
  answer : Extension

def counted (b : Amount) :=
  !b.earlier.isEmpty && b.numeralFirst && ["pāda","śata"].contains b.final

def offerVun (b : Amount) : List Extension :=
  [.vun (b.earlier ++ [b.final.dropRight 1]) true true, .expression]

def introduce (context : Amount → Bool) (q : Quantity) :=
  counted q.base && context q.base && (offerVun q.base).contains q.answer

def Coupled (q : Quantity) : Prop :=
  q.base.earlier ≠ [] ∧ q.base.numeralFirst ∧
    ((q.base.final = "pāda" ∧
      (q.answer = .vun (q.base.earlier ++ ["pād"]) true true ∨ q.answer = .expression)) ∨
     (q.base.final = "śata" ∧
      (q.answer = .vun (q.base.earlier ++ ["śat"]) true true ∨ q.answer = .expression)))

theorem introduce_iff (p : Amount → Bool) (q : Quantity) :
    introduce p q ↔ Coupled q ∧ p q.base := by
  by_cases a : q.base.final = "pāda"
  · simp [introduce, counted, offerVun, Coupled, a, and_assoc, and_left_comm, and_comm,
      show "pāda".dropRight 1 = "pād" from rfl]
  by_cases b : q.base.final = "śata" <;>
    simp [introduce,counted,offerVun,Coupled,a,b,and_assoc,and_left_comm,and_comm,
      show "śata".dropRight 1 = "śat" from rfl]

def distributionSpec (q : Quantity) : Prop := Coupled q ∧ q.base.distributive

-- coverage: 5.4.1 | exactShares | Couple distributive vun with independent loss of the last vowel and a feminine derivative, preserving the phrase.
-- reading: 5.4.1 | exactShares | Kāśikā on numeral-initial pāda and śata, separate from the vārttika extending the list beyond the two sūtra terms | Analyzed constituents, numeral status of the first and the distributive interpretation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactShares : RuleExact "5.4.1" (introduce Amount.distributive) distributionSpec := by
  constructor
  · intro q; exact introduce_iff _ _
  · exact ⟨⟨⟨["dvi"],"pāda",true,true,.other⟩,.vun ["dvi","pād"] true true⟩,rfl⟩
  · exact ⟨⟨⟨["dvi"],"pāda",true,true,.other⟩,.vun ["dvi","pāda"] true true⟩,rfl⟩

def transfer (b : Amount) := !b.distributive && b.transaction != .other
def transferSpec (q : Quantity) : Prop :=
  Coupled q ∧ q.base.distributive = false ∧
    (q.base.transaction = .penalty ∨ q.base.transaction = .donation)

-- coverage: 5.4.2 | exactTransfer | Extend the same paired operation and phrase choice to a non-distributive fine or gift.
-- reading: 5.4.2 | exactTransfer | Kāśikā and Nyāsa taking daṇḍa as punishment and vyavasarga as donation, leaving distributive uses to 5.4.1 | Nominal compound members, numeral status, distributivity and purpose of the transfer | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactTransfer : RuleExact "5.4.2" (introduce transfer) transferSpec := by
  constructor
  · intro q; cases h : q.base.transaction <;> simp [transferSpec,introduce_iff,transfer,h]
  · exact ⟨⟨⟨["tri"],"śata",true,false,.penalty⟩,.vun ["tri","śat"] true true⟩,rfl⟩
  · exact ⟨⟨⟨["tri"],"śata",true,false,.other⟩,.vun ["tri","śat"] true true⟩,rfl⟩

/-! ## Kan, ṭhak and aṇ

The underlying source and intended sense have independent identifiers.
For an operation preserving the sense, agreement of identifiers is
required. The class in 5.4.3 and the extent in 5.4.4 are conveyed by
the expression itself. In 5.4.5 a separate upapada conveys the half
sense. That prohibition is on bare svārtha kan in the Kāśikā's
concluding discussion and does not introduce a half sense.
-/

inductive Mark where
  | kan | thak | an
  deriving DecidableEq

inductive Choice where
  | unextended
  | attach (source : String) (suffix : Mark)
  deriving DecidableEq

inductive Domain where
  | sesame | rice | liquor | garment | snake | sali
  | season | animal | dexterous | artificial | vedaCompleted | empty
  | despised | thread | body | blackAntelope | other
  deriving DecidableEq

inductive Mode where
  | subtypeBearer | similarBearer | abstractType | other
  deriving DecidableEq

inductive Modifier where
  | half | other
  deriving DecidableEq

structure Input where
  key : String
  original : Nat := 0
  intended : Nat := 0
  domain : Domain := .other
  mode : Mode := .other
  kta : Bool := false
  total : Nat := 0
  affected : Nat := 0
  upapada : Option Modifier := none
  comparativeIyas : Bool := false
  girlsToy : Bool := false
  satrOfVid : Bool := false

structure Query where
  x : Input
  answer : Choice

def choices (m : Mark) (base : String) : List Choice :=
  [.attach base m,.unextended]

def May (q : Query) (m : Mark) (base : String) : Prop :=
  q.answer = .attach base m ∨ q.answer = .unextended

def Same (x : Input) := x.intended = x.original
def give (p : Input → Bool) (m : Mark) (spelling : Input → String) (q : Query) : Bool :=
  q.x.original == q.x.intended && p q.x && (choices m (spelling q.x)).contains q.answer

theorem give_iff (p : Input → Bool) (m : Mark) (spell : Input → String) (q : Query) :
    give p m spell q ↔ Same q.x ∧ p q.x ∧ May q m (spell q.x) := by
  simp [give,Same,choices,May,and_assoc,eq_comm (a := q.x.original)]

/-- In the Nyāsa's first reading sthūla, aṇu, māṣa and iṣu are
four independent bases. All three of pādya, kāla and avadāta take
the liquor condition. Patra and mūla occur together or separately.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.3.htm -/
def typeUnrestricted : List String :=
  ["sthūla","aṇu","māṣa","iṣu","patra","mūla","patramūla",
   "kumārīputra","kumāra","śvaśura","maṇi"]

def typeRestricted : List (String × Domain) :=
  [("kṛṣṇa",.sesame),("yava",.rice),("pādya",.liquor),("kāla",.liquor),
   ("avadāta",.liquor),("gomūtra",.garment),("surā",.snake),("jīrṇa",.sali)]

def varieties (x : Input) :=
  [Mode.subtypeBearer,.similarBearer].contains x.mode &&
    (typeUnrestricted.contains x.key || typeRestricted.contains (x.key,x.domain))

def Sthuladi (x : Input) : Prop :=
  x.key ∈ typeUnrestricted ∨
  (x.key = "kṛṣṇa" ∧ x.domain = .sesame) ∨ (x.key = "yava" ∧ x.domain = .rice) ∨
  ((x.key = "pādya" ∨ x.key = "kāla" ∨ x.key = "avadāta") ∧ x.domain = .liquor) ∨
  (x.key = "gomūtra" ∧ x.domain = .garment) ∨ (x.key = "surā" ∧ x.domain = .snake) ∨
  (x.key = "jīrṇa" ∧ x.domain = .sali)

def varietySpec (q : Query) : Prop :=
  Same q.x ∧ (q.x.mode = .subtypeBearer ∨ q.x.mode = .similarBearer) ∧
    Sthuladi q.x ∧ May q .kan q.x.key

-- coverage: 5.4.3 | exactVariety | Offer kan in place of jātīyar to the complete sthūlādi group for a bearer of the variety or resemblance.
-- reading: 5.4.3 | exactVariety | Kāśikā with Nyāsa's four initial bases and Bālamanoramā on the bearer, excluding the separate cañcat and bṛhat supplements | Lexical citation, contextual denotation, kind of predication and intended sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactVariety : RuleExact "5.4.3" (give varieties .kan Input.key) varietySpec := by
  constructor
  · intro q
    simp [give_iff,varietySpec,varieties,typeRestricted,Sthuladi,or_and_right,or_assoc,and_assoc]
  · exact ⟨⟨{key := "kṛṣṇa",mode := .subtypeBearer,domain := .sesame},.attach "kṛṣṇa" .kan⟩,rfl⟩
  · exact ⟨⟨{key := "kṛṣṇa",mode := .subtypeBearer,domain := .rice},.attach "kṛṣṇa" .kan⟩,rfl⟩

/-- A result affected only in part has a positive affected extent
and a positive remainder. The two quantities use the same unit.
Sāmi and every synonym of it are recognized by meaning. -/
def partialResult (x : Input) :=
  x.kta && x.upapada != some .half && x.affected != 0 && decide (x.affected < x.total)
def partialSpec (q : Query) : Prop :=
  Same q.x ∧ q.x.kta ∧ q.x.upapada ≠ some .half ∧
    (∃ n r, q.x.affected = n + 1 ∧ q.x.total = q.x.affected + r + 1) ∧
    May q .kan q.x.key

theorem portion (a t : Nat) :
    a ≠ 0 ∧ a < t ↔ ∃ n r, a = n + 1 ∧ t = a + r + 1 := by
  constructor
  · intro h; exact ⟨a - 1,t - a - 1,by omega,by omega⟩
  · rintro ⟨n,r,h,k⟩; omega

-- coverage: 5.4.4 | exactPartial | Offer kan on kta when its result affects only part of the object and a separate half modifier does not already express this.
-- reading: 5.4.4 | exactPartial | Kāśikā and Nyāsa on incomplete coverage, read with the explanation of 5.4.5 | Outermost kta analysis, affected and total extents in common units, dependent word meaning and sense identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactPartial : RuleExact "5.4.4" (give partialResult .kan Input.key) partialSpec := by
  constructor
  · intro q
    rw [partialSpec,← portion]
    simp [give_iff,partialResult,and_assoc]
  · exact ⟨⟨{key := "bhinna",kta := true,total := 6,affected := 2},.attach "bhinna" .kan⟩,rfl⟩
  · exact ⟨⟨{key := "bhinna",kta := true,total := 6,affected := 6},.attach "bhinna" .kan⟩,rfl⟩

def removeKan (q : Query) :=
  q.x.original == q.x.intended && q.x.kta && q.x.upapada == some .half &&
  ((choices .kan q.x.key).filter (· != .attach q.x.key .kan)).contains q.answer
def removeSpec (q : Query) : Prop :=
  Same q.x ∧ q.x.kta ∧ q.x.upapada = some .half ∧ q.answer = .unextended

-- coverage: 5.4.5 | exactHalf | Delete the independent svārtha kan alternative on a kta base with sāmi or any equivalent upapada.
-- reading: 5.4.5 | exactHalf | Kāśikā's concluding analysis and Nyāsa on the redundant expression of partiality | Kta history, the upapada's meaning and the proposed use without a change of sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactHalf : RuleExact "5.4.5" removeKan removeSpec := by
  constructor
  · intro q
    simp [removeKan,removeSpec,Same,choices,and_assoc,eq_comm (a := q.x.original)]
  · exact ⟨⟨{key := "ardhakṛta",kta := true,upapada := some .half},.unextended⟩,rfl⟩
  · exact ⟨⟨{key := "sāmikṛta",kta := true,upapada := some .half},.attach "sāmikṛta" .kan⟩,rfl⟩


/-! ## Abundance in the plural

For the comparison in 5.4.22 use a record of independent taddhita
analyses. A lexical key and analysis identity together identify the
qualified base, including such features as accent, segmentation and
lexical sense. The catalogue gives all independently licensed outcomes
in the comparison domain (4.2.37–51) and can also contain other
analyses. Only the **affix** is copied. No collective meaning or genitive
syntax is imposed on the present expression. The input contains no
decision about abundance.

The two readings of abundance are inherited directly from 5.4.21.
Cardinality counts the items described, irrespective of the number
and gender of the resulting expression.
-/

inductive Comparison where
  | aggregate | descent | place | other
  deriving DecidableEq

structure Parallel where
  key : String
  analysis : Nat
  sense : Comparison
  suffix : String
  deriving DecidableEq

inductive Use where
  | phrase
  | add (base suffix : String)
  deriving DecidableEq

structure Plenty where
  name : String
  analysis : Nat
  members : Nat
  source : Nat
  result : Nat
  role : PrefixMeanings.CaseRole
  facts : List PrefixMeanings.Fact
  parallels : List Parallel
  answer : Use

def familiar (q : Plenty) : PrefixMeanings.Context :=
  ⟨{word := .other,sense := .other,output := .append .mayat,
    sourceId := q.source,resultId := q.result},q.role,q.facts⟩

def Abundant (q : Plenty) : Prop :=
  q.role = .nominative ∧
    ((q.result = q.source ∧ .abundant q.source ∈ q.facts) ∨
      .abundantIn q.source q.result ∈ q.facts)

theorem abundant_iff (q : Plenty) : PrefixMeanings.plenty (familiar q) ↔ Abundant q := by
  simp [PrefixMeanings.exactPlenty.iff_spec,familiar,PrefixMeanings.plentySpec,
    PrefixMeanings.self,Abundant]

def borrow (q : Plenty) : List Use :=
  q.parallels.filterMap fun p =>
    if p.sense == .aggregate && p.analysis == q.analysis && p.key == q.name then
      some (.add q.name p.suffix)
    else none

theorem borrow_iff (q : Plenty) : q.answer ∈ borrow q ↔
    ∃ aff, (⟨q.name,q.analysis,.aggregate,aff⟩ : Parallel) ∈ q.parallels ∧
      q.answer = .add q.name aff := by
  simp only [borrow,List.mem_filterMap]
  constructor
  · rintro ⟨⟨k,a,s,m⟩,h,p⟩
    simp at p
    rcases p with ⟨⟨⟨rfl,rfl⟩,rfl⟩,ha⟩
    exact ⟨_,h,ha.symm⟩
  · rintro ⟨m,h,r⟩
    exact ⟨_,h,by simp [r]⟩

def many (q : Plenty) :=
  PrefixMeanings.plenty (familiar q) && decide (q.members > 2) &&
  (Use.phrase :: .add q.name "mayaṭ" :: borrow q).contains q.answer

def manySpec (q : Plenty) : Prop :=
  Abundant q ∧ 2 < q.members ∧
    (q.answer = .phrase ∨ q.answer = .add q.name "mayaṭ" ∨
      ∃ aff, (⟨q.name,q.analysis,.aggregate,aff⟩ : Parallel) ∈ q.parallels ∧
        q.answer = .add q.name aff)

private def cakes : Plenty :=
  ⟨"modaka",1,7,4,8,.nominative,[.abundantIn 4 8],
   [⟨"modaka",1,.aggregate,"ṭhak"⟩,⟨"modaka",2,.place,"aṇ"⟩],.add "modaka" "ṭhak"⟩

-- coverage: 5.4.22 | exactAbundance | For plural abundant items copy all same-base collective affixes alongside mayaṭ and the phrase option in either reading.
-- reading: 5.4.22 | exactAbundance | Kāśikā with Nyāsa on samūhavat as suffix transfer and independent output number | Complete collective analysis catalogue on the qualified source, linked nominative abundance facts and item cardinality | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactAbundance : RuleExact "5.4.22" many manySpec := by
  constructor
  · intro q
    simp [many,manySpec,abundant_iff,borrow_iff,and_assoc]
  · exact ⟨cakes,rfl⟩
  · exact ⟨{cakes with answer := .add "modaka" "aṇ"},rfl⟩

/-! ## Dative purpose

Read the numbered tādarthya extension with Bālamanoramā on 5.4.25,
taking the lexical citations pāda and argha as in the pinned text
and the Kāśikā. Separate Vedic svārtha usages and the subsequent
vārttikas are outside this purpose prescription.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.25.htm
-/
structure Purpose where
  base : String
  reference : Nat
  object : Nat
  role : PrefixMeanings.CaseRole
  facts : List PrefixMeanings.Fact
  answer : Use

def purpose (q : Purpose) :=
  ["pāda","argha"].contains q.base && q.role == .dative &&
  q.facts.contains (.forUseOf q.object q.reference) &&
  [Use.add q.base "yat", .phrase].contains q.answer

def purposeSpec (q : Purpose) : Prop :=
  (q.base = "pāda" ∨ q.base = "argha") ∧ q.role = .dative ∧
    .forUseOf q.object q.reference ∈ q.facts ∧
    (q.answer = .add q.base "yat" ∨ q.answer = .phrase)

-- coverage: 5.4.25 | exactPurpose | Offer yat or the expression for a thing intended for dative pāda or argha.
-- reading: 5.4.25 | exactPurpose | Bālamanoramā on the two sūtra terms continuing tādarthye yat, apart from distinct svārtha supplements | Dative dependency and directed purpose relation between the object and the named referent | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.25.htm
theorem exactPurpose : RuleExact "5.4.25" purpose purposeSpec := by
  constructor
  · intro q; simp [purpose,purposeSpec,and_assoc]
  · exact ⟨⟨"pāda",0,1,.dative,[.forUseOf 1 0],.add "pāda" "yat"⟩,rfl⟩
  · exact ⟨⟨"argha",0,1,.dative,[.forUseOf 0 1],.add "argha" "yat"⟩,rfl⟩

/-! ## Lexical groups

The unrestricted lists below are the Puṣpā readings, with technical
citations retained as entry identifiers. E.g. vidan is the entry
for śatṛ on vid, not a sound-matched homonym. The separately qualified
entries are tested against their contextual senses.
-/

def yavaFree : List String := ["yāva","maṇi","asthi","caṇḍa","pīta","stamba","jñāta"]
def yavaPairs : List (String × Domain) :=
  [("uṣṇa",.season),("śīta",.season),("lūna",.animal),("viyāta",.animal),
   ("aṇu",.dexterous),("putra",.artificial),("snāta",.vedaCompleted),("śūnya",.empty),
   ("dāna",.despised),("tanu",.thread)]

def yava (x : Input) := yavaFree.contains x.key || yavaPairs.contains (x.key,x.domain) ||
  x.comparativeIyas || x.girlsToy

def Yavadi (x : Input) : Prop :=
  x.key ∈ yavaFree ∨
  ((x.key = "uṣṇa" ∨ x.key = "śīta") ∧ x.domain = .season) ∨
  ((x.key = "lūna" ∨ x.key = "viyāta") ∧ x.domain = .animal) ∨
  (x.key = "aṇu" ∧ x.domain = .dexterous) ∨ (x.key = "putra" ∧ x.domain = .artificial) ∨
  (x.key = "snāta" ∧ x.domain = .vedaCompleted) ∨ (x.key = "śūnya" ∧ x.domain = .empty) ∨
  (x.key = "dāna" ∧ x.domain = .despised) ∨ (x.key = "tanu" ∧ x.domain = .thread) ∨
  x.comparativeIyas ∨ x.girlsToy

def yavaSpec (q : Query) := Same q.x ∧ Yavadi q.x ∧ May q .kan q.x.key

-- coverage: 5.4.29 | exactYava | Offer svārtha kan for the complete yāvādi group with its sense restrictions and both productive entries.
-- reading: 5.4.29 | exactYava | Kāśikā and Nyāsa taking īyas as a suffix and including names of things girls play with | Lexeme, contextual use, derivational comparative and plaything status, original and intended senses | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactYava : RuleExact "5.4.29" (give yava .kan Input.key) yavaSpec := by
  constructor
  · intro q; simp [give_iff,yavaSpec,Yavadi,yava,yavaPairs,or_assoc,or_and_right]
  · exact ⟨⟨{key := "snāta",domain := .vedaCompleted},.attach "snāta" .kan⟩,rfl⟩
  · exact ⟨⟨{key := "snāta"},.attach "snāta" .kan⟩,rfl⟩

def vinaya (x : Input) :=
  ["vinaya","samaya","upāya","saṃgati","kathaṃcit","akasmāt","samayācāra",
   "upacāra","samācāra","vyavahāra","saṃpradāna","samutkarṣa","samūha",
   "viśeṣa","atyaya"].contains x.key

def shorten (x : Input) : String :=
  if x.key == "upāya" then String.mk (x.key.toList.map (fun c => if c == 'ā' then 'a' else c))
  else x.key

def Vinayadi (s : String) : Prop :=
  s = "vinaya" ∨ s = "samaya" ∨ s = "upāya" ∨ s = "saṃgati" ∨ s = "kathaṃcit" ∨
  s = "akasmāt" ∨ s = "samayācāra" ∨ s = "upacāra" ∨ s = "samācāra" ∨
  s = "vyavahāra" ∨ s = "saṃpradāna" ∨ s = "samutkarṣa" ∨ s = "samūha" ∨
  s = "viśeṣa" ∨ s = "atyaya"

def vinayaSpec (q : Query) := Same q.x ∧ Vinayadi q.x.key ∧
  May q .thak (if q.x.key = "upāya" then "upaya" else q.x.key)

-- coverage: 5.4.34 | exactVinaya | Offer svārtha ṭhak on the fifteen vinayādi bases, shortening upāya only on the affixed branch.
-- reading: 5.4.34 | exactVinaya | Puṣpā Kāśikā on the full gaṇa and the included shortening prescription | Lexical citation and semantic identity, before taddhita grade and ṭh replacement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactVinaya : RuleExact "5.4.34" (give vinaya .thak shorten) vinayaSpec := by
  constructor
  · intro q
    have e : shorten q.x = if q.x.key = "upāya" then "upaya" else q.x.key := by
      by_cases h : q.x.key = "upāya" <;> simp [shorten,h]
    simp [give_iff,vinayaSpec,vinaya,Vinayadi,e]
  · exact ⟨⟨{key := "upāya"},.attach "upaya" .thak⟩,rfl⟩
  · exact ⟨⟨{key := "upāya"},.attach "upāya" .thak⟩,rfl⟩

def prajnaFree : List String :=
  ["prajña","vaṇij","uśij","uṣṇij","pratyakṣa","vidvas","ṣoḍan","ṣoḍaśa","vidyā",
   "manas","cikīrṣat","cora","śatru","yodha","cakṣus","vakṣas","dhūrta",
   "vas","et","marut","kruṅ","rājā","satvantu","daśārha","vayas","ātura",
   "rakṣas","piśāca","aśani","kārṣāpaṇa","devatā","bandhu"]

def prajna (x : Input) := prajnaFree.contains x.key ||
  (x.key == "vidan" && x.satrOfVid) ||
  [("śrotra",Domain.body),("juhvat",.blackAntelope)].contains (x.key,x.domain)

def prajnaSpec (q : Query) :=
  Same q.x ∧
    (q.x.key ∈ prajnaFree ∨ (q.x.key = "vidan" ∧ q.x.satrOfVid) ∨
      (q.x.key = "śrotra" ∧ q.x.domain = .body) ∨
      (q.x.key = "juhvat" ∧ q.x.domain = .blackAntelope)) ∧
    May q .an q.x.key

-- coverage: 5.4.38 | exactPrajna | Offer svārtha aṇ for prajñādi, including śatṛ vidan, bodily śrotra and juhvat referring to a black antelope.
-- reading: 5.4.38 | exactPrajna | Puṣpā Kāśikā retaining its entry labels and taking kṛṣṇamṛge together, distinguishing prajña from the possession base prajñā | Lexical identity in the cited gaṇa, suffix history, contextual denotation and meaning identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactPrajna : RuleExact "5.4.38" (give prajna .an Input.key) prajnaSpec := by
  constructor
  · intro q; simp [give_iff,prajnaSpec,prajna,or_assoc]
  · exact ⟨⟨{key := "vidan",satrOfVid := true},.attach "vidan" .an⟩,rfl⟩
  · exact ⟨⟨{key := "prajñā"},.attach "prajñā" .an⟩,rfl⟩


/-! ## Scope and prohibitions on compound endings

Compounds use the same segmentation and SLP1 citation keys as
CompoundsFinal. Thus naY denotes morphological nañ, fc is ṛc,
and the two rightmost members of the current node remain distinct.
They may themselves be complex. Results retain any earlier material.

The input is a particular operation proposed by an independent rule.
An introduction supplies its actual suffix. An alteration of an existing
word only, or a prohibition, is not an introduction. The heading acts on
the affix on the branch where it is introduced. It does not make the
choice on an optional branch. The ordinary vetoes concern a suffix
proposed after a final member, as distinct from a whole lexical form
stipulated by nipātana (such as sucatura in 5.4.77).
-/

open CompoundsFinal (Frame Suffix Result Piece attach bare members Ends Bare)

inductive Emphasis where
  | praise | contempt | other
  deriving DecidableEq

inductive Step where
  | suffix (m : Suffix)
  | fixedAffix (m : Suffix)
  | stemChange | prohibition | other
  deriving DecidableEq

structure Source where
  chapter : Nat := 5
  pada : Nat := 4
  number : Nat
  step : Step

structure Application where
  origin : Source
  frame : Frame
  answer : Result
  attitude : Emphasis := .other

def inSection (s : Source) := s.chapter == 5 && s.pada == 4 &&
  decide (68 < s.number && s.number ≤ 160)

def InSection (s : Source) : Prop :=
  s.chapter = 5 ∧ s.pada = 4 ∧ 68 < s.number ∧ s.number ≤ 160

theorem section_iff (s : Source) : inSection s ↔ InSection s := by
  simp [inSection,InSection,and_assoc]

def introduced : Step → Option Suffix
  | .suffix aff | .fixedAffix aff => some aff
  | _ => none

def heading (x : Application) :=
  inSection x.origin && (introduced x.origin.step).map (attach x.frame) == some x.answer

def headingSpec (x : Application) :=
  InSection x.origin ∧ ∃ aff, (x.origin.step = .suffix aff ∨ x.origin.step = .fixedAffix aff) ∧
    Ends ⟨x.frame,x.answer⟩ aff

theorem extension_iff (f : Frame) (m : Suffix) (r : Result) :
    r = attach f m ↔ Ends ⟨f,r⟩ m := by
  rw [Result.ext_iff,← List.reverse_inj]
  simp [attach,bare,Ends,members,List.map_reverse]

theorem unchanged_iff (f : Frame) (r : Result) : r = bare f ↔ Bare ⟨f,r⟩ := by
  rw [Result.ext_iff,← List.reverse_inj]
  simp [bare,Bare,members,List.map_reverse]

private def king (l : String) : Frame := {kind := .tat,left := l,right := "rAjan"}
private def tacAt (f : Frame) (use : Emphasis) : Application :=
  ⟨{number := 91,step := .suffix .tac},f,bare f,use⟩

-- coverage: 5.4.68 | exactBoundary | Make each affix introduced after the heading through the end of this pāda the last internal member, preserving compound designation.
-- reading: 5.4.68 | exactBoundary | Kāśikā on anta as constituent, covering ordinary and explicitly stipulated affix introductions in this section | Formed compound with its full constituent sequence, locus and kind of independently proposed operation, before later spelling | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactBoundary : RuleExact "5.4.68" heading headingSpec := by
  constructor
  · intro x
    cases h : x.origin.step <;>
      simp [heading,headingSpec,section_iff,h,introduced,← extension_iff,eq_comm (b := x.answer)]
  · exact ⟨{tacAt (king "mahA") .other with answer := attach (king "mahA") .tac},rfl⟩
  · exact ⟨{tacAt (king "mahA") .other with origin := {number := 67,step := .suffix (.further "qAc")}},rfl⟩

/-- Ordinary proposals inside the heading reach the prohibitions.
When blocked, the proposed affix disappears, and all members and the
class of the unextended compound remain. -/
def ordinary (s : Source) : Bool :=
  inSection s && match s.step with | .suffix _ => true | _ => false

def veto (condition : Application → Bool) (x : Application) :=
  ordinary x.origin && condition x && x.answer == bare x.frame

def Withdrawn (x : Application) := InSection x.origin ∧
  (∃ m, x.origin.step = .suffix m) ∧ Bare ⟨x.frame,x.answer⟩

theorem veto_iff (p : Application → Bool) (x : Application) :
    veto p x ↔ Withdrawn x ∧ p x := by
  cases h : x.origin.step <;>
    simp [veto,ordinary,section_iff,h,Withdrawn,unchanged_iff,and_assoc,and_left_comm,and_comm]

def praised (x : Application) := decide (x.origin.number < 113) &&
  ["su","ati"].contains x.frame.left && x.attitude == .praise

def praisedSpec (x : Application) :=
  Withdrawn x ∧ x.origin.number < 113 ∧
    (x.frame.left = "su" ∨ x.frame.left = "ati") ∧ x.attitude = .praise

-- coverage: 5.4.69 | exactPraise | Suppress a regular samāsānta after laudatory su or ati up to the opening of the bahuvrīhi section at 5.4.113.
-- reading: 5.4.69 | exactPraise | Kāśikā with both qualifications, excluding laudatory parama and the later sakthi and akṣi prescriptions | Prior suffix proposal with rule location, compound and sense of the preceding member | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactPraise : RuleExact "5.4.69" (veto praised) praisedSpec := by
  constructor
  · intro x; simp [veto_iff,praisedSpec,praised,and_assoc]
  · exact ⟨tacAt (king "su") .praise,rfl⟩
  · exact ⟨tacAt (king "parama") .praise,rfl⟩

def disparaged (x : Application) := x.frame.left == "kim" && x.attitude == .contempt

def disparagedSpec (x : Application) :=
  Withdrawn x ∧ x.frame.left = "kim" ∧ x.attitude = .contempt

-- coverage: 5.4.70 | exactContempt | Suppress a regular samāsānta after kim in contempt, leaving interrogative kim outside the prohibition.
-- reading: 5.4.70 | exactContempt | Kāśikā with Nyāsa on the semantic condition rather than a restriction to one specific compound derivation | Prior suffix proposal, underlying member kim and its discourse sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactContempt : RuleExact "5.4.70" (veto disparaged) disparagedSpec := by
  constructor
  · intro x; simp [veto_iff,disparagedSpec,disparaged]
  · exact ⟨tacAt (king "kim") .contempt,rfl⟩
  · exact ⟨tacAt (king "kim") .other,rfl⟩

def negativeTat (f : Frame) := f.left == "naY" && CompoundsFinal.tat f
def NegativeTat (f : Frame) := f.left = "naY" ∧ (f.kind = .tat ∨ f.kind = .dvigu)
theorem negative_iff (f : Frame) : negativeTat f ↔ NegativeTat f := by
  simp [negativeTat,NegativeTat,CompoundsFinal.tat]

def negativeSpec (x : Application) := Withdrawn x ∧ NegativeTat x.frame

-- coverage: 5.4.71 | exactNegative | Withdraw an otherwise proposed compound ending after nañ in a tatpuruṣa, before the pathin exception.
-- reading: 5.4.71 | exactNegative | Kāśikā on the restriction to tatpuruṣas, in contrast to the nañ bahuvrīhis anṛc and adhur | Prior ordinary suffix proposal, compound type and pre-realization negative member | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactNegative : RuleExact "5.4.71" (veto (fun x => negativeTat x.frame)) negativeSpec := by
  constructor
  · intro x; simp [veto_iff,negativeSpec,negative_iff]
  · exact ⟨tacAt (king "naY") .other,rfl⟩
  · let f : Frame := {kind := .bahu,left := "naY",right := "Dur"}
    exact ⟨⟨{number := 74,step := .suffix .a},f,bare f,.other⟩,rfl⟩

def pathException (q : CompoundsFinal.Query) :=
  negativeTat q.f && q.f.right == "paTin" &&
    [bare q.f,attach q.f .a].contains q.result

def pathSpec (q : CompoundsFinal.Query) :=
  NegativeTat q.f ∧ q.f.right = "paTin" ∧ (Bare q ∨ Ends q .a)

private def noRoad : Frame := {kind := .tat,left := "naY",right := "paTin"}

-- coverage: 5.4.72 | exactPath | Restore the a proposal of 5.4.74 as an option alongside a bare nañ tatpuruṣa ending in pathin.
-- reading: 5.4.72 | exactPath | Kāśikā with the two analyses underlying apatham and apanthāḥ, before ṭi loss or inflection | Formed compound, type, nañ and the lexical citation pathin | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactPath : RuleExact "5.4.72" pathException pathSpec := by
  constructor
  · rintro ⟨f,r⟩
    simp [pathException,pathSpec,negative_iff,unchanged_iff,extension_iff,and_assoc]
  · exact ⟨⟨noRoad,attach noRoad .a⟩,rfl⟩
  · exact ⟨⟨noRoad,attach noRoad .ac⟩,rfl⟩

example : pathException ⟨noRoad,bare noRoad⟩ = true := by rfl


/-! ## Ordinary a and ac

For the ṛc pair we incorporate the Mahābhāṣya qualification adopted
by the Kāśikā. The classifiers concern what the expression denotes.
A recitation school is the designation of a caraṇa, not simply a text
with many stanzas. The axle condition concerns the particular sense of
dhur even when akṣa is not an overt member. This is a proposal before
the restrictions of 5.4.69–72.
-/

inductive RcUse where
  | pupil | school | other
  deriving DecidableEq

structure Five where
  f : Frame
  result : Result
  use : RcUse

def recited (x : Five) :=
  if x.f.left == "naY" then x.use == .pupil
  else if x.f.left == "bahu" then x.use == .school
  else true

def five (x : Five) :=
  (["pur","ap","paTin"].contains x.f.right ||
    (x.f.right == "Dur" && x.f.sense != .axle) ||
    (x.f.right == "fc" && recited x)) && x.result == attach x.f .a

def fiveSpec (x : Five) : Prop :=
  (x.f.right = "fc" ∧ (x.f.left = "naY" → x.use = .pupil) ∧
      (x.f.left = "bahu" → x.use = .school) ∨
   x.f.right = "pur" ∨ x.f.right = "ap" ∨
   x.f.right = "Dur" ∧ x.f.sense ≠ .axle ∨ x.f.right = "paTin") ∧
    Ends ⟨x.f,x.result⟩ .a

theorem recited_iff (x : Five) :
    recited x ↔ (x.f.left = "naY" → x.use = .pupil) ∧
      (x.f.left = "bahu" → x.use = .school) := by
  by_cases h : x.f.left = "naY"
  · simp [recited,h,show "naY" ≠ "bahu" by decide]
  by_cases k : x.f.left = "bahu" <;> simp [recited,h,k]

-- coverage: 5.4.74 | exactFive | Attach a after final ṛc, pur, ap, non-axle dhur or pathin, with the pupil and school restrictions for anṛc and bahvṛc.
-- reading: 5.4.74 | exactFive | Kāśikā including the Mahābhāṣya restriction and dropping the preceding bahuvrīhi scope, before separately numbered vetoes | Compound analysis with citation stems, dhur sense and classification of the ṛc referent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactFive : RuleExact "5.4.74" five fiveSpec := by
  constructor
  · intro x; simp [five,fiveSpec,recited_iff,extension_iff,or_assoc,or_left_comm,or_comm]
  · exact ⟨⟨noRoad,attach noRoad .a,.other⟩,rfl⟩
  · let f : Frame := {kind := .bahu,left := "dfQa",right := "Dur",sense := .axle}
    exact ⟨⟨f,attach f .a,.other⟩,rfl⟩

/-- The negative pathin option is exactly the union of the bare
result of 5.4.71 and the otherwise suppressed proposal of 5.4.74. -/
theorem path_interaction (f : Frame) (r : Result) (neg : NegativeTat f)
    (h : f.right = "paTin") :
    pathException ⟨f,r⟩ ↔
      veto (fun x => negativeTat x.frame) ⟨{number := 74,step := .suffix .a},f,r,.other⟩ ∨
      five ⟨f,r,.other⟩ := by
  rw [exactPath.iff_spec,exactNegative.iff_spec,exactFive.iff_spec]
  simp [pathSpec,negativeSpec,Withdrawn,InSection,fiveSpec,h,neg]

/-- These SLP1 keys are morphological entries. For example A denotes
āṅ with the indicator removed and excludes a homonymous nominal.
The list follows the separate nis/nir and dus/dur entries of 1.4.58.
There is no requirement of a simultaneous action-link in the compound. -/
def prefixes : List String :=
  ["pra","parA","apa","sam","anu","ava","nis","nir","dus","dur","vi",
   "A","ni","aDi","api","ati","su","ud","aBi","prati","pari","upa"]

def road (q : CompoundsFinal.Query) :=
  q.f.right == "aDvan" && prefixes.contains q.f.left && q.result == attach q.f .ac

def roadSpec (q : CompoundsFinal.Query) :=
  q.f.left ∈ prefixes ∧ q.f.right = "aDvan" ∧ Ends q .ac

-- coverage: 5.4.85 | exactRoad | Introduce ac after final adhvan preceded by a prādi prefix in a compound.
-- reading: 5.4.85 | exactRoad | Kāśikā with Nyāsa on lexical upasarga in the absence of an action-link, before the tatpuruṣa scope of 5.4.86 | Prior compound analysis with distinct lexical keys for prādi and their homonyms | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactRoad : RuleExact "5.4.85" road roadSpec := by
  constructor
  · rintro ⟨f,r⟩; simp [road,roadSpec,extension_iff,and_assoc,and_left_comm,and_comm]
  · let f : Frame := {kind := .tat,left := "pra",right := "aDvan"}
    exact ⟨⟨f,attach f .ac⟩,rfl⟩
  · let f : Frame := {kind := .tat,left := "parama",right := "aDvan"}
    exact ⟨⟨f,attach f .ac⟩,rfl⟩


/-! ## Two prescribed formations

The following are nipātanas. In addition to the members and the
samāsānta, we check the stipulated unaccented citation form. In
5.4.83 the ox-drawn object and its comparison in length with the
cattle are independent of the sense of anu. The Nyāsa limits the
construction to this conventional use, even among length comparisons.
-/

inductive AnuUse where
  | length | behind | other
  deriving DecidableEq

structure Vehicle where
  f : Frame
  relation : AnuUse
  oxDrawn : Bool
  lengthComparedToOx : Ordering
  result : Result
  citation : String

def along (x : Vehicle) :=
  x.f.kind == .avyayi && members x.f == [.member "anu", .member "go"] &&
  x.relation == .length && x.oxDrawn && x.lengthComparedToOx == .eq &&
  x.result == attach x.f .ac &&
  x.citation == x.f.left ++ x.f.right.dropRight 1 ++ "avam"

def alongSpec (x : Vehicle) :=
  x.f.kind = .avyayi ∧ x.f.earlier = [] ∧ x.f.left = "anu" ∧ x.f.right = "go" ∧
  x.relation = .length ∧ x.oxDrawn ∧ x.lengthComparedToOx = .eq ∧
  Ends ⟨x.f,x.result⟩ .ac ∧ x.citation = "anugavam"

private def wagon : Vehicle :=
  let f : Frame := { kind := .avyayi, left := "anu", right := "go" }
  ⟨f,.length,true,.eq,attach f .ac,"anugavam"⟩

-- coverage: 5.4.83 | exactAlong | Prescribe the ac analysis and anugavam for the anu and go avyayībhāva in the length comparison of an ox-drawn object with the cattle.
-- reading: 5.4.83 | exactAlong | Kāśikā with Nyāsa on the conventional use in equal length, excluding the following-behind sense | Compound from the preceding formation stage, lexical senses, traction and independent length comparison | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.83.htm
theorem exactAlong : RuleExact "5.4.83" along alongSpec := by
  constructor
  · intro x
    by_cases h : members x.f = [.member "anu",.member "go"]
    · have hr := congrArg List.reverse h
      simp [members,List.map_reverse] at hr
      obtain ⟨r,l,b⟩ := hr
      simp [along,h,alongSpec,extension_iff,l,r,b,and_assoc,
        show "anu" ++ "go".dropRight 1 ++ "avam" = "anugavam" from rfl]
    · have n : ¬ (x.f.earlier = [] ∧ x.f.left = "anu" ∧ x.f.right = "go") := by
        rintro ⟨b,l,r⟩; apply h; simp [members,b,l,r]
      simp only [along,beq_iff_eq,Bool.and_eq_true,h,false_and,and_false,alongSpec,false_iff]
      rintro ⟨_,b,l,r,_⟩; exact n ⟨b,l,r⟩
  · exact ⟨wagon,rfl⟩
  · exact ⟨{wagon with relation := .behind},rfl⟩

/-- For the ritual comparison tāvatī refers to the standard in the
prakṛti. The pair is supplied *before* compounding. Areas use a common
unit. Only equality to two or three times a positive standard matters,
so no fixed size or particular ritual is privileged. -/
structure Measure where
  repetition : String
  demonstrative : String
  altar : Bool
  adaptedRite : Bool
  originalArea : Nat
  newArea : Nat
  result : Result
  feminine : String

def multiple (s : String) : Option Nat :=
  if s == "dvis" then some 2 else if s == "tris" then some 3 else none

/-- Drop feminine ī, then the ṭi of tāvat. This is stipulated for ac.
The kind 'other' records a special compound without independently
assigning any ordinary compound analysis. -/
def ritualCompound (x : Measure) : Frame :=
  {kind := .other, left := x.repetition, right := (x.demonstrative.dropRight 1).dropRight 2}

def scale (x : Measure) :=
  x.altar && x.adaptedRite && x.demonstrative == "tAvatI" &&
  decide (0 < x.originalArea) &&
  (multiple x.repetition).map (· * x.originalArea) == some x.newArea &&
  x.result == attach (ritualCompound x) .ac &&
  x.feminine == x.repetition ++ (ritualCompound x).right ++ "A"

def scaleSpec (x : Measure) :=
  x.altar ∧ x.adaptedRite ∧ x.demonstrative = "tAvatI" ∧ 0 < x.originalArea ∧
    ((x.repetition = "dvis" ∧ x.newArea = 2 * x.originalArea ∧
      x.result = ⟨.other,[.member "dvis",.member "tAv",.suffix .ac]⟩ ∧ x.feminine = "dvistAvA") ∨
     (x.repetition = "tris" ∧ x.newArea = 3 * x.originalArea ∧
      x.result = ⟨.other,[.member "tris",.member "tAv",.suffix .ac]⟩ ∧ x.feminine = "tristAvA"))

private def doubleAltar : Measure :=
  ⟨"dvis","tAvatI",true,true,17,34,⟨.other,[.member "dvis",.member "tAv",.suffix .ac]⟩,"dvistAvA"⟩

-- coverage: 5.4.84 | exactAltar | Form the compound, remove the ṭi after loss of ī, and supply ac and the feminine citation for a double or triple ritual altar.
-- reading: 5.4.84 | exactAltar | Kāśikā with Bālamanoramā comparing areas in the adapted and original rites, excluding a rope even with the same ratio | Uncompounded repetition adverb and demonstrative keyed to the original standard, measured areas, ritual role and denotation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.84.htm
theorem exactAltar : RuleExact "5.4.84" scale scaleSpec := by
  constructor
  · intro x
    by_cases h : x.demonstrative = "tAvatI"
    · by_cases d : x.repetition = "dvis"
      · simp [scale,scaleSpec,h,d,multiple,ritualCompound,attach,bare,members,and_assoc,
          show "dvis" ≠ "tris" by decide, show ("tAvatI".dropRight 1).dropRight 2 = "tAv" from rfl,
          eq_comm (b := x.newArea)]
      by_cases t : x.repetition = "tris" <;>
        simp [scale,scaleSpec,h,d,t,multiple,ritualCompound,attach,bare,members,and_assoc,
          show "tris" ≠ "dvis" by decide, show ("tAvatI".dropRight 1).dropRight 2 = "tAv" from rfl,
          eq_comm (b := x.newArea)]
    · simp [scale,scaleSpec,h]
  · exact ⟨doubleAltar,rfl⟩
  · exact ⟨{doubleAltar with altar := false},rfl⟩


/-! ## The śarad list

This list is edition-dependent. We follow the Puṣpā Kāśikā at 5.4.107
including its two numbered gaṇa rules (160 and 161), reading pathin as
a separate entry following the second. Its four illustrations parallel
the four akṣi examples. Only akṣi is expressly governed by the four
predecessors in gaṇa rule 161. We use underlying śarad for final śarat.
Some recensions also include sadṛś or further stems. No union of the
different lists is intended. For the alternative text and the treatment
of jarā and akṣi see
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.107.htm .

The statement here contributes the obligatory ṭac proposal, even for
the jhay finals that would otherwise have an option under 5.4.111.
In the pathin case this is the more specific avyayībhāva proposal
beside the general a of 5.4.74. Neither its subsequent ṭi loss nor
the i loss of akṣi under 6.4.148 is a gaṇa substitution.
-/

def autumnFree : List String :=
  ["Sarad","vipAS","anas","manas","upAnah","div","himavat",
   "anaquh","diS","dfS","catur","yad","tad","paTin"]

def autumn (q : CompoundsFinal.Query) :=
  let f := q.f
  let stem := if f.right == "jarA" then "jaras" else f.right
  f.kind == .avyayi &&
    (autumnFree.contains f.right || f.right == "jarA" ||
      (f.right == "akzi" && ["prati","para","sam","anu"].contains f.left)) &&
    q.result == attach {f with right := stem} .tac

def OrdinaryAutumn (f : Frame) : Prop :=
  f.right = "Sarad" ∨ f.right = "vipAS" ∨ f.right = "anas" ∨
  f.right = "manas" ∨ f.right = "upAnah" ∨ f.right = "div" ∨
  f.right = "himavat" ∨ f.right = "anaquh" ∨ f.right = "diS" ∨
  f.right = "dfS" ∨ f.right = "catur" ∨ f.right = "yad" ∨
  f.right = "tad" ∨ f.right = "paTin" ∨ f.right = "akzi" ∧
    (f.left = "prati" ∨ f.left = "para" ∨ f.left = "sam" ∨ f.left = "anu")

def autumnSpec (q : CompoundsFinal.Query) :=
  q.f.kind = .avyayi ∧
    ((q.f.right = "jarA" ∧ Ends ⟨{q.f with right := "jaras"},q.result⟩ .tac) ∨
    (OrdinaryAutumn q.f ∧ Ends q .tac))

private def nearAge : Frame := {kind := .avyayi,left := "upa",right := "jarA"}

-- coverage: 5.4.107 | exactAutumn | Attach obligatory ṭac to avyayībhāvas with śarad-list finals, changing jarā to jaras and checking the preceding member for akṣi.
-- reading: 5.4.107 | exactAutumn | Kāśikā Puṣpā recension with gaṇa rules 160 and 161, treating pathin as an independent entry | Compound designation, underlying lexical stems and preceding member, before general ṭi loss and spelling | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactAutumn : RuleExact "5.4.107" autumn autumnSpec := by
  constructor
  · rintro ⟨f,r⟩
    by_cases h : f.right = "jarA"
    · have n : ¬ OrdinaryAutumn f := by
        unfold OrdinaryAutumn
        rw [h]
        simp only [show "jarA" ≠ "akzi" by decide,false_and,or_false]
        decide
      simp [autumn,autumnSpec,h,n,extension_iff]
    · simp [autumn,autumnSpec,h,OrdinaryAutumn,autumnFree,extension_iff,or_assoc,and_assoc]
  · exact ⟨⟨nearAge,attach {nearAge with right := "jaras"} .tac⟩,rfl⟩
  · exact ⟨⟨nearAge,attach nearAge .tac⟩,rfl⟩

example : let f : Frame := {kind := .avyayi,left := "upa",right := "Sarad"}
    autumn ⟨f,attach f .tac⟩ ∧ ¬ autumn ⟨f,bare f⟩ := by decide

example : let f : Frame := {kind := .avyayi,left := "prati",right := "akzi"}
    autumn ⟨f,attach f .tac⟩ ∧ ¬ autumn ⟨{f with left := "upa"},attach {f with left := "upa"} .tac⟩ := by decide

end Panini.Certified.CompoundSuffixes

