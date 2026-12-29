import Panini.RuleExact
import Panini.Certified.OriginSense
import Panini.Certified.Materials
import Panini.Certified.Exchange
import Panini.Certified.RegionalSense

/-!
# Residual taddhita derivation in 4.2 and 4.3

The main text is the Kāśikā in the Puṣpā edition at
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
and https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/

These are local proposals, before conflict resolution with more
specific rules unless explicitly stated. Lexical keys are normalized
IAST citations, distinguished upstream from homonyms. A stem can
include a feminine suffix. A compound analysis supplies its immediate
constituents, which may themselves be complex. Inputs are analyses
of occurrences, with independent information about meaning and syntax.

We reuse the first related source, semantic routing and retention
of the original expression from OriginSense. The offer to derive
and the subsequent operations on a selected suffix are distinct.
Affixes retain their technical markers. No later strengthening,
accent, sandhi or inflection is presupposed of an output.
-/

namespace Panini.Certified.RegionalDerivation

open OriginSense (Frame Ask Mark Residual active active_iff plain Retain
  Offer Pair give single double awarded)

/-! ## Pronouns after the end of the geographical heading

At 4.3.1 each pronoun has three choices. At 4.3.2 the pairwise
correspondence is between source and replacement, never between
suffix and replacement. We show the effective domains of both
substitutions after the exception in 4.3.3. Reference to one person,
the second Kāśikā reading of ekavacana, is independent of a deleted
case ending. This includes dual reference on the non-single side.
Compare the Siddhāntakaumudī and Bālamanoramā at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.1.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.3.htm .
-/

def pronouns (q : Ask) :=
  give q (active q.input && ["yuṣmad","asmad"].contains q.input.stem)
    [.«khañ»,.cha,.«aṇ»]

def pronounSpec (q : Ask) :=
  Residual q.input ∧ (q.input.stem = "yuṣmad" ∨ q.input.stem = "asmad") ∧
    (Retain q ∨ q.answer = plain q.input .«khañ» ∨
      q.answer = plain q.input .cha ∨ q.answer = plain q.input .«aṇ»)

private def owner (w : String) : Frame :=
  {stem := w, relation := .remaining .gen, role := .gen}

private def ask (f : Frame) (m : Mark) : Ask := ⟨f,plain f m⟩

-- coverage: 4.3.1 | exactPronouns | Offer khañ, cha and aṇ on each of yuṣmad and asmad across the residual senses, alongside the original phrase.
-- reading: 4.3.1 | exactPronouns | Kāśikā on the end of deśa and the three options, without pairing affixes to bases | Nominal identity and OriginSense case, meaning and dependency analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactPronouns : RuleExact "4.3.1" pronouns pronounSpec := by
  constructor
  · intro q; simp [pronouns,give,awarded,active_iff,pronounSpec,and_assoc]
  · exact ⟨ask (owner "yuṣmad") .«aṇ»,rfl⟩
  · exact ⟨ask (owner "tad") .«aṇ»,rfl⟩

inductive Reference where
  | one | two | many
  deriving DecidableEq

structure Change where
  base : Frame
  persons : Reference
  selected : Mark
  result : String

def alternate (one : Bool) (s : String) : Option String :=
  if s == "yuṣmad" then some (if one then "tavaka" else "yuṣmāka")
  else if s == "asmad" then some (if one then "mamaka" else "asmāka")
  else none

def change (one : Bool) (q : Change) :=
  active q.base && (q.persons == .one) == one &&
    [Mark.«khañ»,.«aṇ»].contains q.selected &&
    alternate one q.base.stem == some q.result

def Replaces (q : Change) (second first : String) :=
  Residual q.base ∧ (q.selected = .«khañ» ∨ q.selected = .«aṇ») ∧
    ((q.base.stem = "yuṣmad" ∧ q.result = second) ∨
     (q.base.stem = "asmad" ∧ q.result = first))

theorem change_iff (one : Bool) (q : Change) :
    change one q ↔ ((q.persons == .one) = one ∧
      Replaces q (if one then "tavaka" else "yuṣmāka")
        (if one then "mamaka" else "asmāka")) := by
  by_cases y : q.base.stem = "yuṣmad"
  · simp [change,Replaces,alternate,y,active_iff,and_assoc,and_left_comm,and_comm,
      eq_comm (b := q.result)]
  by_cases a : q.base.stem = "asmad" <;>
    simp [change,Replaces,alternate,y,a,active_iff,and_assoc,and_left_comm,and_comm,
      eq_comm (b := q.result)]

def several (q : Change) :=
  (q.persons = .two ∨ q.persons = .many) ∧ Replaces q "yuṣmāka" "asmāka"

def alone (q : Change) := q.persons = .one ∧ Replaces q "tavaka" "mamaka"

-- coverage: 4.3.2 | exactSeveral | With khañ or aṇ replace non-single yuṣmad by yuṣmāka and asmad by asmāka, excluding cha.
-- reading: 4.3.2 | exactSeveral | Kāśikā on tasmin with the single-reference exception in 4.3.3 applied | Independent pronoun reference, selected suffix and residual construction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactSeveral : RuleExact "4.3.2" (change false) several := by
  constructor
  · intro q; cases h : q.persons <;> simp [change_iff,several,h]
  · exact ⟨⟨owner "yuṣmad",.two,.«khañ»,"yuṣmāka"⟩,rfl⟩
  · exact ⟨⟨owner "asmad",.many,.cha,"asmāka"⟩,rfl⟩

-- coverage: 4.3.3 | exactSingle | With either khañ or aṇ use tavaka for yuṣmad and mamaka for asmad denoting a single individual.
-- reading: 4.3.3 | exactSingle | Kāśikā's semantic reading of ekavacana, retaining both suffix triggers | Intended reference, actual affix and residual construction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactSingle : RuleExact "4.3.3" (change true) alone := by
  constructor
  · intro q; simp [change_iff,alone]
  · exact ⟨⟨owner "asmad",.one,.«aṇ»,"mamaka"⟩,rfl⟩
  · exact ⟨⟨owner "yuṣmad",.one,.«aṇ»,"yuṣmāka"⟩,rfl⟩

theorem selected_before_change (q : Change) (one : Bool) (h : change one q) :
    pronouns (ask q.base q.selected) := by
  obtain ⟨_,support,sel,pair⟩ := (change_iff one q).mp h
  apply (exactPronouns.iff_spec _).mpr
  refine ⟨support,pair.imp And.left And.left,?_⟩
  rcases sel with k | k <;> simp [ask,k]


/-! ## Ardha

The Nyāsa at 4.3.5 excludes compound extension of 4.3.4.
The additional ṭhañ of the vārttika at 4.3.4 is outside the numbered
rule. For the four specified first members 4.3.5 takes priority
over 4.3.6, including the directional senses of para and avara.
The two geographic alternatives of 4.3.7 are a distinct proposal
with its own conditions. No priority between that rule and 4.3.5 is
asserted at their intersection. Compare
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.5.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.6.htm .
-/

inductive Division where
  | villagePart | territoryPart | other
  deriving DecidableEq

structure Half extends Ask where
  members : Option (String × String) := none
  directional : Bool := false
  denotes : Division := .other

def bare (q : Half) :=
  give q.toAsk (active q.input && q.members.isNone && q.input.stem == "ardha") [.yat]

def unqualified (q : Half) :=
  Residual q.input ∧ q.members = none ∧ q.input.stem = "ardha" ∧ Offer q.toAsk .yat

private def simple : Half := {toAsk := ask {stem := "ardha"} .yat}

private def halves (s : String) (d : Division) (m : Mark) : Half :=
  {toAsk := ask {stem := s.dropRight 1 ++ "ārdha"} m,
   members := some (s,"ardha"), directional := true, denotes := d}

-- coverage: 4.3.4 | exactHalf | Offer yat from the simple nominal ardha in the residual domain.
-- reading: 4.3.4 | exactHalf | Kāśikā and Nyāsa excluding the additional vārttika about compounds | Analyzed stem and its segmentation, governing sense and dependency | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactHalf : RuleExact "4.3.4" bare unqualified := by
  constructor
  · intro q; simp [bare,unqualified,single,active_iff,and_assoc]
  · exact ⟨simple,rfl⟩
  · exact ⟨halves "para" .other .yat,rfl⟩

def special (s : String) := ["para","avara","adhama","uttama"].contains s

def Specified (s : String) := s = "para" ∨ s = "avara" ∨ s = "adhama" ∨ s = "uttama"

def compound (p : String → Bool) (q : Half) :=
  active q.input && q.members.any (fun e => e.2 == "ardha" && p e.1)

def HasFirst (p : String → Prop) (q : Half) :=
  Residual q.input ∧ ∃ s, q.members = some (s,"ardha") ∧ p s

theorem compound_iff (p : String → Bool) (r : String → Prop)
    (h : ∀ s, p s = true ↔ r s) (q : Half) : compound p q ↔ HasFirst r q := by
  cases e : q.members with
  | none => simp [compound,HasFirst,e]
  | some a => rcases a with ⟨x,y⟩; simp [compound,HasFirst,e,h,active_iff,and_assoc]

def four (q : Half) := give q.toAsk (compound special q) [.yat]

def fourSpec (q : Half) := HasFirst Specified q ∧ Offer q.toAsk .yat

-- coverage: 4.3.5 | exactFour | Offer yat on ardha with any of para, avara, adhama and uttama as the preceding member, including directional uses.
-- reading: 4.3.5 | exactFour | Kāśikā on the force of pūrva, before the separate place prescription | Constituent identities independent of the geographical and directional analysis, residual frame | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactFour : RuleExact "4.3.5" four fourSpec := by
  constructor
  · intro q
    rw [four,single,fourSpec,compound_iff special Specified]
    intro s; simp [special,Specified]
  · exact ⟨halves "avara" .other .yat,rfl⟩
  · exact ⟨halves "avara" .other .«ṭhañ»,rfl⟩

def compass (q : Half) :=
  give q.toAsk (q.directional && compound (fun s => !special s) q) [.yat,.«ṭhañ»]

def compassSpec (q : Half) :=
  q.directional ∧ HasFirst (fun s => ¬ Specified s) q ∧ Pair q.toAsk .yat .«ṭhañ»

-- coverage: 4.3.6 | exactCompass | For a directional first member before ardha give both yat and ṭhañ outside the four-member exception.
-- reading: 4.3.6 | exactCompass | Kāśikā and Bālamanoramā on directional meaning and prior specificity, before 4.3.7 | Actual directional sense of the first constituent, segmented stem and residual analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactCompass : RuleExact "4.3.6" compass compassSpec := by
  constructor
  · intro q
    rw [compass,double,Bool.and_eq_true,compassSpec,and_assoc,
      compound_iff _ (fun s => ¬ Specified s)]
    intro s; simp [special,Specified]
  · exact ⟨halves "pūrva" .other .«ṭhañ»,rfl⟩
  · exact ⟨halves "para" .other .«ṭhañ»,rfl⟩

def geographic (q : Half) :=
  give q.toAsk (q.denotes != .other && q.directional && compound (fun _ => true) q)
    [.«añ»,.«ṭhañ»]

def geographicSpec (q : Half) :=
  (q.denotes = .villagePart ∨ q.denotes = .territoryPart) ∧ q.directional ∧
    HasFirst (fun _ => True) q ∧ Pair q.toAsk .«añ» .«ṭhañ»

-- coverage: 4.3.7 | exactGeographic | Propose añ and ṭhañ for a directional ardha compound denoting part of a village or janapada.
-- reading: 4.3.7 | exactGeographic | Kāśikā carrying the directional preceding member and replacing the yat alternative in this proposal | Denotation of the whole compound, sense of first member, segmentation and supported residual reading | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactGeographic : RuleExact "4.3.7" geographic geographicSpec := by
  constructor
  · intro q
    have h := compound_iff (fun _ => true) (fun _ => True) (by simp) q
    cases e : q.denotes <;> simp [geographic,double,h,e,geographicSpec,and_assoc]
  · exact ⟨halves "pūrva" .villagePart .«añ»,rfl⟩
  · exact ⟨halves "pūrva" .territoryPart .yat,rfl⟩


/-! ## Further transformations and the purchase comparison

The ñ of the previous affix is the actual indicatory letter in the
derivational record. An independent occurrence of ñ in a stem is
irrelevant. The last affix belongs to the source of the new step.
The new meaning and the old meaning need not be identical. Both
may be vikāra or avayava as in the repeated derivation from a product
of devadāru. We follow the Kāśikā examples, including portions of
the derived product. This is the specifically licensed second step,
distinct from eligibility of an underived source under 4.3.135.
The Nyāsa includes even the multiply marked ṭlañ and includes the
continued añ from 4.3.139. The Bhāṣya rejection of the repeated
derivation is a different analysis. Compare
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.155.htm .
-/

structure Ending where
  citation : String
  indicators : List Char
  meaning : Materials.Relation

structure Reuse extends Materials.Ask where
  outer : Option Ending

def materialSenses (r : Materials.Relation) :=
  [Materials.Relation.changed,.component].contains r

def again (q : Reuse) :=
  Materials.give q.toAsk (Materials.support .gen q.input && materialSenses q.input.sense &&
    q.outer.any (fun e => e.indicators.contains 'ñ' && materialSenses e.meaning)) [.anj]

def ProductOrPart (r : Materials.Relation) := r = .changed ∨ r = .component

def againSpec (q : Reuse) :=
  Materials.Support .gen q.input ∧ ProductOrPart q.input.sense ∧
  (∃ e, q.outer = some e ∧ 'ñ' ∈ e.indicators ∧ ProductOrPart e.meaning) ∧
    Materials.Single q.toAsk .anj

private def secondProduct : Reuse :=
  ⟨Materials.request {stem := "śāmīla"} .anj,some ⟨"ṭlañ",['ṭ','ñ'],.changed⟩⟩

-- coverage: 4.3.155 | exactAgain | Give añ for a further transformation or part of a derivative ending in a ñ-marked material or portion suffix.
-- reading: 4.3.155 | exactAgain | Kāśikā and Nyāsa admitting repeated derivation and multi-marker affixes in place of the vṛddha default | Outermost affix with its indicators and original semantic derivation, new genitive relation and proposed operation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactAgain : RuleExact "4.3.155" again againSpec := by
  constructor
  · intro q
    cases h : q.outer <;>
      simp [again,Materials.single,Materials.supports,materialSenses,againSpec,
        ProductOrPart,h,and_assoc]
  · exact ⟨secondProduct,rfl⟩
  · exact ⟨⟨Materials.request {stem := "bailva"} .anj,some ⟨"aṇ",['ṇ'],.changed⟩⟩,rfl⟩

/-! A transfer query asks about a derivative, after choosing to derive.
The catalogue contains independently generated affix and loss branches
of the ārhīya rules, including all purchase alternatives. Each branch
is indexed by the qualified base, i.e. the same stem with its sense,
compound analysis, number and naming circumstances. Its syntax may
be for a different construction from purchase, which must be tested.
We retain every affix distinction of 5.1.18–37 together with any luk,
so that a suppressed and a visible suffix remain distinguishable.

The transferred operation retains the material source and construction.
Only the comparison construction uses an instrumental price and the
independent evidence required of a non-single price. Neither the buyer
nor an implement of purchase is a price. See Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.156.htm .
-/

inductive Quantity where
  | conventionalMeasure | numeral | other
  deriving DecidableEq

structure Parallel where
  stem : String
  analysis : Nat
  trade : Exchange.Trade

structure Transfer where
  input : Materials.Frame
  analysis : Nat
  kind : Quantity
  branches : List Parallel
  answer : Nat × String × Exchange.Trace

def borrow (q : Transfer) :=
  q.branches.filterMap fun b =>
    if b.stem == q.input.stem && b.analysis == q.analysis && Exchange.run Exchange.purchase Exchange.current b.trade then
      some (q.input.source,q.input.stem,b.trade.result)
    else none

def purchasing (q : Transfer) :=
  Materials.product q.input && q.kind != .other && (borrow q).contains q.answer

def purchasingSpec (q : Transfer) :=
  Materials.Product q.input ∧
    (q.kind = .conventionalMeasure ∨ q.kind = .numeral) ∧
    ∃ b ∈ q.branches, b.stem = q.input.stem ∧ b.analysis = q.analysis ∧
      (Exchange.Price b.trade ∧ Exchange.Inherited b.trade) ∧ q.answer = (q.input.source,q.input.stem,b.trade.result)

private def twice : Exchange.Trade :=
  {base := "niṣka", form := .dvigu "dvi", source := .ins, relation := .buys .price,
   prior := .given .thanj true, result := .luk .thanj}

private def coins : Transfer :=
  ⟨{stem := "dviniṣka"},1,.conventionalMeasure,
   [⟨"dviniṣka",1,twice⟩,
    ⟨"dviniṣka",1,{twice with prior := .given .thanj false, result := .visible .thanj}⟩],(1,"dviniṣka",.luk .thanj)⟩

-- coverage: 4.3.156 | exactTransfer | Transfer the corresponding purchase suffix, including its visible or luk treatment, to a product of a measure or number.
-- reading: 4.3.156 | exactTransfer | Kāśikā and Nyāsa on full comparison including dvigu loss, limited to vikāra | Genitive product frame, nature of the amount and catalogue of prior ārhīya branches indexed by fully analyzed base | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactTransfer : RuleExact "4.3.156" purchasing purchasingSpec := by
  constructor
  · intro q
    cases h : q.kind <;> simp [purchasing,borrow,Materials.exactProduct.iff_spec,
      purchasingSpec,h,List.mem_filterMap,Exchange.exactPrice.iff_spec,and_assoc,eq_comm (b := q.answer)]
  · exact ⟨coins,rfl⟩
  · exact ⟨{coins with input := {coins.input with sense := .component}},rfl⟩

example : purchasing {coins with answer := (1,"dviniṣka",.visible .thanj)} := by rfl


/-! ## Entry into a semantic domain and the digādi list

For udaka the gaṇa specifies a conventional designation, such as
udakyā. We evaluate the formal derivation under tatra bhava even
when the established name does not assert literal presence in water.
In contrast, a fish that lives in water gives no such naming ground.
For mukha and jaghana the non-anatomical uses belong here. The
anatomical reading has its own rule in 4.3.55.
The Puṣpā text gives विश between अनुवंश and काल. We therefore
use the vowel-final stem viśa, distinguishing it from viś. The
same list marks final consonants explicitly in दिश् and अप्.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.54.htm
-/

structure Place extends RegionalSense.Ask where
  designation : Bool

def directionFree : List String :=
  ["diś","varga","pūga","gaṇa","pakṣa","dhāyyā","mitra","medhā","antara",
   "pathin","rahas","alīka","ukhā","sākṣin","ādi","anta","megha","yūtha",
   "nyāya","vaṃśa","anuvaṃśa","viśa","kāla","ap","ākāśa"]

def direction (q : Place) :=
  let x := q.input
  RegionalSense.localMarks q.toAsk
    (directionFree.contains x.stem ||
     (["mukha","jaghana"].contains x.stem && x.body == .other) ||
     (x.stem == "udaka" && q.designation)) [.yat]

def directionSpec (q : Place) :=
  RegionalSense.Here q.input ∧
    (q.input.stem ∈ directionFree ∨
      (q.input.stem = "mukha" ∨ q.input.stem = "jaghana") ∧ q.input.body = .other ∨
      q.input.stem = "udaka" ∧ q.designation) ∧
    RegionalSense.Offer q.toAsk .yat

private def water (n : Bool) : Place :=
  ⟨RegionalSense.attempt {stem := "udaka"} .yat,n⟩

-- coverage: 4.3.54 | exactDirections | Offer yat from the digādi list in the locative bhava construction with naming and anatomical distinctions.
-- reading: 4.3.54 | exactDirections | Puṣpā Kāśikā with Nyāsa on the designation condition for udaka and nonbodily mukha and jaghana | Cited lexeme, body-part sense, conventional naming, formal locative construction and requested operation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactDirections : RuleExact "4.3.54" direction directionSpec := by
  constructor
  · intro q
    simp [direction,RegionalSense.localMarks,RegionalSense.one,RegionalSense.exactPresence.iff_spec,
      directionSpec,and_assoc,or_assoc]
  · exact ⟨water true,rfl⟩
  · exact ⟨water false,rfl⟩

example : direction ⟨RegionalSense.attempt {stem := "viśa"} .yat,false⟩ := by rfl
example : direction ⟨RegionalSense.attempt {stem := "viś"} .yat,false⟩ = false := by rfl

/-! In 4.3.88 the first two lexemes and the full class of coordinative
compounds are named expressly. We follow the Kāśikā's first analysis
including the separate devāsurādi prohibition on dvandvas. The
alternative collapses the entire list into one open class. The two
open lexical classes here are inputs to the grammar, since the
commentary says the indrajananādi is learned from usage and is not
listed among the nominal stems. We include its two cited entries and
all three cited exceptions even if a supplementary list is empty.
Membership is tested on a lexical key, separately from composition
of a grantha, its accusative topic and the choice of affix.
-/

structure Topic extends RegionalSense.Ask where
  dvandva : Bool
  otherIndrajananadi : List String := []
  otherDevasuradi : List String := []

def exceptions (q : Topic) :=
  ["devāsura","rakṣo'sura","gauṇamukhya"] ++ q.otherDevasuradi

def topics (q : Topic) :=
  ["śiśukranda","yamasabha","indrajanana","pradyumnāgamana"] ++ q.otherIndrajananadi

def composition (q : Topic) :=
  let stem := q.input.stem
  RegionalSense.give q.toAsk
    (RegionalSense.composed q.input && (q.dvandva || (topics q).contains stem) &&
      !(q.dvandva && (exceptions q).contains stem)) [.cha]

def composedSpec (q : Topic) :=
  RegionalSense.Composed q.input ∧
    (q.dvandva ∨ q.input.stem = "śiśukranda" ∨ q.input.stem = "yamasabha" ∨
      q.input.stem = "indrajanana" ∨ q.input.stem = "pradyumnāgamana" ∨
      q.input.stem ∈ q.otherIndrajananadi) ∧
    (q.dvandva → q.input.stem ≠ "devāsura" ∧ q.input.stem ≠ "rakṣo'sura" ∧
      q.input.stem ≠ "gauṇamukhya" ∧ q.input.stem ∉ q.otherDevasuradi) ∧
    RegionalSense.Offer q.toAsk .cha

private def subject (s : String) : Topic :=
  {toAsk := RegionalSense.attempt
    {stem := s, role := .acc, sense := .madeOn, target := .book} .cha, dvandva := true}

-- coverage: 4.3.88 | exactComposition | Offer cha on the two named themes, dvandvas outside devāsurādi and the indrajananādi themes of composed texts.
-- reading: 4.3.88 | exactComposition | Kāśikā's explicit group analysis with dvandva prohibition, retaining both open lexical classes | Independent supplementary gaṇa lexica, dvandva analysis, connected accusative topic and composed work | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactComposition : RuleExact "4.3.88" composition composedSpec := by
  constructor
  · intro q
    cases h : q.dvandva <;>
      simp [composition,RegionalSense.one,RegionalSense.exactTheme.iff_spec,exceptions,
        topics,h,composedSpec,and_assoc,or_assoc]
  · exact ⟨subject "śyenakapota",rfl⟩
  · exact ⟨subject "devāsura",rfl⟩


/-! ## Use of promulgated works

The Kāśikā at 4.2.66 rejects independent use, another qualifier and
a mere phrase. The subject of the restriction is the title with
prokta as its final derivational layer, including a prokta affix
subsequently elided. We filter the previously proposed continuations.
4.2.64 separately governs the loss of the retained outer affix.

We identify the chandas prescriptions from their origin in 4.3,
including their extension to Kalpa. 4.3.105 stands outside that
heading. Its prescription for ancient Brāhmaṇas entails this
restriction, its Kalpa prescription does not. The rule number on
a prokta layer identifies the independently licensed prescription.
For a Brāhmaṇa we also need the traditional dating of the teacher
who promulgated it. The extension of aṇ in 4.3.108 includes the
saulabhāni Brāhmaṇas, which the Nyāsa treats as recent and allows
to stand independently. Yājñavalkya is another recent example.
The restriction on ancient Brāhmaṇas survives even if the prokta
affix has been elided.
The two rules on manuals count under ca. See Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.66.htm
and the Kāśikā at 4.3.102–111, especially 4.3.105 and 4.3.108.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.108.htm
-/

inductive TeacherEra where
  | ancient | recent
  deriving DecidableEq

inductive Work where
  | mantra | brahmana (teacher : TeacherEra) | kalpa | monkManual | actorManual | other
  deriving DecidableEq

inductive Layer where
  | prokta (sourceRule : Nat)
  | other
  deriving DecidableEq

inductive Continuation where
  | study (suffix : String)
  | know (suffix : String)
  | independent | qualifying | paraphrase
  | other (suffix : String)
  deriving DecidableEq

structure TextUse where
  last : Layer
  genre : Work
  alternatives : List Continuation
  result : Continuation

def vedicHeading (n : Nat) := decide (102 ≤ n ∧ n ≤ 109 ∧ n ≠ 105)

def reserved (q : TextUse) :=
  match q.last with
  | .other => false
  | .prokta n =>
    match q.genre with
    | .mantra => true
    | .brahmana era => era == TeacherEra.ancient && (vedicHeading n || n == 105)
    | .kalpa => vedicHeading n
    | .monkManual | .actorManual => [110,111].contains n
    | .other => false

def student : Continuation → Bool
  | .study _ | .know _ => true
  | _ => false

def confine (q : TextUse) :=
  reserved q && (q.alternatives.filter student).contains q.result

def VedicSource (n : Nat) :=
  (102 ≤ n ∧ n ≤ 104) ∨ (106 ≤ n ∧ n ≤ 109)

def Restricted (q : TextUse) :=
  ∃ n, q.last = .prokta n ∧
    (q.genre = .mantra ∨
     q.genre = .brahmana .ancient ∧ (n = 105 ∨ VedicSource n) ∨
     q.genre = .kalpa ∧ VedicSource n ∨
     (q.genre = .monkManual ∨ q.genre = .actorManual) ∧ (n = 110 ∨ n = 111))

theorem reserved_iff (q : TextUse) : reserved q ↔ Restricted q := by
  have hb (n : Nat) : (vedicHeading n || n == 105) = true ↔ n = 105 ∨ VedicSource n := by
    simp [vedicHeading,VedicSource]
    omega
  cases h : q.last <;> cases e : q.genre <;>
    simp [reserved,Restricted,h,e,hb] <;> simp [vedicHeading,VedicSource] <;> omega

def pupilSpec (q : TextUse) :=
  Restricted q ∧ q.result ∈ q.alternatives ∧
    ∃ m, q.result = .study m ∨ q.result = .know m

private def kalpa : TextUse :=
  ⟨.prokta 103,.kalpa,[.independent,.paraphrase,.study "aṇ"],.study "aṇ"⟩

-- coverage: 4.2.66 | exactPupil | Restrict the specified prokta titles to student and knower derivatives, exempting recent Brāhmaṇas including saulabhāni.
-- reading: 4.2.66 | exactPupil | Kāśikā with Nyāsa on ancient Brāhmaṇas and the additional Kalpa and sūtra cases of ca | Prokta prescription in 4.3 with last-layer history, genre, traditional age of the teacher and prior proposed uses before outer affix loss | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactPupil : RuleExact "4.2.66" confine pupilSpec := by
  constructor
  · intro q
    cases h : q.result <;> simp [confine,pupilSpec,reserved_iff,h,student]
  · exact ⟨kalpa,rfl⟩
  · exact ⟨{kalpa with result := .paraphrase},rfl⟩

example : ¬ reserved {kalpa with last := .prokta 105} := by decide
example : reserved {kalpa with last := .prokta 105, genre := .brahmana .ancient} := by decide

private def saulabhani : TextUse :=
  ⟨.prokta 108,.brahmana .recent,[.independent,.study "aṇ"],.independent⟩

/-- The original independent alternative remains outside this restriction.
Even proposing an admissible study suffix cannot activate it. -/
example : saulabhani.result ∈ saulabhani.alternatives ∧ ¬ reserved saulabhani ∧
    confine {saulabhani with result := .study "aṇ"} = false := by decide

theorem recentExempt (q : TextUse) (h : q.genre = .brahmana .recent) :
    reserved q = false := by cases e : q.last <;> simp [reserved,h,e]


/-! ## Śeṣa as prescription and governing heading

A source and head may stand in many relationships. The semantic index
records which of these readings are already separately described by
each meaning prescription, independently of which affix wins. For
example the same descent reading can be described by the general
association in tasya idam. The earlier special meaning still excludes
it. A rule reference in the index records an attested semantic
classification, not a successful application of the residual suffix.

At the other end the same lexical prescriptions can serve each of
the later meanings up to, but excluding, the new material heading.
Ordinary interpretation under 4.2.92 itself also covers meanings
without a separate later prescription, e.g. perception through a
sense organ. The required supporting case and the intended reading
in such a paraphrase are independent input. The working domain is
the pre-dīvyati taddhita constructions here, not unrelated affixes.
We ask about the derivational branch after the choice in 4.1.82.
Affix proposals have already met their independent lexical conditions.
No priority between two different lexical grants is asserted.
See the Nyāsa and Bālamanoramā at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.92.htm .
-/

structure Locus where
  pada : Nat
  number : Nat
  deriving DecidableEq

/-- The first argument identifies the intended relation between the
two occurrences. The locus is a prescription of that meaning in
chapter four. In particular the number concerns the relation, not
the origin of the proposed suffix. -/
abbrev Entry := Nat × Locus

def earlier (s : Locus) :=
  decide ((s.pada = 1 ∧ 92 ≤ s.number ∧ s.number ≤ 178) ∨
          (s.pada = 2 ∧ 1 ≤ s.number ∧ s.number ≤ 91))

def prior (i : Nat) (entries : List Entry) :=
  entries.any (fun e => e.1 == i && earlier e.2)

def Fresh (i : Nat) (entries : List Entry) :=
  (∀ n, 92 ≤ n → n ≤ 178 → (i,⟨1,n⟩) ∉ entries) ∧
  (∀ n, 1 ≤ n → n ≤ 91 → (i,⟨2,n⟩) ∉ entries)

theorem fresh_iff (i : Nat) (es : List Entry) : (!prior i es) = true ↔ Fresh i es := by
  simp only [prior,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.any_eq_true,
    earlier,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun n a b g => h ⟨_,g,rfl,Or.inl ⟨rfl,a,b⟩⟩,
           fun n a b g => h ⟨_,g,rfl,Or.inr ⟨rfl,a,b⟩⟩⟩
  · rintro ⟨h₁,h₂⟩ ⟨⟨j,⟨p,n⟩⟩,g,e,h⟩
    change j = i at e
    subst j
    change (p = 1 ∧ 92 ≤ n ∧ n ≤ 178) ∨ (p = 2 ∧ 1 ≤ n ∧ n ≤ 91) at h
    rcases h with ⟨rfl,a,b⟩ | ⟨rfl,a,b⟩
    · exact h₁ n a b g
    · exact h₂ n a b g

/-- An independent grant identifies one affix in a menu. Each
alternative can be submitted to the construction separately.
The general grants precede the meanings. The lexical grants under
śeṣa range from rāṣṭra onward to the end of this heading. -/
structure Grant where
  origin : Locus
  suffix : String

def general (s : Locus) :=
  s.pada == 1 && decide (83 ≤ s.number ∧ s.number ≤ 87)

def regional (s : Locus) :=
  (s.pada == 2 && decide (93 ≤ s.number ∧ s.number ≤ 145)) ||
  (s.pada == 3 && decide (1 ≤ s.number ∧ s.number < 134))

def Inherited (s : Locus) :=
  s.pada = 1 ∧ 83 ≤ s.number ∧ s.number ≤ 87 ∨
  s.pada = 2 ∧ 93 ≤ s.number ∧ s.number ≤ 145 ∨
  s.pada = 3 ∧ 1 ≤ s.number ∧ s.number ≤ 133

theorem inherit_iff (s : Locus) : (general s || regional s) ↔ Inherited s := by
  simp [general,regional,Inherited,and_assoc]
  omega

structure Scope where
  frame : Frame
  intended : Nat
  entries : List Entry
  governing : Option Locus
  grant : Grant
  result : Nat × String × String

/-- A governing meaning instruction, when present, gives its own
locus. If absent, śeṣe itself is the instruction. -/
def openMeaning (q : Scope) :=
  match q.governing with
  | none => true
  | some s => s.pada == 3 && decide (25 ≤ s.number && s.number < 134)

def Within (q : Scope) :=
  q.governing = none ∨ ∃ n, q.governing = some ⟨3,n⟩ ∧ 25 ≤ n ∧ n ≤ 133

theorem within_iff (q : Scope) : openMeaning q ↔ Within q := by
  cases e : q.governing with
  | none => simp [openMeaning,Within,e]
  | some s =>
    cases s
    simp [openMeaning,Within,e,and_assoc]
    omega

def serve (q : Scope) :=
  active q.frame && !prior q.intended q.entries && openMeaning q &&
    (general q.grant.origin || regional q.grant.origin) &&
    q.result == (q.frame.source,q.frame.stem,q.grant.suffix)

def scopeSpec (q : Scope) :=
  Residual q.frame ∧ Fresh q.intended q.entries ∧ Within q ∧
    Inherited q.grant.origin ∧ q.result.1 = q.frame.source ∧
    q.result.2.1 = q.frame.stem ∧ q.result.2.2 = q.grant.suffix

private def byEye : Scope :=
  ⟨{stem := "cakṣus",role := .ins,relation := .remaining .ins},
    7,[],none,⟨⟨1,83⟩,"aṇ"⟩,(1,"cakṣus","aṇ")⟩

private def realm : Scope :=
  ⟨owner "rāṣṭra",9,[],some ⟨3,120⟩,⟨⟨2,93⟩,"gha"⟩,(1,"rāṣṭra","gha")⟩

-- coverage: 4.2.92 | exactResidual | Apply a prior general or śaiṣika affix to a supported remaining sense, including the unlisted route, excluding earlier meanings and stopping before the material domain.
-- reading: 4.2.92 | exactResidual | Kāśikā and Nyāsa on prescription and heading with the boundary explained by Bālamanoramā | Independent semantic index by reading, construction heading if any, OriginSense frame and independently proposed lexical affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactResidual : RuleExact "4.2.92" serve scopeSpec := by
  constructor
  · rintro ⟨f,i,es,g,a,token,word,m⟩
    simp only [serve,Bool.and_eq_true,active_iff,fresh_iff,within_iff,inherit_iff,
      beq_iff_eq,Prod.mk.injEq,scopeSpec,and_assoc]
  · exact ⟨byEye,rfl⟩
  · exact ⟨{realm with entries := [(9,⟨2,37⟩)]},rfl⟩

example : serve realm := by rfl
example : ¬ serve {realm with governing := some ⟨3,134⟩} := by decide


/-! ## Tasya idam

The genitive expresses a relationship, and the intended head is
the related entity. Neither demonstrative limits gender, number or
proximity. We use Materials' semantic analysis of belonging as a
general association, including e.g. a wheel related to a chariot
without ownership. Bare sequencing is distinct. For the remaining
phenomenon of anabhidhāna we use the independent lexical analysis
of the senses conveyed by the expression in context. Semantic
identifiers do not contain a spelling, suffix or rule decision.

The lexical proposal already respects specific restrictions on
its own sense. We also check its origin against the five ordinary
sources, the general śaiṣika grants and those specific to tasya idam.
No separate vārttika on particular words is included.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.120.htm
-/

structure Association where
  base : Materials.Frame
  intended : Nat
  readings : List Nat
  entries : List Entry
  grant : Grant
  result : Nat × String × String

def associationFrame (f : Materials.Frame) : Frame :=
  {stem := f.stem, relation := .remaining .gen, role := .gen,
   source := f.source, head := f.head, order := f.order, links := f.links}

def associationScope (q : Association) : Scope :=
  ⟨associationFrame q.base,q.intended,q.entries,some ⟨3,120⟩,q.grant,q.result⟩

def unrelatedHeading (l : Locus) :=
  l.pada == 3 && decide (25 ≤ l.number ∧ l.number < 120)

def belong (q : Association) :=
  Materials.related q.base && q.readings.contains q.intended &&
    !unrelatedHeading q.grant.origin && serve (associationScope q)

def GeneralOrHere (l : Locus) :=
  l.pada = 1 ∧ 83 ≤ l.number ∧ l.number ≤ 87 ∨
  l.pada = 2 ∧ 93 ≤ l.number ∧ l.number ≤ 145 ∨
  l.pada = 3 ∧ 1 ≤ l.number ∧ l.number ≤ 24 ∨
  l.pada = 3 ∧ 120 ≤ l.number ∧ l.number ≤ 133

def belongSpec (q : Association) :=
  Materials.Related q.base ∧ q.intended ∈ q.readings ∧
    Fresh q.intended q.entries ∧ GeneralOrHere q.grant.origin ∧
    q.result = (q.base.source,q.base.stem,q.grant.suffix)

theorem related_scope (f : Materials.Frame) (h : Materials.Related f) :
    Residual (associationFrame f) := by
  obtain ⟨⟨_,order,sep,link⟩,_⟩ := h
  exact ⟨⟨order,Ne.symm sep,link⟩,.further .gen,rfl,rfl⟩

theorem general_here (l : Locus) :
    (!unrelatedHeading l) = true ∧ Inherited l ↔ GeneralOrHere l := by
  simp [unrelatedHeading,Inherited,GeneralOrHere]
  omega

private def property : Association :=
  ⟨{stem := "upagu",sense := .belonging},3,[3,5],[],⟨⟨1,83⟩,"aṇ"⟩,(1,"upagu","aṇ")⟩

-- coverage: 4.3.120 | exactBelong | Apply general or specific inherited affixes to a genitive association expressed in context, excluding bare sequence and earlier special meanings.
-- reading: 4.3.120 | exactBelong | Kāśikā, Nyāsa and Bālamanoramā on general association, anabhidhāna and the continuing śeṣa restriction | Proposed lexical grant, genitive semantic relation, contextually conveyed meanings, prior semantic index and dependency | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactBelong : RuleExact "4.3.120" belong belongSpec := by
  constructor
  · intro q
    have cut := general_here q.grant.origin
    have w : Within (associationScope q) := Or.inr ⟨120,rfl,by decide,by decide⟩
    by_cases h : Materials.Related q.base
    · simp only [belong,Bool.and_eq_true,Materials.related_iff,exactResidual.iff_spec,
        List.contains_iff_mem,scopeSpec,w]
      rcases q with ⟨f,i,r,e,g,⟨n,s,a⟩⟩
      have a₁ := related_scope _ h
      simp [belongSpec,associationScope,h,a₁,← cut,and_assoc,and_left_comm,and_comm,
        show (associationFrame f).source = f.source from rfl,
        show (associationFrame f).stem = f.stem from rfl]
    · simp [belong,Materials.related_iff,h,belongSpec]
  · exact ⟨property,rfl⟩
  · exact ⟨{property with base := {property.base with sense := .sequence}},rfl⟩

example : ¬ belong {property with entries := [(3,⟨1,92⟩)]} := by decide


/-! ## Kāśyādi

Use the complete Puṣpā list, including its short-i citation kāśi.
The ordinary entries include the explicitly listed avṛddha bases by
force of their citation. Devadatta can have the requisite vṛddha
designation through 1.1.75 specifically as an eastern place name,
with e as its first vowel. The optional designation of personal names
for cha does not extend to these two affixes.
Āpadādi is an open class according to Padamañjarī. We include the
three heads illustrated by the Kāśikā and admit further members from
the external lexicon. See Padamañjarī and Vasu at
https://akshara.ru/sutraani/4/2/116 . Neither the different base
list of Vasu nor later feminine inflection is imported into this
selection. The two grammatical suffixes remain distinct even when
their eventual masculine forms coincide.
-/

inductive Area where
  | east | vahika | elsewhere | nonPlace
  deriving DecidableEq

structure Kashi where
  frame : Frame
  area : Area
  members : Option (String × String)
  furtherApadadi : List String
  result : Nat × String × String

def kashiFree : List String :=
  ["kāśi","cedi","saṃjñā","saṃvāha","acyuta","mohamāna","śakulāda","hastikarṣū",
   "kudāman","hiraṇya","karaṇa","godhāśana","bhauriki","bhauliṅgi","arindama",
   "sarvamitra","sādhumitra","dāsamitra","dāsagrāma","saudhāvatāna","yuvarāja",
   "uparāja","sindhumitra","devarāja"]

def kashi (q : Kashi) :=
  let heads := ["āpad","ūrdhva","tad"] ++ q.furtherApadadi
  let k := q.frame.stem
  let permitted := kashiFree.contains k || (k == "devadatta" && q.area == .east) ||
    q.members.any (fun p => p.2 == "kāla" && heads.contains p.1)
  active q.frame && permitted &&
    (["ṭhañ","ñiṭha"].map fun s => (q.frame.source,k,s)).contains q.result

def TimeCompound (q : Kashi) :=
  ∃ w, q.members = some (w,"kāla") ∧
    (w = "āpad" ∨ w = "ūrdhva" ∨ w = "tad" ∨ w ∈ q.furtherApadadi)

def kashiSpec (q : Kashi) :=
  Residual q.frame ∧
    (q.frame.stem ∈ kashiFree ∨
      q.frame.stem = "devadatta" ∧ q.area = .east ∨ TimeCompound q) ∧
    (q.result = (q.frame.source,q.frame.stem,"ṭhañ") ∨
     q.result = (q.frame.source,q.frame.stem,"ñiṭha"))

private def devadatta (a : Area) : Kashi :=
  ⟨{stem := "devadatta"},a,none,[],(1,"devadatta","ṭhañ")⟩

-- coverage: 4.2.116 | exactKashi | On kāśyādi offer ṭhañ and ñiṭha, including the kāla compounds and the eastern-place qualification of devadatta.
-- reading: 4.2.116 | exactKashi | Puṣpā Kāśikā on explicit avṛddha entries, with Padamañjarī on the open initial-member class | Residual frame, gaṇa lexical keys and supplementary āpadādi vocabulary, area of reference and segmentation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactKashi : RuleExact "4.2.116" kashi kashiSpec := by
  constructor
  · intro q
    cases h : q.members with
    | none => simp [kashi,kashiSpec,TimeCompound,active_iff,h,and_assoc,or_assoc]
    | some x =>
      rcases x with ⟨a,b⟩
      simp [kashi,kashiSpec,TimeCompound,active_iff,h,and_assoc,or_assoc]
  · exact ⟨devadatta .east,rfl⟩
  · exact ⟨devadatta .vahika,rfl⟩

example : kashi ⟨{stem := "tatkāla"},.nonPlace,some ("tad","kāla"),[],
    (1,"tatkāla","ñiṭha")⟩ := by rfl


/-! ## Gahādi and the extent of the geographical condition

The Kāśikā applies the deśa restriction where the lexical reading
admits it. A geographical use, another use of such a lexeme and a
lexical reading without geographical application are distinguished.
For example the half-month readings of pūrvapakṣa and aparapakṣa do
not require geographical reference. The Puṣpā recension has its
own list, with five gaṇa prescriptions. The last class is open.
No additional entries from recensions that also cite sva are assumed.

The special change to madhyama is for the middle of the earth. The
aṇ exception is specifically the residence relation of a caraṇa.
The title refers to the school and its genitive possessor lives
in the named region, as in 4.3.89. For this we keep the inhabitants
of the place, the owner's case, and the intended relationship in
the analysis. Compare Vasu on 4.2.138 at
https://www.pushtisahitya.org/sanskrit/Generic/Sanskrit/ashtadhyayi_of_panini_book.iv.pdf#page=157
and the Bālamanoramā on the tas deletion and kuk at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.138.htm .
-/

inductive Locality where
  | geographical | otherUse | noGeographicalSense
  deriving DecidableEq

structure Gaha where
  frame : Frame
  denotation : Locality
  earthCentre : Bool := false
  school : Bool := false
  relation : RegionalSense.Meaning := .other
  ownerCase : OriginSense.Vibhakti := .gen
  inhabitants : List Nat := []
  otherVenukadi : List String := []
  result : String × String

def gahaFree : List String :=
  ["gaha","antaḥstha","sama","viṣama","uttama","aṅga","vaṅga","magadha",
   "pūrvapakṣa","aparapakṣa","adhamaśākha","uttamaśākha","samānaśākha",
   "ekagrāma","ekavṛkṣa","ekapalāśa","iṣvagra","iṣvanī","avasyandī","kāmaprastha",
   "khāḍāyani","kāveraṇi","śaiśiri","śauṅgi","āsuri","āhiṃsi","āmitri","vyāḍi",
   "vaidaji","bhauji","āḍhyaśvi","ānṛśaṃsi","sauvi","pāraki","agniśarman",
   "devaśarman","śrauti","āraṭaki","vālmīki","kṣemavṛddhin","uttara","antara"]

def venuka (q : Gaha) :=
  ["veṇuka","vetraka","uttarapadaka","prasthaka","madhyamaka"] ++ q.otherVenukadi

def schoolResidence (q : Gaha) :=
  q.school && q.relation == .residence && q.frame.role == .nom &&
    q.ownerCase == .gen && q.inhabitants.contains q.frame.head

def SchoolDwelling (q : Gaha) :=
  q.school ∧ q.relation = .residence ∧ q.frame.role = .nom ∧
    q.ownerCase = .gen ∧ q.frame.head ∈ q.inhabitants

theorem dwelling_iff (q : Gaha) : schoolResidence q ↔ SchoolDwelling q := by
  simp [schoolResidence,SchoolDwelling,and_assoc]

def branch {α} (b : Bool) (a : α) := if b then [a] else []

theorem branch_iff {α} (b : Bool) (a x : α) : x ∈ branch b a ↔ b ∧ x = a := by
  cases b <;> simp [branch]

def gaha (q : Gaha) :=
  let k := q.frame.stem
  let choices :=
    branch (gahaFree.contains k) (k,"cha") ++
    branch (k == "madhya" && q.earthCentre && q.denotation == .geographical)
      (k ++ "ma",if schoolResidence q then "aṇ" else "cha") ++
    branch (["mukhatas","pārśvatas"].contains k) (k.dropRight 1,"cha") ++
    branch (["jana","para","deva"].contains k) (k ++ "k","cha") ++
    branch ((venuka q).contains k) (k,"chaṇ")
  active q.frame && q.denotation != .otherUse && choices.contains q.result

def gahaSpec (q : Gaha) :=
  Residual q.frame ∧ q.denotation ≠ .otherUse ∧
    (q.frame.stem ∈ gahaFree ∧ q.result = (q.frame.stem,"cha") ∨
     (q.frame.stem = "madhya" ∧ q.earthCentre ∧ q.denotation = .geographical) ∧
       (SchoolDwelling q ∧ q.result = ("madhyama","aṇ") ∨
        ¬ SchoolDwelling q ∧ q.result = ("madhyama","cha")) ∨
     q.frame.stem = "mukhatas" ∧ q.result = ("mukhata","cha") ∨
     q.frame.stem = "pārśvatas" ∧ q.result = ("pārśvata","cha") ∨
     (q.frame.stem = "jana" ∨ q.frame.stem = "para" ∨ q.frame.stem = "deva") ∧
       q.result = (q.frame.stem ++ "k","cha") ∨
     q.frame.stem ∈ venuka q ∧ q.result = (q.frame.stem,"chaṇ"))

theorem tas_iff (s : String) (p : String × String) :
    (s = "mukhatas" ∨ s = "pārśvatas") ∧ p = (s.dropRight 1,"cha") ↔
    s = "mukhatas" ∧ p = ("mukhata","cha") ∨
    s = "pārśvatas" ∧ p = ("pārśvata","cha") := by
  constructor
  · rintro ⟨rfl | rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨Or.inl rfl,rfl⟩
    · exact ⟨Or.inr rfl,rfl⟩

theorem madhya_iff (q : Gaha) :
    (q.frame.stem = "madhya" ∧ q.earthCentre ∧ q.denotation = .geographical) ∧
      q.result = (q.frame.stem ++ "ma",if schoolResidence q then "aṇ" else "cha") ↔
    (q.frame.stem = "madhya" ∧ q.earthCentre ∧ q.denotation = .geographical) ∧
       (SchoolDwelling q ∧ q.result = ("madhyama","aṇ") ∨
        ¬ SchoolDwelling q ∧ q.result = ("madhyama","cha")) := by
  by_cases h : q.frame.stem = "madhya"
  · cases e : schoolResidence q <;> simp [h,← dwelling_iff,e]
  · simp [h]

private def teachers : Gaha :=
  {frame := {stem := "madhya", role := .nom, relation := .remaining .nom},
    denotation := .geographical, earthCentre := true, school := true,
    relation := .residence, inhabitants := [2], result := ("madhyama","aṇ")}

-- coverage: 4.2.138 | exactGaha | Offer cha to gahādi with the earth-centre change and school exception, tas loss, kuk and the veṇukādi chaṇ alternative on its own bases.
-- reading: 4.2.138 | exactGaha | Puṣpā Kāśikā with gaṇa rules 97–101 and deśa where applicable | Residual frame, geographical possibilities and use, school residence facts and additional veṇukādi lexical entries | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactGaha : RuleExact "4.2.138" gaha gahaSpec := by
  constructor
  · intro q
    simp only [gaha,Bool.and_eq_true,active_iff,bne_iff_ne,List.contains_iff_mem,
      List.mem_append,branch_iff,List.mem_cons,List.not_mem_nil,or_false,beq_iff_eq,
      or_assoc,tas_iff,gahaSpec]
    have h := madhya_iff q
    simp only [and_assoc] at h
    simp only [and_assoc,h]
  · exact ⟨teachers,rfl⟩
  · exact ⟨{teachers with result := ("madhyama","cha")},rfl⟩


/-! ## Kratu, ukthādi and sūtra titles

The numbered prescription is the ṭhak offer in study and knowledge.
For its lexical entries we use Puṣpā, including the distinction
between uktha as a work explaining the sāman and the chants themselves.
Aukthikya as a separate word is not the listed expression.
The kratu category is the name of a specific rite and does not
include the common noun for the class. For narratives the sense is
decisive, whereas itihāsa and purāṇa are lexemes.

We also give the distinct operations in the gaṇa supplements,
following the Tattvabodhinī at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.60.htm
on luk and on the Bhāṣya reading without the vṛttikāra's extra
bahulam. Thus ikan after a compound ending in pada and ṣikan
in the two pathin cases are direct proposals. The alternative
aṇ on śatapatha in the Kāśikā is excluded on this reading.

As in Schools, we are on the derivational branch of 4.1.82.
An offer is local, prior to the narrower override of 4.2.61.
The luk prescription acts later on an actual pending affix,
independently of the source of that affix. It is not itself
a fresh ṭhak grant.
-/

inductive Activity where
  | study | knowledge | other
  deriving DecidableEq

inductive SchoolStep where
  | attach (affix : String)
  | luk (affix : String)
  deriving DecidableEq

structure Lesson where
  frame : Frame
  act : Activity
  kratuName : Bool := false
  samanManual : Bool := false
  astrology : Bool := false
  akhyana : Bool := false
  akhyayika : Bool := false
  members : Option (String × String) := none
  dvigu : Bool := false
  pending : Option String := none
  result : SchoolStep

def ukthaFree : List String :=
  ["lokāyata","nyāya","nyāsa","nimitta","punarukta","nirukta","yajña","carcā",
   "dharma","krametara","ślakṣṇa","saṃhitā","pada","krama","saṃghāta","vṛtti",
   "saṃgraha","guṇāguṇa","āyurveda","anupada","anukalpa","anuguṇa"]

def uktha (q : Lesson) :=
  let s := q.frame.stem
  ukthaFree.contains s || (s == "uktha" && q.samanManual) ||
    (s == "dvipadī" && q.astrology) || q.akhyana || q.akhyayika ||
    ["itihāsa","purāṇa","anusū","lakṣya","lakṣaṇa"].contains s

def InGroup (q : Lesson) :=
  q.frame.stem ∈ ukthaFree ∨ q.frame.stem = "uktha" ∧ q.samanManual ∨
    q.frame.stem = "dvipadī" ∧ q.astrology ∨ q.akhyana ∨ q.akhyayika ∨
    q.frame.stem = "itihāsa" ∨ q.frame.stem = "purāṇa" ∨ q.frame.stem = "anusū" ∨
    q.frame.stem = "lakṣya" ∨ q.frame.stem = "lakṣaṇa"

def title (p : String × String) :=
  let x := p.1
  let y := p.2
  (y == "sūtra" && x != "kalpa") ||
    (y == "vidyā" && !["aṅga","kṣatra","dharma","saṃsarga","tri"].contains x) ||
    ["lakṣaṇa","kalpa"].contains y

def Title (q : Lesson) :=
  ∃ x y, q.members = some (x,y) ∧
    (y = "sūtra" ∧ x ≠ "kalpa" ∨
     y = "vidyā" ∧ x ≠ "aṅga" ∧ x ≠ "kṣatra" ∧ x ≠ "dharma" ∧
       x ≠ "saṃsarga" ∧ x ≠ "tri" ∨
     y = "lakṣaṇa" ∨ y = "kalpa")

theorem title_iff (q : Lesson) : q.members.any title ↔ Title q := by
  cases h : q.members with
  | none => simp [Title,h]
  | some a =>
    rcases a with ⟨x,y⟩
    simp [Title,h,title,and_assoc,or_assoc]

def furtherTitles (q : Lesson) : List SchoolStep :=
  branch (q.members.any (fun p => p.2 == "pada")) (.attach "ikan") ++
  branch (q.members.any (fun p => ["śata","ṣaṣṭi"].contains p.1 && p.2 == "pathin"))
    (.attach "ṣikan")

def Additional (q : Lesson) :=
  (∃ x, q.members = some (x,"pada") ∧ q.result = .attach "ikan") ∨
  (q.members = some ("śata","pathin") ∨ q.members = some ("ṣaṣṭi","pathin")) ∧
    q.result = .attach "ṣikan"

theorem additional_iff (q : Lesson) : q.result ∈ furtherTitles q ↔ Additional q := by
  cases h : q.members with
  | none => simp [Additional,furtherTitles,h,branch_iff]
  | some a =>
    rcases a with ⟨x,y⟩
    simp [Additional,furtherTitles,h,branch_iff,or_and_right,and_assoc]

def teaching (q : Lesson) :=
  let menu :=
    match q.pending with
    | none =>
      branch (q.kratuName || uktha q || q.members.any title)
        (SchoolStep.attach "ṭhak") ++ furtherTitles q
    | some m =>
      branch (q.dvigu || q.members.any (fun (p : String × String) => ["sarva","sa"].contains p.1)) (.luk m)
  OriginSense.connected q.frame && q.frame.role == .acc && q.act != .other &&
    menu.contains q.result

def lessonSpec (q : Lesson) :=
  OriginSense.Supported q.frame ∧ q.frame.role = .acc ∧
    (q.act = .study ∨ q.act = .knowledge) ∧
    (q.pending = none ∧
      ((q.kratuName ∨ InGroup q ∨ Title q) ∧ q.result = .attach "ṭhak" ∨ Additional q) ∨
     (∃ m, q.pending = some m ∧ q.result = .luk m) ∧
      (q.dvigu ∨ ∃ x y, q.members = some (x,y) ∧ (x = "sarva" ∨ x = "sa")))

private def hymns : Lesson :=
  {frame := {stem := "uktha",role := .acc},act := .study,samanManual := true,
    result := .attach "ṭhak"}

-- coverage: 4.2.60 | exactStudy | For study or knowledge offer ṭhak with kratu, ukthādi and sūtra restrictions, distinguishing ikan, ṣikan and the separate luk instruction.
-- reading: 4.2.60 | exactStudy | Puṣpā lexical list with Tattvabodhinī on the Bhāṣya supplement reading and luk, before separate 4.2.61 | Accusative dependency, topic, lexical and constituent analyses, optional pending affix and requested operation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactStudy : RuleExact "4.2.60" teaching lessonSpec := by
  constructor
  · intro q
    have a : (q.act != .other) = true ↔ q.act = .study ∨ q.act = .knowledge := by
      cases h : q.act <;> simp [h]
    cases h : q.pending with
    | none =>
      simp only [teaching,h,Bool.and_eq_true,OriginSense.connected_iff,a,beq_iff_eq,
        List.contains_iff_mem,List.mem_append,branch_iff,Bool.or_eq_true,
        title_iff,additional_iff,lessonSpec]
      simp [uktha,InGroup,and_assoc,or_assoc]
    | some m =>
      simp only [teaching,h,Bool.and_eq_true,OriginSense.connected_iff,a,beq_iff_eq,
        List.contains_iff_mem,branch_iff,Bool.or_eq_true,lessonSpec]
      cases e : q.members with
      | none => simp [and_assoc,and_comm,and_left_comm]
      | some p =>
        rcases p with ⟨x,y⟩
        simp [and_assoc,and_comm,and_left_comm]
  · exact ⟨hymns,rfl⟩
  · exact ⟨{hymns with samanManual := false},rfl⟩

example : teaching {hymns with
    frame := {stem := "śatapatha",role := .acc},
    members := some ("śata","pathin"), result := .attach "ṣikan"} := by rfl

end Panini.Certified.RegionalDerivation
