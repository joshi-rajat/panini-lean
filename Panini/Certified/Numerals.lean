import Panini.RuleExact
import Panini.Batch.B063

/-!
# Quantity, completion and further secondary formations

Readings follow the Kāśikā for 5.2, with numbering from the pinned text.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/

A query concerns the taddhita branch chosen under 4.1.82. A corresponding
analytic phrase remains possible independently. The input gives a connected
expression, its first eligible base (normalized lexical IAST), the source
case in that expression and the intended meaning. The output is the edit at
the named stage. Earlier general licenses remain separately inspectable
when a later exception narrows them. Marked suffixes, distinct even when
they sound alike, are retained for downstream accent and phonology.
No decision about an unrelated derivation follows from a negative answer.
-/

namespace Panini.Certified.Numerals

open Batch.B063 (Case)

private def offers {α : Type} [DecidableEq α] (xs : List α) (x : α) : Bool :=
  xs.contains x

private theorem offered {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    offers xs x = true ↔ x ∈ xs := by simp [offers]

/-! ## Amount and components

The bearer is the genitive referent in tad asya. A numerical question
actually seeks a delimiting count, in contrast to a dismissive remark
such as "what number is that!" The two types of measure are kept
apart following 5.2.39. The independent saṃkhyā classification includes
ordinary number words and technical additions where applicable.

A changed ending keeps its source. See the Nyāsa on 5.2.40, 43 and 44
at https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.40.htm
and the corresponding 5.2.43.htm and 5.2.44.htm pages. The substitute
for v is the consonant gh alone. The usual cit accent of ayac is final.
-/

inductive Relation where
  | itsAmount | itsDeterminateNumber | dismissive | itsLinearMeasure
  | itsComponents | other
  deriving DecidableEq, Repr

inductive Accent where
  | usual | initialHigh | finalHigh
  deriving DecidableEq, Repr

inductive Ending where
  | add (affix : String)
  | replace (affix result : String) (accent : Accent)
  deriving DecidableEq, Repr

structure Quantity where
  word : String
  source : Case
  relation : Relation
  numberWord : Bool
  result : Ending

private def gh : Ending := .replace "vatup" ("gh" ++ "atup") .usual

private def measure (countOnly : Bool) (q : Quantity) : List Ending :=
  if q.source != .nom then []
  else if countOnly then
    if q.word == "kim" && q.relation == .itsDeterminateNumber
    then [.add "ḍati", gh] else []
  else if ["kim", "idam"].contains q.word &&
      [Relation.itsAmount, .itsDeterminateNumber].contains q.relation
    then [gh] else []

def measureRun (countOnly : Bool) (q : Quantity) := offers (measure countOnly q) q.result

def extentSpec (q : Quantity) : Prop :=
  q.source = .nom ∧ (q.word = "kim" ∨ q.word = "idam") ∧
  (q.relation = .itsAmount ∨ q.relation = .itsDeterminateNumber) ∧
  q.result = .replace "vatup" "ghatup" .usual

-- coverage: 5.2.40 | exactExtent | In the amount-of relation on nominative kim or idam introduce vatup and substitute gh for its initial v.
-- reading: 5.2.40 | exactExtent | Kāśikā's split reading gives the suffix and the change together, before the additional count option | Lexical identity, source case, sense and proposed ending history | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactExtent : RuleExact "5.2.40" (measureRun false) extentSpec := by
  refine ⟨?_, ⟨⟨"idam",.nom,.itsAmount,false,gh⟩, by decide⟩,
    ⟨⟨"kim",.nom,.itsAmount,false,.add "vatup"⟩, by decide⟩⟩
  intro q
  simp [measureRun, offered, measure, extentSpec, gh, List.contains_iff_mem, and_assoc]

def howManySpec (q : Quantity) : Prop :=
  q.word = "kim" ∧ q.source = .nom ∧ q.relation = .itsDeterminateNumber ∧
  (q.result = .replace "vatup" "ghatup" .usual ∨ q.result = .add "ḍati")

-- coverage: 5.2.41 | exactHowMany | Kim asking for the actual count allows both ḍati and vatup with the v change, excluding dismissive uses.
-- reading: 5.2.41 | exactHowMany | Kāśikā on numerical delimitation and the continuation of the preceding vatup alternative | Nominative or other source, word identity, intended relation, proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactHowMany : RuleExact "5.2.41" (measureRun true) howManySpec := by
  refine ⟨?_, ⟨⟨"kim",.nom,.itsDeterminateNumber,false,.add "ḍati"⟩, by decide⟩,
    ⟨⟨"kim",.nom,.dismissive,false,.add "ḍati"⟩, by decide⟩⟩
  intro q
  simp [measureRun, offered, measure, howManySpec, gh, and_assoc, and_left_comm,
    and_comm, or_comm]

inductive Part where
  | general | twoThree | both

/-- 5.2.44 uses the analysis under which ubha itself supplies the
otherwise missing license for tayap. The replacement must target this
very suffix. Even the optional outcome retains its derivational source. -/
private def components (p : Part) (q : Quantity) : List Ending :=
  if q.source == .nom && q.relation == .itsComponents then
    let origin := if q.numberWord || (q.word == "ubha" && match p with
      | .both => true
      | _ => false) then ["tayap"] else []
    origin.flatMap fun aff =>
      match p with
      | .general => [.add aff]
      | .twoThree => if ["dvi","tri"].contains q.word then
          [.add aff, .replace aff "ayac" .finalHigh] else []
      | .both => if q.word == "ubha" then [.replace aff "ayac" .initialHigh] else []
  else []

def partRun (p : Part) (q : Quantity) := offers (components p q) q.result

def partSpec (q : Quantity) : Prop :=
  q.numberWord ∧ q.source = .nom ∧ q.relation = .itsComponents ∧
    q.result = .add "tayap"

-- coverage: 5.2.42 | exactParts | A nominative numeral denoting the components of a whole takes tayap to denote the whole.
-- reading: 5.2.42 | exactParts | Kāśikā on the relation between avayava and avayavin before separate substitutions | Upstream numeral class, case and relation to the genitive possessor | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactParts : RuleExact "5.2.42" (partRun .general) partSpec := by
  refine ⟨?_, ⟨⟨"pañcan",.nom,.itsComponents,true,.add "tayap"⟩, by decide⟩,
    ⟨⟨"pañcan",.nom,.itsAmount,true,.add "tayap"⟩, by decide⟩⟩
  intro q
  cases h : q.numberWord <;>
    simp [partRun, offered, components, partSpec, h, and_assoc]

def twoThreeSpec (q : Quantity) : Prop :=
  (q.word = "dvi" ∨ q.word = "tri") ∧
    (partSpec q ∨ partSpec {q with result := .add "tayap"} ∧
      q.result = .replace "tayap" "ayac" .finalHigh)

-- coverage: 5.2.43 | exactTwoThree | In the component-count formation from dvi and tri either retain tayap or replace it with ordinary final-accent ayac.
-- reading: 5.2.43 | exactTwoThree | Kāśikā and Nyāsa treat ayac as a substitute preserving the tayap origin | Numeral identity and designation, intended component relation, source case and proposed ending history | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactTwoThree : RuleExact "5.2.43" (partRun .twoThree) twoThreeSpec := by
  refine ⟨?_, ⟨⟨"tri",.nom,.itsComponents,true,.replace "tayap" "ayac" .finalHigh⟩, by decide⟩,
    ⟨⟨"dvi",.nom,.itsComponents,true,.add "ayac"⟩, by decide⟩⟩
  intro q
  cases h : q.numberWord <;>
    simp [partRun, offered, components, twoThreeSpec, partSpec, h,
      List.contains_iff_mem, and_assoc]
  rw [← and_or_left, ← and_or_left]
  simp only [and_left_comm, and_assoc, and_comm]

def bothSpec (q : Quantity) : Prop :=
  q.word = "ubha" ∧ q.source = .nom ∧ q.relation = .itsComponents ∧
    q.result = .replace "tayap" "ayac" .initialHigh

-- coverage: 5.2.44 | exactBoth | Ubha denoting the components necessarily has the initially high ayac substitute for tayap.
-- reading: 5.2.44 | exactBoth | Kāśikā's split analysis licenses tayap even without a separate numeral designation and rules out ordinary final accent | Lexeme, source case, sense and proposed ending history | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactBoth : RuleExact "5.2.44" (partRun .both) bothSpec := by
  refine ⟨?_, ⟨⟨"ubha",.nom,.itsComponents,false,.replace "tayap" "ayac" .initialHigh⟩, by decide⟩,
    ⟨⟨"ubha",.nom,.itsComponents,true,.add "tayap"⟩, by decide⟩⟩
  intro q
  by_cases hw : q.word = "ubha" <;> cases h : q.numberWord <;>
    simp [partRun, offered, components, bothSpec, h, hw, and_assoc]


/-! ## Excess relative to a stated total

The final constituent is analyzed morphologically. In particular śat
here is the element of triṃśat etc., distinct from śata 'hundred'.
A compound with an initial non-numeral (e.g. go-triṃśat) need not
itself be a numeral. The baseline records the actual hundred or thousand
unit used, so that a hundred thousands can be analyzed either way as in
the gloss. Two unit IDs compare the things counted, e.g. māṣas against
kārṣāpaṇas. The locative relation is semantic, independent of the
nominative supplying the excess.
-/

inductive Tail where
  | dasan | sat | vimsati | other
  deriving DecidableEq

inductive HundredOrThousand where
  | hundred | thousand | other
  deriving DecidableEq

structure Excess where
  source : Case
  finalMember : Tail
  priorMembers : List String
  wholeNumeral : Bool
  extraUnit : Nat
  baseUnit : Nat
  baseline : HundredOrThousand
  /-- The first amount is excess over the stated amount (tad asmin adhikam). -/
  isAddition : Bool
  proposed : Ending

def addRun (extension : Bool) (q : Excess) : Bool :=
  let branch := match q.finalMember with
    | .dasan => !extension && !q.priorMembers.isEmpty
    | .sat | .vimsati => extension
    | .other => false
  offers (if branch && q.source == .nom && q.wholeNumeral &&
      q.isAddition && q.extraUnit == q.baseUnit && q.baseline != .other
    then [.add "ḍa"] else []) q.proposed

def excessContext (q : Excess) : Prop :=
  q.source = .nom ∧ q.wholeNumeral ∧ q.isAddition ∧ q.extraUnit = q.baseUnit ∧
    (q.baseline = .hundred ∨ q.baseline = .thousand) ∧ q.proposed = .add "ḍa"

def tenSpec (q : Excess) : Prop :=
  q.finalMember = .dasan ∧ (∃ a t, q.priorMembers = a :: t) ∧ excessContext q

def largerSpec (q : Excess) : Prop :=
  (q.finalMember = .sat ∨ q.finalMember = .vimsati) ∧ excessContext q

-- coverage: 5.2.45 | exactTenEnd | For additions to a hundred or thousand in the same units, suffix ḍa to a numeral with a preceding member before daśan.
-- reading: 5.2.45 | exactTenEnd | Kāśikā on iti, homogeneous units and excluding bare ten, with the numeral reading of Tattvabodhinī | Source case, stem analysis, relation of excess, baseline and units counted | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactTenEnd : RuleExact "5.2.45" (addRun false) tenSpec := by
  refine ⟨?_, ⟨⟨.nom,.dasan,["eka"],true,1,1,.hundred,true,.add "ḍa"⟩, by decide⟩,
    ⟨⟨.nom,.dasan,[],true,1,1,.hundred,true,.add "ḍa"⟩, by decide⟩⟩
  rintro ⟨s,f,xs,b,i,j,m,e,r⟩
  cases f <;> cases xs <;> cases m <;> simp [addRun, offered, tenSpec, excessContext, and_assoc]

-- coverage: 5.2.46 | exactLargerEnd | The same excess formation extends to the śat ending and viṃśati, including numeral compounds.
-- reading: 5.2.46 | exactLargerEnd | Kāśikā includes tadanta for viṃśati and restricts both series to whole numerals | Analyzed final member, numeral class, cases and meanings, base unit and excess unit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactLargerEnd : RuleExact "5.2.46" (addRun true) largerSpec := by
  refine ⟨?_, ⟨⟨.nom,.vimsati,["eka"],true,2,2,.thousand,true,.add "ḍa"⟩, by decide⟩,
    ⟨⟨.nom,.sat,["go"],false,1,1,.hundred,true,.add "ḍa"⟩, by decide⟩⟩
  rintro ⟨s,f,xs,b,i,j,m,e,r⟩
  cases f <;> cases m <;> simp [addRun, offered, largerSpec, excessContext, and_assoc]

/-! ## Ordinal formation

A cardinal value here belongs to a conventional numeral **as a whole**.
The other numerical class includes words with a grammatical designation
without a specified cardinal value. A numeral as first constituent means
a *prior* member, allowing simplex pañcan but excluding ekādaśan under
5.2.49. Final n is tested on the input stem itself.

An augment may belong to the end of the stem (k-it) or to the beginning
of the suffix (ṭ-it). This distinction is needed even though the linear
positions coincide. See Nyāsa and Tattvabodhinī ad 5.2.51
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.51.htm
and the Nyāsa on 5.2.49. Each augmentation branch describes the formation
including its ordinal ḍaṭ. Where the provision itself indicates ḍaṭ after
a non-numeral we supply it there, preserving the domain of 5.2.48.
-/

inductive NumberClass where
  | cardinal (n : Nat)
  | indefinite
  | nonNumeral
  deriving DecidableEq, Repr

inductive Completion where
  | completesCount | physicalFilling | other
  deriving DecidableEq, Repr

structure Base where
  lemma : String
  kind : NumberClass
  source : Case := .gen
  meaning : Completion := .completesCount
  firstIsNumeral : Bool := false
  vedic : Bool := false
  /-- Derivational identity of the last suffix, even when v has changed. -/
  lastAffix : Option String := none
  deriving Repr

inductive Augment where
  | none
  | stemEnd (marker : String)
  | suffixStart (marker : String)
  deriving DecidableEq, Repr

structure Formation where
  stem : String
  augment : Augment
  affix : String
  deriving DecidableEq, Repr

structure Ordinal where
  base : Base
  output : Formation
  deriving Repr

def datForm (b : Base) (a : Augment := .none) : Formation :=
  ⟨b.lemma,a,"ḍaṭ"⟩

private def checkOrdinal (forms : Base → List Formation) (q : Ordinal) :=
  q.base.source == .gen && q.base.meaning == .completesCount &&
    offers (forms q.base) q.output

def ordinalContext (b : Base) : Prop :=
  b.source = .gen ∧ b.meaning = .completesCount

private theorem check_iff (forms : Base → List Formation) (q : Ordinal) :
    checkOrdinal forms q = true ↔ ordinalContext q.base ∧ q.output ∈ forms q.base := by
  simp [checkOrdinal, ordinalContext, offered]

def numeral (b : Base) : Bool :=
  match b.kind with
  | .nonNumeral => false
  | _ => true

def counts (b : Base) : Prop :=
  (∃ n, b.kind = .cardinal n) ∨ b.kind = .indefinite

private theorem counts_iff (b : Base) : numeral b = true ↔ counts b := by
  cases h : b.kind <;> simp [numeral, counts, h]

def defaultOrdinal := checkOrdinal fun b =>
  if numeral b then [datForm b] else []

def defaultSpec (q : Ordinal) : Prop :=
  ordinalContext q.base ∧ counts q.base ∧ q.output = ⟨q.base.lemma,.none,"ḍaṭ"⟩

private def five : Base := { lemma := "pañcan", kind := .cardinal 5 }

-- coverage: 5.2.48 | exactCompletion | General ḍaṭ from a genitive numeral to name the member completing its count, before exceptions.
-- reading: 5.2.48 | exactCompletion | Kāśikā distinguishes the completion of a number by an added member from the filling of a container | Source case, grammatical number-word analysis, reference and proposed marked formation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactCompletion : RuleExact "5.2.48" defaultOrdinal defaultSpec := by
  refine ⟨?_, ⟨⟨five,datForm five⟩, by decide⟩,
    ⟨⟨{five with meaning := .physicalFilling},datForm five⟩, by decide⟩⟩
  intro q
  simp [defaultOrdinal, check_iff, defaultSpec, counts_iff, datForm]

def finalN (vedicChoice : Bool) := checkOrdinal fun b =>
  if numeral b && !b.firstIsNumeral && b.lemma.toList.getLast? == some 'n' then
    let aug := if vedicChoice then (if b.vedic then ["thaṭ","maṭ"] else []) else ["maṭ"]
    aug.map fun m => datForm b (.suffixStart m)
  else []

def nContext (b : Base) : Prop :=
  counts b ∧ b.firstIsNumeral = false ∧ ∃ front, b.lemma.toList = front ++ ['n']

def maSpec (q : Ordinal) : Prop :=
  ordinalContext q.base ∧ nContext q.base ∧
    q.output = ⟨q.base.lemma,.suffixStart "maṭ","ḍaṭ"⟩

def thaSpec (q : Ordinal) : Prop :=
  ordinalContext q.base ∧ nContext q.base ∧ q.base.vedic ∧
    (q.output = ⟨q.base.lemma,.suffixStart "maṭ","ḍaṭ"⟩ ∨
     q.output = ⟨q.base.lemma,.suffixStart "thaṭ","ḍaṭ"⟩)

-- coverage: 5.2.49 | exactMa | Prefix maṭ to ordinal ḍaṭ after an n-final number word with no numeral first member.
-- reading: 5.2.49 | exactMa | Kāśikā and Nyāsa treat maṭ as a suffix augment, before the Vedic choice | Analyzed base, prior numeral constituency, source case and kind of completion | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactMa : RuleExact "5.2.49" (finalN false) maSpec := by
  let eleven : Base := {lemma := "ekādaśan",kind := .cardinal 11, firstIsNumeral := true}
  refine ⟨?_, ⟨⟨five,datForm five (.suffixStart "maṭ")⟩, by decide⟩,
    ⟨⟨eleven,datForm eleven (.suffixStart "maṭ")⟩, by decide +revert⟩⟩
  intro q
  simp [finalN, check_iff, maSpec, nContext, counts_iff, datForm, List.getLast?_eq_some_iff, and_assoc]

-- coverage: 5.2.50 | exactTha | Vedic usage permits thaṭ or maṭ prefixed to ḍaṭ under both inherited stem conditions.
-- reading: 5.2.50 | exactTha | Kāśikā takes ca as preserving the earlier alternative and cites both Vedic outputs | Register, source and sense, numeral designation, stem form and first constituent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactTha : RuleExact "5.2.50" (finalN true) thaSpec := by
  refine ⟨?_, ⟨⟨{five with vedic := true},datForm five (.suffixStart "thaṭ")⟩, by decide⟩,
    ⟨⟨five,datForm five (.suffixStart "thaṭ")⟩, by decide⟩⟩
  intro q
  cases h : q.base.vedic <;>
    simp [finalN, check_iff, thaSpec, nContext, counts_iff, datForm,
      List.getLast?_eq_some_iff, h, and_assoc, or_comm] <;> simp [eq_comm]


/-- The additional catur alternatives in the vārttika have their own
suffixes cha and yat with deletion of the first syllable ca. Tattvabodhinī
explicitly preserves catur + thuk + ḍaṭ alongside these. Here ṣaṣ is
the lexical numeral six (ṣaṭ in the sūtra), not the entire ṣaṭ class. -/
def thuk := checkOrdinal fun b =>
  if ["ṣaṣ","kati","katipaya","catur"].contains b.lemma then
    datForm b (.stemEnd "thuk") :: (if b.lemma == "catur" then
      ["cha","yat"].map (fun a => ⟨String.mk (b.lemma.toList.drop 2),.none,a⟩) else [])
  else []

def thukSpec (q : Ordinal) : Prop :=
  ordinalContext q.base ∧
   (((q.base.lemma = "ṣaṣ" ∨ q.base.lemma = "kati" ∨
     q.base.lemma = "katipaya" ∨ q.base.lemma = "catur") ∧
     q.output = ⟨q.base.lemma,.stemEnd "thuk","ḍaṭ"⟩) ∨
    (q.base.lemma = "catur" ∧
      (q.output = ⟨"tur",.none,"cha"⟩ ∨ q.output = ⟨"tur",.none,"yat"⟩)))

-- coverage: 5.2.51 | exactThuk | Add thuk to the stem before ordinal ḍaṭ for six, kati, katipaya and catur, also deriving the two shorter catur alternatives.
-- reading: 5.2.51 | exactThuk | Kāśikā including the catur supplement and the implied ḍaṭ for katipaya, with Tattvabodhinī on coexistence | Lexical base, source case, ordinal meaning and proposed formation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.51.htm
theorem exactThuk : RuleExact "5.2.51" thuk thukSpec := by
  let four : Base := {lemma := "catur", kind := .cardinal 4}
  refine ⟨?_, ⟨⟨four,⟨"tur",.none,"yat"⟩⟩, by decide +revert⟩,
    ⟨⟨five,datForm five (.stemEnd "thuk")⟩, by decide⟩⟩
  intro q
  by_cases h : q.base.lemma = "catur" <;>
    simp [thuk, check_iff, thukSpec, datForm, h, List.contains_iff_mem]

def tithuk := checkOrdinal fun b =>
  if ["bahu","pūga","gaṇa","saṅgha"].contains b.lemma then
    [datForm b (.stemEnd "tithuk")] else []

def tithukSpec (q : Ordinal) : Prop :=
  ordinalContext q.base ∧
    (q.base.lemma = "bahu" ∨ q.base.lemma = "pūga" ∨
     q.base.lemma = "gaṇa" ∨ q.base.lemma = "saṅgha") ∧
    q.output = ⟨q.base.lemma,.stemEnd "tithuk","ḍaṭ"⟩

-- coverage: 5.2.52 | exactTithuk | Add stem-final tithuk before ḍaṭ on bahu, pūga, gaṇa and saṅgha in the ordinal sense.
-- reading: 5.2.52 | exactTithuk | Kāśikā and the pinned sūtra read tithuk, including implied ḍaṭ for pūga and saṅgha despite their lack of number designation | Lexical identity, source case, kind of completion and output structure | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactTithuk : RuleExact "5.2.52" tithuk tithukSpec := by
  let host : Base := {lemma := "pūga",kind := .nonNumeral}
  refine ⟨?_, ⟨⟨host,datForm host (.stemEnd "tithuk")⟩, by decide +revert⟩,
    ⟨⟨host,datForm host (.stemEnd "thuk")⟩, by decide +revert⟩⟩
  intro q
  simp [tithuk, check_iff, datForm, tithukSpec, List.contains_iff_mem]

def ithuk := checkOrdinal fun b =>
  if numeral b && b.lastAffix == some "vatup" then
    [datForm b (.stemEnd "ithuk")] else []

def ithukSpec (q : Ordinal) : Prop :=
  ordinalContext q.base ∧ counts q.base ∧ q.base.lastAffix = some "vatup" ∧
    q.output = ⟨q.base.lemma,.stemEnd "ithuk","ḍaṭ"⟩

-- coverage: 5.2.53 | exactIthuk | Append ithuk to the vatup-derived numeral before ordinal ḍaṭ.
-- reading: 5.2.53 | exactIthuk | Kāśikā invokes the numeral status of the vatup derivative and the previously provided ordinal suffix | Derivational suffix identity, saṃkhyā analysis, genitive relation and proposed construction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactIthuk : RuleExact "5.2.53" ithuk ithukSpec := by
  let host : Base := {lemma := "yāvat",kind := .indefinite, lastAffix := some "vatup"}
  refine ⟨?_, ⟨⟨host,datForm host (.stemEnd "ithuk")⟩, by decide +revert⟩,
    ⟨⟨{host with lastAffix := some "matup"},datForm host (.stemEnd "ithuk")⟩,
       by decide +revert⟩⟩
  intro q
  simp [ithuk, check_iff, datForm, ithukSpec, counts_iff, and_assoc]

/-- Tīya is a distinct suffix. For tri record r → ṛ while the old
i is still present. The subsequent pūrvarūpa leaves tṛ, as explained
by Bālamanoramā on the sūtra beginning treḥ
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.55.htm .
The page's internal numbering is one lower than the pinned text. -/
def tiya (third : Bool) := checkOrdinal fun b =>
  if b.lemma == (if third then "tri" else "dvi") then
    let stem := if third then String.mk (b.lemma.toList.map fun c =>
      if c == 'r' then 'ṛ' else c) else b.lemma
    [⟨stem,.none,"tīya"⟩]
  else []

def secondSpec (q : Ordinal) : Prop :=
  ordinalContext q.base ∧ q.base.lemma = "dvi" ∧
    q.output = ⟨"dvi",.none,"tīya"⟩

def thirdSpec (q : Ordinal) : Prop :=
  ordinalContext q.base ∧ q.base.lemma = "tri" ∧
    q.output = ⟨"tṛi",.none,"tīya"⟩

-- coverage: 5.2.54 | exactSecond | For genitive dvi in the count-completing sense select tīya directly in place of the default suffix.
-- reading: 5.2.54 | exactSecond | Kāśikā and Nyāsa take tīya as an exceptional affix, with no surviving ḍaṭ identity | Source lemma, case, intended sense and proposed ordinal structure | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactSecond : RuleExact "5.2.54" (tiya false) secondSpec := by
  let two : Base := {lemma := "dvi",kind := .cardinal 2}
  refine ⟨?_, ⟨⟨two,⟨"dvi",.none,"tīya"⟩⟩, by decide +revert⟩,
    ⟨⟨two,datForm two⟩, by decide +revert⟩⟩
  intro q
  by_cases h : q.base.lemma = "dvi" <;> simp [tiya, check_iff, secondSpec, h]

-- coverage: 5.2.55 | exactThird | For genitive tri introduce tīya together with samprasāraṇa of r to ṛ before the subsequent vowel contraction.
-- reading: 5.2.55 | exactThird | Kāśikā on obligatory joint selection of the separate suffix and vowel replacement | Lexical base, source case, ordinal meaning and intermediate form | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactThird : RuleExact "5.2.55" (tiya true) thirdSpec := by
  let three : Base := {lemma := "tri",kind := .cardinal 3}
  refine ⟨?_, ⟨⟨three,⟨"tṛi",.none,"tīya"⟩⟩, by decide +revert⟩,
    ⟨⟨three,⟨"tri",.none,"tīya"⟩⟩, by decide +revert⟩⟩
  intro q
  by_cases h : q.base.lemma = "tri" <;> simp [tiya, check_iff, thirdSpec, h]


/-! ## When the tamaṭ option becomes obligatory

Use conventional number words from twenty upwards as in the Kāśikā.
Tattvabodhinī expressly contrasts this with a different reading which
also admits a subtractive expression for nineteen ending in viṃśati:
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.56.htm .
Nyāsa limits the special sixty series to below one hundred, where the
preceding mandatory rule takes over. See the commentary on ṣaṣṭyādeḥ at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.58.htm .
-/

inductive Series where
  | optional | hundredOrPeriod | sixty

private def scale (b : Base) : Nat :=
  match b.kind with
  | .cardinal n => n
  | _ => 0

private def grades (s : Series) (b : Base) : List Augment :=
  let tam := Augment.suffixStart "tamaṭ"
  match s with
  | .optional => if 20 ≤ scale b then [tam,.none] else []
  | .hundredOrPeriod =>
    if decide (100 ≤ scale b) || ["māsa","ardhamāsa","saṃvatsara"].contains b.lemma
    then [tam] else []
  | .sixty =>
    if !b.firstIsNumeral && decide (60 ≤ scale b) && decide (scale b < 100)
    then [tam] else []

def tama (s : Series) := checkOrdinal fun b => (grades s b).map (fun a => datForm b a)

def optionalSpec (q : Ordinal) : Prop :=
  ordinalContext q.base ∧ (∃ n, q.base.kind = .cardinal n ∧ 20 ≤ n) ∧
    (q.output = ⟨q.base.lemma,.none,"ḍaṭ"⟩ ∨
     q.output = ⟨q.base.lemma,.suffixStart "tamaṭ","ḍaṭ"⟩)

def periodSpec (q : Ordinal) : Prop :=
  ordinalContext q.base ∧
    ((∃ n, q.base.kind = .cardinal n ∧ 100 ≤ n) ∨
      q.base.lemma = "māsa" ∨ q.base.lemma = "ardhamāsa" ∨ q.base.lemma = "saṃvatsara") ∧
    q.output = ⟨q.base.lemma,.suffixStart "tamaṭ","ḍaṭ"⟩

def sixtySpec (q : Ordinal) : Prop :=
  ordinalContext q.base ∧ q.base.firstIsNumeral = false ∧
    (∃ n, q.base.kind = .cardinal n ∧ 60 ≤ n ∧ n < 100) ∧
    q.output = ⟨q.base.lemma,.suffixStart "tamaṭ","ḍaṭ"⟩

-- coverage: 5.2.56 | exactOptional | General ordinal ḍaṭ for conventional numeral values from twenty upward may take tamaṭ or remain unchanged before the mandatory exceptions.
-- reading: 5.2.56 | exactOptional | Kāśikā's ordinary numeral series includes compounds by their own numerical value | Type and value of numeral, case and ordinal reference, proposed affix with augment placement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactOptional : RuleExact "5.2.56" (tama .optional) optionalSpec := by
  let a : Base := {lemma := "ekaviṃśati",kind := .cardinal 21,firstIsNumeral := true}
  refine ⟨?_, ⟨⟨a,datForm a⟩, by decide +revert⟩,
    ⟨⟨five,datForm five (.suffixStart "tamaṭ")⟩, by decide⟩⟩
  intro q
  cases h : q.base.kind <;>
    simp [tama, check_iff, grades, scale, datForm, optionalSpec, h,
      -List.mem_map, apply_ite (List.map _), or_comm]

-- coverage: 5.2.57 | exactPeriod | Ordinals of conventional numerals from a hundred upward or of māsa, ardhamāsa and saṃvatsara require ḍaṭ with initial tamaṭ.
-- reading: 5.2.57 | exactPeriod | Kāśikā includes numeral-first compounds and infers ḍaṭ for all three nonnumerical period words | Lexical base and cardinal value if any, genitive completion relation and proposed formation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactPeriod : RuleExact "5.2.57" (tama .hundredOrPeriod) periodSpec := by
  let a : Base := {lemma := "māsa",kind := .nonNumeral}
  refine ⟨?_, ⟨⟨a,datForm a (.suffixStart "tamaṭ")⟩, by decide +revert⟩,
    ⟨⟨a,datForm a⟩, by decide +revert⟩⟩
  intro q
  cases h : q.base.kind <;>
    simp [tama, check_iff, grades, scale, datForm, periodSpec, h, List.contains_iff_mem,
      -List.mem_map, apply_ite (List.map _)]

-- coverage: 5.2.58 | exactSixty | In the series from sixty to below a hundred the tamaṭ augment of ordinal ḍaṭ is mandatory absent a numeral first member.
-- reading: 5.2.58 | exactSixty | Nyāsa's pre-hundred range and Kāśikā's exclusion of compounds starting with a numeral | Conventional cardinal value and first-member analysis separately, case and meaning | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.58.htm
theorem exactSixty : RuleExact "5.2.58" (tama .sixty) sixtySpec := by
  let a : Base := {lemma := "ṣaṣṭi",kind := .cardinal 60}
  let c : Base := {lemma := "ekaṣaṣṭi",kind := .cardinal 61,firstIsNumeral := true}
  refine ⟨?_, ⟨⟨a,datForm a (.suffixStart "tamaṭ")⟩, by decide +revert⟩,
    ⟨⟨c,datForm c (.suffixStart "tamaṭ")⟩, by decide +revert⟩⟩
  intro q
  cases h : q.base.kind <;>
    simp [tama, check_iff, grades, scale, datForm, sixtySpec, h, and_assoc,
      -List.mem_map, apply_ite (List.map _)]

/-- Reconcile 5.2.56 with its two overrides. Only in the true option
domain is absence of the augment still an available derivation. -/
def resolvedTama (q : Ordinal) : Bool :=
  let test : Ordinal := ⟨q.base, datForm q.base (.suffixStart "tamaṭ")⟩
  if tama .hundredOrPeriod test || tama .sixty test then
    tama .hundredOrPeriod q || tama .sixty q
  else tama .optional q

theorem bareOrdinal (b : Base) :
    resolvedTama ⟨b,datForm b⟩ = true ↔
    ordinalContext b ∧ (∃ n, b.kind = .cardinal n ∧ 20 ≤ n ∧ n < 100 ∧
      (n < 60 ∨ b.firstIsNumeral = true)) ∧
    b.lemma ≠ "māsa" ∧ b.lemma ≠ "ardhamāsa" ∧ b.lemma ≠ "saṃvatsara" := by
  cases h : b.kind <;>
    simp [resolvedTama, exactOptional.iff_spec, exactPeriod.iff_spec, exactSixty.iff_spec,
      optionalSpec, periodSpec, sixtySpec, datForm, h, not_or]

  constructor
  · rintro ⟨⟨p,s⟩,ok,lo⟩
    obtain ⟨hi,words⟩ := p ok
    refine ⟨ok,⟨lo,hi,?_⟩,words⟩
    cases hfirst : b.firstIsNumeral with
    | true => exact Or.inr rfl
    | false => exact Or.inl (Nat.lt_of_not_ge fun hge => (Nat.not_le_of_lt hi) (s ok hfirst hge))
  · rintro ⟨ok,⟨lo,hi,small⟩,words⟩
    refine ⟨⟨fun _ => ⟨hi,words⟩,?_⟩,ok,lo⟩
    intro _ hf hge
    rcases small with lt | he
    · exact ((Nat.not_le_of_lt lt) hge).elim
    · simp [hf] at he


/-! ## Lexical and semantic restrictions

One analysis supplies the source case, the relation under discussion,
the lexical sense of the source and properties of the entity described.
These distinctions permit e.g. desire as a noun against someone desiring,
and a literal side against pārśva used of a dishonest means. Svāṅga is
an independently given designation, including collectives such as
keśa-nakha. For prasita, the intended attachment is to an activity
associated with the body part (Kāśikā and Nyāsa on 5.2.66). The
starvation reading of ādyūna is from the Kāśikā on 5.2.67.

The three columns returned by the dispatcher specify the source
case, the intended relation and the available suffixes. A missing
suffix does not authorize retention. The optional analytic paraphrase
comes from 4.1.82. The implementation returns complete marked affix
identities; realization of vun or ṭhak belongs to following rules.
-/

inductive Link where
  | appliesOneself | skill | desireItself | desiringAgent | preoccupation
  | bornWith | taking | removed | seeksBy | chiefOfGroup | restrains | other
  deriving DecidableEq, Repr

inductive Denotation where
  | simpleBodyPart | bodyPartGroup | excellence | loom
  | crookedMeans | harshMeans | pretence | woodenHobble | other
  deriving DecidableEq, Repr

structure Expression where
  word : String
  source : Case
  link : Link
  denotes : Denotation := .other
  hungerDistress : Bool := false
  flawless : Bool := false
  necessary : Bool := false
  recent : Bool := false
  youngCamel : Bool := false
  deriving Repr

structure Derivative where
  input : Expression
  proposed : Ending
  deriving Repr

inductive Branch where
  | work | path | akarsa | desire | limbs | belly | excellence
  | share | fabric | indirect | harshOrFeigned | chief | restraint
  deriving DecidableEq

/-- The nineteen entries of the cited recension of the Kāśikā on
5.2.64, including nipāda and the three distinct hrada, hrāda, hlāda. -/
def akarsaList : List String :=
  ["ākarṣa","tsaru","pipāsā","picaṇḍa","aśani","aśman","vicaya","caya",
   "jaya","ācaya","aya","naya","nipāda","gadgada","dīpa","hrada","hrāda",
   "hlāda","śakuni"]

private def dispatch (b : Branch) (x : Expression) : Case × Link × List String :=
  match b with
  | .work => (.loc,.appliesOneself, if x.word == "karman" then ["aṭhac"] else [])
  | .path => (.loc,.skill, if x.word == "pathin" then ["vun"] else [])
  | .akarsa => (.loc,.skill, if akarsaList.contains x.word then ["kan"] else [])
  | .desire => (.loc,.desireItself,
      if ["dhana","hiraṇya"].contains x.word then ["kan"] else [])
  | .limbs => (.loc,.preoccupation,
      if [Denotation.simpleBodyPart,.bodyPartGroup].contains x.denotes then ["kan"] else [])
  | .belly => (.loc,.preoccupation,
      if x.word == "udara" && x.denotes == .simpleBodyPart && x.hungerDistress
      then ["ṭhak"] else [])
  | .excellence => (.instr,.bornWith,
      if x.word == "sasya" && x.denotes == .excellence && x.flawless then ["kan"] else [])
  | .share => (.acc,.taking, if x.word == "aṃśa" && x.necessary then ["kan"] else [])
  | .fabric => (.abl,.removed,
      if x.word == "tantra" && x.denotes == .loom && x.recent then ["kan"] else [])
  | .indirect => (.instr,.seeksBy,
      if x.word == "pārśva" && x.denotes == .crookedMeans then ["kan"] else [])
  | .harshOrFeigned => (.instr,.seeksBy,
      if x.word == "ayaḥśūla" && x.denotes == .harshMeans then ["ṭhak"]
      else if x.word == "daṇḍājina" && x.denotes == .pretence then ["ṭhañ"] else [])
  | .chief => (.nom,.chiefOfGroup,["kan"])
  | .restraint => (.nom,.restrains, if x.word == "śṛṅkhala" &&
      x.denotes == .woodenHobble && x.youngCamel then ["kan"] else [])

def derive (b : Branch) (x : Expression) : List Ending :=
  let (c,rel,affixes) := dispatch b x
  if x.source == c && x.link == rel then affixes.map Ending.add else []

def prescribes (b : Branch) (q : Derivative) := offers (derive b q.input) q.proposed

private theorem dispatch_iff (b : Branch) (q : Derivative) :
    prescribes b q = true ↔
      q.input.source = (dispatch b q.input).1 ∧
      q.input.link = (dispatch b q.input).2.1 ∧
      ∃ a ∈ (dispatch b q.input).2.2, q.proposed = .add a := by
  simp [prescribes, derive, offered, and_assoc, eq_comm (a := q.proposed)]

def workSpec (q : Derivative) : Prop :=
  q.input.source = .loc ∧ q.input.link = .appliesOneself ∧ q.input.word = "karman" ∧
    q.proposed = .add "aṭhac"

-- coverage: 5.2.35 | exactWork | The lexical locative of karman gives aṭhac to denote someone applying themselves to work.
-- reading: 5.2.35 | exactWork | Nyāsa and Bālamanoramā identify the actual noun karman and the verbal sense of ghaṭa | Lexeme, source case, intended relation and target affix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.35.htm
theorem exactWork : RuleExact "5.2.35" (prescribes .work) workSpec := by
  let x : Expression := {word := "karman",source := .loc,link := .appliesOneself}
  refine ⟨?_, ⟨⟨x,.add "aṭhac"⟩, by decide +revert⟩,
    ⟨⟨{x with word := "ghaṭa"},.add "aṭhac"⟩, by decide +revert⟩⟩
  intro q
  simp [dispatch_iff, dispatch, workSpec, and_assoc]

def pathSpec (q : Derivative) : Prop :=
  q.input.source = .loc ∧ q.input.link = .skill ∧ q.input.word = "pathin" ∧
    q.proposed = .add "vun"

-- coverage: 5.2.63 | exactPath | Skill in the road denoted by locative pathin gives vun.
-- reading: 5.2.63 | exactPath | Kāśikā retains vun but introduces a new locative relation of competence independent of textual subject matter | Lexeme, case supplying the base, intended meaning and proposed affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactPath : RuleExact "5.2.63" (prescribes .path) pathSpec := by
  let x : Expression := {word := "pathin",source := .loc,link := .skill}
  refine ⟨?_, ⟨⟨x,.add "vun"⟩, by decide +revert⟩,
    ⟨⟨x,.add "kan"⟩, by decide +revert⟩⟩
  intro q
  simp [dispatch_iff, dispatch, pathSpec, and_assoc]

def skillSpec (q : Derivative) : Prop :=
  q.input.source = .loc ∧ q.input.link = .skill ∧
    (q.input.word = "ākarṣa" ∨ q.input.word = "tsaru" ∨ q.input.word = "pipāsā" ∨
     q.input.word = "picaṇḍa" ∨ q.input.word = "aśani" ∨ q.input.word = "aśman" ∨
     q.input.word = "vicaya" ∨ q.input.word = "caya" ∨ q.input.word = "jaya" ∨
     q.input.word = "ācaya" ∨ q.input.word = "aya" ∨ q.input.word = "naya" ∨
     q.input.word = "nipāda" ∨ q.input.word = "gadgada" ∨ q.input.word = "dīpa" ∨
     q.input.word = "hrada" ∨ q.input.word = "hrāda" ∨ q.input.word = "hlāda" ∨
     q.input.word = "śakuni") ∧ q.proposed = .add "kan"

-- coverage: 5.2.64 | exactSkill | Locative competence takes kan on exactly the nineteen ākarṣādi entries of the cited text.
-- reading: 5.2.64 | exactSkill | Kāśikā's explicit list from ākarṣa through śakuni inherits tatra kuśalaḥ | Normalized lexical identity, source case, competence or other sense and proposed ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactSkill : RuleExact "5.2.64" (prescribes .akarsa) skillSpec := by
  let x : Expression := {word := "śakuni",source := .loc,link := .skill}
  refine ⟨?_, ⟨⟨x,.add "kan"⟩, by decide +revert⟩,
    ⟨⟨{x with word := "pathin"},.add "kan"⟩, by decide +revert⟩⟩
  intro q
  simp [dispatch_iff, dispatch, skillSpec, akarsaList, List.contains_iff_mem, and_assoc]

def desireSpec (q : Derivative) : Prop :=
  q.input.source = .loc ∧ q.input.link = .desireItself ∧
    (q.input.word = "dhana" ∨ q.input.word = "hiraṇya") ∧ q.proposed = .add "kan"

-- coverage: 5.2.65 | exactDesire | Kan names desire itself with locative dhana or hiraṇya.
-- reading: 5.2.65 | exactDesire | Kāśikā construes both members separately and glosses kāma as longing | Lexeme, case, intended referent of the derivative and proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactDesire : RuleExact "5.2.65" (prescribes .desire) desireSpec := by
  let x : Expression := {word := "hiraṇya",source := .loc,link := .desireItself}
  refine ⟨?_, ⟨⟨x,.add "kan"⟩, by decide +revert⟩,
    ⟨⟨{x with link := .desiringAgent},.add "kan"⟩, by decide +revert⟩⟩
  intro q
  simp [dispatch_iff, dispatch, desireSpec, List.contains_iff_mem, and_assoc]

def limbsSpec (q : Derivative) : Prop :=
  q.input.source = .loc ∧ q.input.link = .preoccupation ∧
    (q.input.denotes = .simpleBodyPart ∨ q.input.denotes = .bodyPartGroup) ∧
    q.proposed = .add "kan"

-- coverage: 5.2.66 | exactLimbs | Locative svāṅga terms, including groups of parts, take kan for a person preoccupied with the associated activity.
-- reading: 5.2.66 | exactLimbs | Kāśikā extends the locative to collectives and takes prasita as absorbed in an activity, before the udara exception | Independent svāṅga analysis, source case, sense of preoccupation and proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactLimbs : RuleExact "5.2.66" (prescribes .limbs) limbsSpec := by
  let x : Expression := {
    word := "keśanakha",source := .loc,link := .preoccupation,
    denotes := .bodyPartGroup}
  refine ⟨?_, ⟨⟨x,.add "kan"⟩, by decide +revert⟩,
    ⟨⟨{x with source := .instr},.add "kan"⟩, by decide +revert⟩⟩
  intro q
  simp [dispatch_iff, dispatch, limbsSpec, List.contains_iff_mem, and_assoc]

def bellySpec (q : Derivative) : Prop :=
  q.input.source = .loc ∧ q.input.link = .preoccupation ∧ q.input.word = "udara" ∧
  q.input.denotes = .simpleBodyPart ∧ q.input.hungerDistress ∧ q.proposed = .add "ṭhak"

-- coverage: 5.2.67 | exactBelly | Locative udara in the inherited preoccupation relation gives ṭhak for someone suffering intense hunger.
-- reading: 5.2.67 | exactBelly | Kāśikā restricts ādyūna to the hunger-stricken referent and contrasts ordinary udaraka | Use of udara for the belly, source case, relation and the person's condition | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactBelly : RuleExact "5.2.67" (prescribes .belly) bellySpec := by
  let x : Expression := {
    word := "udara",source := .loc,link := .preoccupation,
    denotes := .simpleBodyPart,hungerDistress := true}
  refine ⟨?_, ⟨⟨x,.add "ṭhak"⟩, by decide +revert⟩,
    ⟨⟨{x with hungerDistress := false},.add "ṭhak"⟩, by decide +revert⟩⟩
  intro q
  simp [dispatch_iff, dispatch, bellySpec, and_assoc]


def bodyChoice (q : Derivative) : Bool :=
  if (derive .belly q.input).isEmpty then prescribes .limbs q else prescribes .belly q

theorem udaraContrast (x : Expression) (h : x.word = "udara")
    (c : x.source = .loc) (l : x.link = .preoccupation)
    (d : x.denotes = .simpleBodyPart) (s : Ending) :
    bodyChoice ⟨x,s⟩ = true ↔
      s = .add (if x.hungerDistress then "ṭhak" else "kan") := by
  cases hunger : x.hungerDistress <;>
    simp [bodyChoice, derive, dispatch, prescribes, offered, h, c, l, d, hunger]

def qualitySpec (q : Derivative) : Prop :=
  q.input.source = .instr ∧ q.input.link = .bornWith ∧
  q.input.word = "sasya" ∧ q.input.denotes = .excellence ∧ q.input.flawless ∧
  q.proposed = .add "kan"

-- coverage: 5.2.68 | exactQuality | Instrumental sasya meaning excellence gives kan for something arising with qualities complete and free of defect.
-- reading: 5.2.68 | exactQuality | Kāśikā resumes kan, construes sasya as guṇa and takes pari to require completeness | Source word and meaning, case, birth or origin relation and absence of defects | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactQuality : RuleExact "5.2.68" (prescribes .excellence) qualitySpec := by
  let x : Expression := {
    word := "sasya",source := .instr,link := .bornWith,denotes := .excellence,flawless := true}
  refine ⟨?_, ⟨⟨x,.add "kan"⟩, by decide +revert⟩,
    ⟨⟨{x with flawless := false},.add "kan"⟩, by decide +revert⟩⟩
  intro q
  simp [dispatch_iff, dispatch, qualitySpec, and_assoc]

def shareSpec (q : Derivative) : Prop :=
  q.input.source = .acc ∧ q.input.link = .taking ∧ q.input.word = "aṃśa" ∧
    q.input.necessary ∧ q.proposed = .add "kan"

-- coverage: 5.2.69 | exactShare | Accusative aṃśa gives kan for a person bound to take a share.
-- reading: 5.2.69 | exactShare | Kāśikā takes hārin in the āvaśyaka sense and explicitly excludes a source genitive | Identity of the noun, case, taking relation and its necessity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactShare : RuleExact "5.2.69" (prescribes .share) shareSpec := by
  let x : Expression := {word := "aṃśa",source := .acc,link := .taking,necessary := true}
  refine ⟨?_, ⟨⟨x,.add "kan"⟩, by decide +revert⟩,
    ⟨⟨{x with source := .gen},.add "kan"⟩, by decide +revert⟩⟩
  intro q
  simp [dispatch_iff, dispatch, shareSpec, and_assoc]

def fabricSpec (q : Derivative) : Prop :=
  q.input.source = .abl ∧ q.input.link = .removed ∧ q.input.word = "tantra" ∧
    q.input.denotes = .loom ∧ q.input.recent ∧ q.proposed = .add "kan"

-- coverage: 5.2.70 | exactFabric | Kan after ablative tantra denotes something recently removed from the loom.
-- reading: 5.2.70 | exactFabric | Kāśikā reads acira as little elapsed time since removal and carries forward kan | Source noun and sense, source case and temporal analysis of removal | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactFabric : RuleExact "5.2.70" (prescribes .fabric) fabricSpec := by
  let x : Expression := {
    word := "tantra",source := .abl,link := .removed,denotes := .loom,recent := true}
  refine ⟨?_, ⟨⟨x,.add "kan"⟩, by decide +revert⟩,
    ⟨⟨{x with recent := false},.add "kan"⟩, by decide +revert⟩⟩
  intro q
  simp [dispatch_iff, dispatch, fabricSpec, and_assoc]

def indirectSpec (q : Derivative) : Prop :=
  q.input.source = .instr ∧ q.input.link = .seeksBy ∧ q.input.word = "pārśva" ∧
    q.input.denotes = .crookedMeans ∧ q.proposed = .add "kan"

-- coverage: 5.2.75 | exactIndirect | Instrumental pārśva gives kan of a person pursuing aims by devious means.
-- reading: 5.2.75 | exactIndirect | Kāśikā specifies the figurative sense of pārśva as a dishonest expedient | Lexical item, literal or figurative sense, source case and relation of seeking by a means | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactIndirect : RuleExact "5.2.75" (prescribes .indirect) indirectSpec := by
  let x : Expression := {
    word := "pārśva",source := .instr,link := .seeksBy,denotes := .crookedMeans}
  refine ⟨?_, ⟨⟨x,.add "kan"⟩, by decide +revert⟩,
    ⟨⟨{x with denotes := .simpleBodyPart},.add "kan"⟩, by decide +revert⟩⟩
  intro q
  simp [dispatch_iff, dispatch, indirectSpec, and_assoc]

def methodsSpec (q : Derivative) : Prop :=
  q.input.source = .instr ∧ q.input.link = .seeksBy ∧
    ((q.input.word = "ayaḥśūla" ∧ q.input.denotes = .harshMeans ∧ q.proposed = .add "ṭhak") ∨
     (q.input.word = "daṇḍājina" ∧ q.input.denotes = .pretence ∧ q.proposed = .add "ṭhañ"))

-- coverage: 5.2.76 | exactMethods | In the instrumental relation of seeking, pair ayaḥśūla as a harsh means with ṭhak and daṇḍājina as pretence with ṭhañ.
-- reading: 5.2.76 | exactMethods | Kāśikā on the two figurative meanings and ordered assignments, retaining anvicchati | Nominal identity and figurative interpretation, case, relation and marked suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactMethods : RuleExact "5.2.76" (prescribes .harshOrFeigned) methodsSpec := by
  let x : Expression := {
    word := "daṇḍājina",source := .instr,link := .seeksBy,denotes := .pretence}
  refine ⟨?_, ⟨⟨x,.add "ṭhañ"⟩, by decide +revert⟩,
    ⟨⟨x,.add "ṭhak"⟩, by decide +revert⟩⟩
  intro q
  by_cases h : q.input.word = "ayaḥśūla" <;>
    simp [dispatch_iff, dispatch, methodsSpec, h, and_assoc]

def chiefSpec (q : Derivative) : Prop :=
  q.input.source = .nom ∧ q.input.link = .chiefOfGroup ∧ q.proposed = .add "kan"

-- coverage: 5.2.78 | exactChief | Kan on a nominative term denoting the chief designates the group of which that person is chief.
-- reading: 5.2.78 | exactChief | Kāśikā reads grāmaṇī as the principal person of the genitive group without restricting the base to proper names | Arbitrary nominal identity, source case and relation to the group denoted | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactChief : RuleExact "5.2.78" (prescribes .chief) chiefSpec := by
  let x : Expression := {word := "devadatta",source := .nom,link := .chiefOfGroup}
  refine ⟨?_, ⟨⟨x,.add "kan"⟩, by decide +revert⟩,
    ⟨⟨{x with link := .other},.add "kan"⟩, by decide +revert⟩⟩
  intro q
  simp [dispatch_iff, dispatch, chiefSpec]

def restraintSpec (q : Derivative) : Prop :=
  q.input.source = .nom ∧ q.input.link = .restrains ∧ q.input.word = "śṛṅkhala" ∧
    q.input.denotes = .woodenHobble ∧ q.input.youngCamel ∧ q.proposed = .add "kan"

-- coverage: 5.2.79 | exactRestraint | From nominative śṛṅkhala as a restraining hobble, kan denotes the camel calf restrained by it.
-- reading: 5.2.79 | exactRestraint | Kāśikā describes the wooden fetter and allows other simultaneous means of restraint, on a young camel | Source case, lexical identity and meaning, function of the hobble and genitive referent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactRestraint : RuleExact "5.2.79" (prescribes .restraint) restraintSpec := by
  let x : Expression := {
    word := "śṛṅkhala",source := .nom,link := .restrains,denotes := .woodenHobble,
    youngCamel := true}
  refine ⟨?_, ⟨⟨x,.add "kan"⟩, by decide +revert⟩,
    ⟨⟨{x with youngCamel := false},.add "kan"⟩, by decide +revert⟩⟩
  intro q
  simp [dispatch_iff, dispatch, restraintSpec, and_assoc]

end Panini.Certified.Numerals
