import Panini.RuleExact
import Panini.IASTFinal
import Panini.Certified.Exchange
import Panini.Certified.Measure
import Panini.Certified.Possession
import Panini.Batch.B104
import Panini.Batch.B105

/-!
# Taddhita defaults, measurements, textual occurrences and lexical formations

The queries take a connected paraphrase and the decision to use a
derivative as given. They test individual operations before the resolution
of competing proposals. E.g. supplying the default cha does not mean it
survives a specific yat provision. Where a local rule is itself optional,
both alternatives are tested. Vārttika supplements are separate unless
specified. Words in lexical lists are IAST citation forms before juncture.
We give the operation with its original markers before general phonology
and inflection, except where a particular stem is stipulated.

The Kāśikā texts used are
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
and
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
-/

namespace Panini.Certified.SecondaryQualities

open Batch
open Possession (gate gate_iff)


namespace Defaults

open Exchange (Early benefit material potential Benefit Product Fitness
  benefit_iff material_iff potential_iff)

def beforePurchase (q : Early) := benefit q || material q || potential q

def BeforePurchase (q : Early) := Benefit q ∨ Product q ∨ Fitness q

theorem before_iff (q : Early) : beforePurchase q = true ↔ BeforePurchase q := by
  simp [beforePurchase,BeforePurchase,benefit_iff,material_iff,potential_iff,or_assoc]

/-- The three semantic environments before 5.1.37 are introduced in
5.1.5, 12 and 16. The intervening affix rules 18–36 do not introduce
another such meaning. Read cha as setting the initial default before
the lexical parameters in 2–4 are examined. -/
def basic (q : Early) :=
  Exchange.introduce beforePurchase {q with inherited := .cha}

-- coverage: 5.1.1 | exactCha | Set the default cha in all three pre-purchase meanings with their respective case requirements
-- reading: 5.1.1 | exactCha | Kāśikā takes the boundary to be the purchase meaning, with lexical exceptions evaluated separately | Connected paraphrase and interpretation as in Exchange, including material and suitability relations, proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactCha : RuleExact "5.1.1" basic
    (fun q => BeforePurchase q ∧ q.result = .cha) := by
  refine ⟨?_,⟨{base := "vatsa",source := .dat,meaning := .benefit,result := .cha},rfl⟩,
    ⟨{base := "vatsa",source := .gen,meaning := .benefit,result := .cha},rfl⟩⟩
  intro q
  simp [basic,Exchange.introduce_iff,before_iff,Exchange.Carries,BeforePurchase,
    Benefit,Product,Fitness]

/-- A heading adds a default to the active stack. An instruction which
prescribes an affix of its own need not realize the default. -/
structure Transmission where
  chapter : Nat
  quarter : Nat
  rule : Nat
  active : List B096.Affix
  result : List B096.Affix

def carry (q : Transmission) :=
  q.chapter == 5 && q.quarter == 1 && (List.range' 19 96).contains q.rule &&
    q.result == q.active ++ [.thanj]

-- coverage: 5.1.18 | exactThanj | Transmit default ṭhañ to instructions after 5.1.18 up to but excluding 5.1.115
-- reading: 5.1.18 | exactThanj | Kāśikā heading with the boundary at tena tulyaṃ kriyā ced vatiḥ, before more specific prescriptions | Address of the receiving instruction and the incoming and outgoing default lists | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactThanj : RuleExact "5.1.18" carry (fun q =>
    q.chapter = 5 ∧ q.quarter = 1 ∧ 18 < q.rule ∧ q.rule < 115 ∧
    q.result.reverse = .thanj :: q.active.reverse) := by
  refine ⟨?_,⟨⟨5,1,114,[],[.thanj]⟩,rfl⟩,⟨⟨5,1,115,[],[.thanj]⟩,rfl⟩⟩
  intro q
  have mem : q.rule ∈ List.range' 19 96 ↔ 18 < q.rule ∧ q.rule < 115 := by
    rw [List.mem_range'_1]
    omega
  have endeq : q.result.reverse = .thanj :: q.active.reverse ↔
      q.result = q.active ++ [.thanj] := by
    constructor
    · intro h
      simpa using congrArg List.reverse h
    · rintro h
      simp [h]
  simp [carry,mem,endeq,and_assoc]

/-- The list, when supplied, holds actual affixes selected at earlier
lexical steps. A citation can be any marked suffix, including one
destined for luk. In the absence of such a specialization, 5.1.19
reaches its inclusive boundary here. -/
structure Reward where
  source : B097.Vibhakti
  sense : Measure.Sense
  kind : B096.Class
  prior : Option (List String)
  suffix : String

def rewarding (q : Reward) :=
  let choices := match q.prior with
    | some as => as
    | none => (B096.heading 63 q.kind).map fun (a : B096.Affix) => if a == B096.Affix.thak then "ṭhak" else "ṭhañ"
  q.source == .acc && Measure.deserves q.sense && choices.contains q.suffix

def Payable (q : Reward) :=
  q.source = .acc ∧ (∃ stable, q.sense = .deserves stable) ∧
   ((∃ as, q.prior = some as ∧ q.suffix ∈ as) ∨
    (q.prior = none ∧ ((q.kind = .ordinary ∧ q.suffix = "ṭhak") ∨
     ((q.kind = .gopuccha ∨ q.kind = .numeral ∨ q.kind = .measure) ∧ q.suffix = "ṭhañ"))))

-- coverage: 5.1.63 | exactReward | Apply the prescribed affixes to an accusative support denoting what someone merits, including both defaults at the inner boundary
-- reading: 5.1.63 | exactReward | Kāśikā with the yathāvihita alternatives before specific exceptions starting in 64, including the numeral and measure restrictions on ṭhak | Case and deserving-to-receive reading, lexical class and any prior lexical affix selection, marked proposal | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
-- connects: Panini.Batch.B096 | Panini.Certified.Measure | exactReward | Apply the lexical default at the last ārhīya position to the deserving sense used by the subsequent exceptions.
theorem exactReward : RuleExact "5.1.63" rewarding Payable := by
  refine ⟨?_,⟨⟨.acc,.deserves false,.ordinary,none,"ṭhak"⟩,rfl⟩,
    ⟨⟨.acc,.deserves false,.numeral,none,"ṭhak"⟩,rfl⟩⟩
  intro q
  cases h : q.prior <;> cases k : q.kind <;>
    simp [rewarding,Payable,h,k,Measure.worth_iff,Measure.Worth,B096.heading,and_assoc]

end Defaults


namespace Extent

/-! The measurement is the intended linguistic analysis. Measuring
upwards is different from using a length horizontally. Amount is
parimāṇa, as of a heap, including a figurative construal as quantity.
The Nyāsa distinguishes it from simple linear extent in 39. In 37 the
broader use of pramāṇa admits mātrac even with a capacity or weight.
Independently added vārttikas for doubt and the like are separate.

The lexical key in the dvigu case denotes the unit at its end.
The selection of a measurement affix and its possible invisibility
are different levels. In 37 we test selection, in 38 we also give
the mandatory dvigu loss explicitly recalled there by the Kāśikā.
-/

open B105 (Vibhakti)

inductive Reading where
  | vertical | linear | amount | weight | otherMeasure | nonmeasure
  deriving DecidableEq

inductive Suffix where
  | dvayasac | daghnac | matrac | an | vatup
  deriving DecidableEq

structure Query where
  base : String
  source : Vibhakti
  target : Vibhakti
  reading : Reading
  proposed : Suffix

def casesOk (s t : Vibhakti) := s == .nom && t == .gen

def units (d : Reading) : List Suffix :=
  gate (d == .vertical) [.dvayasac,.daghnac] ++ gate (d != .nonmeasure) [.matrac]

def Measured (d : Reading) := d = .vertical ∨ d = .linear ∨ d = .amount ∨ d = .weight ∨
    d = .otherMeasure

def UnitPlan (d : Reading) (y : Suffix) :=
  Measured d ∧ (y = .matrac ∨ (d = .vertical ∧ (y = .dvayasac ∨ y = .daghnac)))

theorem unit_iff (d : Reading) (y : Suffix) : y ∈ units d ↔ UnitPlan d y := by
  cases d <;> simp [units,UnitPlan,Measured,or_comm]

def extent (q : Query) :=
  casesOk q.source q.target && (units q.reading).contains q.proposed

-- coverage: 5.2.37 | exactExtent | From a nominative measure in the genitive construction give mātrac generally and dvayasac and daghnac for vertical measure
-- reading: 5.2.37 | exactExtent | Kāśikā prose and Nyāsa on the distinction between upward and other measures, affix selection before separate luk provisions | Grammatical role of both members, the measure interpretation and proposed affix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.37.htm
theorem exactExtent : RuleExact "5.2.37" extent (fun q =>
    q.source = .nom ∧ q.target = .gen ∧ UnitPlan q.reading q.proposed) := by
  refine ⟨?_,⟨⟨"ūru",.nom,.gen,.vertical,.dvayasac⟩,rfl⟩,
    ⟨⟨"prastha",.nom,.gen,.amount,.dvayasac⟩,rfl⟩⟩
  intro q
  simp [extent,casesOk,unit_iff,and_assoc]

structure Height where
  query : Query
  numeral : Option String
  elided : Bool

def alsoAn (x : Height) :=
  let q := x.query
  let choices := gate (q.reading != .nonmeasure) [Suffix.an] ++ units q.reading
  casesOk q.source q.target && ["puruṣa","hastin"].contains q.base &&
    (choices.map (fun a => (a,x.numeral.isSome))).contains (q.proposed,x.elided)

def Extra (x : Height) :=
  let q := x.query
  q.source = .nom ∧ q.target = .gen ∧ (q.base = "puruṣa" ∨ q.base = "hastin") ∧
    ((Measured q.reading ∧ q.proposed = .an) ∨ UnitPlan q.reading q.proposed) ∧
    ((x.numeral = none ∧ x.elided = false) ∨ ((∃ w, x.numeral = some w) ∧ x.elided = true))

theorem measure_iff (d : Reading) : d ≠ .nonmeasure ↔ Measured d := by
  cases d <;> simp [Measured]

-- coverage: 5.2.38 | exactAdditionalAn | Add aṇ for puruṣa and hastin as measures alongside the inherited choices, with luk in a dvigu
-- reading: 5.2.38 | exactAdditionalAn | Kāśikā on ca and its explicit mandatory dvigu luk while retaining the vertical condition on the first two options | Independent dvigu analysis with the numeral if present, measured unit, case relations, dimension and affix trace | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactAdditionalAn : RuleExact "5.2.38" alsoAn Extra := by
  refine ⟨?_,⟨⟨⟨"hastin",.nom,.gen,.vertical,.an⟩,some "dvi",true⟩,rfl⟩,
    ⟨⟨⟨"hastin",.nom,.gen,.vertical,.an⟩,some "dvi",false⟩,rfl⟩⟩
  intro x
  cases h : x.numeral <;> cases e : x.elided <;> simp [alsoAn,Extra,casesOk,h,e,unit_iff,measure_iff,and_assoc,eq_comm (a := Suffix.an)]

def demonstrative (q : Query) :=
  casesOk q.source q.target && q.reading == .amount &&
    (gate (["yad","tad","etad"].contains q.base) [Suffix.vatup]).contains q.proposed

-- coverage: 5.2.39 | exactAmount | Yad, tad and etad for parimāṇa give vatup with a nominative source and genitive correlate
-- reading: 5.2.39 | exactAmount | Kāśikā and Nyāsa distinguish the amount reading from linear pramāṇa, excluding the separate Vedic similarity supplement | Canonical pronominal base, both grammatical cases, intended construal of the measure and proposed suffix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.39.htm
theorem exactAmount : RuleExact "5.2.39" demonstrative (fun q =>
    q.source = .nom ∧ q.target = .gen ∧ q.reading = .amount ∧
    (q.base = "yad" ∨ q.base = "tad" ∨ q.base = "etad") ∧ q.proposed = .vatup) := by
  refine ⟨?_,⟨⟨"etad",.nom,.gen,.amount,.vatup⟩,rfl⟩,
    ⟨⟨"etad",.nom,.gen,.linear,.vatup⟩,rfl⟩⟩
  intro q
  simp [demonstrative,casesOk,and_assoc]

/-- A list records equal-size or unequal portions of a single commodity,
each in the given common unit system. A whole commodity without a
division into portions has a different analysis. The direct reading
counts the price, the recorded converse counts the goods. In both
readings the affix describes what has the single portion. -/
inductive Share where
  | portions (sizes : List Nat)
  | undivided
  deriving DecidableEq

inductive Direction where
  | price | goods | mixture
  deriving DecidableEq

structure Valuation where
  source : Vibhakti
  target : Vibhakti
  numeral : Option Nat
  unit : Nat
  price : Share
  goods : Share
  fromWhat : Direction
  proposed : B104.Affix

def ratio (q : Valuation) (xs ys : Share) :=
  match q.numeral,xs,ys with
  | some n,.portions ps,.portions [u] =>
    u == q.unit && B104.price .exchange n 1 q.unit ps == some q.proposed
  | _,_,_ => false

def portionRun (q : Valuation) :=
  casesOk q.source q.target &&
    match q.fromWhat with
    | .price => ratio q q.price q.goods
    | .goods => ratio q q.goods q.price
    | _ => false

def More (q : Valuation) (xs ys : Share) :=
  ∃ n ps, q.numeral = some n ∧ xs = .portions ps ∧ ys = .portions [q.unit] ∧
    1 < n ∧ ps.length = n ∧ 0 < q.unit ∧ (∀ p ∈ ps, p = q.unit) ∧ q.proposed = .mayat

theorem ratio_iff (q : Valuation) (xs ys : Share) :
    ratio q xs ys = true ↔ More q xs ys := by
  cases h : q.numeral <;> cases xs <;> cases ys <;> simp [ratio,More,h]
  rename_i n ps ys
  cases ys with
  | nil => simp
  | cons y tail =>
    cases tail <;> simp [B104.price,List.eq_replicate_iff,and_assoc]
    intro _ _
    rw [eq_comm (a := B104.Affix.mayat),and_left_comm]

-- coverage: 5.2.47 | exactExchange | Mayat for a numeral of equal portions in exchange for one like-sized share, including the converse construction
-- reading: 5.2.47 | exactExchange | Kāśikā on guṇa as an equal part, more than one including exactly two, and the attested nimeya reversal | Real numeral interpretation, cases, direction of pricing, two portion analyses in common integral units and proposed affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactExchange : RuleExact "5.2.47" portionRun (fun q =>
    q.source = .nom ∧ q.target = .gen ∧
    ((q.fromWhat = .price ∧ More q q.price q.goods) ∨
     (q.fromWhat = .goods ∧ More q q.goods q.price))) := by
  refine ⟨?_,⟨⟨.nom,.gen,some 2,1,.portions [1],.portions [1,1],.goods,.mayat⟩,rfl⟩,
    ⟨⟨.nom,.gen,some 2,1,.portions [1,1],.portions [1,1,1],.price,.mayat⟩,rfl⟩⟩
  intro q
  cases h : q.fromWhat <;> simp [portionRun,casesOk,h,ratio_iff,and_assoc]

end Extent


namespace Passage

open Possession (Support Appropriate supported supported_iff)
open B105 (Ending)

/-! Matvartha supplies the nominative and the two possible target
relations. Here existence has a witness in the text. Quotation can
extend over several words, which must occur in order with no gap.
The caller supplies the text and quotation in the same segmentation,
with juncture already normalized to the citation in this edition.
For example iṣe and tvā concatenate as iṣetvā. Lexical exceptions
are queried at the next step after the optional cha treatment.
-/
inductive Genre where
  | sukta | saman | chapter | lesson | other
  deriving DecidableEq

structure Query where
  kind : Genre
  phrase : List String
  body : List String
  source : B106.Vibhakti
  target : B106.Vibhakti
  result : Ending
  reading : Possession.Aspect := .explicitBeing

def basis (q : Query) : Support :=
  ⟨q.source,q.target,if !q.phrase.isEmpty && B104.occurs q.phrase q.body then 1 else 0,q.reading⟩

def Mention (q : Query) :=
  Appropriate ⟨q.source,q.target,1,q.reading⟩ ∧ q.phrase ≠ [] ∧
  ∃ l r, l ++ (q.phrase ++ r) = q.body

theorem mention_iff (q : Query) : supported (basis q) = true ↔ Mention q := by
  rw [supported_iff]
  simp only [basis,Mention]
  split
  next h =>
    simp [B104.occurs_iff,List.IsInfix] at h
    exact ⟨fun a => ⟨a,h⟩,And.left⟩
  next h =>
    simp [B104.occurs_iff,List.IsInfix] at h
    constructor
    · simp [Appropriate]
    · rintro ⟨_,ne,l,r,e⟩
      exact False.elim (h ne l r e)

def check (genres : List Genre) (menu : String → List Ending) (q : Query) :=
  supported (basis q) && genres.contains q.kind &&
    (menu (String.join q.phrase)).contains q.result

theorem check_iff (gs : List Genre) (f : String → List Ending) (q : Query) :
    check gs f q = true ↔ Mention q ∧ q.kind ∈ gs ∧
    q.result ∈ f (String.join q.phrase) := by
  simp [check,mention_iff,and_assoc]

-- coverage: 5.2.59 | exactHymn | Grant cha for a sūkta or sāman containing the quoted expression, including contiguous multiword quotations
-- reading: 5.2.59 | exactHymn | Kāśikā on anukaraṇa with Nyāsa inheriting nominative support, existence and genitive or locative meaning from matvartha | Canonical token sequences for the text and quotation, target genre, intended cases, possession reading and affix proposal | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
-- connects: Panini.Batch.B104 | Panini.Certified.Possession | exactHymn | A successful quotation search supplies the positive existence count for the matvartha support check.
theorem exactHymn : RuleExact "5.2.59" (check [.sukta,.saman] (fun _ => [.cha]))
    (fun q => Mention q ∧ (q.kind = .sukta ∨ q.kind = .saman) ∧ q.result = .cha) := by
  refine ⟨?_,⟨⟨.sukta,["asya","vāma"],["asya","vāma","x"],.nom,.loc,.cha,.explicitBeing⟩,rfl⟩,
    ⟨⟨.sukta,["asya","vāma"],["asya","x","vāma"],.nom,.loc,.cha,.explicitBeing⟩,rfl⟩⟩
  intro q
  simp [check_iff]

def Lesson (q : Query) := Mention q ∧ (q.kind = .chapter ∨ q.kind = .lesson)

theorem lesson_iff (f : String → List Ending) (q : Query) :
    check [.chapter,.lesson] f q = true ↔ Lesson q ∧ q.result ∈ f (String.join q.phrase) := by
  simp [check_iff,Lesson,and_assoc]

-- coverage: 5.2.60 | exactOptionalLoss | For an adhyāya or anuvāka containing the expression allow both overt cha and luk of cha
-- reading: 5.2.60 | exactOptionalLoss | Kāśikā and Nyāsa on the inferred grant of cha and optional loss, before the two lexical exceptions | Normalized text and quotation, genre, matvartha cases and intended reading, affix and visibility | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactOptionalLoss : RuleExact "5.2.60"
    (check [.chapter,.lesson] (fun _ => [.cha,.deletedCha]))
    (fun q => Lesson q ∧ (q.result = .cha ∨ q.result = .deletedCha)) := by
  refine ⟨?_,⟨⟨.chapter,["dīrghajīvita"],["dīrghajīvita"],.nom,.loc,.deletedCha,.explicitBeing⟩,rfl⟩,
    ⟨⟨.saman,["dīrghajīvita"],["dīrghajīvita"],.nom,.loc,.deletedCha,.explicitBeing⟩,rfl⟩⟩
  intro q
  simp [lesson_iff]

def vimuktaWords := ["vimukta","devāsura","vasumat","satvat","upasat","daśārhapayas",
  "havirdhāna","mitrī","somāpūṣan","agnāviṣṇu","vṛtrahati","iḍā","rakṣosura",
  "sadasat","pariṣādak","vasu","marutvat","patnīvat","mahīyala","daśārha",
  "vayas","patatri","soma","mahitrī","hetu"]

def Vimukta (s : String) :=
  s = "vimukta" ∨ s = "devāsura" ∨ s = "vasumat" ∨ s = "satvat" ∨ s = "upasat" ∨
  s = "daśārhapayas" ∨ s = "havirdhāna" ∨ s = "mitrī" ∨ s = "somāpūṣan" ∨
  s = "agnāviṣṇu" ∨ s = "vṛtrahati" ∨ s = "iḍā" ∨ s = "rakṣosura" ∨ s = "sadasat" ∨
  s = "pariṣādak" ∨ s = "vasu" ∨ s = "marutvat" ∨ s = "patnīvat" ∨ s = "mahīyala" ∨
  s = "daśārha" ∨ s = "vayas" ∨ s = "patatri" ∨ s = "soma" ∨ s = "mahitrī" ∨ s = "hetu"

-- coverage: 5.2.61 | exactVimukta | Aṇ replaces the cha alternatives for a chapter or lesson identified by an occurrence from vimuktādi
-- reading: 5.2.61 | exactVimukta | Kāśikā Puṣpā recension with all twenty-five citations through hetu and the inherited matvartha | Genre, cases, possession reading and normalized quotation and text, proposed affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactVimukta : RuleExact "5.2.61"
    (check [.chapter,.lesson] (fun s => gate (vimuktaWords.contains s) [.aN]))
    (fun q => Lesson q ∧ Vimukta (String.join q.phrase) ∧ q.result = .aN) := by
  refine ⟨?_,⟨⟨.lesson,["devāsura"],["x","devāsura"],.nom,.loc,.aN,.explicitBeing⟩,rfl⟩,
    ⟨⟨.lesson,["devāsura"],["x","devāsura"],.nom,.loc,.cha,.explicitBeing⟩,rfl⟩⟩
  intro q
  simp [lesson_iff,vimuktaWords,Vimukta]

def gosadaWords := ["goṣada","iṣetvā","mātariśvan","devasyatvā","devīrāpaḥ",
  "kṛṣṇosyākhareṣṭaḥ","daivīṃdhiyam","rakṣohaṇa","añjana","prabhūta","pratūrta","kṛśānu"]

def Gosada (s : String) :=
  s = "goṣada" ∨ s = "iṣetvā" ∨ s = "mātariśvan" ∨ s = "devasyatvā" ∨
  s = "devīrāpaḥ" ∨ s = "kṛṣṇosyākhareṣṭaḥ" ∨ s = "daivīṃdhiyam" ∨
  s = "rakṣohaṇa" ∨ s = "añjana" ∨ s = "prabhūta" ∨ s = "pratūrta" ∨ s = "kṛśānu"

-- coverage: 5.2.62 | exactGosada | Vun for an adhyāya or anuvāka containing a quotation from goṣadādi
-- reading: 5.2.62 | exactGosada | Kāśikā Puṣpā list through kṛśānu including multiword citations, with inherited matvartha | Normalized lexical citations with sandhi and no avagraha, text tokens, genre, support cases, reading and suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactGosada : RuleExact "5.2.62"
    (check [.chapter,.lesson] (fun s => gate (gosadaWords.contains s) [.vun]))
    (fun q => Lesson q ∧ Gosada (String.join q.phrase) ∧ q.result = .vun) := by
  refine ⟨?_,⟨⟨.chapter,["iṣe","tvā"],["iṣe","tvā"],.nom,.loc,.vun,.explicitBeing⟩,rfl⟩,
    ⟨⟨.chapter,["iṣe","tvā"],["iṣe","tvā"],.nom,.acc,.vun,.explicitBeing⟩,rfl⟩⟩
  intro q
  simp [lesson_iff,gosadaWords,Gosada]

end Passage


namespace Formations

open B105 (Form Ending Vibhakti Manner kan)

/-- The region has residents living by arms. The sparse gruel is
distinguished by the proportion of cooked grain, independently of its
temperature. The nipātana supplies the fixed lexical form. -/
inductive Denotation where
  | region (brahminsPresent liveByArms : Bool)
  | gruel (littleGrain : Bool)
  | other
  deriving DecidableEq

structure Name where
  nameUse : Bool
  what : Denotation
  word : Form

def special (q : Name) :=
  let forms := match q.what with
    | .region b a => gate (b && a) [kan "brāhmaṇa"]
    | .gruel light => gate light [⟨.kan,"uṣṇ" ++ "ikā"⟩]
    | _ => []
  (gate q.nameUse forms).contains q.word

-- coverage: 5.2.71 | exactNamed | Stipulate brāhmaṇaka for the region of arms-bearing Brahmins and uṣṇikā for gruel with little grain, both with kan
-- reading: 5.2.71 | exactNamed | Kāśikā takes the pair as fixed designations, the first for a place where Brahmins live by arms and the second with its feminine ending | Referent including the means of subsistence or the gruel composition, naming use, proposed stem and affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactNamed : RuleExact "5.2.71" special (fun q =>
    q.nameUse = true ∧
    ((q.what = .region true true ∧ q.word = ⟨.kan,"brāhmaṇaka"⟩) ∨
     (q.what = .gruel true ∧ q.word = ⟨.kan,"uṣṇikā"⟩))) := by
  refine ⟨?_,⟨⟨true,.gruel true,⟨.kan,"uṣṇikā"⟩⟩,rfl⟩,
    ⟨⟨false,.region true true,⟨.kan,"brāhmaṇaka"⟩⟩,rfl⟩⟩
  intro q
  have h : kan "brāhmaṇa" = ⟨.kan,"brāhmaṇaka"⟩ := rfl
  have k : "uṣṇ" ++ "ikā" = "uṣṇikā" := rfl
  cases a : q.what <;> simp [special,a,h,k,and_assoc]

inductive Role where
  | agent | object | circumstance | other
  deriving DecidableEq

structure Work where
  stem : String
  source : Vibhakti
  role : Role
  characteristic : Bool
  manner : Manner
  word : Form

def working (q : Work) :=
  let speed := match q.manner with
    | .slow => q.stem == "śīta"
    | .quick => q.stem == "uṣṇa"
    | _ => false
  q.source == .acc && q.role == .agent && q.characteristic &&
    (gate speed [kan q.stem]).contains q.word

def Worker (q : Work) := q.source = .acc ∧ q.role = .agent ∧ q.characteristic = true ∧
  ((q.manner = .slow ∧ q.stem = "śīta" ∧ q.word = ⟨.kan,"śītaka"⟩) ∨
   (q.manner = .quick ∧ q.stem = "uṣṇa" ∧ q.word = ⟨.kan,"uṣṇaka"⟩))

-- coverage: 5.2.72 | exactPace | Adverbial accusatives śīta and uṣṇa give śītaka and uṣṇaka with kan for the characteristically slow and quick doer
-- reading: 5.2.72 | exactPace | Kāśikā and Nyāsa take kārin as habitual agency and exclude physical temperature | Role of the derivative, grammatical case, lexical stem and characteristic manner of acting, proposed formation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.72.htm
theorem exactPace : RuleExact "5.2.72" working Worker := by
  refine ⟨?_,⟨⟨"śīta",.acc,.agent,true,.slow,⟨.kan,"śītaka"⟩⟩,rfl⟩,
    ⟨⟨"śīta",.acc,.agent,true,.literalTemperature,⟨.kan,"śītaka"⟩⟩,rfl⟩⟩
  intro q
  have h : kan "śīta" = ⟨.kan,"śītaka"⟩ := rfl
  have k : kan "uṣṇa" = ⟨.kan,"uṣṇaka"⟩ := rfl
  cases a : q.manner <;> simp [working,Worker,a,and_assoc]
  · by_cases e : q.stem = "śīta" <;> simp [e,h]
  · by_cases e : q.stem = "uṣṇa" <;> simp [e,k]

/-- The two kta analyses of adhyārūḍha are supplied with its reading
of excess. The active one names the amount in excess and the passive
one the measure exceeded. This is a lexical operation, independent
of the numerical size of an excess. -/
structure Excess where
  input : List String
  role : Role
  excess : Bool
  word : Form

def additional (q : Excess) :=
  q.excess && [Role.agent,.object].contains q.role &&
    q.input == ["adhi","ārūḍha"] &&
    q.word == kan (String.join q.input.dropLast)

-- coverage: 5.2.73 | exactExcess | Derive adhika by deleting the second member of adhyārūḍha and adding kan, in both active and passive analyses of excess
-- reading: 5.2.73 | exactExcess | Kāśikā with Nyāsa on the two kta roles and the stipulated loss of ārūḍha | Underlying members before sandhi, excess interpretation, role and proposed formation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactExcess : RuleExact "5.2.73" additional (fun q =>
    q.excess = true ∧ (q.role = .agent ∨ q.role = .object) ∧ q.input = ["adhi","ārūḍha"] ∧
    q.word = ⟨.kan,"adhika"⟩) := by
  refine ⟨?_,⟨⟨["adhi","ārūḍha"],.object,true,⟨.kan,"adhika"⟩⟩,rfl⟩,
    ⟨⟨["adhi","ārūḍha"],.agent,true,⟨.kan,"adhyārūḍhaka"⟩⟩,rfl⟩⟩
  intro q
  have h : kan (String.join ["adhi"]) = ⟨.kan,"adhika"⟩ := rfl
  by_cases e : q.input = ["adhi","ārūḍha"] <;> simp [additional,e,h,and_assoc]

structure Desire where
  first : String
  role : Role
  desire : Bool
  word : Form

def lover (q : Desire) :=
  (B105.desirer (q.role == .agent && q.desire) q.first).contains q.word

def Wishing (q : Desire) :=
  q.role = .agent ∧ q.desire = true ∧
  ((q.first = "anu" ∧ q.word = ⟨.kan,"anuka"⟩) ∨
   (q.first = "abhi" ∧ (q.word = ⟨.kan,"abhika"⟩ ∨ q.word = ⟨.kan,"abhīka"⟩)))

-- coverage: 5.2.74 | exactDesire | Anu and abhi take kan in anuka, abhika and abhīka for an agent of desire, with lengthening only optional after abhi
-- reading: 5.2.74 | exactDesire | Kāśikā and Nyāsa on the two source particles and three fixed stems | Underlying particle, desire event, role of referent and proposed stem and suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactDesire : RuleExact "5.2.74" lover Wishing := by
  refine ⟨?_,⟨⟨"abhi",.agent,true,⟨.kan,"abhīka"⟩⟩,rfl⟩,
    ⟨⟨"anu",.agent,true,⟨.kan,"anūka"⟩⟩,rfl⟩⟩
  intro q
  by_cases a : q.first = "anu"
  · have e : ∀ z, B105.desirer z "anu" = gate z [⟨.kan,"anuka"⟩] := by
      intro z
      cases z <;> rfl
    simp [lover,Wishing,a,e,and_assoc]
  by_cases b : q.first = "abhi"
  · have e : ∀ z, B105.desirer z "abhi" = gate z [⟨.kan,"abhika"⟩,⟨.kan,"abhīka"⟩] := by
      intro z
      cases z <;> rfl
    simp [lover,Wishing,b,e,and_assoc]
  · have h : ∀ z, B105.desirer z q.first = [] := by
      intro z
      unfold B105.desirer
      simp [a,b]
      cases z <;> rfl
    simp [lover,Wishing,a,b,h]

/-- The ordinal has already been analyzed. The output is a derivational
history, before general changes to the base. Luk of the ordinal formative
suppresses its accompanying adjustments too, so a luk record keeps the
underlying cardinal, e.g. tri in trika. The independent supplement
denoting a learner has a different meaning and obligatory loss. -/
inductive Portion where
  | ordinal (formative : B104.Plan)
  | luk (formative : B104.Plan)
  | outer (ending : Ending)
  deriving DecidableEq

inductive Acquisition where
  | learningText | learner | takingObject | other
  deriving DecidableEq

structure Lesson where
  original : String
  source : Vibhakti
  use : Acquisition
  ordinal : Option B104.Plan
  result : String × List Portion

def learn (q : Lesson) :=
  q.source == .instr && q.use == .learningText &&
    q.ordinal.any fun p =>
      [Portion.ordinal p,.luk p].any fun t => q.result == (q.original,[t,.outer .kan])

-- coverage: 5.2.77 | exactLearning | An instrumental ordinal used for acquisition of a text takes kan with optional luk of the ordinal formative
-- reading: 5.2.77 | exactLearning | Bālamanoramā on the instrumental paraphrase and bhāva reading, excluding the separate learner vārttika | Canonical base and ordinal analysis including augment history, source case, object of acquisition and proposed suffix history | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.77.htm
theorem exactLearning : RuleExact "5.2.77" learn (fun q =>
    q.source = .instr ∧ q.use = .learningText ∧
    ∃ p, q.ordinal = some p ∧ q.result.1 = q.original ∧
      (q.result.2 = [.ordinal p,.outer .kan] ∨ q.result.2 = [.luk p,.outer .kan])) := by
  refine ⟨?_,⟨⟨"tri",.instr,.learningText,some .tiya,("tri",[.luk .tiya,.outer .kan])⟩,rfl⟩,
    ⟨⟨"tri",.instr,.takingObject,some .tiya,("tri",[.luk .tiya,.outer .kan])⟩,rfl⟩⟩
  intro q
  cases h : q.ordinal <;> simp [learn,h,Prod.ext_iff,and_assoc,← and_or_left]

end Formations


namespace Defaults

/-! The gava and apūpa rules have the same three constructional
environments as cha. The lexical stem is the relevant final member
before any sandhi, as in Exchange. The list citation srak is the
pausal form of sraj. We follow the Puṣpā list, including both kūpa
and udara. For śvan, retain the n in both branches and stipulate
final udātta together with the long vowel. The short branch remains
under ordinary accent rules. See also the explanation under 5.1.2 at
https://cs.rkmvu.ac.in/~tamal/learn/sanskrit/Grammar/site/read.html?s=51002 .

The output preserves material before the selected member implicitly.
For all ordinary entries the unmodified base is passed on with yat.
Nabha, śun, śūn and ūdhan are the adjusted bases before subsequent
general operations. The lexical nābhi of 5.1.2 is distinct from the
body part treated in 5.1.6. -/

structure BaseStep where
  use : Exchange.Early
  adjusted : String
  specialFinalAccent : Bool

/-- Precomposed lexical IAST. Final au is a diphthong, not short u. -/
def finalU (w : String) := IASTFinal.matchesEnd w 'u' || IASTFinal.matchesEnd w 'ū'

def Rounded (w : String) := IASTFinal.Ending w 'u' ∨ IASTFinal.Ending w 'ū'

theorem finalU_iff (w : String) : finalU w = true ↔ Rounded w := by
  simp only [finalU,Rounded,Bool.or_eq_true,IASTFinal.exact]

def plainWords := ["go","havis","barhiṣ","khaṭa","aṣṭakā","yuga","medhā","sraj",
  "kūpa","udara","khara","skhada","akṣara","viṣa"]

def Plain (w : String) :=
  w = "go" ∨ w = "havis" ∨ w = "barhiṣ" ∨ w = "khaṭa" ∨ w = "aṣṭakā" ∨
  w = "yuga" ∨ w = "medhā" ∨ w = "sraj" ∨ w = "kūpa" ∨ w = "udara" ∨
  w = "khara" ∨ w = "skhada" ∨ w = "akṣara" ∨ w = "viṣa"

def adjustment (w : String) (anatomical : Bool) : List (String × Bool) :=
  gate (finalU w || plainWords.contains w) [(w,false)] ++
  gate (w == "nābhi" && !anatomical) [("nabha",false)] ++
  gate (w == "śvan") [("śun",false),("śūn",true)] ++
  gate (w == "ūdhas") [("ūdhan",false)]

def gava (q : BaseStep) :=
  beforePurchase q.use && q.use.result == .yat &&
    (adjustment q.use.base q.use.bodyPart).contains (q.adjusted,q.specialFinalAccent)

def BaseForms (w : String) (b : Bool) (z : String) (h : Bool) :=
  ((Rounded w ∨ Plain w) ∧ z = w ∧ h = false) ∨
  (w = "nābhi" ∧ b = false ∧ z = "nabha" ∧ h = false) ∨
  (w = "śvan" ∧ ((z = "śun" ∧ h = false) ∨ (z = "śūn" ∧ h = true))) ∨
  (w = "ūdhas" ∧ z = "ūdhan" ∧ h = false)

-- coverage: 5.1.2 | exactGava | Yat in the pre-purchase senses from u or ū finals and gavādi, with the special nābhi, śvan and ūdhas changes
-- reading: 5.1.2 | exactGava | Kāśikā Puṣpā gaṇa including the tied length and final accent for śvan and excluding anatomical nābhi from the nabha change | Canonical unit, case, anatomical sense, construction and proposed modified base, special accent status and suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactGava : RuleExact "5.1.2" gava (fun q =>
    BeforePurchase q.use ∧ q.use.result = .yat ∧
    BaseForms q.use.base q.use.bodyPart q.adjusted q.specialFinalAccent) := by
  refine ⟨?_,⟨⟨{base := "śvan",source := .dat,meaning := .benefit,result := .yat},"śūn",true⟩,rfl⟩,
    ⟨⟨{base := "śvan",source := .dat,meaning := .benefit,result := .yat},"śūn",false⟩,rfl⟩⟩
  intro q
  simp [gava,before_iff,adjustment,finalU_iff,BaseForms,plainWords,Plain,and_assoc,or_assoc]

structure Food where
  use : Exchange.Early
  specificOffering : Bool
  foodPreparation : Bool

def apupaWords := ["apūpa","taṇḍula","abhyūṣa","abhyoṣa","pṛthuka","abhyeṣa",
  "argala","musala","sūpa","kaṭaka","karṇaveṣṭaka","kiṇva","pūpa","sthūṇā","pīpa",
  "aśva","patra"]

def Apupa (w : String) :=
  w = "apūpa" ∨ w = "taṇḍula" ∨ w = "abhyūṣa" ∨ w = "abhyoṣa" ∨ w = "pṛthuka" ∨
  w = "abhyeṣa" ∨ w = "argala" ∨ w = "musala" ∨ w = "sūpa" ∨ w = "kaṭaka" ∨
  w = "karṇaveṣṭaka" ∨ w = "kiṇva" ∨ w = "pūpa" ∨ w = "sthūṇā" ∨ w = "pīpa" ∨
  w = "aśva" ∨ w = "patra"

/-- Earlier u-final yat wins over the optional pair. The form
havis itself has its obligatory yat from the explicit list. Here
we test the domain of the optional rule, so a caru query receives
no pair. The positive prescription is in exactGava. -/
def apupa (x : Food) :=
  let w := x.use.base
  let food := x.specificOffering || x.foodPreparation || apupaWords.contains w
  beforePurchase x.use && w != "havis" && !finalU w && food &&
    Exchange.Prior.either.menu.contains x.use.result

-- coverage: 5.1.4 | exactApupa | Permit both yat and cha for specific oblations and apūpādi including food preparations, preserving obligatory yat for havis itself and u finals
-- reading: 5.1.4 | exactApupa | Kāśikā under 5.1.2 and 4 including the earlier-rule priority in caru and saktu, evaluated as the optional grant | Stem identity, interpretation as a particular offering or prepared food, grammatical case, pre-purchase meaning and affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactApupa : RuleExact "5.1.4" apupa (fun x =>
    BeforePurchase x.use ∧ x.use.base ≠ "havis" ∧ ¬Rounded x.use.base ∧
    (x.specificOffering = true ∨ x.foodPreparation = true ∨ Apupa x.use.base) ∧
    (x.use.result = .yat ∨ x.use.result = .cha)) := by
  refine ⟨?_,⟨⟨{base := "apūpa",source := .dat,meaning := .benefit,result := .cha},false,true⟩,rfl⟩,
    ⟨⟨{base := "caru",source := .dat,meaning := .benefit,result := .cha},true,false⟩,rfl⟩⟩
  intro x
  simp [apupa,before_iff,← Bool.not_eq_true,finalU_iff,apupaWords,Apupa,
    Exchange.Prior.menu,and_assoc,or_assoc]

end Defaults


namespace Tens

/-! These are the ten conventional words of the sūtra. We check
their stipulated derivations in the measure paraphrase. We do not
constrain the later lexical uses of these words to be compositional
(e.g. paṅkti for a row).

A metre is measured in pādas, and a collection in groups of ten.
Both have nominative support and a genitive correlate. Use B098's
reading of saṅgha and its independent list of cardinal stems. The
first two fields of a result give the adjusted base and ending in the
Kāśikā analysis. At sixty it specifies ṣaḍ without pada status. In
the output the special non-pada flag is true only in that case.
-/

structure Form where
  adjusted : String
  affix : String
  nonPada : Bool
  stem : String
  deriving DecidableEq

structure Query where
  source : B105.Vibhakti
  target : B105.Vibhakti
  base : B098.Base
  reading : B098.CountUse
  proposal : Form

def byTen (n : Nat) : Option Form := do
  let z ← B098.decade? n
  let newBase ← ["vin","trin","catvārin","pañcā","ṣaḍ","sapta","aśī","nava","śa"][n-2]?
  let ending := if n == 2 then "śatic" else if n < 6 then "śat" else if n < 10 then "ti" else "ta"
  return ⟨newBase,ending,n == 6,z⟩

def formation (q : Query) :=
  Extent.casesOk q.source q.target &&
    match q.reading,q.base with
    | .metre,.word w =>
      w == "pañcan" && q.proposal == ⟨w.dropRight 2,"ti",false,"paṅkti"⟩
    | .association,.tens n => byTen n == some q.proposal
    | _,_ => false

def Decades (n : Nat) (result : Form) :=
  (n = 2 ∧ result = ⟨"vin","śatic",false,"viṃśati"⟩) ∨
  (n = 3 ∧ result = ⟨"trin","śat",false,"triṃśat"⟩) ∨
  (n = 4 ∧ result = ⟨"catvārin","śat",false,"catvāriṃśat"⟩) ∨
  (n = 5 ∧ result = ⟨"pañcā","śat",false,"pañcāśat"⟩) ∨
  (n = 6 ∧ result = ⟨"ṣaḍ","ti",true,"ṣaṣṭi"⟩) ∨
  (n = 7 ∧ result = ⟨"sapta","ti",false,"saptati"⟩) ∨
  (n = 8 ∧ result = ⟨"aśī","ti",false,"aśīti"⟩) ∨
  (n = 9 ∧ result = ⟨"nava","ti",false,"navati"⟩) ∨
  (n = 10 ∧ result = ⟨"śa","ta",false,"śata"⟩)

theorem byTen_iff (n : Nat) (r : Form) : byTen n = some r ↔ Decades n r := by
  by_cases hn : 2 ≤ n ∧ n ≤ 10
  · have nums : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by
      omega
    rcases nums with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Decades,eq_comm (a := r)] <;> exact Option.some.injEq _ _ |>.to_iff
  · have h : B098.decade? n = none := by
      cases e : B098.decade? n with
      | none => rfl
      | some z => exact False.elim (hn ((B098.decade_domain _).mp (by simp [e])))
    simp [byTen,h,Decades]
    omega

-- coverage: 5.1.59 | exactTens | Derive paṅkti for a five-pāda metre and the nine collective tens viṃśati through śata with the stipulated base and suffix histories
-- reading: 5.1.59 | exactTens | Kāśikā Puṣpā analysis of the ten named nipātanas, including apadatva for six, restricted to the derivational measure paraphrases | Canonical count, counting use including groups of ten, case support and proposed history and stem | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactTens : RuleExact "5.1.59" formation (fun q =>
    q.source = .nom ∧ q.target = .gen ∧
    ((q.reading = .metre ∧ q.base = .word "pañcan" ∧ q.proposal = ⟨"pañc","ti",false,"paṅkti"⟩) ∨
     (q.reading = .association ∧ ∃ n, q.base = .tens n ∧ Decades n q.proposal))) := by
  refine ⟨?_,⟨⟨.nom,.gen,.tens 6,.association,⟨"ṣaḍ","ti",true,"ṣaṣṭi"⟩⟩,rfl⟩,
    ⟨⟨.nom,.gen,.tens 6,.association,⟨"ṣaḍ","ti",false,"ṣaṣṭi"⟩⟩,rfl⟩⟩
  intro q
  cases h : q.reading <;> cases b : q.base <;>
    simp [formation,Extent.casesOk,h,b,byTen_iff,and_assoc]
  rename_i w
  by_cases e : w = "pañcan" <;> simp [e]
  intro _ _
  rfl

end Tens

end Panini.Certified.SecondaryQualities
