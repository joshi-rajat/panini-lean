import Panini.RuleExact
import Panini.Certified.AccentBases

/-!
# Independent accents at the affix boundary

Readings follow the Kāśikāvṛtti under the matching numbers in Puṣpā,
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
See also the Nyāsa at the links below. Some Nyāsa headings in that
edition have a six-rule offset, so compare the actual sūtra text.

The accent engine in AccentBases materializes one tone per vowel,
with the independent accent isolated from subsequent pitch rules.
The executable traverses actual SLP1 vowel seats. The specifications
count low vowels to the left and right of a proposed peak. The
morphological parse, spelling at this stage and underlying keys always
describe one analysis. The tested item can precede arbitrary other
material where indicated. Each local proposal is prior to separate
overrides unless a priority decision is explicitly made here.
-/

namespace Panini.Certified.AccentRemainders

open Panini.Batch
open Panini.Certified.AccentBases

/-! ## The pronoun dative

The same B133 allomorph selection as for 211 also gives the datives.
Here the affix is selected by its grammatical value. As in B133,
spellings and vowel tiers in this section only use IAST. -/

structure Dative where
  stem : String
  affix : B133.Ending
  form : String
  result : B133.Tier

def dative (d : Dative) :=
  match d.affix with
  | .dativeSg =>
    B133.pronounForm d.stem d.affix == some d.form &&
    B133.pronoun d.stem d.affix == some d.result
  | _ => false

def DativeSpec (d : Dative) :=
  d.affix = .dativeSg ∧
    ((d.stem = "yuṣmad" ∧ d.form = "tubhyam" ∧ d.result = [('u',true),('a',false)]) ∨
     (d.stem = "asmad" ∧ d.form = "mahyam" ∧ d.result = [('a',true),('a',false)]))

-- coverage: 6.1.212 | exactDative | Accent the first vowel of full tubhyam and mahyam for the dative singular of yuṣmad and asmad.
-- reading: 6.1.212 | exactDative | Kāśikā carries both pronouns and initial udātta from 211, avoiding a respective pairing of the two rules. | Underlying IAST pronoun and affix identity, proposed word and accented vowels before clitic substitutions. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactDative : RuleExact "6.1.212" dative DativeSpec := by
  refine ⟨?_,⟨⟨"asmad",.dativeSg,"mahyam",[('a',true),('a',false)]⟩,rfl⟩,
    ⟨⟨"yuṣmad",.dativeSg,"tubhyam",[('u',false),('a',true)]⟩,rfl⟩⟩
  intro d
  have t : B133.accent 0 (B133.nuclei ['t','u','b','h','y','a','m']) = [('u',true),('a',false)] := rfl
  have m : B133.accent 0 (B133.nuclei ['m','a','h','y','a','m']) = [('a',true),('a',false)] := rfl
  cases h : d.affix <;> simp [dative,DativeSpec,h]
  by_cases a : d.stem = "yuṣmad"
  · simp [B133.pronoun,B133.pronounForm,a,t,eq_comm]
  by_cases b : d.stem = "asmad" <;>
    simp [B133.pronoun,B133.pronounForm,a,b,m,eq_comm]

/-! ## Yat and ṇyat

These rules govern the whole derivative, so the two sound strings
together end at the derivational boundary. A later inflection is
outside that domain. Yat includes both kṛt and taddhita. The two-marker
ṇyat is distinct. Root keys disambiguate the homonymous vṛ entries
by retaining the relevant nasal marker on the citation. -/

inductive Derivative where
  | yat | nyat | other
  deriving DecidableEq

structure Derived where
  q : Ask
  affix : Derivative

def fromYat (d : Derived) :=
  initial d.q (d.affix == .yat && d.q.f.key != "nO" && (word d.q.f).length == 2)

def FromYat (d : Derived) :=
  d.affix = .yat ∧ d.q.f.key ≠ "nO" ∧ size d.q.f = 2 ∧ Initial d.q

private def yatForm (base key : String) : Derived :=
  ⟨⟨{base, key, ending := "ya"},[.udatta,.low]⟩,.yat⟩

-- coverage: 6.1.213 | exactYat | Give initial udātta to disyllabic yat derivatives other than those from nau.
-- reading: 6.1.213 | exactYat | Kāśikā carries the two-vowel test from 205 for both verbal and nominal yat, overriding the ordinary tit svarita. | Affix identity, pre-alternation source key, realized sound domain and proposed tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactYat : RuleExact "6.1.213" fromYat FromYat := by
  refine ⟨?_,⟨yatForm "ce" "ci",rfl⟩,⟨yatForm "nAv" "nO",rfl⟩⟩
  intro d
  simp [fromYat,FromYat,initial_iff,size_iff,and_assoc]

def fromNyat (d : Derived) :=
  initial d.q (d.affix == .nyat &&
    ["Iq","vand","vfN","SaMs","duh"].contains d.q.f.key)

def FromNyat (d : Derived) :=
  d.affix = .nyat ∧ (d.q.f.key = "Iq" ∨ d.q.f.key = "vand" ∨ d.q.f.key = "vfN" ∨
    d.q.f.key = "SaMs" ∨ d.q.f.key = "duh") ∧ Initial d.q

private def nyatForm (base key : String) : Derived :=
  {yatForm base key with affix := .nyat}

-- coverage: 6.1.214 | exactNyat | Give initial udātta to ṇyat derivatives of īḍ, vand, vṛṅ, śaṃs and duh.
-- reading: 6.1.214 | exactNyat | Kāśikā on two-marker ṇyat and Nyāsa distinguishing vṛṅ sambhaktau from vṛñ. | Source dhātu key, derivational affix, sounds of the derivative and proposed tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactNyat : RuleExact "6.1.214" fromNyat FromNyat := by
  refine ⟨?_,⟨nyatForm "vAr" "vfN",rfl⟩,⟨nyatForm "vAr" "vfY",rfl⟩⟩
  intro d
  simp [fromNyat,FromNyat,initial_iff,and_assoc]

theorem yatControls :
    fromYat (yatForm "kaRW" "kaRWa") = true ∧
    fromYat (yatForm "lalAw" "lalAwa") = false ∧
    fromYat (nyatForm "kAr" "kf") = false ∧
    fromNyat (nyatForm "kAr" "kf") = false ∧
    fromNyat (nyatForm "doh" "duh") = true := by decide

/-! ## Lexical alternatives

The source stem is in base, with any inflection in ending. For
indhāna the analysis determines which accent competes with initial
udātta. Veṇu used as the standard of comparison in a name is subject
to obligatory 204. -/

structure Choice where
  q : Ask
  formation : B133.IndhanaSuffix

def twoStems (c : Choice) :=
  let f := c.q.f
  if f.base == "veRu" then
    if f.name && f.meaning == .comparisonStandard then standard c.q
    else choose c.q true [0,1]
  else choose c.q (f.base == "inDAna") [0,match c.formation with
    | .canash => 2
    | .shanac => 1]

def TwoStems (c : Choice) :=
  (c.q.f.base = "veRu" ∧
    (Initial c.q ∨ (¬ (c.q.f.name = true ∧ c.q.f.meaning = .comparisonStandard) ∧
      Peak c.q 1))) ∨
  (c.q.f.base = "inDAna" ∧ (Initial c.q ∨
    (c.formation = .canash ∧ Peak c.q 2) ∨ (c.formation = .shanac ∧ Peak c.q 1)))

private def indhana (s : B133.IndhanaSuffix) (ts : B132.Pattern) : Choice :=
  ⟨⟨{base := "inDAna"},ts⟩,s⟩

-- coverage: 6.1.215 | exactTwoStems | Offer first or last accent on veṇu and first or derivation-specific alternative on indhāna.
-- reading: 6.1.215 | exactTwoStems | Kāśikā keeps compulsory 204 for a naming comparison with veṇu. The competing peak of indhāna is final for cānaś and medial for śānac. | Stem, semantics of naming, affix identity for indhāna and proposed tone pattern. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactTwoStems : RuleExact "6.1.215" twoStems TwoStems := by
  refine ⟨?_,⟨indhana .canash [.low,.low,.udatta],rfl⟩,
    ⟨indhana .shanac [.low,.low,.udatta],rfl⟩⟩
  intro c
  by_cases e : c.q.f.base = "veRu"
  · by_cases p : c.q.f.name = true ∧ c.q.f.meaning = .comparisonStandard
    · simp [twoStems,TwoStems,e,p.1,p.2,standard,initial_iff]
    · simp [twoStems,TwoStems,e,p,pair,Initial]
  · cases h : c.formation <;> simp [twoStems,TwoStems,e,h,pair,Initial]

def sixStems (q : Ask) :=
  choose q (["tyAga","rAga","hAsa","kuha","SvaWa","kraTa"].contains q.f.base) [0,1]

def SixStems (q : Ask) :=
  (q.f.base = "tyAga" ∨ q.f.base = "rAga" ∨ q.f.base = "hAsa" ∨
   q.f.base = "kuha" ∨ q.f.base = "SvaWa" ∨ q.f.base = "kraTa") ∧
  (Initial q ∨ Peak q 1)

-- coverage: 6.1.216 | exactSix | Give the six named stems the initial and final accent alternatives.
-- reading: 6.1.216 | exactSix | Kāśikā carries vibhāṣā from 215 for tyāga, rāga, hāsa, kuha, śvaṭha and kratha. | Effective lexical stem before inflection, following material and proposed tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSix : RuleExact "6.1.216" sixStems SixStems := by
  refine ⟨?_,⟨⟨{base := "SvaWa"},[.low,.udatta]⟩,rfl⟩,
    ⟨⟨{base := "tyAga"},[.low,.svarita]⟩,rfl⟩⟩
  intro q
  simp [sixStems,SixStems,pair,Initial]

theorem lexicalControls :
    twoStems (indhana .shanac [.low,.udatta,.low]) = true ∧
    twoStems (indhana .canash [.low,.udatta,.low]) = false ∧
    twoStems ⟨⟨{base := "veRu"},[.low,.udatta]⟩,.shanac⟩ = true ∧
    twoStems ⟨⟨{base := "veRu",name := true,meaning := .comparisonStandard},
      [.low,.udatta]⟩,.shanac⟩ = false ∧
    sixStems ⟨{base := "rAga"},[.udatta,.low]⟩ = true ∧
    sixStems ⟨{base := "rAga"},[.low,.udatta]⟩ = true := by decide

/-! ## The next to last vowel

Base includes the r-marked suffix or caṅ itself, ending any material
that follows that unit. This matters in cīkara-tām. Upottama requires
at least three vowels within the unit. The nonapplication branch
of 218 leaves caṅ's own accent. We evaluate this contribution before
independent accent of any augment and before sentence lowering. -/

def longEnough (f : Form) := decide (2 < (seats f.base).length)

theorem longEnough_iff (f : Form) :
    longEnough f = true ↔ 3 ≤ B132.nuclei f.base := by
  simp [longEnough,lengthSeats]
  omega

def rit (q : Ask) :=
  choose q (q.f.markers.contains 'r' && !q.f.elided && longEnough q.f)
    [(seats q.f.base).length - 2]

def Rit (q : Ask) :=
  'r' ∈ q.f.markers ∧ q.f.elided = false ∧ 3 ≤ B132.nuclei q.f.base ∧
    Peak q (B132.nuclei q.f.base - 2)

-- coverage: 6.1.217 | exactRit | Place udātta on the penultimate vowel of a domain ending in an r-marked affix with three or more vowels in the domain.
-- reading: 6.1.217 | exactRit | Kāśikā takes upottama relative to the whole ridanta, replacing the ordinary suffix accent. | Marker list, elision, sounds through the affix boundary, any following material and proposed tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactRit : RuleExact "6.1.217" rit Rit := by
  refine ⟨?_,⟨⟨{base := "karaRIya",markers := ['r']},[.low,.low,.udatta,.low]⟩,rfl⟩,
    ⟨⟨{base := "karaRIya",markers := ['r']},[.low,.low,.low,.udatta]⟩,rfl⟩⟩
  intro q
  simp [rit,Rit,one,longEnough_iff,lengthSeats,and_assoc]

structure Aorist where
  q : Ask
  vikarana : String

def alternating (a : Aorist) :=
  let n := (seats a.q.f.base).length
  choose a.q (a.vikarana == "caN" && !a.q.f.elided && longEnough a.q.f) [n-2,n-1]

def Alternating (a : Aorist) :=
  a.vikarana = "caN" ∧ a.q.f.elided = false ∧ 3 ≤ B132.nuclei a.q.f.base ∧
    (Peak a.q (B132.nuclei a.q.f.base - 2) ∨ Peak a.q (B132.nuclei a.q.f.base - 1))

-- coverage: 6.1.218 | exactCang | Offer udātta on the penultimate vowel or the caṅ vowel within a caṅ-ending domain of at least three vowels.
-- reading: 6.1.218 | exactCang | Kāśikā on the two accents in mā hi cīkaratām and the disyllabic exclusion dadhat. | Vikaraṇa identity, sounds through that overt affix, any ending beyond it and proposed tones before sentence accent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCang : RuleExact "6.1.218" alternating Alternating := by
  refine ⟨?_,⟨⟨⟨{base := "cIkara",ending := "tAm"},[.low,.udatta,.low,.low]⟩,"caN"⟩,rfl⟩,
    ⟨⟨⟨{base := "daDa",ending := "t"},[.udatta,.low]⟩,"caN"⟩,rfl⟩⟩
  intro a
  simp [alternating,Alternating,pair,longEnough_iff,lengthSeats,and_assoc]

theorem distinctCang (a : Aorist) (h : alternating a = true) :
    let n := B132.nuclei a.q.f.base
    B132.acute (n-2) (size a.q.f-(n-2)-1) ≠ B132.acute (n-1) (size a.q.f-(n-1)-1) := by
  have len := ((exactCang.iff_spec a).mp h).2.2.1
  apply B132.different_sites
  omega

/-! ## Feminine names

The left string ends immediately before matup for 219. For 220–221
it is the portion preceding the last vatī, with the remaining string
supplied explicitly for verification. The latter rules mention the
phonological ending. Inspect the form before opaque n loss but with
the v of vatī visible by express mention. For instance rājan + vatī
still has n, unlike ajira + vatī.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.220.htm
-/

inductive Gender where
  | feminine | masculine | neuter
  deriving DecidableEq

structure NameForm where
  q : Ask
  gender : Gender

def onName (x : NameForm) (c : Char) :=
  x.gender == .feminine && x.q.f.name && x.q.f.base.toList.getLast? == some c

def OnName (x : NameForm) (c : Char) :=
  x.gender = .feminine ∧ x.q.f.name = true ∧ ∃ xs, x.q.f.base.toList = xs ++ [c]

theorem onName_iff (x : NameForm) (c : Char) : onName x c = true ↔ OnName x c := by
  simp [onName,OnName,List.getLast?_eq_some_iff,and_assoc]

def beforeMat (x : NameForm) :=
  beforeSuffix x.q (onName x 'A' && x.q.f.suffix == .matup)

def BeforeMat (x : NameForm) :=
  OnName x 'A' ∧ x.q.f.suffix = .matup ∧ BeforeSuffix x.q

private def river (base : String) (out : B132.Pattern) : NameForm :=
  ⟨⟨{base,ending := "vatI",suffix := .matup,name := true},out⟩,.feminine⟩

-- coverage: 6.1.219 | exactLongA | Give udātta to the long ā directly preceding matup in a feminine name.
-- reading: 6.1.219 | exactLongA | Kāśikā includes a lengthened ā and excludes short a, other endings, non-names and other genders. | Gender, naming use, matup identity, realized left and right pieces and proposed tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactLongA : RuleExact "6.1.219" beforeMat BeforeMat := by
  refine ⟨?_,⟨river "SarA" [.low,.udatta,.low,.low],rfl⟩,
    ⟨river "druma" [.low,.udatta,.low,.low],rfl⟩⟩
  intro x
  simp [beforeMat,BeforeMat,before_iff,onName_iff,and_assoc]

def atVati (c : Char) (x : NameForm) :=
  ult x.q (onName x c && x.q.f.ending == "vatI")

def AtVati (c : Char) (x : NameForm) :=
  OnName x c ∧ x.q.f.ending = "vatI" ∧ Ult x.q

theorem vati_iff (c : Char) (x : NameForm) : atVati c x = true ↔ AtVati c x := by
  simp [atVati,AtVati,ult_iff,onName_iff,and_assoc]

-- coverage: 6.1.220 | exactAvati | Give final udātta to feminine names ending in short a plus vatī at the accent stage.
-- reading: 6.1.220 | exactAvati | Kāśikā and Nyāsa count vatva but do not see later n loss, excluding rājavatī from rājan. | Gender, naming use, sounds on either side of the vatī boundary before n loss and proposed pitch. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactAvati : RuleExact "6.1.220" (atVati 'a') (AtVati 'a') := by
  exact ⟨vati_iff _,⟨river "ajira" [.low,.low,.low,.low,.udatta],rfl⟩,
    ⟨river "rAjan" [.low,.low,.low,.udatta],rfl⟩⟩

-- coverage: 6.1.221 | exactIvati | Give final udātta to feminine names ending in īvatī.
-- reading: 6.1.221 | exactIvati | Pinned īvatyāḥ with the Kāśikā examples ahīvatī, kṛṣīvatī and munīvatī. Both feminine gender and name use continue. | Gender, naming use, actual pre-vatī sound and following string with proposed tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactIvati : RuleExact "6.1.221" (atVati 'I') (AtVati 'I') := by
  exact ⟨vati_iff _,⟨river "ahI" [.low,.low,.low,.udatta],rfl⟩,
    ⟨river "ahi" [.low,.low,.low,.udatta],rfl⟩⟩

theorem aLengthContrast :
    beforeMat (river "SarA" [.low,.udatta,.low,.low]) = true ∧
    atVati 'a' (river "SarA" [.low,.low,.low,.udatta]) = false ∧
    atVati 'a' (river "haMsa" [.low,.low,.low,.udatta]) = true ∧
    atVati 'I' (river "munI" [.low,.low,.low,.udatta]) = true := by decide

/-! ## Compounds, añc and the weak case endings

Compound class here records how the compound was licensed. Under
169 the disqualifying nitya is specifically the heading, not the
unavailability of a free paraphrase. The output in 223 is the
default prior to the more specific prescriptions of 6.2. Base holds
the whole compound at this stage and ending its external inflection.
The last-member field in 169 is its analyzed sound string, distinct
from the whole base used to count the pitch positions. -/

inductive Built where
  | simplex | nityaHeading | elsewhere
  deriving DecidableEq

structure Samasa where
  q : Ask
  construction : Built
  lastMember : String
  prior : B132.Pattern

def compound (x : Samasa) :=
  beforeSuffix x.q (x.construction != .simplex)

def Compound (x : Samasa) :=
  (x.construction = .nityaHeading ∨ x.construction = .elsewhere) ∧ BeforeSuffix x.q

private def nominal (base suffix : String) (out : B132.Pattern) : Samasa :=
  ⟨⟨{base,ending := suffix,caseNo := 3},out⟩,.elsewhere,"vAc",[.udatta]⟩

-- coverage: 6.1.223 | exactCompound | Place the default compound accent on the final vowel of the compound itself.
-- reading: 6.1.223 | exactCompound | Kāśikā replaces the separate accents of the constituents even with a consonant after the last vowel. This is the general assignment before 6.2. | Formation by compounding, sounds of the whole compound, external material and proposed tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCompound : RuleExact "6.1.223" compound Compound := by
  refine ⟨?_,⟨nominal "rAjapfzat" "A" [.low,.low,.low,.udatta,.low],rfl⟩,
    ⟨nominal "rAjapfzat" "A" [.low,.low,.low,.low,.udatta],rfl⟩⟩
  intro x
  cases h : x.construction <;> simp [compound,Compound,h,before_iff]

def obliqueChoice (x : Samasa) :=
  x.construction == .elsewhere && (seats x.lastMember).length == 1 &&
    x.prior == [B132.Tone.udatta] && oblique x.q.f.caseNo &&
    !(seats x.q.f.ending).isEmpty && (compound x || endingHigh x.q true)

def ObliqueChoice (x : Samasa) :=
  x.construction = .elsewhere ∧ B132.nuclei x.lastMember = 1 ∧
  x.prior = [.udatta] ∧ Oblique x.q.f.caseNo ∧ B132.nuclei x.q.f.ending ≠ 0 ∧
  (BeforeSuffix x.q ∨ Ult x.q)

private def speech (out : B132.Pattern) := nominal "paramavAc" "A" out

-- coverage: 6.1.169 | exactObliqueChoice | In cases three through seven after an acute monosyllabic last member, allow the ending or compound peak outside nitya scope.
-- reading: 6.1.169 | exactObliqueChoice | Kāśikā and Nyāsa distinguish the nitya heading from compounds without a paraphrase. Only the last member must have one vowel. | Compound origin, last member and its actual tone in the compound, case, complete sound strings and pitch proposal. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactObliqueChoice : RuleExact "6.1.169" obliqueChoice ObliqueChoice := by
  refine ⟨?_,⟨speech [.low,.low,.low,.low,.udatta],rfl⟩,
    ⟨{speech [.low,.low,.low,.low,.udatta] with construction := .nityaHeading},rfl⟩⟩
  intro x
  by_cases ne : B132.nuclei x.q.f.ending = 0 <;> cases h : x.construction <;>
    simp [obliqueChoice,ObliqueChoice,h,oblique_iff,exactCompound.iff_spec,Compound,
      ending_iff,EndingHigh,← lengthSeats] at ne ⊢ <;> simp_all [and_assoc]

theorem compoundChoices :
    obliqueChoice (speech [.low,.low,.low,.udatta,.low]) = true ∧
    obliqueChoice (speech [.low,.low,.low,.low,.udatta]) = true ∧
    obliqueChoice {speech [.low,.low,.low,.low,.udatta] with prior := [.low]} = false := by decide

/-- In these queries key identifies the analyzed final verbal root
even after deletion of the nasal and initial a. For 222 base is
everything before its residue. Ending starts with the residue and
includes the following material. For 170 base includes the whole
stem including that residue. -/
structure Anc where
  q : Ask
  residue : String

def reduced (x : Anc) :=
  beforeSuffix x.q (x.q.f.key == "aYc" && x.residue == "c" &&
    x.q.f.ending.toList.head? == some 'c' && !x.q.f.taddhita)

def Reduced (x : Anc) :=
  x.q.f.key = "aYc" ∧ x.residue = "c" ∧
  (∃ tail, x.q.f.ending.toList = 'c' :: tail) ∧ x.q.f.taddhita = false ∧ BeforeSuffix x.q

-- coverage: 6.1.222 | exactReduced | Give the preceding member final udātta before añc reduced to c, excluding a taddhita formation.
-- reading: 6.1.222 | exactReduced | Kāśikā with cāv ataddhita and Nyāsa on the override of the accent following loss of udātta. | Root identity and remainder, pre-c member, following material, taddhita history and proposed tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactReduced : RuleExact "6.1.222" reduced Reduced := by
  refine ⟨?_,⟨⟨⟨{base := "daDI",ending := "cA",key := "aYc"},[.low,.udatta,.low]⟩,"c"⟩,rfl⟩,
    ⟨⟨⟨{base := "dADI",ending := "ca",key := "aYc",taddhita := true},
      [.low,.udatta,.low]⟩,"c"⟩,rfl⟩⟩
  intro x
  cases h : x.q.f.ending.data <;> simp [reduced,Reduced,h,before_iff,and_assoc]

def weak (f : Form) := inflection f && !f.strong

def Weak (f : Form) := Sup f ∧ f.strong = false

theorem weak_iff (f : Form) : weak f = true ↔ Weak f := by
  simp [weak,Weak,inflection_iff]

def vedicAnc (q : Ask) :=
  endingHigh q (q.f.register != .ordinary && q.f.key == "aYc" && weak q.f)

def VedicAnc (q : Ask) :=
  q.f.register ≠ .ordinary ∧ q.f.key = "aYc" ∧ Weak q.f ∧ EndingHigh q

private def facing : Ask :=
  ⟨{base := "pratIc",ending := "as",key := "aYc",caseNo := 2,suffix := .shas,
    register := .mantra},[.low,.low,.udatta]⟩

-- coverage: 6.1.170 | exactVedicAnc | Give udātta to Vedic non-sarvanāmasthāna inflections after añc, including śas.
-- reading: 6.1.170 | exactVedicAnc | Kāśikā on dadhīcas and pratīcas. Take the weak ending after the verbal final member even against the preceding-vowel accent of 222. | Register, analyzed final root, stem, case ending, its strong designation and proposed pitch. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactVedicAnc : RuleExact "6.1.170" vedicAnc VedicAnc := by
  refine ⟨?_,⟨facing,rfl⟩,⟨{facing with f := {facing.f with register := .ordinary}},rfl⟩⟩
  intro q
  simp [vedicAnc,VedicAnc,ending_iff,weak_iff,and_assoc]

theorem ancContrast :
    let d : Ask := ⟨{base := "daDIc",ending := "as",key := "aYc",caseNo := 6,register := .mantra},[.low,.low,.udatta]⟩
    vedicAnc d = true ∧ vedicAnc {d with out := [.low,.udatta,.low]} = false ∧
    reduced ⟨⟨{d.f with base := "daDI",ending := "cas"},[.low,.udatta,.low]⟩,"c"⟩ = true := by decide

/-! ## Additional weak endings

The licensed padādi substitutions of 6.1.63 are separately tagged
so a homophone of pad does not pass. The range ends at niś. An ūṭh
substitution is classified by the sounds after it at the stage of
substitution. Exactly one such sound makes it upadhā. The input
stem accent is read before any later coalescence or consonant change.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.171.htm
-/

def finalHigh (prior : B132.Pattern) :=
  prior.getLast? == some B132.Tone.udatta

def FinalHigh (prior : B132.Pattern) :=
  ∃ ts, prior = ts ++ [B132.Tone.udatta]

theorem finalHigh_iff (p : B132.Pattern) : finalHigh p = true ↔ FinalHigh p := by
  simp [finalHigh,FinalHigh,List.getLast?_eq_some_iff]

inductive Source where
  | lexeme
  | substitution63
  | uth (following : List Char)

structure Listed where
  q : Ask
  source : Source
  prior : B132.Pattern

def namedBase (x : Listed) :=
  match x.source with
  | .lexeme => ["idam","ap","pum","rE","div"].contains x.q.f.key
  | .substitution63 => ["pad","dat","nas","mAs","hfd","niS"].contains x.q.f.key
  | .uth after => after.length == 1

def NamedBase (x : Listed) :=
  let k := x.q.f.key
  (x.source = .lexeme ∧ (k = "idam" ∨ k = "ap" ∨ k = "pum" ∨ k = "rE" ∨ k = "div")) ∨
  (x.source = .substitution63 ∧
    (k = "pad" ∨ k = "dat" ∨ k = "nas" ∨ k = "mAs" ∨ k = "hfd" ∨ k = "niS")) ∨
  ∃ c, x.source = .uth [c]

theorem namedBase_iff (x : Listed) : namedBase x = true ↔ NamedBase x := by
  cases h : x.source with
  | uth after =>
    cases after with
    | nil => simp [h,namedBase,NamedBase]
    | cons a as => cases as <;> simp [h,namedBase,NamedBase]
  | _ => simp [h,namedBase,NamedBase]

def additional (x : Listed) :=
  endingHigh x.q (weak x.q.f && finalHigh x.prior && namedBase x)

def Additional (x : Listed) :=
  Weak x.q.f ∧ FinalHigh x.prior ∧ NamedBase x ∧ EndingHigh x.q

private def weakBase (base key : String) (source : Source) : Listed :=
  ⟨⟨{base,key,caseNo := 3,ending := "A"},[.low,.udatta]⟩,source,[.udatta]⟩

-- coverage: 6.1.171 | exactAdditional | Accent weak case endings after the acute bases with penultimate ūṭh, idam, pad through niś, ap, pum, rai and div.
-- reading: 6.1.171 | exactAdditional | Kāśikā and Nyāsa restrict ūṭh to upadhā and padādi to the first six substitutes of 63. Prior final accent excludes anaphoric low idam. | Stem accent, source of substitution, lexical key, weak ending and complete proposal before the jhal prohibition. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactAdditional : RuleExact "6.1.171" additional Additional := by
  refine ⟨?_,⟨weakBase "pad" "pad" .substitution63,rfl⟩,
    ⟨weakBase "asn" "asan" .substitution63,rfl⟩⟩
  intro x
  simp [additional,Additional,ending_iff,weak_iff,finalHigh_iff,namedBase_iff,and_assoc]

theorem rangeOf171 :
    namedBase (weakBase "prazWOh" "vah" (.uth ['h'])) = true ∧
    namedBase (weakBase "akzadyuv" "div" (.uth [])) = false ∧
    additional (weakBase "niS" "niS" .substitution63) = true ∧
    additional (weakBase "pad" "pad" .lexeme) = false ∧
    additional {weakBase "A" "idam" .lexeme with prior := [.low]} = false := by decide

/-! ## Jhal prohibitions on earlier case accents

Only the inflectional tier is changed here. Its previously proposed
udātta disappears under prohibition. The accent of the untouched
base can then be selected separately. In 184 retention of the proposed
ending accent is also licensed. The jhal test uses the actual first
sound after removal of it markers. -/

structure Check where
  f : Form
  prior : B132.Pattern
  out : B132.Pattern

def jhalCase (x : Check) :=
  inflection x.f && onset x.f jhal &&
    x.prior.length == (seats x.f.ending).length && x.prior.contains .udatta

def JhalCase (x : Check) :=
  Sup x.f ∧ (∃ c tail, x.f.ending.toList = c :: tail ∧
    c ∈ "JBGQDjbgqdKPCWTcwtkpSzsh".toList) ∧
  x.prior.length = B132.nuclei x.f.ending ∧ B132.Tone.udatta ∈ x.prior

theorem jhalCase_iff (x : Check) : jhalCase x = true ↔ JhalCase x := by
  simp [jhalCase,JhalCase,inflection_iff,onset_iff,jhal,lengthSeats,and_assoc]

def clearAcute (t : B132.Tone) :=
  if t == .udatta then B132.Tone.low else t

def ClearedAux : B132.Pattern → B132.Pattern → Prop
  | [], [] => True
  | a :: p, b :: o =>
    ((a = .udatta ∧ b = .low) ∨ (a ≠ .udatta ∧ b = a)) ∧ ClearedAux p o
  | _, _ => False

def Cleared (x : Check) := ClearedAux x.prior x.out

theorem cleared_iff (x : Check) :
    x.out = x.prior.map clearAcute ↔ Cleared x := by
  unfold Cleared
  generalize x.prior = p
  generalize x.out = o
  induction p generalizing o with
  | nil => cases o <;> simp [ClearedAux]
  | cons a p ih => cases o <;> cases a <;> simp [clearAcute,ih,ClearedAux]

def divBlock (x : Check) :=
  x.f.key == "div" && jhalCase x && x.out == x.prior.map clearAcute

def DivBlock (x : Check) := x.f.key = "div" ∧ JhalCase x ∧ Cleared x

private def proposed (k base ending : String) (t : B132.Tone) : Check :=
  ⟨{base,key := k,ending,caseNo := 3},[.udatta],[t]⟩

-- coverage: 6.1.183 | exactDiv | Prohibit an earlier proposed udātta on a jhal-initial inflection after div.
-- reading: 6.1.183 | exactDiv | Kāśikā on blocking 168 or 171 in dyubhyām and dyubhis while leaving divā outside. | Underlying stem identity, actual case ending, prior inflectional tone proposal and resulting ending tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactDiv : RuleExact "6.1.183" divBlock DivBlock := by
  refine ⟨?_,⟨proposed "div" "dyu" "Bis" .low,rfl⟩,
    ⟨proposed "div" "div" "A" .low,rfl⟩⟩
  intro q
  simp [divBlock,DivBlock,jhalCase_iff,cleared_iff,and_assoc]

def nrOption (x : Check) :=
  x.f.key == "nf" && jhalCase x && [x.prior.map clearAcute,x.prior].contains x.out

def NrOption (x : Check) :=
  x.f.key = "nf" ∧ JhalCase x ∧ (Cleared x ∨ x.out = x.prior)

-- coverage: 6.1.184 | exactNr | Allow both suppression and retention of udātta on jhal-initial inflections of nṛ.
-- reading: 6.1.184 | exactNr | Kāśikā carries the jhal restriction and distinguishes nṛbhyām and nṛbhis from nrā and nre. | Stem identity, effective inflection, prior acute ending and proposed resulting ending tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactNr : RuleExact "6.1.184" nrOption NrOption := by
  refine ⟨?_,⟨proposed "nf" "nf" "ByAm" .low,rfl⟩,
    ⟨proposed "nf" "nr" "A" .low,rfl⟩⟩
  intro q
  simp [nrOption,NrOption,jhalCase_iff,cleared_iff,and_assoc]

theorem dyuControls :
    let d := proposed "div" "dyu" "Bis" .udatta
    additional ⟨⟨d.f,[.low,.udatta]⟩,.lexeme,[.udatta]⟩ = true ∧
    divBlock d = false ∧ divBlock {d with out := [.low]} = true ∧
    nrOption (proposed "nf" "nf" "Bis" .udatta) = true ∧
    nrOption (proposed "nf" "nf" "Bis" .low) = true := by decide

/-! ## Loss and transfer

For 161 keep the history of deleted vowels with the attachment
event at which each was lost. Event identities distinguish an
earlier luk from loss occasioned by the present item. The input
base is the surviving material. Ending denotes the triggering item,
whose first low seat is promoted, not necessarily its last one. -/

structure Loss where
  q : Ask
  now : Nat
  deletions : List (Nat × B132.Tone)

def transfer (x : Loss) :=
  let f := x.q.f
  choose x.q (x.deletions.contains (x.now,B132.Tone.udatta) &&
    f.priorEnding == B132.lows (seats f.ending).length) [(seats f.base).length]

def Transfer (x : Loss) :=
  (x.now,B132.Tone.udatta) ∈ x.deletions ∧
  x.q.f.priorEnding.length = B132.nuclei x.q.f.ending ∧
  (∀ t ∈ x.q.f.priorEnding, t = B132.Tone.low) ∧
  Peak x.q (B132.nuclei x.q.f.base)

private def daughter : Ask :=
  ⟨{base := "kumAr",ending := "I",priorEnding := [.low]},[.low,.low,.udatta]⟩

-- coverage: 6.1.161 | exactTransfer | Promote the first vowel of the low item at whose attachment an acute is lost.
-- reading: 6.1.161 | exactTransfer | Kāśikā specifies the initial vowel of the low trigger and contrasts an earlier independent luk. A deleted low vowel does not suffice. | Deletions indexed by their triggering events, surviving base, current item with its tone pattern and proposed word tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactTransfer : RuleExact "6.1.161" transfer Transfer := by
  refine ⟨?_,⟨⟨daughter,2,[(2,.udatta)]⟩,rfl⟩,
    ⟨⟨daughter,2,[(1,.udatta),(2,.low)]⟩,rfl⟩⟩
  intro x
  simp [transfer,Transfer,one,lengthSeats,B132.lows,List.eq_replicate_iff,and_assoc]

theorem noEmptyTransfer (x : Loss) (h : B132.nuclei x.q.f.ending = 0) :
    transfer x = false := by
  apply Bool.eq_false_iff.mpr
  simp [exactTransfer.iff_spec,Transfer,Peak,size,h]

/-! ## A nadī formative or vowel-initial weak case ending

The source analysis distinguishes a śatṛ stem without num from the
same participle retaining the nasal. Include the two stems added by
the commentary under 173. For the latter the effective keys are
bṛhat and mahat. The ending is either the nadī formative itself or
a case suffix. These are separate routes. -/

structure Participle where
  q : Ask
  satr : Bool
  num : Bool
  nadi : Bool
  prior : B132.Pattern

def feminineOrWeak (x : Participle) :=
  x.nadi || (weak x.q.f && onset x.q.f B131.isVowel)

def FeminineOrWeak (x : Participle) :=
  x.nadi = true ∨ (Weak x.q.f ∧
    ∃ v tail, x.q.f.ending.toList = v :: tail ∧ v ∈ "aAiIuUfFxXeEoO".toList)

theorem feminineOrWeak_iff (x : Participle) :
    feminineOrWeak x = true ↔ FeminineOrWeak x := by
  simp [feminineOrWeak,FeminineOrWeak,weak_iff,onset_iff,B131.isVowel]

def participial (x : Participle) :=
  endingHigh x.q (feminineOrWeak x && finalHigh x.prior &&
    ((x.satr && !x.num) || ["bfhat","mahat"].contains x.q.f.key))

def Participial (x : Participle) :=
  FeminineOrWeak x ∧ FinalHigh x.prior ∧
  ((x.satr = true ∧ x.num = false) ∨ x.q.f.key = "bfhat" ∨ x.q.f.key = "mahat") ∧
  EndingHigh x.q

private def striking : Participle :=
  ⟨⟨{base := "tudat",ending := "I"},[.low,.low,.udatta]⟩,
    true,false,true,[.low,.udatta]⟩

-- coverage: 6.1.173 | exactParticiple | Accent nadī or a vowel-initial weak inflection after acute-final śatṛ without num and after bṛhat or mahat.
-- reading: 6.1.173 | exactParticiple | Kāśikā with the two additions under this rule. Final stem pitch is taken after the relevant vowel contraction, excluding initial-accented dadat. | Stem and ending, source affix, num history, prior accent, nadī status or inflectional case and strength, proposed word tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactParticiple : RuleExact "6.1.173" participial Participial := by
  refine ⟨?_,⟨striking,rfl⟩,⟨{striking with num := true},rfl⟩⟩
  intro x
  simp [participial,Participial,ending_iff,feminineOrWeak_iff,finalHigh_iff,and_assoc]

theorem participleControls :
    let form := fun (s e : String) (key : String) =>
      {striking with q := ⟨{base := s,ending := e,key,caseNo := 3},[.low,.low,.udatta]⟩,nadi := false}
    participial (form "tudat" "A" "tud") = true ∧
    participial (form "tudad" "ByAm" "tud") = false ∧
    participial {form "mahat" "A" "mahat" with satr := false} = true ∧
    participial {form "dadat" "A" "dA" with prior := [.udatta,.low]} = false := by decide

end Panini.Certified.AccentRemainders
