import Panini.RuleExact
import Panini.Batch.B123
import Panini.Batch.B161

/-!
# Local changes and elisions in 2.4

Numbers and readings follow the project's sūtrapāṭha and the Kāśikā,
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/

A luk event operates on a single actual affix in a morphological
analysis. The output carries both the kind of event and the entire
remaining sequence of constituents. This is before any subsequent
changes of grade, accent or external junction. Lexical keys below
denote the specified dictionary entries, not arbitrary homophones.
The supplied derivation decides which affix has been introduced.
-/
namespace Panini.Certified.StemOptions

inductive Act where
  | luk | retain | replace (name : String)
  deriving DecidableEq, Repr

abbrev Outcome := Act × List String

structure Site where
  left : List String
  token : String
  tail : List String := []
  result : Outcome
  deriving Repr

def Site.realize (s : Site) (action : Act) : Outcome :=
  let visible := match action with
    | .luk => []
    | .retain => [s.token]
    | .replace name => [name]
  (action, s.left ++ visible ++ s.tail)

def Site.check (s : Site) (actions : List Act) :=
  (actions.map s.realize).contains s.result

def Removed (s : Site) : Prop :=
  s.result.1 = .luk ∧ s.result.2 = s.left ++ s.tail

def Retained (s : Site) : Prop :=
  s.result.1 = .retain ∧ s.result.2 = s.left ++ s.token :: s.tail

private theorem remove_ok (s : Site) : s.check [.luk] = true ↔ Removed s := by
  obtain ⟨xs,x,tail,act,body⟩ := s
  simp [Site.check,Site.realize,Removed,List.contains_iff_mem]

private theorem keep_ok (s : Site) : s.check [.retain] = true ↔ Retained s := by
  obtain ⟨xs,x,tail,act,body⟩ := s
  simp [Site.check,Site.realize,Retained,List.contains_iff_mem]

private theorem optional_ok (s : Site) :
    s.check [.luk,.retain] = true ↔ Removed s ∨ Retained s := by
  obtain ⟨xs,x,tail,act,body⟩ := s
  simp [Site.check,Site.realize,Removed,Retained,List.contains_iff_mem]

/-!
## The additional affix of a young descendant

The contextual analysis distinguishes a gotra, the affix by which it
was formed, and the live *following* suffix. The latter is the only
one deleted. The markers of the inner suffix are supplied by it analysis,
so the ñit test extends to the full class. Eastern descent in 60 does
not include Bharata, as specified in the Kāśikā on 66. The prohibition
in 61 addresses the immediately preceding rule alone.

The recited gaṇa keys use the spelling of the linked Kāśikā edition.
A lexical reference can supply a further member of the open pailādi
class, independently of the grammatical context. The gaṇasūtra on
tadrāja aṇ concerns the *inner* affix, as in āṅga followed by phiñ.
The supplementary proposal on non-Brahmin gotras reported ad 58 is
explained there through pailādi, not by relaxing the two endings in 58.
-/

inductive Origin where | eastern | bharata | other
  deriving DecidableEq, Repr

inductive Meaning where
  | young | gotra | immediateDescendant | student | other
  deriving DecidableEq, Repr

structure Young extends Site where
  meaning : Meaning
  stem : String
  isGotra : Bool
  inner : String
  markers : List String := []
  warrior : Bool := false
  seer : Bool := false
  tadraja : Bool := false
  origin : Origin := .other
  pailaReferences : List Nat := []
  deriving Repr

def youngSite (q : Young) := q.isGotra && q.meaning == .young

def lineage (q : Young) :=
  youngSite q && ["aṇ","iñ"].contains q.token &&
    (q.inner == "ṇya" || q.warrior || q.seer || q.markers.contains "ñ") &&
    q.check [.luk]

def Younger (q : Young) :=
  q.isGotra = true ∧ q.meaning = .young

def Lineage (q : Young) :=
  Younger q ∧ (q.token = "aṇ" ∨ q.token = "iñ") ∧
    (q.inner = "ṇya" ∨ q.warrior = true ∨ q.seer = true ∨ "ñ" ∈ q.markers) ∧
    Removed q.toSite

private theorem young_ok (q : Young) : youngSite q = true ↔ Younger q := by
  simp [youngSite,Younger]

private def kauravya : Young :=
  {left := ["kuru","ṇya"], token := "iñ", result := (.luk,["kuru","ṇya"]),
   meaning := .young, stem := "कौरव्य", isGotra := true, inner := "ṇya"}

-- coverage: 2.4.58 | exactLineage | Remove the youth suffix aṇ or iñ after a ṇya, kṣatriya, seer or ñit gotra, preserving the inner formation.
-- reading: 2.4.58 | exactLineage | Kāśikā four gotra classes and two outer affixes in the sūtra, before separate extensions. | Gotra identity and lineage, inner suffix and it markers, following suffix and meaning. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactLineage : RuleExact "2.4.58" lineage Lineage := by
  refine ⟨?_,⟨kauravya,rfl⟩,⟨{kauravya with meaning := .student},rfl⟩⟩
  intro q
  simp only [lineage,Lineage,Bool.and_eq_true,Bool.or_eq_true,young_ok,remove_ok,
    List.contains_iff_mem,beq_iff_eq,and_assoc,or_assoc]
  simp

def pailadi :=
  ["पैल","शालङ्कि","सात्यकि","सात्यकामि","दैवि","औदमज्जि","औदव्रजि","औदमेघि",
   "औदबुद्धि","दैवस्थानि","पैङ्गलायनि","राणायनि","रौहक्षिति","भौलिङ्गि","औद्गाहमानि","औज्जिहानि"]

def pailaRun (q : Young) :=
  youngSite q && (pailadi.contains q.stem || !q.pailaReferences.isEmpty ||
    (q.tadraja && q.inner == "aṇ")) && q.check [.luk]

def Paila (q : Young) :=
  Younger q ∧ (q.stem ∈ pailadi ∨ (∃ ref, ref ∈ q.pailaReferences) ∨
    (q.tadraja = true ∧ q.inner = "aṇ")) ∧ Removed q.toSite

private def paila : Young :=
  {left := ["pīlā","aṇ"], token := "phiñ", result := (.luk,["pīlā","aṇ"]),
   meaning := .young, stem := "पैल", isGotra := true, inner := "aṇ"}

-- coverage: 2.4.59 | exactPaila | Elide the outer youth affix after pailādi, including tadrāja aṇ formations, without restricting that outer suffix to aṇ or iñ.
-- reading: 2.4.59 | exactPaila | Kāśikā open gaṇa with its sixteen cited items and the included tadrāja provision. | Gotra and inner suffix provenance, lexical identity and references for open extensions, outer interpretation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactPaila : RuleExact "2.4.59" pailaRun Paila := by
  refine ⟨?_,⟨paila,rfl⟩,⟨{paila with meaning := .other},rfl⟩⟩
  intro q
  have h : (!q.pailaReferences.isEmpty) = true ↔ ∃ ref, ref ∈ q.pailaReferences := by
    cases q.pailaReferences <;> simp
  simp only [pailaRun,Paila,Bool.and_eq_true,Bool.or_eq_true,h,young_ok,
    List.contains_iff_mem,beq_iff_eq,remove_ok,and_assoc,or_assoc]

def taulvali :=
  ["तौल्वलि","धारणि","रावणि","पारणि","दैलीपि","दैवलि","दैवमित्रि","दैवयज्ञि",
   "प्रावाहणि","मान्धातकि","आनुहारति","श्वाफल्कि","आनुमति","आहिंसि","आसुरि","आयुधि",
   "नैमिषि","आसिबन्धकि","बैकि","आन्तरहाति","पौष्करसादि","वैरकि","वैलकि","वैहति",
   "वैकर्णि","कारेणुपालि","कामालि"]

def eastern (q : Young) :=
  youngSite q && q.inner == "iñ" && q.origin == .eastern

def easternRun (q : Young) :=
  eastern q && !taulvali.contains q.stem && q.check [.luk]
def taulvaliRun (q : Young) :=
  eastern q && taulvali.contains q.stem && q.check [.retain]

def Eastern (q : Young) :=
  Younger q ∧ q.inner = "iñ" ∧ q.origin = .eastern
def Prac (q : Young) :=
  Eastern q ∧ q.stem ∉ taulvali ∧ Removed q.toSite
def Taulvali (q : Young) :=
  Eastern q ∧ q.stem ∈ taulvali ∧ Retained q.toSite

private theorem eastern_ok (q : Young) : eastern q = true ↔ Eastern q := by
  simp [eastern,Eastern,young_ok,and_assoc]

private def pannagari : Young :=
  {left := ["pannāgāra","iñ"], token := "phak", result := (.luk,["pannāgāra","iñ"]),
   meaning := .young, stem := "पान्नागारि", isGotra := true, inner := "iñ", origin := .eastern}

-- coverage: 2.4.60 | exactEastern | Elide the youth suffix following eastern gotra iñ outside the taulvali prohibition.
-- reading: 2.4.60 | exactEastern | Kāśikā on 60, 61 and 66, mandatory for eastern lineages with Bharatas excluded. | Inner suffix and gotra, origin, lexical identity and outer affix with its meaning. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactEastern : RuleExact "2.4.60" easternRun Prac := by
  refine ⟨?_,⟨pannagari,rfl⟩,⟨{pannagari with origin := .bharata},rfl⟩⟩
  intro q
  simp only [easternRun,Prac,Bool.and_eq_true,eastern_ok,← Bool.not_eq_true,
    Bool.not_eq_true',List.contains_iff_mem,remove_ok,and_assoc]

-- coverage: 2.4.61 | exactTaulvali | Retain the actual outer youth suffix for the twenty-seven taulvali entries otherwise subject to 60.
-- reading: 2.4.61 | exactTaulvali | Kāśikā prohibition of the immediately preceding eastern iñ rule only. | Source derivation, eastern lineage, gotra name and meaning of the following suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactTaulvali : RuleExact "2.4.61" taulvaliRun Taulvali := by
  let q : Young :=
    {pannagari with stem := "तौल्वलि", left := ["tulvala","iñ"], result := (.retain,["tulvala","iñ","phak"])}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with result := (.luk,q.left)},rfl⟩⟩
  intro u
  simp only [taulvaliRun,Taulvali,Bool.and_eq_true,eastern_ok,List.contains_iff_mem,
    keep_ok,and_assoc]

/-!
## Plural referents

Two indices into the upstream referential analysis distinguish a
plurality introduced by the suffix from, for example, the many
possessors of one beloved Vāṅga. The affix can be tadrāja by either
4.1.174 or 5.3.119. In 63ff. the ordinary sense of gotra extends to
the immediate descendant. The spelling of the prospective suffix
belongs to its pronounced initial portion after it analysis.

On 4.1.89 see the Kāśikā at
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
The veto is specific to gotra loss. The number supplied is that at
the stage of application, with any prior interpretation of number
already settled. Supplementary provisions on changing number in youth
formations and on singular or dual genitive compounds are separate.
-/

open Panini.Batch.B123 (Text Phone V nuclei)
inductive Gender where | masc | fem | neut
  deriving Repr, DecidableEq

structure Plural extends Site where
  number : Nat
  counted : Nat
  suffixReferent : Nat
  gender : Gender
  deriving Repr

def several (q : Plural) :=
  decide (2 < q.number) && q.counted == q.suffixReferent && q.gender != .fem

def Several (q : Plural) :=
  3 ≤ q.number ∧ q.suffixReferent = q.counted ∧ (q.gender = .masc ∨ q.gender = .neut)

private theorem several_ok (q : Plural) : several q = true ↔ Several q := by
  have hg : (q.gender != .fem) = true ↔ q.gender = .masc ∨ q.gender = .neut := by
    cases q.gender <;> decide
  simp only [several,Several,Bool.and_eq_true,hg,beq_iff_eq,decide_eq_true_eq,and_assoc]
  rw [eq_comm (a := q.counted)]
  rfl

inductive Designation where | tadraja | other
  deriving Repr, DecidableEq

structure Royal extends Plural where
  labels : List Designation
  deriving Repr

def royalRun (q : Royal) :=
  q.labels.contains .tadraja && several q.toPlural && q.check [.luk]
def RoyalLoss (q : Royal) :=
  .tadraja ∈ q.labels ∧ Several q.toPlural ∧ Removed q.toSite

private def anga : Royal :=
  {left := ["aṅga"],token := "aṇ",result := (.luk,["aṅga"]),labels := [.tadraja],
   number := 7,counted := 3,suffixReferent := 3,gender := .masc}

-- coverage: 2.4.62 | exactRoyal | Delete a tadrāja suffix for its own nonfeminine plurality, excluding plural reference borne elsewhere.
-- reading: 2.4.62 | exactRoyal | Kāśikā including both sources of the technical designation and the tenaiva restriction. | Grammatical labels, indices of the counted and suffix referents, count, gender and constituents. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactRoyal : RuleExact "2.4.62" royalRun RoyalLoss := by
  refine ⟨?_,⟨anga,rfl⟩,⟨{anga with counted := 2},rfl⟩⟩
  intro q
  simp only [royalRun,RoyalLoss,Bool.and_eq_true,List.contains_iff_mem,several_ok,remove_ok,and_assoc]

inductive Section where | pragdivya | other
  deriving Repr, DecidableEq

inductive Coord where | alone | leftOf (mate : String) | rightOf (mate : String) | otherDvandva
  deriving Repr, DecidableEq

structure Family extends Plural where
  key : String
  meaning : Meaning
  origin : Origin := .other
  stem : Text := []
  prospect : Option (Section × Text) := none
  coord : Coord := .alone
  deriving Repr

def veto : Option (Section × Text) → Bool
  | some (.pragdivya, .vow _ :: _) => true
  | _ => false

def Veto (x : Option (Section × Text)) :=
  ∃ v ys, x = some (.pragdivya, .vow v :: ys)

private theorem veto_ok (x : Option (Section × Text)) : veto x = true ↔ Veto x := by
  rcases x with _|⟨s,_|⟨(_|_),_⟩⟩
  · simp [veto,Veto]
  all_goals cases s <;> simp [veto,Veto]

def familyRun (q : Family) :=
  several q.toPlural && [Meaning.gotra,.immediateDescendant].contains q.meaning && !veto q.prospect

def Gotra (q : Family) :=
  Several q.toPlural ∧ (q.meaning = .gotra ∨ q.meaning = .immediateDescendant) ∧ ¬ Veto q.prospect

private theorem family_ok (q : Family) : familyRun q = true ↔ Gotra q := by
  simp only [familyRun,Gotra,Bool.and_eq_true,List.contains_iff_mem,List.mem_cons,
    List.not_mem_nil,or_false,several_ok,Bool.not_eq_true',← Bool.not_eq_true,veto_ok,and_assoc]

/-!
The recitation of the Kāśikā at 63 gives groups of 5, 6, 4 and 12,
followed by Kharapa, two iñ bases, Bhalandana and four phañ bases.
The printed string kaṭukamanthaka in the fourth group represents
two entries. Compare the separate kaṭuka and manthaka in the
Gaṇapāṭha at https://sanskritvidya.com/library/ganapatha/11 .
This also accounts for the stated twelve. We use the Kāśikā lexical
spellings for the rest, e.g. Varmaka. The second mention of
Puṣkarasat explains the source of iñ and does not add a name.
-/

def yaskadi :=
  ["यस्क","लभ्य","दुह्य","अयःस्थूण","तृणकर्ण",
   "सदामत्त","कम्बलभार","बहिर्योग","कर्णाटक","पिण्डीजङ्घ","बकसक्थ",
   "बस्ति","कुद्रि","अजबस्ति","मित्रयु",
   "रक्षोमुख","जङ्घारथ","उत्कास","कटुक","मन्थक","पुष्करसत्","विषपुट","उपरिमेखल",
   "क्रोष्टुमान","क्रोष्टुपाद","क्रोष्टुमाय","शीर्षमाय",
   "खरप","पदक","वर्मक","भलन्दन","भडिल","भण्डिल","भडित","भण्डित"]

example : yaskadi.length = 35 := rfl

def yaskaRun (q : Family) :=
  familyRun q && yaskadi.contains q.key && q.check [.luk]

def YaskaLoss (q : Family) :=
  Gotra q ∧ q.key ∈ yaskadi ∧ Removed q.toSite

-- coverage: 2.4.63 | exactYaska | Delete the gotra affix after yaskādi in its own nonfeminine plurality, including immediate descent and excluding the student interpretation.
-- reading: 2.4.63 | exactYaska | Kāśikā laukika gotra and recited lexical groups with kaṭuka and manthaka separate, subject to 4.1.89. | Base, introduced suffix and sense, referent and number, gender, prospective suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactYaska : RuleExact "2.4.63" yaskaRun YaskaLoss := by
  let q : Family :=
    {left := ["yaska"],key := "यस्क",token := "aṇ",result := (.luk,["yaska"]),number := 4,
     counted := 1,suffixReferent := 1,gender := .masc,meaning := .immediateDescendant}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with meaning := .student},rfl⟩⟩
  intro u
  simp only [yaskaRun,YaskaLoss,Bool.and_eq_true,List.contains_iff_mem,
    family_ok,remove_ok,and_assoc]

def gopavana :=
  ["गोपवन","शिग्रु","बिन्दु","भाजन","अश्व","अवतान","श्यामाक","श्वापर्ण"]

def eitherRun (q : Family) :=
  familyRun q && (q.token == "yañ" || (q.token == "añ" && !gopavana.contains q.key)) &&
    q.check [.luk]

def EitherLoss (q : Family) :=
  Gotra q ∧ (q.token = "yañ" ∨ q.token = "añ") ∧
    (q.token = "añ" → q.key ∉ gopavana) ∧ Removed q.toSite

private def garga : Family :=
  {left := ["garga"],key := "गर्ग",token := "yañ",result := (.luk,["garga"]),number := 6,
   counted := 0,suffixReferent := 0,gender := .masc,meaning := .gotra}

-- coverage: 2.4.64 | exactEither | Remove gotra yañ or añ in its own nonfeminine plural, subject to 67 and the prospective vowel veto.
-- reading: 2.4.64 | exactEither | Kāśikā plural sūtra, before residual substitutions such as 70, excluding the separate singular and dual vārttika. | Family and suffix identities, referent and number analysis, gender, following suffix section and phonemes. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactEither : RuleExact "2.4.64" eitherRun EitherLoss := by
  refine ⟨?_,⟨garga,rfl⟩,⟨{garga with prospect := some (.pragdivya,[.vow .ii])},rfl⟩⟩
  intro q
  simp only [eitherRun,EitherLoss,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,family_ok,remove_ok,and_assoc]
  by_cases h : q.token = "añ"
  · simp [h]
  · simp [h]

def seers := ["अत्रि","भृगु","कुत्स","वसिष्ठ","गोतम","अङ्गिरस्"]

def seerRun (q : Family) := familyRun q && seers.contains q.key && q.check [.luk]
def SeerLoss (q : Family) :=
  Gotra q ∧ (q.key = "अत्रि" ∨ q.key = "भृगु" ∨ q.key = "कुत्स" ∨ q.key = "वसिष्ठ" ∨
    q.key = "गोतम" ∨ q.key = "अङ्गिरस्") ∧ Removed q.toSite

-- coverage: 2.4.65 | exactSeers | Remove the gotra suffix after precisely Atri, Bhṛgu, Kutsa, Vasiṣṭha, Gotama and Aṅgiras under the inherited plural conditions.
-- reading: 2.4.65 | exactSeers | Kāśikā including Atri with ḍhak and the other five with ṛṣi aṇ, subject to 4.1.89. | Already introduced gotra affix and base, plurality and bearer, gender, prospective suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactSeers : RuleExact "2.4.65" seerRun SeerLoss := by
  let q : Family := {garga with key := "अत्रि",left := ["atri"],token := "ḍhak",result := (.luk,["atri"])}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with gender := .fem},rfl⟩⟩
  intro u
  simp only [seerRun,SeerLoss,seers,Bool.and_eq_true,List.contains_iff_mem,
    family_ok,remove_ok,List.mem_cons,List.not_mem_nil,or_false,and_assoc]


def longRun (q : Family) :=
  familyRun q && q.token == "iñ" && q.origin != .other &&
    decide (2 < (nuclei q.stem).length) && q.check [.luk]

def LongLoss (q : Family) :=
  Gotra q ∧ q.token = "iñ" ∧ (q.origin = .eastern ∨ q.origin = .bharata) ∧
    (∃ x y z rest, nuclei q.stem = x :: y :: z :: rest) ∧ Removed q.toSite

private theorem many_ok (vs : List V) :
    2 < vs.length ↔ ∃ x y z rest, vs = x :: y :: z :: rest := by
  rcases vs with _|⟨x,_|⟨y,_|⟨z,zs⟩⟩⟩ <;> simp

-- coverage: 2.4.66 | exactLong | Remove gotra iñ after a base with at least three vowel nuclei for eastern and Bharata families under the plural conditions.
-- reading: 2.4.66 | exactLong | Kāśikā counts the underlying prātipadika and expressly includes Bharata, subject to 4.1.89. | Base phonemes, lineage, suffix, assigned referents and number, gender and prospective suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactLong : RuleExact "2.4.66" longRun LongLoss := by
  let q : Family := {garga with
    token := "iñ", left := ["arjuna"],key := "अर्जुन",origin := .bharata
    stem := [.vow .a,.con .r,.con .j,.vow .u,.con .n,.vow .a],result := (.luk,["arjuna"])}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with origin := .other},rfl⟩⟩
  intro u
  have h : (u.origin != .other) = true ↔ u.origin = .eastern ∨ u.origin = .bharata := by
    cases u.origin <;> decide
  simp only [longRun,LongLoss,Bool.and_eq_true,beq_iff_eq,h,decide_eq_true_eq,
    family_ok,many_ok,remove_ok,and_assoc]

def exceptionRun (q : Family) :=
  familyRun q && q.token == "añ" && gopavana.contains q.key && q.check [.retain]
def ExceptionHeld (q : Family) :=
  Gotra q ∧ q.token = "añ" ∧ q.key ∈ gopavana ∧ Retained q.toSite

private def gopa : Family :=
  {garga with key := "गोपवन",token := "añ",left := ["gopavana"],result := (.retain,["gopavana","añ"])}

-- coverage: 2.4.67 | exactGopa | Preserve the gotra añ otherwise removed by 64 for exactly the eight gopavanādi bases.
-- reading: 2.4.67 | exactGopa | Kāśikā bidādi subgroup through Śvāparṇa, explicitly excluding the spurious Harita continuation. | Lexical identity, affix and sense, number and bearer, gender, prospective suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactGopa : RuleExact "2.4.67" exceptionRun ExceptionHeld := by
  refine ⟨?_,⟨gopa,rfl⟩,⟨{gopa with result := (.luk,gopa.left)},rfl⟩⟩
  intro q
  simp only [exceptionRun,ExceptionHeld,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,
    family_ok,keep_ok,and_assoc]

/-!
The focus can be either member of a dvandva. The mate key identifies
its gotra base in the coordinate analysis. We use the actual pairings
of the puṣpā edition rather than the Cartesian product of two lists.
The three overlaps are mandatory in the specified pairs. Outside those
pairs 69 gives alternatives, also for the remaining members in dvandvas.
-/
def pairs :=
  [("तिक","कितव"),("वङ्खर","भण्डीरथ"),("उपक","लमक"),("पफक","नरक"),
   ("बकनख","श्वगुदपरिणद्ध"),("उब्ज","ककुभ"),("लङ्क","शान्तमुख"),("उरस","लङ्कट"),
   ("भ्रष्टक","कपिष्ठल"),("कृष्णाजिन","कृष्णसुन्दर"),("अग्निवेश","दासेरक")]

def paired (q : Family) :=
  match q.coord with
  | .leftOf y => pairs.contains (q.key,y)
  | .rightOf x => pairs.contains (x,q.key)
  | _ => false

def Paired (q : Family) :=
  ∃ x y, (x,y) ∈ pairs ∧
    ((q.key = x ∧ q.coord = .leftOf y) ∨ (q.key = y ∧ q.coord = .rightOf x))

private theorem paired_ok (q : Family) : paired q = true ↔ Paired q := by
  cases h : q.coord <;>
    simp [paired,Paired,h,List.contains_iff_mem,and_assoc]
  constructor
  · exact fun hm => ⟨_,_,hm,rfl,rfl⟩
  · rintro ⟨x,y,hm,rfl,rfl⟩
    exact hm

def pairRun (q : Family) := familyRun q && paired q && q.check [.luk]
def PairLoss (q : Family) := Gotra q ∧ Paired q ∧ Removed q.toSite

private def upaka : Family :=
  {garga with key := "उपक",token := "phak",left := ["upaka"],result := (.luk,["upaka"])}

-- coverage: 2.4.68 | exactPairs | Delete the focused gotra suffix on either side of one of eleven specified dvandvas under the inherited plural conditions.
-- reading: 2.4.68 | exactPairs | Kāśikā ordered pair readings, prior to the option of 69 and subject to 4.1.89. | Dvandva structure and both gotra keys, target suffix and sense, counted referent, number, gender, forthcoming suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactPairs : RuleExact "2.4.68" pairRun PairLoss := by
  refine ⟨?_,⟨{upaka with coord := .leftOf "लमक"},rfl⟩,⟨{upaka with coord := .leftOf "कितव"},rfl⟩⟩
  intro q
  simp only [pairRun,PairLoss,Bool.and_eq_true,family_ok,paired_ok,remove_ok,and_assoc]

def upakadi :=
  ["उपक","लमक","भ्रष्टक","कपिष्ठल","कृष्णाजिन","कृष्णसुन्दर","पण्डारक","अण्डारक",
   "गडुक","सुपर्यक","सुपिष्ठ","मयूरकर्ण","खारीजङ्घ","शलावल","पतञ्जल","कठेरणि","कुषीतक",
   "काशकृत्स्न","निदाघ","कलशीकण्ठ","दामकण्ठ","कृष्णपिङ्गल","कर्णक","पर्णक","जटिलक",
   "बधिरक","जन्तुक","अनुलोम","अर्धपिङ्गलक","प्रतिलोम","प्रतान","अनभिहित"]

def upakaRun (q : Family) :=
  familyRun q && upakadi.contains q.key && !paired q && q.check [.luk,.retain]

def OptionalLoss (q : Family) :=
  Gotra q ∧ q.key ∈ upakadi ∧ ¬Paired q ∧ (Removed q.toSite ∨ Retained q.toSite)

-- coverage: 2.4.69 | exactUpaka | License both deletion and retention of the gotra affix on upakādi outside the mandatory pairs under the plural conditions.
-- reading: 2.4.69 | exactUpaka | Kāśikā puṣpā edition list of six overlapping and twenty-six further names, including nonobligatory dvandvas, subject to 4.1.89. | Gotra keys, coordination, affix, referents, count, gender and prospective suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactUpaka : RuleExact "2.4.69" upakaRun OptionalLoss := by
  let keep : Family := {upaka with result := (.retain,["upaka","phak"])}
  refine ⟨?_,⟨keep,rfl⟩,⟨{keep with coord := .leftOf "लमक"},rfl⟩⟩
  intro q
  simp only [upakaRun,OptionalLoss,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    family_ok,paired_ok,List.contains_iff_mem,optional_ok,and_assoc]

example : upakaRun upaka = true := rfl


/-!
The special rule 70 consumes a **pair** consisting of the base and
its suffix. We use a focused pair site, so `left` now denotes the
material preceding the whole pair, `key` the base, and `token` the
suffix. The replacement is still technical. In particular kuṇḍinac
preserves the marker for final accent. A blocked luk also blocks the
dependent replacement. Compare the two student formations ad 70.
-/

def residue (q : Family) :=
  if q.key == "अगस्त्य" && q.token == "aṇ" then some "agasti"
  else if q.key == "कुण्डिनी" && q.token == "yañ" then some "kuṇḍinac"
  else none

def residueRun (q : Family) :=
  familyRun q && (residue q).any fun base =>
    q.result == (.luk, q.left ++ [base] ++ q.tail)

def Residue (q : Family) :=
  Gotra q ∧ q.result.1 = .luk ∧
    ((q.key = "अगस्त्य" ∧ q.token = "aṇ" ∧ q.result.2 = q.left ++ "agasti" :: q.tail) ∨
     (q.key = "कुण्डिनी" ∧ q.token = "yañ" ∧ q.result.2 = q.left ++ "kuṇḍinac" :: q.tail))

-- coverage: 2.4.70 | exactResidue | Delete aṇ or yañ in the respective plural gotra formations and replace their bases by agasti and kuṇḍinac respectively.
-- reading: 2.4.70 | exactResidue | Kāśikā joint loss and substitution, retaining the accent marker c and applying the veto of 4.1.89 to the whole step. | Underlying base and suffix, referent analysis, gender, following suffix, material on both sides of the pair. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactResidue : RuleExact "2.4.70" residueRun Residue := by
  let q : Family := {garga with key := "कुण्डिनी",left := [],result := (.luk,["kuṇḍinac"])}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with token := "aṇ"},rfl⟩⟩
  intro u
  simp only [residueRun,Residue,family_ok,Bool.and_eq_true,residue,beq_iff_eq]
  split
  · rename_i h
    simp [h.1,h.2,Prod.ext_iff]
  · rename_i h
    split
    · rename_i h'
      simp [h'.1,h'.2,Prod.ext_iff]
    · rename_i h'
      simp [← and_assoc,h,h']

/-! ## Vedic aorist

The target here is cli itself. It is important that an already
substituted sic cannot trigger the same event. The name keys refer to
verbal lexemes, so that hvṛ denotes the root of crooked movement, ṇaś
that of disappearance. The general long-ā condition is phonemic and
does not require membership in a list of roots. Mantra is read as
inclusive of the Veda on account of the Brāhmaṇa example with jan.
-/

inductive Usage where | ordinary | mantra | brahmana | otherVedic
  deriving Repr, DecidableEq

structure Aorist extends Site where
  usage : Usage
  root : String
  phones : Text
  deriving Repr

def roots :=
  ["ghas","hvṛ","ṇaś","vṛṅ","vṛñ","dah","vṛc","kṛ","gam","jan"]

def cliRun (q : Aorist) :=
  q.usage != .ordinary && q.token == "cli" &&
    (roots.contains q.root || q.phones.getLast? == some (.vow .aa)) && q.check [.luk]

def CliLoss (q : Aorist) :=
  (q.usage = .mantra ∨ q.usage = .brahmana ∨ q.usage = .otherVedic) ∧
    q.token = "cli" ∧ (q.root ∈ roots ∨ ∃ xs, q.phones = xs ++ [.vow .aa]) ∧ Removed q.toSite

private theorem final_ok (xs : Text) (p : Phone) :
    xs.getLast? = some p ↔ ∃ ys, xs = ys ++ [p] := List.getLast?_eq_some_iff

-- coverage: 2.4.80 | exactCli | Delete cli in Vedic aorists for the specified roots including both vṛ roots and every long ā final root.
-- reading: 2.4.80 | exactCli | Kāśikā mantra inclusive of Brāhmaṇa and Nyāsa on the express use of li to target cli itself. | Register, identified root with current phonemes, actual aorist formative and surrounding analysis. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.80.htm
theorem exactCli : RuleExact "2.4.80" cliRun CliLoss := by
  let q : Aorist :=
    {left := ["a","jan"],token := "cli",tail := ["ta"],result := (.luk,["a","jan","ta"]),
     usage := .brahmana,root := "jan",phones := [.con .j,.vow .a,.con .n]}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with token := "sic"},rfl⟩⟩
  intro u
  have h : (u.usage != .ordinary) = true ↔
      u.usage = .mantra ∨ u.usage = .brahmana ∨ u.usage = .otherVedic := by
    cases u.usage <;> decide
  simp only [cliRun,CliLoss,Bool.and_eq_true,h,beq_iff_eq,Bool.or_eq_true,
    List.contains_iff_mem,final_ok,remove_ok,and_assoc]


/-! ## Instrumental and locative adverbials

We operate on the sup slot of the avyayībhāva. Retention means
retention of that slot before the regular inflectional substitutions.
The Kāśikā incorporates three fixed locatives in its interpretation of
bahulam. They do not remove the instrumental option.
-/

open Panini.Batch.B161 (Case Count Sup source)

inductive Compound where
  | avyayibhava | tatpurusa | dvandva | bahuvrihi | other
  deriving Repr, DecidableEq

inductive Use where
  | prosperity | riverCompound | numeralPart | other
  deriving Repr, DecidableEq

structure Adverbial where
  kind : Compound
  use : Use
  spelling : Text
  slot : Case
  count : Count
  result : Sup
  deriving Repr

def options (q : Adverbial) : List Sup :=
  let old := source q.slot q.count
  match q.slot with
  | .ins => [.am,old]
  | .loc => if q.use == .other then [.am,old] else [.am]
  | _ => []

def adverbialRun (q : Adverbial) :=
  q.kind == .avyayibhava && q.spelling.getLast? == some (.vow .a) &&
    (options q).contains q.result

def AdverbialChoice (q : Adverbial) :=
  q.kind = .avyayibhava ∧ (∃ init, q.spelling = init ++ [.vow .a]) ∧
    (q.slot = .ins ∨ q.slot = .loc) ∧
    (q.result = .am ∨ (q.result = source q.slot q.count ∧
      (q.slot = .loc → q.use ≠ .prosperity ∧ q.use ≠ .riverCompound ∧ q.use ≠ .numeralPart)))

private def sumadra : Adverbial :=
  ⟨.avyayibhava,.prosperity,
   [.con .s,.vow .u,.con .m,.vow .a,.con .d,.con .r,.vow .a],.loc,.sg,.am⟩

-- coverage: 2.4.84 | exactAdverbial | Allow am or the existing sup in instrumental and locative of short a final avyayībhāva, requiring am in the three fixed locatives.
-- reading: 2.4.84 | exactAdverbial | Kāśikā bahulam with obligatory locative am for prosperity, river compounds and parts of numerals. | Compound classification and sense, phonemic stem and already assigned sup slot with number. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.84.htm
theorem exactAdverbial : RuleExact "2.4.84" adverbialRun AdverbialChoice := by
  refine ⟨?_,⟨sumadra,rfl⟩,⟨{sumadra with result := .ngi},rfl⟩⟩
  intro q
  simp only [adverbialRun,AdverbialChoice,Bool.and_eq_true,beq_iff_eq,final_ok,
    List.contains_iff_mem,and_assoc]
  cases h : q.slot <;> simp [options,h]
  cases ht : q.use <;> simp

example : adverbialRun {sumadra with slot := .ins,result := .TA} = true := rfl

/-! ## Verbal replacements

The chosen suffix has a technical name, a phonemic shape without
markers, and the markers supplied by analysis. For a root site, the
next suffix is recorded separately from the rest of the right context
and is reattached unchanged. A fixed lexical entry is identified
independently of its eventual spelling. Thus the food noun anna
does not enter the productive replacement under 36.
-/

inductive Division where | ardha | sarva | other
  deriving Repr, DecidableEq

inductive LexicalUse where | foodNoun | avoidance | other
  deriving Repr, DecidableEq

structure Verb where
  preverbs : List String := []
  root : String
  use : LexicalUse := .other
  following : String
  division : Division
  phones : Text
  markers : List String := []
  further : List String := []
  result : Outcome
  deriving Repr

def Verb.site (q : Verb) : Site :=
  ⟨q.preverbs,q.root,q.following :: q.further,q.result⟩

def Changed (q : Verb) (new : String) :=
  q.result.1 = .replace new ∧ q.result.2 = q.preverbs ++ new :: q.following :: q.further

private theorem change_ok (q : Verb) (new : String) :
    q.site.check [.replace new] = true ↔ Changed q new := by
  simp [Site.check,Site.realize,Verb.site,Changed,List.contains_iff_mem,Prod.ext_iff]

def jagdhRun (q : Verb) :=
  q.root == "ad" && q.division == .ardha &&
    (q.following == "lyap" || (q.phones.head? == some (.con .t) && q.markers.contains "k")) &&
    !(q.following == "kta" && q.use == .foodNoun) && q.site.check [.replace "jagdh"]

def Jagdh (q : Verb) :=
  q.root = "ad" ∧ q.division = .ardha ∧
    (q.following = "lyap" ∨ ((∃ ys, q.phones = .con .t :: ys) ∧ "k" ∈ q.markers)) ∧
    (q.following = "kta" → q.use ≠ .foodNoun) ∧ Changed q "jagdh"

-- coverage: 2.4.36 | exactJagdh | Replace ad by jagdh before ārdhadhātuka lyap or t initial kit, except the fixed food noun anna.
-- reading: 2.4.36 | exactJagdh | Kāśikā treats final i as pronunciation only, expressly includes lyap and excludes the nipātana of 4.4.85. | Root and lexical use, suffix name, division, initial phoneme and marker analysis. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.36.htm
theorem exactJagdh : RuleExact "2.4.36" jagdhRun Jagdh := by
  let q : Verb := {root := "ad",following := "kta",division := .ardha,phones := [.con .t,.vow .a],
                   markers := ["k"],result := (.replace "jagdh",["jagdh","kta"])}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with use := .foodNoun},rfl⟩⟩
  intro u
  simp only [jagdhRun,Jagdh,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,beq_iff_eq,List.contains_iff_mem,change_ok,and_assoc]
  cases u.phones <;> simp

def perfectRun (q : Verb) :=
  q.root == "cakṣiṅ" && q.division == .ardha && q.following == "liṭ" &&
    q.use != .avoidance && q.site.check [.replace "khyāñ",.retain]

def Perfect (q : Verb) :=
  q.root = "cakṣiṅ" ∧ q.division = .ardha ∧ q.following = "liṭ" ∧ q.use ≠ .avoidance ∧
    (Changed q "khyāñ" ∨ Retained q.site)

-- coverage: 2.4.55 | exactPerfect | Give cakṣiṅ both the marked replacement khyāñ and retention before ārdhadhātuka liṭ outside the avoidance sense.
-- reading: 2.4.55 | exactPerfect | Kāśikā pair of branches at 55 with the avoidance veto of 54, before further developments or supplementary readings of khyāñ. | Lexeme, meaning, liṭ identity and suffix division, proposed technical replacement and context. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.55.htm
theorem exactPerfect : RuleExact "2.4.55" perfectRun Perfect := by
  let q : Verb := {root := "cakṣiṅ",following := "liṭ",division := .ardha,phones := [],
                   result := (.retain,["cakṣiṅ","liṭ"])}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with use := .avoidance},rfl⟩⟩
  intro u
  simp [perfectRun,Perfect,Verb.site,Site.check,Site.realize,Changed,Retained,
    List.contains_iff_mem,Prod.ext_iff,and_assoc]

end Panini.Certified.StemOptions
