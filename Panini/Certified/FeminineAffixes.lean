import Panini.RuleExact
import Panini.IASTFinal
import Panini.Batch.B067

/-!
# Feminine stem formation in the middle of 4.1

Reading Jayāditya and Vāmana's Kāśikā, Puṣpā edition, on the individual
sūtras below. The anuvṛtti of striyām, prātipadikāt and anupasarjanāt
is tested at the boundary of the entire input. A subordinate final member
inside that stem can itself matter, notably for 4.1.54.

All decisions are local. An operation retains the input stem or explicitly
supplies its replacement and the affix to introduce. Ṅīp and ṅīṣ stay
distinct through the step even when their segments coincide. Marker loss,
vowel coalescence, independent accent rules and case inflection are later.
The inputs distinguish a compound's forms before and after joining.
A supplied first member belongs to the formation, never to a separate
word in the sentence. Strings are IAST citations, with accents separately
analyzed. Outside supplementary prescriptions are distinguished from
the numbered rule wherever relevant.
-/

namespace Panini.Certified.FeminineAffixes
open Panini.Batch

inductive Basis where
  | pratipadika | ngyap | other
  deriving DecidableEq

inductive Mark where
  | bare | tap | ngip | ngis | ung | cap | tiTaddhita | other (name : String)
  deriving DecidableEq, Repr

inductive Operation where
  | attach (base : String) (suffix : Mark)
  | join (first last : String) (suffix : Mark)
  | highAi (changed : String) (suffix : Mark)
  | augment (base segment : String) (blockNati : Bool) (suffix : Mark)
  | replaceAffix (source : String) (removed inserted : B067.Affix)
  deriving DecidableEq, Repr

inductive Link where
  | none | pregnant | livingHusband | throughMale | other
  deriving DecidableEq

inductive Ritual where
  | none | instrumental | participatesInFruit | byComparison
  deriving DecidableEq

inductive Lexicon where
  | gopalakadi | sukhadi | krodadi | gotraSubdivision
  deriving DecidableEq

inductive ClassUse where
  | individual | humanKind | otherKind
  deriving DecidableEq

inductive Accent where
  | high | low | other
  deriving DecidableEq

/-- The final member is cited before any reduction at the compound
boundary. Its identity, like the identity of a suffix already present,
is a fact about the derivation. A missing first member is encoded as
the empty string. Lengths and clusters count Sanskrit sounds, not bytes. -/
structure Stem where
  word : String
  basis : Basis := .pratipadika
  feminine : Bool := true
  dependent : Bool := false
  vedic : Bool := false
  name : Bool := false
  first : String := ""
  last : String := ""
  innerFinals : List String := []
  finalAccent : Accent := .other
  penultCluster : Bool := false
  lastVowels : Nat := 0
  classes : List Lexicon := []
  jas : Bool := false
  link : Link := .none
  ritual : Ritual := .none
  colour : Bool := false
  quality : Bool := false
  weapon : Bool := false
  river : Bool := false
  animalPart : Bool := false
  krt : Bool := false
  ktin : Bool := false
  prior : Mark := .bare
  maleTitle : Bool := false
  deity : Bool := false
  meaning : String := ""
  instrumentFirst : Bool := false
  kta : Bool := false
  slight : Bool := false
  bahuvrihi : Bool := false
  firstPart : Bool := false
  timeFirst : Bool := false
  directionFirst : Bool := false
  lastPart : Bool := false
  dependentLast : Bool := false
  nvi : Bool := false
  kind : ClassUse := .individual
  comparison : Bool := false
  ending : Option B067.Affix := none
  eastern : Bool := false
  original : String := ""
  descent : B067.Relation := .unrelated
  sage : Bool := false
  scan : List B067.Nucleus := []

structure Query where
  s : Stem
  proposed : Operation

def active (s : Stem) : Bool :=
  !s.dependent && s.feminine && s.basis == .pratipadika

def Principal (s : Stem) : Prop :=
  s.dependent = false ∧ s.feminine ∧ s.basis = .pratipadika

theorem active_iff (s : Stem) : active s ↔ Principal s := by
  simp [active, Principal, and_assoc]

abbrev Menu := Stem → List Operation
def check (offer : Menu) (q : Query) : Bool :=
  active q.s && (offer q.s).contains q.proposed

def whenTrue (test : Stem → Bool) (plans : Menu) : Menu :=
  fun s => if test s then plans s else []

def add (marks : List Mark) : Menu :=
  fun s => marks.map (.attach s.word ·)

def Appends (q : Query) (m : Mark) : Prop := q.proposed = .attach q.s.word m

theorem check_iff (r : Menu) (q : Query) :
    check r q ↔ Principal q.s ∧ q.proposed ∈ r q.s := by
  simp [check, active_iff]

theorem when_iff (p : Stem → Bool) (r : Menu) (s : Stem) (o : Operation) :
    o ∈ whenTrue p r s ↔ p s ∧ o ∈ r s := by
  by_cases h : p s <;> simp [whenTrue,h]

theorem add_iff (marks : List Mark) (q : Query) :
    q.proposed ∈ add marks q.s ↔ ∃ m ∈ marks, Appends q m := by
  simp [add,Appends,eq_comm]

/-- Read final ai and au as single vowels within an unbroken lexical key. -/
def ends (s : Stem) (c : Char) : Bool := IASTFinal.matchesEnd s.word c
def Ends (s : Stem) (c : Char) : Prop := IASTFinal.Ending s.word c

theorem ends_iff (s : Stem) (c : Char) : ends s c ↔ Ends s c :=
  IASTFinal.exact s.word c

private def ask (s : Stem) (m : Mark) : Query := ⟨s,.attach s.word m⟩

/-! ## The final n and the wives' forms -/

def night := whenTrue
  (fun s => !s.jas && (s.name || s.vedic) && s.word == "rātri") (add [.ngip])
def nightSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.jas = false ∧ (q.s.name ∨ q.s.vedic) ∧
  q.s.word = "rātri" ∧ Appends q .ngip

-- coverage: 4.1.31 | exactNight | Offer ṅīp for rātri in a name or in Vedic use outside the jas environment.
-- reading: 4.1.31 | exactNight | Kāśikā on the sūtra's ajasau, before the proposed extension to ajasādi and the separate bahvādi rule | Prospective case ending, register, naming and principal stem | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactNight : RuleExact "4.1.31" (check night) nightSpec := by
  constructor
  · intro q; simp [night,nightSpec,check_iff,when_iff,add_iff,and_assoc]
  · exact ⟨ask {word := "rātri", vedic := true} .ngip, rfl⟩
  · exact ⟨ask {word := "rātri", vedic := true, jas := true} .ngip, rfl⟩

/-- The nipātana supplies matup for antar or its v realization for
pati. This special pair is formed from the inputs prior to matup. -/
def possessive := whenTrue
  (fun s => (s.link == .pregnant && s.word == "antar") ||
            (s.link == .livingHusband && s.word == "pati"))
  (fun s => let vat := s.word ++ "vat"
            .attach (vat ++ "n") .ngip :: (if s.vedic then [.attach vat .ngip] else []))

def possessiveSpec (q : Query) : Prop :=
  Principal q.s ∧ ((q.s.link = .pregnant ∧ q.s.word = "antar") ∨
    (q.s.link = .livingHusband ∧ q.s.word = "pati")) ∧
  (q.proposed = .attach (q.s.word ++ "vatn") .ngip ∨
   (q.s.vedic ∧ q.proposed = .attach (q.s.word ++ "vat") .ngip))

-- coverage: 4.1.32 | exactPossessive | Supply vat and final nuk before ṅīp for pregnancy and a living husband, with a second Vedic outcome without nuk.
-- reading: 4.1.32 | exactPossessive | Kāśikā including its verse on matup, vatva and Vedic variation | Source word before the possessive suffix, possession sense and register | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactPossessive : RuleExact "4.1.32" (check possessive) possessiveSpec := by
  constructor
  · intro q; cases h : q.s.vedic <;>
      simp [possessive,possessiveSpec,check_iff,when_iff,h,String.append_assoc]
  · exact ⟨⟨{word := "antar",link := .pregnant},.attach "antarvatn" .ngip⟩, rfl⟩
  · exact ⟨⟨{word := "pati",link := .livingHusband},.attach "pativat" .ngip⟩, rfl⟩

def sacrifice := whenTrue
  (fun s => s.word == "pati" && s.ritual != .none)
  (fun s => [.attach (s.word.dropRight 1 ++ "n") .ngip])

def sacrificeSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.word = "pati" ∧
    (q.s.ritual = .instrumental ∨ q.s.ritual = .participatesInFruit ∨
     q.s.ritual = .byComparison) ∧ q.proposed = .attach "patn" .ngip

-- coverage: 4.1.33 | exactSacrifice | Change final i of pati to n and introduce ṅīp in the sacrificial connection.
-- reading: 4.1.33 | exactSacrifice | Kāśikā on participation as means or beneficiary and its upamāna extension | Pati as the input stem and the construed connection with sacrifice | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactSacrifice : RuleExact "4.1.33" (check sacrifice) sacrificeSpec := by
  constructor
  · intro q
    by_cases w : q.s.word = "pati"
    · cases h : q.s.ritual <;> simp [sacrifice,sacrificeSpec,check_iff,when_iff,w,h]
      all_goals intros; rfl
    · simp [sacrifice,sacrificeSpec,check_iff,when_iff,w]
  · exact ⟨⟨{word := "pati",ritual := .participatesInFruit},.attach "patn" .ngip⟩,rfl⟩
  · exact ⟨⟨{word := "pati"},.attach "patn" .ngip⟩,rfl⟩

def withPati (s : Stem) := s.last == "pati" && s.first != ""
def compulsory (s : Stem) :=
  ["samāna","eka","vīra","piṇḍa","bhrātṛ","putra"].contains s.first ||
  (s.vedic && s.first == "dāsa")

def Special (s : Stem) : Prop :=
  (s.first = "samāna" ∨ s.first = "eka" ∨ s.first = "vīra" ∨ s.first = "piṇḍa" ∨
  s.first = "bhrātṛ" ∨ s.first = "putra") ∨ (s.vedic ∧ s.first = "dāsa")

theorem compulsory_iff (s : Stem) : compulsory s ↔ Special s := by
  simp [compulsory,Special]

def paired := whenTrue (fun s => withPati s && s.ritual == .none && !compulsory s)
  (fun s => [.join s.first (s.last.dropRight 1 ++ "n") .ngip, .attach s.word .bare])
def pairedSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.last = "pati" ∧ q.s.first ≠ "" ∧ q.s.ritual = .none ∧
  ¬ Special q.s ∧ (q.proposed = .join q.s.first "patn" .ngip ∨ Appends q .bare)

-- coverage: 4.1.34 | exactPaired | Allow patn plus ṅīp or unchanged pati after an integral first member outside ritual and compulsory cases.
-- reading: 4.1.34 | exactPaired | Kāśikā on aprāptavibhāṣā with 4.1.35 applied as override | Principal compound, internal constituents, register and ritual connection | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactPaired : RuleExact "4.1.34" (check paired) pairedSpec := by
  constructor
  · intro q
    by_cases h : q.s.last = "pati"
    · simp [paired,pairedSpec,check_iff,when_iff,withPati,h,Appends,
        Bool.not_eq_true',← Bool.not_eq_true,compulsory_iff,and_assoc]
      intros; rfl
    · simp [paired,pairedSpec,check_iff,when_iff,withPati,h]
  · exact ⟨ask {word := "vṛddhapati",first := "vṛddha",last := "pati"} .bare,rfl⟩
  · exact ⟨ask {word := "ekapati",first := "eka",last := "pati"} .bare,rfl⟩

def required := whenTrue (fun s => withPati s && compulsory s)
  (fun s => [.join (if s.first == "samāna" then "sa" else s.first)
              (s.last.dropRight 1 ++ "n") .ngip])
def requiredSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.last = "pati" ∧ q.s.first ≠ "" ∧ Special q.s ∧
  q.proposed = .join (if q.s.first = "samāna" then "sa" else q.s.first) "patn" .ngip

-- coverage: 4.1.35 | exactRequired | Force patn plus ṅīp with the six first members and Vedic dāsa, reducing samāna to sa.
-- reading: 4.1.35 | exactRequired | Kāśikā on the full sapatnyādi list including the special first-member reduction | Analyzed compound members before substitutions and register | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactRequired : RuleExact "4.1.35" (check required) requiredSpec := by
  constructor
  · intro q
    by_cases h : q.s.last = "pati" <;>
      simp [required,requiredSpec,check_iff,when_iff,withPati,h,compulsory_iff,and_assoc]
    intros; rfl
  · exact ⟨⟨{word := "samānapati",first := "samāna",last := "pati"},.join "sa" "patn" .ngip⟩,rfl⟩
  · exact ⟨⟨{word := "dāsapati",first := "dāsa",last := "pati"},.join "dāsa" "patn" .ngip⟩,rfl⟩

def femaleRelation (w : String) (s : Stem) := s.link == .throughMale && s.word == w

def putakratu := whenTrue (femaleRelation "pūtakratu")
  (fun s => [.attach (s.word.dropRight 1 ++ "ai") .ngip])
def putakratuSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.link = .throughMale ∧ q.s.word = "pūtakratu" ∧
  q.proposed = .attach "pūtakratai" .ngip

-- coverage: 4.1.36 | exactPutakratu | Replace final u of pūtakratu by ai and introduce ṅīp when the reference is through a male bearer.
-- reading: 4.1.36 | exactPutakratu | Kāśikā taking the three consecutive rules under puṃyoga, with no new high accent prescribed here | Principal stem and relationship, before ayādi | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactPutakratu : RuleExact "4.1.36" (check putakratu) putakratuSpec := by
  constructor
  · intro q
    by_cases w : q.s.word = "pūtakratu" <;>
      simp [putakratu,putakratuSpec,femaleRelation,check_iff,when_iff,w]
    intros; rfl
  · exact ⟨⟨{word := "pūtakratu",link := .throughMale},.attach "pūtakratai" .ngip⟩,rfl⟩
  · exact ⟨⟨{word := "pūtakratu"},.attach "pūtakratai" .ngip⟩,rfl⟩

def manu := whenTrue (femaleRelation "manu")
  (fun s => let a := s.word.dropRight 1
            [.highAi (a ++ "ai") .ngip, .attach (a ++ "au") .ngip, .attach s.word .bare])
def manuSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.link = .throughMale ∧ q.s.word = "manu" ∧
   (q.proposed = .highAi "manai" .ngip ∨ q.proposed = .attach "manau" .ngip ∨
    Appends q .bare)

-- coverage: 4.1.38 | exactManu | Produce all three choices for Manu's wife including the accented ai, plain au and unchanged form.
-- reading: 4.1.38 | exactManu | Kāśikā on vā making both substitutions optional, with ṅīp accompanying each substitution | Relationship to Manu, prior to the semivowel rules | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactManu : RuleExact "4.1.38" (check manu) manuSpec := by
  constructor
  · intro q
    by_cases w : q.s.word = "manu" <;>
      simp [manu,manuSpec,femaleRelation,check_iff,when_iff,w,Appends]
    intros; rfl
  · exact ⟨⟨{word := "manu",link := .throughMale},.highAi "manai" .ngip⟩,rfl⟩
  · exact ⟨⟨{word := "manu",link := .throughMale},.attach "manai" .ngip⟩,rfl⟩


/-! ## Colour, quality and the bahvādi options -/

def penult (s : Stem) (c : Char) := s.word.toList.dropLast.getLast? == some c

def BeforeFinal (s : Stem) (c : Char) : Prop := ∃ xs, s.word.toList.dropLast = xs ++ [c]

theorem penult_iff (s : Stem) (c : Char) : penult s c ↔ BeforeFinal s c := by
  simp [penult, BeforeFinal, List.getLast?_eq_some_iff]

def colour := whenTrue (fun s => s.colour && s.finalAccent == .low &&
    ends s 'a' && penult s 't' && !["asita","palita"].contains s.word)
  (fun s => [.attach (s.word.dropRight 2 ++ "na") .ngip, .attach s.word .tap])

def colourSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.colour ∧ q.s.finalAccent = .low ∧ Ends q.s 'a' ∧
    BeforeFinal q.s 't' ∧ q.s.word ≠ "asita" ∧ q.s.word ≠ "palita" ∧
    (q.proposed = .attach (q.s.word.dropRight 2 ++ "na") .ngip ∨ Appends q .tap)

-- coverage: 4.1.39 | exactColour | Couple optional t to n replacement with ṅīp for low-final ta colour stems, otherwise retaining ṭāp.
-- reading: 4.1.39 | exactColour | Kāśikā with the prohibition for asita and palita, apart from the distinct kna and piśaṅga supplements | Colour use, last-vowel pitch and spelling before deletion of a | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactColour : RuleExact "4.1.39" (check colour) colourSpec := by
  constructor
  · intro q
    simp [colour,colourSpec,check_iff,when_iff,Appends,ends_iff,penult_iff,
      ← Bool.not_eq_true,and_assoc]
  · exact ⟨⟨{word := "harita",colour := true,finalAccent := .low},.attach "harina" .ngip⟩,rfl⟩
  · exact ⟨⟨{word := "palita",colour := true,finalAccent := .low},.attach "palina" .ngip⟩,rfl⟩

/-- This is the optional ṅīṣ channel. The special prescription
of ṅīp for vasu is a distinct vārttika operation. -/
def qualityU := whenTrue (fun s => s.quality && ends s 'u' &&
  !s.penultCluster && !["kharu","vasu"].contains s.word) (add [.ngis,.bare])

def qualityUSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.quality ∧ Ends q.s 'u' ∧ q.s.penultCluster = false ∧
  q.s.word ≠ "kharu" ∧ q.s.word ≠ "vasu" ∧ (Appends q .ngis ∨ Appends q .bare)

-- coverage: 4.1.44 | exactQuality | Offer ṅīṣ or no feminine suffix on short u quality stems subject to the cluster and lexical exceptions.
-- reading: 4.1.44 | exactQuality | Kāśikā on guṇavacana with kharu, conjunct penults and vasu removed from the ordinary option | Quality semantics, Sanskrit cluster analysis and stem spelling | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactQuality : RuleExact "4.1.44" (check qualityU) qualityUSpec := by
  constructor
  · intro q
    simp [qualityU,qualityUSpec,check_iff,when_iff,add_iff,ends_iff,
      ← Bool.not_eq_true,and_assoc]
  · exact ⟨ask {word := "paṭu",quality := true} .ngis,rfl⟩
  · exact ⟨ask {word := "pāṇḍu",quality := true,penultCluster := true} .ngis,rfl⟩

/-- The unconditional citations of the Puṣpā gaṇa. We adopt
kṛdikārād aktinaḥ, not the alternative introduced by ity eke.
The two lexical sense tests and both productive entries are below.
The field prior is an independently proposed treatment of the stem,
for example ṭāp from 4.1.4 or the absence of a feminine suffix. The
optional step can keep that treatment without changing the stem. -/
def ordinaryBahu : List String :=
  ["bahu","paddhati","aṅkati","añcati","aṃhati","vaṃhati","śakaṭi","śāri",
   "vāri","gati","ahi","kapi","muni","yaṣṭi","caṇḍa","arāla","kamala",
   "kṛpāṇa","vikaṭa","viśāla","viśaṅkaṭa","bharuja","dhvaja","kalyāṇa",
   "udāra","purāṇa","ahan"]

def bahuMember (s : Stem) := ordinaryBahu.contains s.word ||
  (s.word == "śakti" && s.weapon) || (s.word == "candrabhāga" && s.river) ||
  (ends s 'i' && (s.animalPart || (s.krt && !s.ktin)))

def Bahvadi (s : Stem) : Prop :=
  s.word ∈ ordinaryBahu ∨ (s.word = "śakti" ∧ s.weapon) ∨
    (s.word = "candrabhāga" ∧ s.river) ∨ (Ends s 'i' ∧ s.animalPart) ∨
    (Ends s 'i' ∧ s.krt ∧ s.ktin = false)

theorem bahu_iff (s : Stem) : bahuMember s ↔ Bahvadi s := by
  simp [bahuMember,Bahvadi,ends_iff,and_or_left,or_assoc]

def bahu := whenTrue (fun s => !s.vedic && bahuMember s) (fun s => add [.ngis,s.prior] s)
def bahuSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.vedic = false ∧ Bahvadi q.s ∧
    (Appends q .ngis ∨ Appends q q.s.prior)

-- coverage: 4.1.45 | exactBahu | For ordinary bahvādi stems add ṅīṣ as an alternative to the independently available treatment.
-- reading: 4.1.45 | exactBahu | Puṣpā Kāśikā with all citations, weapon and river qualifiers, short i animal parts and short i kṛt other than ktin, after 4.1.46 | Lexical senses, derivational history, register and prior branch | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactBahu : RuleExact "4.1.45" (check bahu) bahuSpec := by
  constructor
  · intro q
    simp [bahu,bahuSpec,check_iff,when_iff,add_iff,bahu_iff,and_assoc]
  · exact ⟨ask {word := "kamala",prior := .tap} .tap,rfl⟩
  · exact ⟨ask {word := "śakti",weapon := false,krt := true,ktin := true} .ngis,rfl⟩

def vedicBahu := whenTrue (fun s => s.vedic && bahuMember s) (add [.ngis])
def vedicBahuSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.vedic ∧ Bahvadi q.s ∧ Appends q .ngis

-- coverage: 4.1.46 | exactVedicBahu | Select only ṅīṣ for Vedic bahvādi, suppressing the previous alternative.
-- reading: 4.1.46 | exactVedicBahu | Kāśikā carrying the same gaṇa including its productive entries into the obligatory rule | Same lexical and morphological analysis as 4.1.45 with register | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactVedicBahu : RuleExact "4.1.46" (check vedicBahu) vedicBahuSpec := by
  constructor
  · intro q
    simp [vedicBahu,vedicBahuSpec,check_iff,when_iff,add_iff,bahu_iff,and_assoc]
  · exact ⟨ask {word := "bahu",vedic := true} .ngis,rfl⟩
  · exact ⟨ask {word := "bahu",vedic := true} .bare,rfl⟩

def vedicBhu := whenTrue (fun s => s.vedic && ends s 'u' &&
  (s.word == "bhu" || s.last == "bhu" || s.innerFinals.contains "bhu")) (add [.ngis])

def vedicBhuSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.vedic ∧ Ends q.s 'u' ∧
    (q.s.word = "bhu" ∨ q.s.last = "bhu" ∨ "bhu" ∈ q.s.innerFinals) ∧ Appends q .ngis

-- coverage: 4.1.47 | exactVedicBhu | Extend obligatory Vedic ṅīṣ to stems ending in the bhu element with short u.
-- reading: 4.1.47 | exactVedicBhu | Kāśikā carrying the tapara restriction of utaḥ, excluding long ū in svayambhū | Register, actual final vowel and identity of the final formative including after a prefix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactVedicBhu : RuleExact "4.1.47" (check vedicBhu) vedicBhuSpec := by
  constructor
  · intro q
    simp [vedicBhu,vedicBhuSpec,check_iff,when_iff,add_iff,ends_iff,and_assoc,or_assoc]
  · exact ⟨ask {word := "vibhu",last := "bhu",vedic := true} .ngis,rfl⟩
  · exact ⟨ask {word := "svayambhū",last := "bhū",vedic := true} .ngis,rfl⟩

/-! ## Titles and the insertion of ānuk

A title is a prior designation for a man. The reason for the new use
of that designation is tested separately. The gopālakādi classification
denotes the contextual lexicon of pālaka endings in Bālamanoramā.
The short-a reading follows the inherited ataḥ, also discussed in Nyāsa
under 4.1.49.
-/

def title := whenTrue (fun s => ends s 'a' && s.maleTitle && s.link == .throughMale &&
  !s.classes.contains .gopalakadi && !(s.word == "sūrya" && s.deity)) (add [.ngis])
def titleSpec (q : Query) : Prop :=
  Principal q.s ∧ Ends q.s 'a' ∧ q.s.maleTitle ∧ q.s.link = .throughMale ∧
    .gopalakadi ∉ q.s.classes ∧ (q.s.word = "sūrya" → q.s.deity = false) ∧
    Appends q .ngis

-- coverage: 4.1.48 | exactTitle | Give ṅīṣ for a male designation applied through a man, barring gopālakādi and divine Sūryā.
-- reading: 4.1.48 | exactTitle | Kāśikā with its two exclusions and the short a carry, before the separate augment under 4.1.49 | Underlying designation, reason for its application, lexical class and deity status | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactTitle : RuleExact "4.1.48" (check title) titleSpec := by
  constructor
  · intro q
    by_cases h : q.s.word = "sūrya" <;>
      simp [title,titleSpec,check_iff,when_iff,add_iff,ends_iff,
      ← Bool.not_eq_true,and_assoc,h]
  · exact ⟨ask {word := "gaṇaka",maleTitle := true,link := .throughMale} .ngis,rfl⟩
  · exact ⟨ask {word := "prajāta",link := .throughMale} .ngis,rfl⟩

def augmented (s : Stem) :=
  (["indra","varuṇa","bhava","śarva","rudra","mṛḍa","mātula","ācārya"].contains s.word &&
     s.link == .throughMale) ||
  (["hima","araṇya"].contains s.word && s.meaning == "greatness") ||
  (s.word == "yava" && s.meaning == "fault") || (s.word == "yavana" && s.meaning == "script")

def AugmentDomain (s : Stem) : Prop :=
  ((s.word = "indra" ∨ s.word = "varuṇa" ∨ s.word = "bhava" ∨ s.word = "śarva" ∨
    s.word = "rudra" ∨ s.word = "mṛḍa" ∨ s.word = "mātula" ∨ s.word = "ācārya") ∧
      s.link = .throughMale) ∨
  ((s.word = "hima" ∨ s.word = "araṇya") ∧ s.meaning = "greatness") ∨
  (s.word = "yava" ∧ s.meaning = "fault") ∨ (s.word = "yavana" ∧ s.meaning = "script")

theorem augmented_iff (s : Stem) : augmented s ↔ AugmentDomain s := by
  simp [augmented,AugmentDomain,or_assoc]

def anuk := whenTrue augmented
  (fun s => .augment s.word "ān" (s.word == "ācārya") .ngis ::
    (if s.word == "mātula" then add [.ngis] s else []))

def anukSpec (q : Query) : Prop :=
  Principal q.s ∧ AugmentDomain q.s ∧
   (q.proposed = .augment q.s.word "ān" (decide (q.s.word = "ācārya")) .ngis ∨
    (q.s.word = "mātula" ∧ Appends q .ngis))

-- coverage: 4.1.49 | exactAnuk | Insert ānuk and give ṅīṣ under the twelve bases' own conditions, permitting plain ṅīṣ for mātula.
-- reading: 4.1.49 | exactAnuk | Kāśikā on the enumerated sūtra bases with semantic qualifiers, mātula variation and prevention of ṇatva for ācārya | Source, associated male or special sense, before coalescence and retroflexion, excluding additional vārttika bases | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactAnuk : RuleExact "4.1.49" (check anuk) anukSpec := by
  constructor
  · intro q
    have b : (q.s.word == "ācārya") = decide (q.s.word = "ācārya") := by
      apply Bool.eq_iff_iff.mpr; simp
    by_cases h : q.s.word = "mātula" <;>
      simp [anuk,anukSpec,check_iff,when_iff,augmented_iff,h,add_iff,Appends,
        b]
  · exact ⟨⟨{word := "ācārya",link := .throughMale},.augment "ācārya" "ān" true .ngis⟩,rfl⟩
  · exact ⟨⟨{word := "yavana",meaning := "people"},.augment "yavana" "ān" false .ngis⟩,rfl⟩

/-! ## Instrumental compounds -/
def instrumental (s : Stem) := s.first != "" && s.instrumentFirst && ends s 'a'
def Instrumental (s : Stem) : Prop := s.first ≠ "" ∧ s.instrumentFirst ∧ Ends s 'a'
theorem instrumental_iff (s : Stem) : instrumental s ↔ Instrumental s := by
  simp [instrumental,Instrumental,ends_iff,and_assoc]

def bought := whenTrue (fun s => instrumental s && s.last == "krīta") (add [.ngis])
def boughtSpec (q : Query) : Prop :=
  Principal q.s ∧ Instrumental q.s ∧ q.s.last = "krīta" ∧ Appends q .ngis

-- coverage: 4.1.50 | exactBought | Append ṅīṣ to a short a stem ending in krīta with an integral purchase instrument as first member.
-- reading: 4.1.50 | exactBought | Puṣpā Kāśikā on karaṇapūrva retaining ataḥ, excluding a preceding free instrumental and previously formed krītā | Compound members, semantic instrument and actual stem ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactBought : RuleExact "4.1.50" (check bought) boughtSpec := by
  constructor
  · intro q
    simp [bought,boughtSpec,check_iff,when_iff,add_iff,instrumental_iff,and_assoc]
  · exact ⟨ask {word := "vastrakrīta",first := "vastra",last := "krīta",instrumentFirst := true} .ngis,rfl⟩
  · exact ⟨ask {word := "dhanakrītā",first := "dhana",last := "krīta",instrumentFirst := true} .ngis,rfl⟩

def slight := whenTrue (fun s => instrumental s && s.kta && s.slight) (add [.ngis])
def slightSpec (q : Query) : Prop :=
  Principal q.s ∧ Instrumental q.s ∧ q.s.kta ∧ q.s.slight ∧ Appends q .ngis

-- coverage: 4.1.51 | exactSlight | Append ṅīṣ to the instrumental-first kta compound when the whole expresses a small amount.
-- reading: 4.1.51 | exactSlight | Kāśikā on alpa as a qualification of the whole expression, preserving karaṇapūrva | Compound analysis, terminal kta, actual ending and semantic scope of smallness | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactSlight : RuleExact "4.1.51" (check slight) slightSpec := by
  constructor
  · intro q
    simp [slight,slightSpec,check_iff,when_iff,add_iff,instrumental_iff,and_assoc]
  · exact ⟨ask {word := "sūpavilipta",first := "sūpa",instrumentFirst := true, kta := true,slight := true} .ngis,rfl⟩
  · exact ⟨ask {word := "candanānulipta",first := "candana",instrumentFirst := true, kta := true} .ngis,rfl⟩


/-! ## Bahuvrīhi and kta

The semantic test on pāṇigṛhīta follows Nyāsa and Bālamanoramā on
4.1.52. Wife here means a marriage made with the ritual hand-taking.
The class sukhādi is the lexical group in the accent analysis of
the first member under 6.2.170.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.52.htm
-/

def highKta (s : Stem) := s.bahuvrihi && s.kta && s.finalAccent == .high &&
  ends s 'a' && s.last != "jāta" && !["bahu","nañ","su"].contains s.first &&
  !s.timeFirst && !s.classes.contains .sukhadi &&
  (s.word != "pāṇigṛhīta" || s.meaning == "ritual wife")

def HighKta (s : Stem) : Prop :=
  s.bahuvrihi ∧ s.kta ∧ s.finalAccent = .high ∧ Ends s 'a' ∧
  s.last ≠ "jāta" ∧ s.first ≠ "bahu" ∧ s.first ≠ "nañ" ∧ s.first ≠ "su" ∧
  s.timeFirst = false ∧ .sukhadi ∉ s.classes ∧
  (s.word = "pāṇigṛhīta" → s.meaning = "ritual wife")

theorem highKta_iff (s : Stem) : highKta s ↔ HighKta s := by
  by_cases h : s.word = "pāṇigṛhīta" <;>
    simp [highKta,HighKta,h,ends_iff,← Bool.not_eq_true,and_assoc]

def highRequired := whenTrue (fun s => highKta s && s.firstPart) (add [.ngis])
def highRequiredSpec (q : Query) : Prop :=
  Principal q.s ∧ HighKta q.s ∧ q.s.firstPart ∧ Appends q .ngis

private def brokenThigh : Stem :=
  {word := "ūrubhinna",first := "ūru",last := "bhinna",bahuvrihi := true,
   firstPart := true,kta := true,finalAccent := .high}

-- coverage: 4.1.52 | exactHighKta | Require ṅīṣ on the final-high kta bahuvrīhi with body-part first member after the optional carve-out.
-- reading: 4.1.52 | exactHighKta | Kāśikā with jāta and first-member exclusions, the ritual wife distinction and the partition by 4.1.53 | Bahuvrīhi structure, kta, accent, time, body-part and sukhādi analyses, lexical sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactHighKta : RuleExact "4.1.52" (check highRequired) highRequiredSpec := by
  constructor
  · intro q
    simp [highRequired,highRequiredSpec,check_iff,when_iff,add_iff,highKta_iff,and_assoc]
  · exact ⟨ask brokenThigh .ngis,rfl⟩
  · exact ⟨ask {brokenThigh with word := "dantajāta",first := "danta",last := "jāta"} .ngis,rfl⟩

def highOptional := whenTrue (fun s => highKta s && !s.firstPart) (add [.ngis,.tap])
def highOptionalSpec (q : Query) : Prop :=
  Principal q.s ∧ HighKta q.s ∧ q.s.firstPart = false ∧
    (Appends q .ngis ∨ Appends q .tap)

-- coverage: 4.1.53 | exactOptionalKta | Allow ṅīṣ alongside ṭāp for the otherwise eligible final-high kta bahuvrīhi with non-body-part first member.
-- reading: 4.1.53 | exactOptionalKta | Kāśikā carrying 4.1.52 through the option, separate from supplementary bahulam outside bahuvrīhi | Same structural, accent and lexical analysis with first-member sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactOptionalKta : RuleExact "4.1.53" (check highOptional) highOptionalSpec := by
  constructor
  · intro q
    simp [highOptional,highOptionalSpec,check_iff,when_iff,add_iff,highKta_iff,and_assoc]
  · exact ⟨ask {word := "surāpīta",first := "surā",last := "pīta",bahuvrihi := true,kta := true,finalAccent := .high} .tap,rfl⟩
  · exact ⟨ask brokenThigh .tap,rfl⟩

/-! ## A subordinate body part as the final constituent

The numbered operations are evaluated by stage. The general grant of
4.1.54 does not by itself take account of the later prohibitions. A
listed member of 4.1.55 escapes the count and cluster constraints.
In 4.1.56 the count belongs to the last member, never to the whole.
The prohibitions delete the ṅīṣ option and retain the ordinary ṭāp.
4.1.60 then uses the surviving grant. The separate supplementary
extensions to aṅga, gātra, kaṇṭha, puccha etc. are outside this sequence.
Citations like nāsikā and jaṅghā are before constituent shortening,
while the short-a test uses the actual compound stem.
-/

def part (s : Stem) := ends s 'a' && s.lastPart && s.dependentLast
def Part (s : Stem) : Prop := Ends s 'a' ∧ s.lastPart ∧ s.dependentLast

def seven (s : Stem) :=
  ["nāsikā","udara","oṣṭha","jaṅghā","danta","karṇa","śṛṅga"].contains s.last
def Seven (s : Stem) : Prop :=
  s.last = "nāsikā" ∨ s.last = "udara" ∨ s.last = "oṣṭha" ∨
    s.last = "jaṅghā" ∨ s.last = "danta" ∨ s.last = "karṇa" ∨ s.last = "śṛṅga"

theorem part_iff (s : Stem) : part s ↔ Part s := by
  simp [part,Part,ends_iff,and_assoc]
theorem seven_iff (s : Stem) : seven s ↔ Seven s := by simp [seven,Seven]

def limbs := add [.ngis,.tap]
def LimbChoice (q : Query) : Prop := Appends q .ngis ∨ Appends q .tap

theorem limbs_iff (q : Query) : q.proposed ∈ limbs q.s ↔ LimbChoice q := by
  simp [limbs,LimbChoice,add_iff]

def limbGrant := whenTrue (fun s => part s && !s.penultCluster) limbs
def limbGrantSpec (q : Query) : Prop :=
  Principal q.s ∧ Part q.s ∧ q.s.penultCluster = false ∧ LimbChoice q

private def moonFace : Stem :=
  {word := "candramukha",first := "candra",last := "mukha",lastPart := true,
   dependentLast := true,lastVowels := 2}

-- coverage: 4.1.54 | exactLimb | Grant ṅīṣ or ṭāp on short a stems ending in a subordinate body part without a penultimate cluster.
-- reading: 4.1.54 | exactLimb | Kāśikā on the initial option before later exceptions, with no carry of compound kind, kta or final pitch | Body-part analysis per the cited svāṅga definition, internal subordination, ending and Sanskrit cluster analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactLimb : RuleExact "4.1.54" (check limbGrant) limbGrantSpec := by
  constructor
  · intro q
    simp [limbGrant,limbGrantSpec,check_iff,when_iff,limbs_iff,part_iff,and_assoc]
  · exact ⟨ask moonFace .ngis,rfl⟩
  · exact ⟨ask {moonFace with dependentLast := false} .ngis,rfl⟩

def sevenGrant := whenTrue (fun s => part s && seven s) limbs
def sevenGrantSpec (q : Query) : Prop :=
  Principal q.s ∧ Part q.s ∧ Seven q.s ∧ LimbChoice q

private def nose : Stem :=
  {moonFace with word := "tuṅganāsika",first := "tuṅga",last := "nāsikā",lastVowels := 3}

-- coverage: 4.1.55 | exactSeven | Restore both options for each of seven named svāṅga endings despite cluster or vowel count.
-- reading: 4.1.55 | exactSeven | Kāśikā keeping the terminal member subordinate and retaining the subsequent first-member prohibition | Pre-shortening last lexeme, actual stem and internal svāṅga analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactSeven : RuleExact "4.1.55" (check sevenGrant) sevenGrantSpec := by
  constructor
  · intro q
    simp [sevenGrant,sevenGrantSpec,check_iff,when_iff,limbs_iff,part_iff,seven_iff,and_assoc]
  · exact ⟨ask nose .ngis,rfl⟩
  · exact ⟨ask {nose with lastPart := false} .ngis,rfl⟩

def tooLong (s : Stem) := s.classes.contains .krodadi || decide (s.lastVowels > 2)
def ForbiddenLast (s : Stem) : Prop := .krodadi ∈ s.classes ∨ 3 ≤ s.lastVowels

theorem length_iff (s : Stem) : tooLong s ↔ ForbiddenLast s := by
  simp [tooLong,ForbiddenLast]
  rfl

def veto : Menu := fun s => (limbs s).filter (· != .attach s.word .ngis)

theorem veto_iff (q : Query) : q.proposed ∈ veto q.s ↔ Appends q .tap := by
  simp [veto,limbs,add,Appends]

def blockedLast := whenTrue
  (fun s => part s && !s.penultCluster && !seven s && tooLong s) veto
def blockedLastSpec (q : Query) : Prop :=
  Principal q.s ∧ Part q.s ∧ q.s.penultCluster = false ∧ ¬ Seven q.s ∧
    ForbiddenLast q.s ∧ Appends q .tap

private def hips : Stem :=
  {moonFace with word := "pṛthujaghana",first := "pṛthu",last := "jaghana",lastVowels := 3}

-- coverage: 4.1.56 | exactLongPart | Withdraw the regular body-part ṅīṣ and retain ṭāp for kroḍādi or a final member with at least three vowels.
-- reading: 4.1.56 | exactLongPart | Kāśikā blocking the 4.1.54 grant and preserving the special seven under 4.1.55 | Open kroḍādi ākṛtigaṇa membership of the final member, its vowel count and the compound analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactLongPart : RuleExact "4.1.56" (check blockedLast) blockedLastSpec := by
  constructor
  · intro q
    simp [blockedLast,blockedLastSpec,check_iff,when_iff,veto_iff,part_iff,
      ← Bool.not_eq_true,seven_iff,length_iff,and_assoc]
  · exact ⟨ask hips .tap,rfl⟩
  · exact ⟨ask nose .tap,rfl⟩


def admitted (s : Stem) := part s && (seven s || (!s.penultCluster && !tooLong s))
def Admitted (s : Stem) : Prop :=
  Part s ∧ (Seven s ∨ (s.penultCluster = false ∧ ¬ ForbiddenLast s))

theorem admitted_iff (s : Stem) : admitted s ↔ Admitted s := by
  simp [admitted,Admitted,part_iff,seven_iff,← Bool.not_eq_true,length_iff]

def forbidFirst (s : Stem) := ["saha","nañ","vidyamāna"].contains s.first
def ForbiddenFirst (s : Stem) : Prop :=
  s.first = "saha" ∨ s.first = "nañ" ∨ s.first = "vidyamāna"
theorem first_iff (s : Stem) : forbidFirst s ↔ ForbiddenFirst s := by
  simp [forbidFirst,ForbiddenFirst]

def blockedFirst := whenTrue (fun s => admitted s && forbidFirst s) veto
def blockedFirstSpec (q : Query) : Prop :=
  Principal q.s ∧ Admitted q.s ∧ ForbiddenFirst q.s ∧ Appends q .tap

-- coverage: 4.1.57 | exactForbiddenFirst | Remove ṅīṣ from either grant after saha, nañ or vidyamāna, even with a listed final member.
-- reading: 4.1.57 | exactForbiddenFirst | Kāśikā expressly including the 4.1.55 option in this prohibition | Underlying first member before loss or reduction and the same terminal analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactForbiddenFirst : RuleExact "4.1.57" (check blockedFirst) blockedFirstSpec := by
  constructor
  · intro q
    simp [blockedFirst,blockedFirstSpec,check_iff,when_iff,veto_iff,
      admitted_iff,first_iff,and_assoc]
  · exact ⟨ask {nose with word := "sanāsika",first := "saha"} .tap,rfl⟩
  · exact ⟨ask {nose with word := "anāsika",first := "nañ"} .ngis,rfl⟩

def forbidName (s : Stem) := s.name && ["nakha","mukha"].contains s.last
def ForbiddenName (s : Stem) : Prop := s.name ∧ (s.last = "nakha" ∨ s.last = "mukha")
theorem name_iff (s : Stem) : forbidName s ↔ ForbiddenName s := by
  simp [forbidName,ForbiddenName]

def blockedName := whenTrue (fun s => admitted s && forbidName s) veto
def blockedNameSpec (q : Query) : Prop :=
  Principal q.s ∧ Admitted q.s ∧ ForbiddenName q.s ∧ Appends q .tap

-- coverage: 4.1.58 | exactForbiddenName | Remove the body-part ṅīṣ for nakha and mukha as final members in names, leaving ṭāp.
-- reading: 4.1.58 | exactForbiddenName | Kāśikā applying the naming prohibition independently of the preceding first-member prohibition | Naming use and underlying member identity before retroflexion | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactForbiddenName : RuleExact "4.1.58" (check blockedName) blockedNameSpec := by
  constructor
  · intro q
    simp [blockedName,blockedNameSpec,check_iff,when_iff,veto_iff,
      admitted_iff,name_iff,and_assoc]
  · exact ⟨ask {moonFace with word := "gauramukha",first := "gaura",name := true} .tap,rfl⟩
  · exact ⟨ask moonFace .tap,rfl⟩

def tongue := whenTrue
  (fun s => s.vedic && s.name && s.word == "dīrghajihva") (add [.ngis])
def tongueSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.vedic ∧ q.s.name ∧ q.s.word = "dīrghajihva" ∧
    q.proposed = .attach "dīrghajihva" .ngis

private def longTongue : Stem :=
  {moonFace with word := "dīrghajihva",first := "dīrgha",last := "jihvā", penultCluster := true,vedic := true,name := true}

-- coverage: 4.1.59 | exactTongue | Require ṅīṣ in the Vedic name Dīrghajihvī despite its penultimate cluster.
-- reading: 4.1.59 | exactTongue | Kāśikā reading ca to continue saṃjñā, with nipātana making the suffix mandatory | Stem after shortening of jihvā, register and naming | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactTongue : RuleExact "4.1.59" (check tongue) tongueSpec := by
  constructor
  · intro q
    by_cases h : q.s.word = "dīrghajihva" <;>
      simp [tongue,tongueSpec,check_iff,when_iff,add_iff,Appends,h,and_assoc]
  · exact ⟨ask longTongue .ngis,rfl⟩
  · exact ⟨ask longTongue .tap,rfl⟩

def redirect : Menu := fun s => (limbs s).map fun o =>
  if o == .attach s.word .ngis then .attach s.word .ngip else o

theorem redirect_iff (q : Query) :
    q.proposed ∈ redirect q.s ↔ Appends q .ngip ∨ Appends q .tap := by
  simp [redirect,limbs,add,Appends]

def directional := whenTrue (fun s => s.directionFirst && admitted s &&
  !forbidFirst s && !forbidName s) redirect

def directionalSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.directionFirst ∧ Admitted q.s ∧ ¬ ForbiddenFirst q.s ∧
    ¬ ForbiddenName q.s ∧ (Appends q .ngip ∨ Appends q .tap)

-- coverage: 4.1.60 | exactDirection | Substitute ṅīp for permitted body-part ṅīṣ after a direction while keeping the ṭāp option.
-- reading: 4.1.60 | exactDirection | Kāśikā taking over the numbered grants and vetoes of 4.1.54 through 4.1.58, without reviving a blocked proposal | Direction sense of the first member and complete internal analysis used by the preceding rules | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactDirection : RuleExact "4.1.60" (check directional) directionalSpec := by
  constructor
  · intro q
    simp [directional,directionalSpec,check_iff,when_iff,redirect_iff,admitted_iff,
      ← Bool.not_eq_true,first_iff,name_iff,and_assoc]
  · exact ⟨ask {nose with word := "prāṅnāsika",first := "prāc",directionFirst := true} .ngip,rfl⟩
  · exact ⟨ask {hips with word := "prāgjaghana",first := "prāc",directionFirst := true} .ngip,rfl⟩

theorem prohibitionsPersist (q : Query)
    (h : check blockedLast q ∨ check blockedFirst q ∨ check blockedName q) :
    check directional (ask q.s .ngip) = false := by
  rw [← Bool.not_eq_true,exactDirection.iff_spec]
  intro h'
  obtain ⟨_,_,⟨_,ok⟩,hf,hn,_⟩ := h'
  change Seven q.s ∨ _ at ok
  rcases h with h | h | h
  · obtain ⟨_,_,_,notSeven,tooMany,_⟩ := (exactLongPart.iff_spec q).mp h
    exact (ok.resolve_left notSeven).2 tooMany
  · exact hf ((exactForbiddenFirst.iff_spec q).mp h).2.2.1
  · exact hn ((exactForbiddenName.iff_spec q).mp h).2.2.1

/-- Sanskrit Documents reads ṅīṣ eva, na ṅīp. This agrees with
the proposed forms and resolves the repeated ṅīṣ in the initial
sentence of the Puṣpā printing.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.61.htm -/
def carrier := whenTrue
  (fun s => s.nvi && (s.last == "vāh" || s.word == "vāh" || s.innerFinals.contains "vāh")) (add [.ngis])

def carrierSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.nvi ∧ (q.s.last = "vāh" ∨ q.s.word = "vāh" ∨ "vāh" ∈ q.s.innerFinals) ∧ Appends q .ngis

-- coverage: 4.1.61 | exactCarrier | Introduce ṅīṣ on a vāh-final stem with the ṇvi analysis, including upapada formations.
-- reading: 4.1.61 | exactCarrier | Kāśikā restoring ṅīṣ instead of carrying ṅīp from 4.1.60, confirmed by Bālamanoramā | Analyzed terminal derivative of vah before ūṭh and subsequent vowel changes | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.61.htm
theorem exactCarrier : RuleExact "4.1.61" (check carrier) carrierSpec := by
  constructor
  · intro q
    simp [carrier,carrierSpec,check_iff,when_iff,add_iff,and_assoc,or_assoc]
  · exact ⟨ask {word := "dityavāh",last := "vāh",nvi := true} .ngis,rfl⟩
  · exact ⟨ask {word := "dityavāh",last := "vāh",nvi := true} .ngip,rfl⟩


/-! ## Human kinds and the ūṅ prescriptions

The class analysis includes a lineage or a school in the traditional
jāti sense. The conditions on the ending operate after earlier
elisions. A compound's last field gives its immediate last member.
If that member is complex, innerFinals gives its further rightmost
constituents in order. This distinguishes bāhvanta in 4.1.67 from
ūru as uttarapada in 4.1.69, as illustrated by the counterexample
hastisvāmyūru in Nyāsa.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.69.htm
-/

def humanI := whenTrue
  (fun s => s.kind == .humanKind && ends s 'i') (add [.ngis])
def humanISpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.kind = .humanKind ∧ Ends q.s 'i' ∧ Appends q .ngis

-- coverage: 4.1.65 | exactHumanI | Prescribe ṅīṣ for short i human class names even with y immediately before i.
-- reading: 4.1.65 | exactHumanI | Kāśikā on the repetition of jāti, with the supplementary non-jāti iñ provision treated separately | Jāti status and humanity of the denotation, current spelling after any elision | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactHumanI : RuleExact "4.1.65" (check humanI) humanISpec := by
  constructor
  · intro q
    simp [humanI,humanISpec,check_iff,when_iff,add_iff,ends_iff,and_assoc]
  · exact ⟨ask {word := "audameyi",kind := .humanKind} .ngis,rfl⟩
  · exact ⟨ask {word := "tittiri",kind := .otherKind} .ngis,rfl⟩

def humanU := whenTrue
  (fun s => s.kind == .humanKind && ends s 'u' && !penult s 'y') (add [.ung])
def humanUSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.kind = .humanKind ∧ Ends q.s 'u' ∧ ¬ BeforeFinal q.s 'y' ∧
    Appends q .ung

-- coverage: 4.1.66 | exactHumanU | Introduce ūṅ for human class stems in short u, excluding y in the penultimate position.
-- reading: 4.1.66 | exactHumanU | Kāśikā reinstating the ayopadha condition unlike 4.1.65, independent of the inanimate vārttika extension | Human jāti analysis and current spelling including the penultimate sound | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactHumanU : RuleExact "4.1.66" (check humanU) humanUSpec := by
  constructor
  · intro q
    simp [humanU,humanUSpec,check_iff,when_iff,add_iff,ends_iff,
      ← Bool.not_eq_true,penult_iff,and_assoc]
  · exact ⟨ask {word := "kuru",kind := .humanKind} .ung,rfl⟩
  · exact ⟨ask {word := "adhvaryu",kind := .humanKind} .ung,rfl⟩

def arm := whenTrue
  (fun s => s.name && (s.word :: s.last :: s.innerFinals).contains "bāhu") (add [.ung])
def armSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.name ∧
    (q.s.word = "bāhu" ∨ q.s.last = "bāhu" ∨ "bāhu" ∈ q.s.innerFinals) ∧ Appends q .ung

-- coverage: 4.1.67 | exactArm | Apply ūṅ in naming use when bāhu is terminal, independently of the human class condition.
-- reading: 4.1.67 | exactArm | Kāśikā on bāhvanta, testing the terminal lexeme at any depth rather than mere letters | Analyzed right edge including embedded constituents and use as a name | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactArm : RuleExact "4.1.67" (check arm) armSpec := by
  constructor
  · intro q
    simp [arm,armSpec,check_iff,when_iff,add_iff,and_assoc,
      eq_comm (a := "bāhu")]
  · exact ⟨ask {word := "bhadrabāhu",last := "bāhu",name := true} .ung,rfl⟩
  · exact ⟨ask {word := "vṛttabāhu",last := "bāhu"} .ung,rfl⟩

def pangu := whenTrue (fun s => s.word == "paṅgu") (add [.ung])
def panguSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.word = "paṅgu" ∧ q.proposed = .attach "paṅgu" .ung

-- coverage: 4.1.68 | exactPangu | Introduce ūṅ on paṅgu without a naming restriction.
-- reading: 4.1.68 | exactPangu | Kāśikā on the independently cited base, separate from the supplementary śvaśura derivation | Principal feminine stem with lexical identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactPangu : RuleExact "4.1.68" (check pangu) panguSpec := by
  constructor
  · intro q
    by_cases h : q.s.word = "paṅgu" <;>
      simp [pangu,panguSpec,check_iff,when_iff,add_iff,h,Appends]
  · exact ⟨ask {word := "paṅgu"} .ung,rfl⟩
  · exact ⟨ask {word := "paṅgu",dependent := true} .ung,rfl⟩

def thigh := whenTrue
  (fun s => s.first != "" && s.last == "ūru" && s.comparison) (add [.ung])

def thighSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.first ≠ "" ∧ q.s.last = "ūru" ∧ q.s.comparison ∧ Appends q .ung

-- coverage: 4.1.69 | exactThigh | Apply ūṅ under comparison when the immediate final compound member is ūru itself.
-- reading: 4.1.69 | exactThigh | Kāśikā and Nyāsa distinguishing ūru as uttarapada from an embedded occurrence | Actual member boundaries before sandhi and the comparison expressed by the first member | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactThigh : RuleExact "4.1.69" (check thigh) thighSpec := by
  constructor
  · intro q
    simp [thigh,thighSpec,check_iff,when_iff,add_iff,and_assoc]
  · exact ⟨ask {word := "karabhoru",first := "karabha",last := "ūru",comparison := true} .ung,rfl⟩
  · exact ⟨ask {word := "hastisvāmyūru",first := "hastin",last := "svāmyūru",innerFinals := ["ūru"],comparison := true} .ung,rfl⟩

def namedThigh := whenTrue
  (fun s => s.last == "ūru" && ["saṃhita","śapha","lakṣaṇa","vāma"].contains s.first)
  (add [.ung])

def namedThighSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.last = "ūru" ∧
    (q.s.first = "saṃhita" ∨ q.s.first = "śapha" ∨ q.s.first = "lakṣaṇa" ∨
     q.s.first = "vāma") ∧ Appends q .ung

-- coverage: 4.1.70 | exactFourThighs | Extend ūṅ to ūru as last member with any of the four stated initial members without demanding comparison.
-- reading: 4.1.70 | exactFourThighs | Kāśikā on the four sūtra citations, leaving the supplementary sahita and saha extension separate | Underlying first and immediate final constituents | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactFourThighs : RuleExact "4.1.70" (check namedThigh) namedThighSpec := by
  constructor
  · intro q
    simp [namedThigh,namedThighSpec,check_iff,when_iff,add_iff,and_assoc]
  · exact ⟨ask {word := "vāmoru",first := "vāma",last := "ūru"} .ung,rfl⟩
  · exact ⟨ask {word := "vṛttoru",first := "vṛtta",last := "ūru"} .ung,rfl⟩

def pairU (s : Stem) := ["kadru","kamaṇḍalu"].contains s.word

def pairRite := whenTrue (fun s => s.vedic && pairU s) (add [.ung])
def pairRiteSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.vedic ∧ (q.s.word = "kadru" ∨ q.s.word = "kamaṇḍalu") ∧
    Appends q .ung

-- coverage: 4.1.71 | exactVedicPair | Select ūṅ after kadru or kamaṇḍalu in Vedic use without requiring a name.
-- reading: 4.1.71 | exactVedicPair | Kāśikā on both sūtra stems, apart from the four additional vārttika items | Vedic register and principal stem | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactVedicPair : RuleExact "4.1.71" (check pairRite) pairRiteSpec := by
  constructor
  · intro q
    simp [pairRite,pairU,pairRiteSpec,check_iff,when_iff,add_iff,and_assoc]
  · exact ⟨ask {word := "kamaṇḍalu",vedic := true} .ung,rfl⟩
  · exact ⟨ask {word := "kamaṇḍalu",name := true} .ung,rfl⟩

def pairName := whenTrue (fun s => !s.vedic && s.name && pairU s) (add [.ung])
def pairNameSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.vedic = false ∧ q.s.name ∧
    (q.s.word = "kadru" ∨ q.s.word = "kamaṇḍalu") ∧ Appends q .ung

-- coverage: 4.1.72 | exactNamedPair | Add the non-Vedic naming cases of ūṅ for kadru and kamaṇḍalu.
-- reading: 4.1.72 | exactNamedPair | Kāśikā interpreting the new contribution as acchando'rtham, with Vedic names already handled by 4.1.71 | Register, name status and principal stem | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactNamedPair : RuleExact "4.1.72" (check pairName) pairNameSpec := by
  constructor
  · intro q
    simp [pairName,pairU,pairNameSpec,check_iff,when_iff,add_iff,and_assoc]
  · exact ⟨ask {word := "kadru",name := true} .ung,rfl⟩
  · exact ⟨ask {word := "kadru"} .ung,rfl⟩

theorem pairCases (q : Query) :
    (check pairRite q ∨ check pairName q) ↔
    Principal q.s ∧ (q.s.vedic ∨ q.s.name) ∧
      (q.s.word = "kadru" ∨ q.s.word = "kamaṇḍalu") ∧ Appends q .ung := by
  cases h : q.s.vedic <;>
    simp [exactVedicPair.iff_spec,exactNamedPair.iff_spec,pairRiteSpec,pairNameSpec,h]


/-! ## Cāp and the taddhita boundary

Here ending identifies the terminal suffix before loss of the markers.
The terminal affix inventory in B067 includes all the distinguished
affixes here. Other and absent affixes can both use none, since neither
can match. In a lineage analysis original denotes the source of that
suffix, while word is the current derivative. A replacement carries
the unchanged source and replaces only the final affix.
-/

def cap := whenTrue
  (fun s => [some B067.Affix.nyyaNg,some .ShyaNg].contains s.ending) (add [.cap])
def capSpec (q : Query) : Prop :=
  Principal q.s ∧ (q.s.ending = some .nyyaNg ∨ q.s.ending = some .ShyaNg) ∧
    Appends q .cap

-- coverage: 4.1.74 | exactCap | Introduce cāp after either ñyaṅ or ṣyaṅ, distinguished from ordinary yañ.
-- reading: 4.1.74 | exactCap | Kāśikā on yaṅ as a generic citation, treating the special yañ after ṣ as a supplementary extension | Analyzed terminal suffix, independently of surface similarity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactCap : RuleExact "4.1.74" (check cap) capSpec := by
  constructor
  · intro q; simp [cap,capSpec,check_iff,when_iff,add_iff,and_assoc]
  · exact ⟨ask {word := "vārāhya",ending := some .ShyaNg} .cap,rfl⟩
  · exact ⟨ask {word := "gārgya",ending := some .yaNj} .cap,rfl⟩

def avatya := whenTrue
  (fun s => !s.eastern && s.word == "āvaṭya" && s.ending == some .yaNj) (add [.cap])
def avatyaSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.eastern = false ∧ q.s.word = "āvaṭya" ∧
    q.s.ending = some .yaNj ∧ q.proposed = .attach "āvaṭya" .cap

-- coverage: 4.1.75 | exactAvatya | Add cāp for āvaṭya with yañ outside the Eastern ṣpha prescription.
-- reading: 4.1.75 | exactAvatya | Kāśikā deriving āvaṭya from the gargādi item avaṭa and reserving ṣpha for the East | Derivative identity, actual suffix and school | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactAvatya : RuleExact "4.1.75" (check avatya) avatyaSpec := by
  constructor
  · intro q
    by_cases h : q.s.word = "āvaṭya" <;>
      simp [avatya,avatyaSpec,check_iff,when_iff,add_iff,h,Appends,and_assoc]
  · exact ⟨ask {word := "āvaṭya",ending := some .yaNj} .cap,rfl⟩
  · exact ⟨ask {word := "āvaṭya",ending := some .yaNj,eastern := true} .cap,rfl⟩

def youth := whenTrue (fun s => s.word == "yuvan") (add [.tiTaddhita])
def youthSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.word = "yuvan" ∧ q.proposed = .attach "yuvan" .tiTaddhita

-- coverage: 4.1.77 | exactYouth | Give yuvan the taddhita ti at the feminine boundary in place of ṅīp.
-- reading: 4.1.77 | exactYouth | Kāśikā after the heading of 4.1.76, marking the distinction from an ordinary feminine affix | Principal lexical base, before independent final n deletion | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactYouth : RuleExact "4.1.77" (check youth) youthSpec := by
  constructor
  · intro q
    by_cases h : q.s.word = "yuvan" <;>
      simp [youth,youthSpec,check_iff,when_iff,add_iff,h,Appends]
  · exact ⟨ask {word := "yuvan"} .tiTaddhita,rfl⟩
  · exact ⟨ask {word := "yuvan"} .ngip,rfl⟩

/-- The ending test is constructive. It enumerates operations only
on aṇ and iñ, preserving which affix is actually replaced. -/
def reshape (s : Stem) : List Operation :=
  match s.ending with
  | some .aN => [.replaceAffix s.original .aN .ShyaNg]
  | some .iNj => [.replaceAffix s.original .iNj .ShyaNg]
  | _ => []

def Replaces (q : Query) : Prop :=
  ∃ a, q.s.ending = some a ∧ (a = .aN ∨ a = .iNj) ∧
    q.proposed = .replaceAffix q.s.original a .ShyaNg

theorem reshape_iff (q : Query) : q.proposed ∈ reshape q.s ↔ Replaces q := by
  cases h : q.s.ending with
  | none => simp [reshape,Replaces,h]
  | some a => cases a <;> simp [reshape,Replaces,h]

def heavy := whenTrue
  (fun s => s.descent == .gotra && !s.sage && B067.heavyPenult s.scan) reshape

def heavySpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.descent = .gotra ∧ q.s.sage = false ∧
    (∃ last pen ante rest, q.s.scan.reverse = last :: pen :: ante :: rest ∧
        (pen.long ∨ 2 ≤ pen.following)) ∧ Replaces q

private def boar : Stem :=
  {word := "vārāhi",original := "varāha",ending := some .iNj,descent := .gotra,
   scan := [⟨true,1⟩,⟨true,1⟩,⟨false,0⟩]}

-- coverage: 4.1.78 | exactHeavy | Replace only aṇ or iñ by ṣyaṅ in a non-seer gotra derivative with three or more vowels and a heavy penult.
-- reading: 4.1.78 | exactHeavy | Kāśikā using the derivative for the penult test and the affix as substitution locus, before 4.1.81 variation | Gotra patronymic use of the final suffix, seer status of its source and ordered vowel nuclei with intervening Sanskrit consonant counts | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactHeavy : RuleExact "4.1.78" (check heavy) heavySpec := by
  constructor
  · intro q
    simp [heavy,heavySpec,check_iff,when_iff,reshape_iff,B067.heavy_penult_iff,and_assoc]
  · exact ⟨⟨boar,.replaceAffix "varāha" .iNj .ShyaNg⟩,rfl⟩
  · exact ⟨⟨{boar with scan := [⟨true,1⟩,⟨false,0⟩]},.replaceAffix "varāha" .iNj .ShyaNg⟩,rfl⟩

/-- gotraSubdivision records a kulākhyā on the underlying source,
a designation by which a clan is known. The examples puṇika,
bhuṇika and mukhara illustrate the class without exhausting it.
This is different from the technical gotra relation of the affix. -/
def clan := whenTrue
  (fun s => s.descent == .gotra && s.classes.contains .gotraSubdivision) reshape
def clanSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.descent = .gotra ∧ .gotraSubdivision ∈ q.s.classes ∧ Replaces q

private def clanName : Stem :=
  {word := "pauṇiki",original := "puṇika",ending := some .iNj,descent := .gotra,
   classes := [.gotraSubdivision],scan := [⟨true,1⟩,⟨false,1⟩,⟨false,0⟩]}

-- coverage: 4.1.79 | exactClan | Apply the aṇ or iñ to ṣyaṅ substitution for clan designations even with a light penult.
-- reading: 4.1.79 | exactClan | Kāśikā retaining the technical gotra condition and taking the source as a kulākhyā, excluding the separate immediate descendant extension | Independent open lexical class of clan names on the source, actual ending and technical descent relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactClan : RuleExact "4.1.79" (check clan) clanSpec := by
  constructor
  · intro q
    simp [clan,clanSpec,check_iff,when_iff,reshape_iff,and_assoc]
  · exact ⟨⟨clanName,.replaceAffix "puṇika" .iNj .ShyaNg⟩,rfl⟩
  · exact ⟨⟨{clanName with descent := .immediate},.replaceAffix "puṇika" .iNj .ShyaNg⟩,rfl⟩

def alternating (s : Stem) := s.ending == some .iNj && s.descent != .unrelated &&
  ["daivayajñi","śaucivṛkṣi","sātyamugri","kāṇṭheviddhi"].contains s.word

def alternants := whenTrue alternating (fun s => reshape s ++ add [.ngis] s)
def alternantsSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.ending = some .iNj ∧
   (q.s.descent = .gotra ∨ q.s.descent = .immediate) ∧
   (q.s.word = "daivayajñi" ∨ q.s.word = "śaucivṛkṣi" ∨ q.s.word = "sātyamugri" ∨
    q.s.word = "kāṇṭheviddhi") ∧
   (q.proposed = .replaceAffix q.s.original .iNj .ShyaNg ∨ Appends q .ngis)

private def sacrificeName : Stem :=
  {word := "daivayajñi",original := "devayajña",ending := some .iNj,descent := .gotra,
   kind := .humanKind,scan := [⟨true,1⟩,⟨false,2⟩,⟨false,0⟩]}

-- coverage: 4.1.81 | exactAlternation | Offer ṣyaṅ substitution or unchanged iñ plus ṅīṣ on each of the four patronymics for both generations.
-- reading: 4.1.81 | exactAlternation | Puṣpā Kāśikā on ubhayatravibhāṣā, using the pinned kāṇṭheviddhi reading and the 4.1.65 alternative | Four cited human patronymic identities, affix source and gotra versus immediate offspring | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactAlternation : RuleExact "4.1.81" (check alternants) alternantsSpec := by
  constructor
  · intro q
    by_cases h : q.s.ending = some .iNj <;> cases d : q.s.descent <;>
      simp [alternants,alternating,alternantsSpec,check_iff,when_iff,reshape,add_iff,h,d,and_assoc]
  · exact ⟨ask {sacrificeName with descent := .immediate} .ngis,rfl⟩
  · exact ⟨ask {sacrificeName with descent := .unrelated} .ngis,rfl⟩


/-- Resolve the three substitution channels studied here. The
four-way lexical option overrides the two unconditional operations.
This makes no choice among other taddhita rules such as 4.1.80. -/
def lineage : Menu := fun s =>
  if alternating s then alternants s else heavy s ++ clan s

theorem optionsFirst (q : Query) (h : alternating q.s) :
    check lineage q ↔ alternantsSpec q := by
  rw [← exactAlternation.iff_spec]
  simp [check,lineage,h]

theorem ordinaryLineage (q : Query) (h : alternating q.s = false) :
    check lineage q ↔ heavySpec q ∨ clanSpec q := by
  simp [← exactHeavy.iff_spec,← exactClan.iff_spec,check_iff,lineage,h,and_or_left]

/-- The output of a successful substitution feeds the generic yaṅ
test whatever the eventual spelling of the derivative. -/
theorem feedsCap (s : Stem) (old : B067.Affix) (realized : String)
    (h : check lineage ⟨s,.replaceAffix s.original old .ShyaNg⟩) :
    check cap (ask {s with word := realized, ending := some .ShyaNg} .cap) := by
  have ha := ((check_iff _ _).mp h).1
  exact (exactCap.iff_spec _).mpr ⟨ha,Or.inr rfl,rfl⟩

example : check heavy (ask sacrificeName .ngis) = false ∧
    check lineage (ask sacrificeName .ngis) = true ∧
    check lineage ⟨sacrificeName,.replaceAffix "devayajña" .iNj .ShyaNg⟩ = true ∧
    check humanI (ask sacrificeName .ngis) = true := by decide

end Panini.Certified.FeminineAffixes

