import Panini.RuleExact
import Panini.Certified.AgentNouns
import Panini.Certified.Habitual
import Panini.Certified.Tense

/-!
# Additional qualifications of kṛt prescriptions in III.2

We follow [Kāśikā, III.2](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/)
and [Padamañjarī, III.2](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः).
Individual prescriptions are tested at their own point, before
competition or the subsequent phonology of ordinary affixes.

The first group uses the agent noun formation algorithm directly.
The query carries the full proposed derivation. Its nominal key
identifies the relevant head, including its lexical sense. The
analyzed form retains previous members. Every nominal link relates
to this dhātu. Preverbs attached to that dhātu are nearest first.
A lexical root key distinguishes homophones when the source does.
-/

namespace Panini.Certified.KrtQualifications

section
open AgentNouns

/-- The default proposal of 3.2.1. Kāśikā allows every kind of
karman here, including an object merely reached. Preverbs are
unrestricted, as in vedādhyāya. As in AgentNouns the question is
local suffixation, prior to competing prescriptions or the general
usage test. In particular this does not decide whether ordinary
usage actually conveys the intended sense (anabhidhāna, illustrated
by Kāśikā with grāmaṃ gacchati and two other sentences). Independent
vārttikas prescribing ṇa are separate. -/
def objectAn (q : Query) :=
  offer q (q.f.link == .object && q.f.meaning == .agent) ["aṇ"]

def ObjectAn (q : Query) :=
  q.f.link = .object ∧ q.f.meaning = .agent ∧ Takes q "aṇ"

-- coverage: 3.2.1 | exactObjectAn | Propose marked aṇ to a dhātu in agent reference with its object as upapada
-- reading: 3.2.1 | exactObjectAn | Kāśikā includes produced, transformed and reached objects. Local proposal before competition and general usage constraints | Resolved dhātu, preceding elements, nominal and syntactic role, intended meaning and proposed constituent sequence | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactObjectAn : RuleExact "3.2.1" objectAn ObjectAn := by
  refine ⟨?_, ⟨attach {base := .root "kṛ",word := "kumbha"} "aṇ", by decide⟩,
    ⟨attach {base := .root "kṛ",word := "kumbha",link := .means} "aṇ", by decide⟩⟩
  intro q
  simp [objectAn,ObjectAn,offer_iff,and_assoc]

/-!
At 4 the Mahābhāṣya splits the instruction, as do Kāśikā and Nyāsa.
We carry the unprefixed environment of 3 into the ā-final agent rule
with sup, but do not carry the object restriction. The distinct action
rule with sthā takes any linked subanta and admits preverbs, including
ud in the Mahābhāṣya's own ākhūttha. No additional case restriction
follows from the locative of supi. The later use of the two headings
karmani and supi belongs to the individual following prescriptions.
-/
def standing (q : Query) :=
  offer q ((nominal q.f && q.f.last == "ā") ||
    (q.f.meaning == .action && q.f.base == .root "sthā" && q.f.link != .absent)) ["ka"]

def Standing (q : Query) :=
  q.f.link ≠ .absent ∧
    ((q.f.meaning = .agent ∧ q.f.prep = [] ∧ q.f.last = "ā") ∨
     (q.f.meaning = .action ∧ q.f.base = .root "sthā")) ∧
    Takes q "ka"

private def rising : Frame :=
  {base := .root "sthā", last := "ā", word := "ākhu", prep := ["ud"],
   link := .otherSup, meaning := .action}

-- coverage: 3.2.4 | exactStanding | Attach ka with a linked subanta to an unprefixed ā-final dhātu in agency or to sthā in action reference
-- reading: 3.2.4 | exactStanding | Mahābhāṣya and Kāśikā construction in two parts. Carry anupasarge for the first part, allow prefixed sthā in the second | Current final sound, lexical root, preverbs, nominal link, intended reference and proposed derivation | https://sanskritvidya.com/panini/3/2/4
theorem exactStanding : RuleExact "3.2.4" standing Standing := by
  refine ⟨?_, ⟨attach rising "ka", by decide⟩,
    ⟨attach {rising with link := .absent} "ka", by decide⟩⟩
  intro q
  by_cases h : q.f.link = .absent <;>
    simp [standing,Standing,nominal_iff,Nominal,Plain,offer_iff,h,and_assoc]

theorem twoAgentRoutes :
    let two : Frame := {base := .root "pā",last := "ā",word := "dvi",link := .means}
    let veda : Frame := {base := .root "i",word := "veda",prep := ["adhi"]}
    standing (attach two "ka") = true ∧ longA (attach two "ka") = false ∧
    objectAn (attach two "aṇ") = false ∧ objectAn (attach veda "aṇ") = true ∧
    standing (attach {rising with base := .root "pā"} "ka") = false := by decide

/-- 3.2.2. The Padamañjarī takes māṅ to exemplify the ṅit family
including meṅ. It excludes plain mā and takes the weaving root veñ,
not vā meaning movement. The next rule, anupasarge, has not started. -/
def exceptionalAn (q : Query) :=
  offer q (q.f.link == .object && q.f.meaning == .agent &&
    (["hveñ","veñ","māṅ","meṅ"].map Base.root).contains q.f.base) ["aṇ"]

def ExceptionalAn (q : Query) :=
  q.f.link = .object ∧ q.f.meaning = .agent ∧
   (q.f.base = .root "hveñ" ∨ q.f.base = .root "veñ" ∨
    q.f.base = .root "māṅ" ∨ q.f.base = .root "meṅ") ∧ Takes q "aṇ"

-- coverage: 3.2.2 | exactExceptionalAn | Grant object-conditioned agent aṇ to the hvā, vā and mā series despite the ā-final ka rule
-- reading: 3.2.2 | exactExceptionalAn | Padamañjarī includes meṅ beside māṅ under the ṅit interpretation and limits vā to veñ | Root identity with markers, linked nominal and its role, intended meaning and full derivation | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactExceptionalAn : RuleExact "3.2.2" exceptionalAn ExceptionalAn := by
  refine ⟨?_, ⟨attach {base := .root "veñ", word := "tantu"} "aṇ", by decide⟩,
    ⟨attach {base := .root "vā", word := "tantu"} "aṇ", by decide⟩⟩
  intro q
  simp [exceptionalAn,offer_iff,ExceptionalAn,and_assoc]

/-- The lexical keys gai and pā pāna refer to gāyati and pibati.
We incorporate the traditional restriction to surā and śīdhu on
the drinking side. This is the primary prescription before the
independent Vedic bahulam supplement. -/
def singing (q : Query) :=
  offer q (object q.f &&
    (q.f.base == .root "gai" || q.f.base == .root "pā pāna" &&
     ["surā","śīdhu"].contains q.f.word)) ["ṭak"]

def Singing (q : Query) :=
  Object q.f ∧
    (q.f.base = .root "gai" ∨
      q.f.base = .root "pā pāna" ∧ (q.f.word = "surā" ∨ q.f.word = "śīdhu")) ∧
    Takes q "ṭak"

-- coverage: 3.2.8 | exactSinging | Prescribe ṭak for unprefixed singing with an object and for unprefixed drinking of surā or śīdhu
-- reading: 3.2.8 | exactSinging | Kāśikā and Bālamanoramā include the restriction for pibati, before the separate Vedic variation | Linked object with its head, root identity, absence of preverbs and proposed agent formation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.8.htm
theorem exactSinging : RuleExact "3.2.8" singing Singing := by
  refine ⟨?_, ⟨attach {base := .root "pā pāna", word := "śīdhu"} "ṭak", by decide⟩,
    ⟨attach {base := .root "pā rakṣaṇa", word := "surā"} "ṭak", by decide⟩⟩
  intro q
  simp [singing,object_iff,offer_iff,Singing,and_assoc]

/-- In the Puṣpā recension, ca adds ghaṭī, khārī and vāta.
Padamañjarī reports a reading kharī and the absence of vāta in
one transmission. We keep the Puṣpā list throughout. -/
def tubes (q : Query) :=
  offer q (object q.f && [Base.root "dhmā",.root "dheṭ"].contains q.f.base &&
    ["nāḍī","muṣṭi","ghaṭī","khārī","vāta"].contains q.f.word) ["khaś"]

def Tubes (q : Query) :=
  Object q.f ∧ (q.f.base = .root "dhmā" ∨ q.f.base = .root "dheṭ") ∧
    (q.f.word = "nāḍī" ∨ q.f.word = "muṣṭi" ∨ q.f.word = "ghaṭī" ∨
      q.f.word = "khārī" ∨ q.f.word = "vāta") ∧ Takes q "khaś"

-- coverage: 3.2.30 | exactTubes | Either dhmā or dheṭ receives khaś for either named object and for the three additions under ca
-- reading: 3.2.30 | exactTubes | Kāśikā in Puṣpā rejects one-to-one pairing and supplies ghaṭī, khārī and vāta with both verbs | Root, lexical object head and link, preverb status, agency and complete suffix formation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactTubes : RuleExact "3.2.30" tubes Tubes := by
  refine ⟨?_, ⟨attach {base := .root "dheṭ", word := "nāḍī"} "khaś", by decide⟩,
    ⟨attach {base := .root "dheṭ", word := "nāḍī", prep := ["ā"]} "khaś", by decide⟩⟩
  intro q
  simp [tubes,offer_iff,object_iff,Tubes,and_assoc]

/-- .human is a complete classification of the actor in the
represented event. Nonhuman includes inanimate causes, unlike the
narrower technical use of amanuṣya elsewhere. The separate derivation
of cauraghāta with aṇ by 3.3.113 does not alter the local proposal. -/
def nonhuman (q : Query) :=
  offer q (object q.f && q.f.base == .root "han" && !has q.f .human) ["ṭak"]

def Nonhuman (q : Query) :=
  Object q.f ∧ q.f.base = .root "han" ∧ .human ∉ q.f.traits ∧ Takes q "ṭak"

-- coverage: 3.2.53 | exactNonhuman | Unprefixed han with an object and nonhuman agent receives ṭak without a death-mark condition
-- reading: 3.2.53 | exactNonhuman | Kāśikā and Padamañjarī construe amanuṣya of the actor and include inanimate agents before competition with other rules | Humanity of the actual agent, nominal role, root, preverbs and marked formation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactNonhuman : RuleExact "3.2.53" nonhuman Nonhuman := by
  refine ⟨?_, ⟨attach {base := .root "han", word := "śleṣman"} "ṭak", by decide⟩,
    ⟨attach {base := .root "han", word := "ākhu", traits := [.human]} "ṭak", by decide⟩⟩
  intro q
  simp [nonhuman,offer_iff,has,object_iff,Nonhuman,and_assoc]

/-- A subanta is still required. As at 61–63 it may itself be an
upasarga. The express reminder at 61 governs this stretch down to
the new supi at 78. Bare vah has neither kind of related word. -/
def carrying (q : Query) :=
  offer q (supported q.f && q.f.vedic && q.f.base == .root "vah") ["ṇvi"]

def Carrying (q : Query) :=
  Supported q.f ∧ q.f.vedic = true ∧ q.f.base = .root "vah" ∧ Takes q "ṇvi"

-- coverage: 3.2.64 | exactCarrying | Grant ṇvi for Vedic vah with a related subanta
-- reading: 3.2.64 | exactCarrying | Kāśikā on 61–64 and 78 allows preverbs as related nominals in this stretch, before special prescriptions 65–66 | Register, nominal link or governing preverb, lexical root and complete agent formation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactCarrying : RuleExact "3.2.64" carrying Carrying := by
  refine ⟨?_, ⟨attach {base := .root "vah", word := "praṣṭha", vedic := true} "ṇvi", by decide⟩,
    ⟨attach {base := .root "vah", word := "", link := .absent, vedic := true} "ṇvi", by decide⟩⟩
  intro q
  simp [carrying,offer_iff,supported_iff,Carrying,and_assoc]

/-! ### 3.2.21 and the neighboring prescriptions of kṛ

Use the Kāśikā's divā as temporal locus, the other lexical heads
as objects and saṃkhyā as a designation, not the name of a literal
word. Bahu in the sense of abundance has its own place even when
not used numerically. We read the s of bhās as fixed in this
formation (Padamañjarī's second explanation). It cannot be replaced
by visarga or jihvāmūlīya before k. This is the sūtra prescription
before the separate ac vārttika for kim, yad, tad and bahu, and
requires none of the grounds of 3.2.20. -/

structure Light where
  derivation : Query
  numeral : Bool
  fixedFinal : Option String

def makerHeads : List String :=
  ["vibhā","niśā","prabhā","bhās","kāra","anta","ananta","ādi","bahu","nāndī",
   "kim","lipi","libi","bali","bhakti","kartṛ","citra","kṣetra","jaṅghā","bāhu",
   "ahas","yad","tad","dhanuṣ","aruṣ"]

def NamedHead (s : String) :=
  s = "vibhā" ∨ s = "niśā" ∨ s = "prabhā" ∨ s = "bhās" ∨ s = "kāra" ∨
  s = "anta" ∨ s = "ananta" ∨ s = "ādi" ∨ s = "bahu" ∨ s = "nāndī" ∨
  s = "kim" ∨ s = "lipi" ∨ s = "libi" ∨ s = "bali" ∨ s = "bhakti" ∨
  s = "kartṛ" ∨ s = "citra" ∨ s = "kṣetra" ∨ s = "jaṅghā" ∨ s = "bāhu" ∨
  s = "ahas" ∨ s = "yad" ∨ s = "tad" ∨ s = "dhanuṣ" ∨ s = "aruṣ"

def lightMaker (x : Light) :=
  let f := x.derivation.f
  offer x.derivation
    (plain f && f.base == .root "kṛ" &&
      ((f.link == .locus && f.word == "divā") ||
       (f.link == .object && (x.numeral || makerHeads.contains f.word)))) ["ṭa"] &&
  x.fixedFinal == (if f.word == "bhās" then some "s" else none)

def LightMaker (x : Light) :=
  let f := x.derivation.f
  Plain f ∧ f.base = .root "kṛ" ∧
    ((f.link = .locus ∧ f.word = "divā") ∨
     (f.link = .object ∧ (x.numeral = true ∨ NamedHead f.word))) ∧
    Takes x.derivation "ṭa" ∧
    ((f.word = "bhās" ∧ x.fixedFinal = some "s") ∨ (f.word ≠ "bhās" ∧ x.fixedFinal = none))

private def lightWord (h : String) (r : Link := .object) :=
  attach {base := .root "kṛ", word := h, link := r} "ṭa"

-- coverage: 3.2.21 | exactLightMaker | Extend ṭa after kṛ to divā as locus, all the named objects and numerals, retaining s of bhās
-- reading: 3.2.21 | exactLightMaker | Kāśikā with Padamañjarī on the distinct adverbial branch and the fixed sibilant, before the separate ac supplement | Unprefixed karoti, lexical head, numeral analysis, nominal role, agency, proposed derivation and fixed consonant | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactLightMaker : RuleExact "3.2.21" lightMaker LightMaker := by
  refine ⟨?_, ⟨⟨lightWord "bhās",false,some "s"⟩, by decide⟩,
    ⟨⟨lightWord "bhās",false,none⟩, by decide⟩⟩
  intro q
  by_cases h : q.derivation.f.word = "bhās" <;>
    simp [lightMaker,LightMaker,offer_iff,plain_iff,makerHeads,NamedHead,h,and_assoc]

theorem upapadaTests :
    let numeral := lightWord "tri"
    lightMaker ⟨lightWord "divā" .locus,false,none⟩ = true ∧
    lightMaker ⟨lightWord "divā",false,none⟩ = false ∧
    lightMaker ⟨numeral,true,none⟩ = true ∧ maker numeral = false ∧
    singing (attach {base := .root "pā pāna", word := "kṣīra"} "ṭak") = false ∧
    longA (attach {base := .root "pā pāna", last := "ā", word := "kṣīra"} "ka") = true ∧
    tubes (attach {base := .root "dhmā", word := "muṣṭi"} "khaś") = true ∧
    nonhuman (attach {base := .root "han", word := "jāyā"} "ṭak") = true ∧
    carrying (attach {base := .root "vah", word := "praṣṭha"} "ṇvi") = false := by decide

end

/-! ## Fixed formations and their internal roles

Inputs identify the grammatical constituents in the cited expression.
Outer material (including the remainder of a compound) lies outside
the edit. In the result the suffix is given as a grammatical label
and the text as its realization, so the suffix is never pronounced
twice. For 71 we return the stipulated pre-affix combination at which
ṇvin is attached, before ordinary ṇit operations. -/

inductive FunctionOf where
  | agent | object | means | locus | manner | adverb | other
  deriving DecidableEq

inductive Register where
  | common | otherVedic | mantra
  deriving DecidableEq

structure Source where
  dhatu : String
  word : String
  link : FunctionOf := .object
  role : FunctionOf := .agent
  preverbs : List String := []
  speech : Register := .common

structure Result where
  affix : String
  text : String
  deriving DecidableEq

structure Question where
  src : Source
  result : Result

def make (ifSo : Bool) (a first second : String) : List Result :=
  if ifSo then [⟨a,first ++ second⟩] else []

def permits (fn : Source → List Result) (q : Question) :=
  decide (q.result ∈ fn q.src)

theorem member_make (r : Result) (b : Bool) (a l u : String) :
    r ∈ make b a l u ↔ b = true ∧ r = ⟨a,l ++ u⟩ := by
  cases b <;> simp [make]

theorem permits_iff (fn : Source → List Result) (q : Question) :
    permits fn q = true ↔ q.result ∈ fn q.src := by
  simp [permits]

/-- Puṣpā's Kāśikā has phale- with final e, then three mum cases
including the two added under ca. We do not adopt the additional
Vedic phala- variant reported in Padamañjarī. -/
def fruit (s : Source) :=
  let direct := s.role == .agent && s.link == .object && s.preverbs.isEmpty
  let bear := direct && s.dhatu == "bhṛñ"
  make (direct && s.dhatu == "grah" && s.word == "phala") "in" "phale" "grahi" ++
  make (bear && s.word == "ātman") "in" "ātmam" "bhari" ++
  make (bear && s.word == "kukṣi") "in" "kukṣim" "bhari" ++
  make (bear && s.word == "udara") "in" "udaram" "bhari"

def Fruit (q : Question) :=
  let s := q.src
  s.role = .agent ∧ s.link = .object ∧ s.preverbs = [] ∧
  ((s.dhatu = "grah" ∧ s.word = "phala" ∧ q.result = ⟨"in","phalegrahi"⟩) ∨
    (s.dhatu = "bhṛñ" ∧
      ((s.word = "ātman" ∧ q.result = ⟨"in","ātmambhari"⟩) ∨
       (s.word = "kukṣi" ∧ q.result = ⟨"in","kukṣimbhari"⟩) ∨
       (s.word = "udara" ∧ q.result = ⟨"in","udarambhari"⟩))))

-- coverage: 3.2.26 | exactFruit | Fix phalegrahi and three agent forms in -mbhari with in and the stipulated internal changes
-- reading: 3.2.26 | exactFruit | Puṣpā Kāśikā on phala with grah, ātman with bhṛñ and the two further objects under ca | Internal lexical pair, nominal role, agent interpretation, governing preverbs and complete proposed stem | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactFruit : RuleExact "3.2.26" (permits fruit) Fruit := by
  refine ⟨?_, ⟨⟨{dhatu := "grah", word := "phala"},⟨"in","phalegrahi"⟩⟩, by decide⟩,
    ⟨⟨{dhatu := "bhṛñ", word := "ātman"},⟨"in","ātmabhari"⟩⟩, by decide⟩⟩
  intro q
  simp [permits_iff,fruit,member_make,Fruit,and_assoc,or_assoc,← and_or_left]

/-- Padamañjarī takes ugra as qualifying the seeing, irā as water
and mad as madī harṣe (no śyan here). The third stem names the
place in which the hands are made to sound, hence a passage or path.
The stem includes the nasal before the dental. -/
def three (s : Source) :=
  let bare := s.preverbs.isEmpty
  make (bare && s.dhatu == "dṛś" && s.word == "ugra" &&
      s.link == .manner && s.role == .agent) "khaś" "ugram" "paśya" ++
  make (bare && s.dhatu == "madī" && s.word == "irā water" &&
      s.link == .means && s.role == .agent) "khaś" "iram" "mada" ++
  make (bare && s.dhatu == "dhmā" && s.word == "pāṇi" &&
      s.link == .object && s.role == .locus) "khaś" "pāṇin" "dhama"

def Three (q : Question) :=
  let s := q.src
  s.preverbs = [] ∧
    ((s.dhatu = "dṛś" ∧ s.word = "ugra" ∧ s.link = .manner ∧ s.role = .agent ∧
        q.result = ⟨"khaś","ugrampaśya"⟩) ∨
     (s.dhatu = "madī" ∧ s.word = "irā water" ∧ s.link = .means ∧ s.role = .agent ∧
        q.result = ⟨"khaś","irammada"⟩) ∨
     (s.dhatu = "dhmā" ∧ s.word = "pāṇi" ∧ s.link = .object ∧ s.role = .locus ∧
        q.result = ⟨"khaś","pāṇindhama"⟩))

-- coverage: 3.2.37 | exactThree | Form ugrampaśya, irammada and pāṇindhama with their separate khaś analyses
-- reading: 3.2.37 | exactThree | Kāśikā and Padamañjarī distinguish the manner, instrumental and patient upapadas and the locus denoted by the last derivative | Internal lexical constituents, semantic relations, absence of another preverb, affix and complete stem | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactThree : RuleExact "3.2.37" (permits three) Three := by
  refine ⟨?_, ⟨⟨{dhatu := "dhmā", word := "pāṇi", role := .locus},⟨"khaś","pāṇindhama"⟩⟩, by decide⟩,
    ⟨⟨{dhatu := "madī", word := "irā water", link := .means},⟨"khaś","irammyada"⟩⟩, by decide⟩⟩
  intro q
  simp [permits_iff,three,member_make,Three,and_assoc,or_assoc,← and_or_left]

/-- Kāśikā distinguishes three exceptional pre-affix combinations
from the actual grant of ṇvin. The two nouns here can supply agent,
object or instrument. Puras is the preceding indeclinable. In the
last two forms the construction itself deletes the nasal of śaṃs
or retroflexes d of dāśṛ. The external ḍas proposal for a later
pada context is a separate vārttika. -/
def mantra (s : Source) :=
  let hymn := s.speech == .mantra && s.preverbs.isEmpty
  make (hymn && s.dhatu == "vah" && s.word == "śveta" &&
      s.link == .agent && s.role == .object) "ṇvin" "śveta" "vah" ++
  make (hymn && s.dhatu == "śaṃs" && s.word == "uktha" &&
      [FunctionOf.object,.means].contains s.link && s.role == .agent) "ṇvin" "uktha" "śas" ++
  make (hymn && s.dhatu == "dāśṛ" && s.word == "puras" &&
      s.link == .adverb && s.role == .object) "ṇvin" "puro" "ḍāś"

def Mantra (q : Question) :=
  let s := q.src
  s.speech = .mantra ∧ s.preverbs = [] ∧
    ((s.dhatu = "vah" ∧ s.word = "śveta" ∧ s.link = .agent ∧ s.role = .object ∧
        q.result = ⟨"ṇvin","śvetavah"⟩) ∨
     (s.dhatu = "śaṃs" ∧ s.word = "uktha" ∧ (s.link = .object ∨ s.link = .means) ∧
        s.role = .agent ∧ q.result = ⟨"ṇvin","ukthaśas"⟩) ∨
     (s.dhatu = "dāśṛ" ∧ s.word = "puras" ∧ s.link = .adverb ∧ s.role = .object ∧
        q.result = ⟨"ṇvin","puroḍāś"⟩))

private def recitation : Source :=
  {dhatu := "śaṃs", word := "uktha", link := .means, speech := .mantra}

-- coverage: 3.2.71 | exactMantra | Three fixed mantra combinations receive ṇvin with prescribed changes and roles
-- reading: 3.2.71 | exactMantra | Kāśikā distinguishes the stipulated combinations from suffixation and takes uktha as object or instrument | Mantra register, root, companion and their semantic relations, proposed modified combination and suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactMantra : RuleExact "3.2.71" (permits mantra) Mantra := by
  refine ⟨?_, ⟨⟨recitation,⟨"ṇvin","ukthaśas"⟩⟩, by decide⟩,
    ⟨⟨recitation,⟨"ṇvin","ukthaśaṃs"⟩⟩, by decide⟩⟩
  intro q
  simp [permits_iff,mantra,member_make,Mantra,and_assoc,or_assoc,← and_or_left]

theorem fixedCombinations :
    fruit {dhatu := "bhṛñ",word := "udara"} = [⟨"in","udarambhari"⟩] ∧
    three {dhatu := "dṛś",word := "ugra",link := .manner} =
      [⟨"khaś","ugrampaśya"⟩] ∧
    mantra {recitation with speech := .otherVedic} = [] ∧
    mantra {recitation with link := .object} = mantra recitation ∧
    mantra {dhatu := "dāśṛ",word := "puras",link := .adverb,
            role := .object,speech := .mantra} = [⟨"ṇvin","puroḍāś"⟩] := by decide

/-! ## Past optionality

Use the temporal domain from Certified.Tense, including disjoint
alternatives. Padamañjarī and Nyāsa apply the optionality to the
special introduction of liṭ in ordinary usage. If chosen it
undergoes replacement. Passing means consulting the ordinary past
rules, so this step never freely grants a finite liṭ. This covers
past reference even where laṅ or the separate parokṣa-liṭ applies.

A route records the original and replacement signs, the sequence
before external sandhi and an intervention on iṭ, if prescribed.
Ordinary kvasu in 108 has no special stem or iṭ operation here.
We test the agent route of the participle before independent pada
controls. Nañ internal to the special expression is distinguished
from an external negative. The preverbs are in utterance order. -/

open Tense (Sign Calendar Past before past_iff)

inductive Augment where
  | regular | insert | exclude
  deriving DecidableEq

inductive Route where
  | ordinary
  | replace (original new : Sign) (pieces : List String) (it : Augment)
  deriving DecidableEq

structure Perfect where
  time : Calendar
  root : String
  prefixes : List String := []
  speech : Register := .common
  role : FunctionOf := .agent
  internalNegation : Bool := false
  vowelInitial : Bool := false
  proposed : Route

def spoken (q : Perfect) :=
  q.speech == .common && q.role == .agent && before q.time q.time.now

def Spoken (q : Perfect) :=
  q.speech = .common ∧ q.role = .agent ∧ Past q.time

theorem spoken_iff (q : Perfect) : spoken q = true ↔ Spoken q := by
  simp [spoken,Spoken,past_iff,and_assoc]

def giveRoute (q : Perfect) (s : Sign) (body : List String) (it : Augment) :=
  [Route.replace .lit s body it,.ordinary].contains q.proposed

def Grants (q : Perfect) (s : Sign) (body : List String) (it : Augment) :=
  q.proposed = .replace .lit s body it ∨ q.proposed = .ordinary

theorem route_iff (q : Perfect) (s : Sign) (body : List String) (it : Augment) :
    giveRoute q s body it = true ↔ Grants q s body it := by
  simp [giveRoute,Grants]

/-- Sad, vas (dwelling) and śru are lexical entries, without any
requirement of upa or anu from the commentator's examples. -/
def pastThree (q : Perfect) :=
  spoken q && ["sad","vas dwell","śru"].contains q.root &&
    giveRoute q .kvasu (q.prefixes ++ [q.root]) .regular

def PastThree (q : Perfect) :=
  Spoken q ∧ (q.root = "sad" ∨ q.root = "vas dwell" ∨ q.root = "śru") ∧
    Grants q .kvasu (q.prefixes ++ [q.root]) .regular

private def thenAt : Calendar := ⟨9,2,7,⟨4,some 1⟩,[]⟩

private def heard : Perfect :=
  {time := thenAt,root := "śru",prefixes := ["upa"],
    proposed := .replace .lit .kvasu ["upa","śru"] .regular}

-- coverage: 3.2.108 | exactPastThree | In ordinary speech offer sad, vas and śru a past liṭ-to-kvasu route or the ordinary past alternatives
-- reading: 3.2.108 | exactPastThree | Padamañjarī and Nyāsa on optional liṭ with obligatory replacement once chosen, including the domains of luṅ and laṅ | Temporal alternatives, register, lexical root, preverbs, proposed agent formation before independent pada selection | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactPastThree : RuleExact "3.2.108" pastThree PastThree := by
  refine ⟨?_, ⟨heard, by decide⟩,
    ⟨{heard with speech := .mantra}, by decide⟩⟩
  intro q
  simp [pastThree,PastThree,spoken_iff,route_iff,and_assoc]

/-- Restore iṭ with iṇ only when the kvasu realization is
consonant-initial. The exceptional long reduplicative ī and y
are retained in both grades. Sandhi across a preverb boundary
is subsequent, e.g. upa + īy → upey. -/
def lexicalPerfect (q : Perfect) :=
  spoken q &&
    ((q.root == "iṇ" && !q.internalNegation &&
        giveRoute q .kvasu (q.prefixes ++ ["ī","y"])
          (if q.vowelInitial then .exclude else .insert)) ||
      (q.root == "aś eat" && q.internalNegation && q.prefixes.isEmpty &&
        giveRoute q .kvasu ["an","āś"] .exclude) ||
      (q.root == "vac" && !q.internalNegation && q.prefixes == ["anu"] &&
        giveRoute q .kanac ["anūc"] .regular))

def LexicalPerfect (q : Perfect) :=
  Spoken q ∧
    ((q.root = "iṇ" ∧ q.internalNegation = false ∧
      (q.vowelInitial = true ∧ q.proposed = .replace .lit .kvasu (q.prefixes ++ ["ī","y"]) .exclude ∨
       q.vowelInitial = false ∧ q.proposed = .replace .lit .kvasu (q.prefixes ++ ["ī","y"]) .insert ∨
       q.proposed = .ordinary)) ∨
     (q.root = "aś eat" ∧ q.internalNegation = true ∧ q.prefixes = [] ∧
       Grants q .kvasu ["an","āś"] .exclude) ∨
     (q.root = "vac" ∧ q.internalNegation = false ∧ q.prefixes = ["anu"] ∧
       Grants q .kanac ["anūc"] .regular))

private def went : Perfect :=
  {time := thenAt,root := "iṇ",prefixes := ["upa"],
    proposed := .replace .lit .kvasu ["upa","ī","y"] .insert}

-- coverage: 3.2.109 | exactLexicalPerfect | Derive the three spoken past participle routes including bare and prefixed iṇ, the iṭ contrast and the ordinary option
-- reading: 3.2.109 | exactLexicalPerfect | Kāśikā on the agent formations upeyivān, anāśvān and anūcāna, with upa nonessential and nañ internal to the eating expression | Past range, register, lexical root, preverbs, internal negation and the initial of the kvasu allomorph before ordinary inflection | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactLexicalPerfect : RuleExact "3.2.109" lexicalPerfect LexicalPerfect := by
  refine ⟨?_, ⟨went, by decide⟩,
    ⟨{went with vowelInitial := true}, by decide⟩⟩
  intro q
  cases h : q.vowelInitial <;>
    simp [lexicalPerfect,LexicalPerfect,spoken_iff,route_iff,Grants,h,and_assoc,or_assoc]

theorem perfectDistinctions :
    pastThree {heard with proposed := .ordinary} = true ∧
    pastThree {heard with time := {thenAt with more := [⟨9,some 0⟩]}} = false ∧
    lexicalPerfect {went with prefixes := [],proposed := .replace .lit .kvasu ["ī","y"] .insert} = true ∧
    lexicalPerfect {went with vowelInitial := true, proposed := .replace .lit .kvasu ["upa","ī","y"] .exclude} = true ∧
    lexicalPerfect {time := thenAt,root := "aś eat",internalNegation := true,
                      proposed := .replace .lit .kvasu ["an","āś"] .exclude} = true ∧
    lexicalPerfect {time := thenAt,root := "vac",prefixes := ["anu"],
                      proposed := .replace .lit .kanac ["anūc"] .regular} = true := by decide

/-! ## Replacements of laṭ

We select the regulated optionality interpretation explicitly
reported at the end of Kāśikā on 124 and explained in Padamañjarī.
In first-case agreement it permits a finite alternative. With
oblique agreement or a following nominal derivative or second member
the participle is necessary. A derivation on a finite verb as such,
e.g. pacatitarām, does not induce this substitution. 125–126
subsequently make the participle necessary in their own contexts.
The separate māṅ supplement about abuse is not part of 124.
The original laṭ can itself have been obtained in another temporal
domain, e.g. through the question and reply provision on nanu.

The participant with whom agreement is intended may be implicit.
Agreement here is the intended nominal construction, not accidental
coreference with some other nominal. The selected pada supplies the
independent distinction between the two replacements. -/

inductive Pada where | parasmai | atmane
  deriving DecidableEq

inductive Case where
  | first | second | third | fourth | fifth | sixth | seventh
  deriving DecidableEq

inductive HostUse where
  | agrees (who : Nat) (c : Case)
  | nominalSuffix | firstMember | finiteDerivative | other
  deriving DecidableEq

inductive Relation where | sign | cause | coordinated | other
  deriving DecidableEq

inductive Referent where | action (id : Nat) | substance (id : Nat) | quality (id : Nat)
  deriving DecidableEq

structure PresentUse where
  beforeStep : Sign
  pada : Pada
  participant : Nat
  target : HostUse
  vocatives : List Nat := []
  act : Nat
  links : List (Nat × Relation × Referent) := []
  afterStep : Sign

def participle : Pada → Sign
  | .parasmai => .shatr
  | .atmane => .shanac

def Sat (q : PresentUse) :=
  (q.pada = .parasmai ∧ q.afterStep = .shatr) ∨
  (q.pada = .atmane ∧ q.afterStep = .shanac)

theorem sat_iff (q : PresentUse) : q.afterStep = participle q.pada ↔ Sat q := by
  cases h : q.pada <;> simp [Sat,participle,h]

def latOptions (q : PresentUse) (b optional : Bool) :=
  q.beforeStep == .lat && b &&
    ((q.afterStep == participle q.pada) || (optional && q.afterStep == q.beforeStep))

theorem lat_iff (q : PresentUse) (b optional : Bool) :
    latOptions q b optional = true ↔
    q.beforeStep = .lat ∧ b = true ∧ (Sat q ∨ optional = true ∧ q.afterStep = .lat) := by
  by_cases h : q.beforeStep = .lat <;> simp [latOptions,h,sat_iff]

def agreement (q : PresentUse) :=
  match q.target with
  | .agrees x c => latOptions q (x == q.participant) (c == Case.first)
  | .nominalSuffix | .firstMember => latOptions q true false
  | _ => false

def Agreement (q : PresentUse) :=
  q.beforeStep = .lat ∧
   ((q.target = .nominalSuffix ∨ q.target = .firstMember) ∧ Sat q ∨
     ∃ c, q.target = .agrees q.participant c ∧
       (Sat q ∨ c = .first ∧ q.afterStep = .lat))

private def cooking : PresentUse :=
  {beforeStep := .lat,pada := .parasmai,participant := 1,target := .agrees 1 .second,
    act := 10,afterStep := .shatr}

-- coverage: 3.2.124 | exactAgreement | Replace laṭ with the pada-specific sat affix in oblique or nominal derivational use, optionally in first-case agreement
-- reading: 3.2.124 | exactAgreement | Padamañjarī on Kāśikā’s regulated vibhāṣā reading, excluding affixation to a finite form as such, before 125–126 | Existing sign and pada, intended participant identity, case or structural use and proposed replacement | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactAgreement : RuleExact "3.2.124" agreement Agreement := by
  refine ⟨?_, ⟨cooking, by decide⟩,
    ⟨{cooking with afterStep := .lat}, by decide⟩⟩
  intro q
  cases h : q.target <;> simp [agreement,Agreement,h,lat_iff,and_assoc]

def vocative (q : PresentUse) :=
  latOptions q (q.target == .agrees q.participant .first &&
      q.vocatives.contains q.participant) false

def Vocative (q : PresentUse) :=
  q.beforeStep = .lat ∧
    (∃ x ∈ q.vocatives, x = q.participant ∧ q.target = .agrees x .first) ∧ Sat q

private def address : PresentUse :=
  {cooking with target := .agrees 1 .first, vocatives := [1]}

-- coverage: 3.2.125 | exactVocative | A first-case addressee requires the corresponding sat replacement of laṭ
-- reading: 3.2.125 | exactVocative | Nyāsa on Kāśikā limits the extension to first-case agreement. The vocative and replacement together express address | Laṭ analysis, pada, addressed participants and the intended nominal agreement | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.125.htm
theorem exactVocative : RuleExact "3.2.125" vocative Vocative := by
  refine ⟨?_, ⟨address, by decide⟩,
    ⟨{address with vocatives := [2]}, by decide⟩⟩
  intro q
  simp [vocative,lat_iff,Vocative]
  intro _ _
  constructor
  · rintro ⟨h,k⟩
    exact ⟨_,k,rfl,h⟩
  · rintro ⟨_,k,rfl,h⟩
    exact ⟨h,k⟩

def pointing (q : PresentUse) :=
  q.links.any fun
    | (a,r,.action b) => a == q.act && a != b && [Relation.sign,.cause].contains r
    | _ => false

def Pointing (q : PresentUse) :=
  ∃ b, q.act ≠ b ∧ ((q.act,.sign,.action b) ∈ q.links ∨ (q.act,.cause,.action b) ∈ q.links)

theorem pointing_iff (q : PresentUse) : pointing q = true ↔ Pointing q := by
  rw [pointing,List.any_eq_true,Pointing]
  constructor
  · rintro ⟨⟨a,r,t⟩,h,ok⟩
    cases t <;> simp at ok
    rcases ok with ⟨⟨rfl,ne⟩,rfl|rfl⟩
    · exact ⟨_,ne,Or.inl h⟩
    · exact ⟨_,ne,Or.inr h⟩
  · rintro ⟨b,ne,h|h⟩
    · exact ⟨_,h,by simp [ne]⟩
    · exact ⟨_,h,by simp [ne]⟩

def marking (q : PresentUse) := latOptions q (pointing q) false
def Marking (q : PresentUse) := q.beforeStep = .lat ∧ Pointing q ∧ Sat q

-- coverage: 3.2.126 | exactMarking | Require sat in place of laṭ when this action identifies or causes another action
-- reading: 3.2.126 | exactMarking | Kāśikā and Padamañjarī take these as qualifications of the predicate’s meaning, excluding mere coordination and signs of substances or qualities | Input sign, pada, event identity and directed dependencies with their referent types | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactMarking : RuleExact "3.2.126" marking Marking := by
  refine ⟨?_, ⟨{address with links := [(10,.cause,.action 11)]}, by decide⟩,
    ⟨{address with links := [(10,.sign,.substance 11)]}, by decide⟩⟩
  intro q
  simp [marking,lat_iff,pointing_iff,Marking]

theorem presentContrasts :
    let first := {address with afterStep := .lat}
    agreement first = true ∧ vocative first = false ∧
    agreement {cooking with target := .finiteDerivative} = false ∧
    marking {address with links := [(10,.coordinated,.action 15)]} = false ∧
    marking {address with pada := .atmane,afterStep := .shanac, links := [(10,.sign,.action 15)]} = true := by decide

section
open Habitual

/-! Both final rules carry the qualified agent of 3.2.134.
For 138 we follow the Bālamanoramā on unextended bhū. Padamañjarī
explicitly questions Kāśikā's extension to the poetic bhrājiṣṇu.
The ṇi-final case has its own rule, 137. -/

def becoming (q : Query) :=
  q.vedic && q.stem == .root "bhū" && grant q "iṣṇuc"

def Becoming (q : Query) :=
  q.vedic = true ∧ q.stem = .root "bhū" ∧ Licensed q "iṣṇuc"

private def bhavishnu : Query :=
  { stem := .root "bhū", readings := [.disposition], vedic := true,
    result := .give [.base (.root "bhū"),.krt "iṣṇuc"] }

-- coverage: 3.2.138 | exactBecoming | Attach iṣṇuc to bhū in Vedic present qualified agent use
-- reading: 3.2.138 | exactBecoming | Bālamanoramā on bhū without ṇi, retaining chandasi and the three qualifications | Stem analysis, register, agency, time, readings, ordered priors and proposed word | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.138.htm
theorem exactBecoming : RuleExact "3.2.138" becoming Becoming := by
  refine ⟨?_, ⟨bhavishnu, by decide⟩,
    ⟨{bhavishnu with vedic := false}, by decide⟩⟩
  intro q
  simp [becoming,Becoming,grant_iff,and_assoc]

/-- Kāśikā explains ajasra with jas in the sense of release,
preceded by nañ and denoting continuity of activity. This is
the lexical analysis of the item, before nañ changes its shape.
The other six are lexical dhātu keys in their plain citation form. -/
def raAffix (q : Query) :=
  ((["nam","kamp","smi","kam","hiṃs","dīp"].map Stem.root).contains q.stem ||
    (q.stem == .root "jas" && q.front.head? == some (.word "nañ") &&
      q.readings.contains .continuity)) && grant q "ra"

def RaAffix (q : Query) :=
  (q.stem = .root "nam" ∨ q.stem = .root "kamp" ∨ q.stem = .root "smi" ∨
   q.stem = .root "kam" ∨ q.stem = .root "hiṃs" ∨ q.stem = .root "dīp" ∨
   (q.stem = .root "jas" ∧ q.front.head? = some (.word "nañ") ∧
      Reading.continuity ∈ q.readings)) ∧ Licensed q "ra"

private def ajasra : Query :=
  { stem := .root "jas", front := [.word "nañ"], readings := [.custom,.continuity],
    result := .give [.prior (.word "nañ"),.base (.root "jas"),.krt "ra"] }

-- coverage: 3.2.167 | exactRaAffix | Attach ra to six roots and to nañ with jas in the continuity reading, under 3.2.134
-- reading: 3.2.167 | exactRaAffix | Kāśikā on the seven items including ajasra in kriyāsātatya, preserving present qualified agency | Lexical dhātu, ordered prior elements, intended readings, time, role and proposal | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactRaAffix : RuleExact "3.2.167" raAffix RaAffix := by
  refine ⟨?_, ⟨ajasra, by decide⟩,
    ⟨{ajasra with readings := [.custom]}, by decide⟩⟩
  intro q
  simp [raAffix,RaAffix,grant_iff,and_assoc,or_assoc]

theorem raContrasts :
    raAffix {ajasra with readings := [.continuity]} = false ∧
    raAffix {ajasra with front := [],result := .give [.base (.root "jas"),.krt "ra"]} = false ∧
    raAffix {stem := .root "kamp",readings := [.disposition],result := .give [.base (.root "kamp"),.krt "ra"]} = true := by decide

end

end Panini.Certified.KrtQualifications
