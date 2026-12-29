import Std

/-!
# Local substitutions in Aṣṭādhyāyī 7.3.44–63

The text is from the pinned sūtrapāṭha, rows 3441–3460.
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Readings and examples follow the Kāśikā and, for 49 and 57, Nyāsa.
The Sanskrit Documents references below use the same path for each rule
number in the indicated range. Examples are in SLP1, one character per
sound (A = ā, f = ṛ, W = ṭh, G = gh, Y = ñ, N = ṅ, R = ṇ, B = bh).

The input is a licensed morphological analysis with morpheme boundaries,
meaning and provenance supplied. The four operations select replacements
at a given position. They do not license affixes, generate the remainder
of a derivation or account for all vārttikas and subsequent exceptions.
Lists of alternatives carry no preference order.
-/

namespace Panini.Batch.B173

/-!
## Short a before affixal k and āp

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.44.htm
through https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.49.htm

Use an already shortened vowel when 7.4.13 has applied. The original
feminine āp and the following āp have distinct roles. An āp immediately
after a sup-ending word counts as afterSup even after sup elision. The
mere presence of a sup earlier in a compound does not suffice.
For 46 we restrict to non-root-final y/k outside the tyak/tyap issue.
For 47 the lexical keys cover bare words and selected nañ compounds
(svā in the permitted senses). Other compounds and homonyms are excluded.
-/

inductive Origin where
  | simple
  | yad
  | tad
  | shortenedAp (hasMasculine : Bool)
  deriving DecidableEq

inductive Contact where
  | directAp
  | afterSup
  | noAp
  deriving DecidableEq

inductive Reading where
  | variants
  | acarya
  deriving DecidableEq

/-- The left part ends immediately before the candidate vowel. -/
structure Site where
  left : String
  origin : Origin := .simple
  vowel : Char := 'a'
  next : Char := 'k'
  inSuffix : Bool := true
  contact : Contact := .directAp

/-- Bhastrā, eṣā, ajā, jñā, dvā, svā and selected negative compounds,
identified before their final ā. The contact test handles aneṣā and advā. -/
def namedFem : List String :=
  ["Bastr", "ez", "aj", "jY", "dv", "sv", "aBastr", "anez", "anaj", "ajY", "adv", "asv"]

def preK (reading : Reading) (s : Site) : List Char :=
  if s.vowel = 'a' ∧ s.next = 'k' ∧ s.inSuffix = true ∧ s.contact = .directAp then
    match s.origin with
    | .simple => ['i']
    | .yad | .tad => ['a']
    | .shortenedAp false =>
        match reading with
        | .variants => ['i', 'a']
        | .acarya => ['A']
    | .shortenedAp true =>
        if s.left.toList.getLast? ∈ [some 'y', some 'k'] ∨ s.left ∈ namedFem
        then ['i', 'a'] else ['i']
  else [s.vowel]

/-- Render the local feminine form with the final ā already coalesced. -/
def feminine (left : String) (origin : Origin) (reading := Reading.variants)
    (contact := Contact.directAp) : List String :=
  (preK reading {left, origin, contact}).map fun v => left ++ String.mk [v, 'k', 'A']

-- coverage: 7.3.44 | ordinaryChange | Exact environment for changing an ordinary vowel before an affix consonant in the local model
theorem ordinaryChange (l : String) (v c : Char) (aff : Bool) (ap : Contact) (r : Reading) :
    preK r ⟨l, .simple, v, c, aff, ap⟩ ≠ [v] ↔
      v = 'a' ∧ c = 'k' ∧ aff = true ∧ ap = .directAp := by
  by_cases h : v = 'a'
  · subst v
    simp [preK]
  · simp [preK, h]

theorem ordinaryControls :
    feminine "kAr" .simple = ["kArikA"] ∧
    preK .variants {left := "S", inSuffix := false} = ['a'] ∧
    preK .variants {left := "kAr", contact := .noAp} = ['a'] ∧
    preK .variants {left := "r", vowel := 'A'} = ['A'] ∧
    feminine "bahuparivrAj" .simple .variants .afterSup = ["bahuparivrAjakA"] := by decide

-- coverage: 7.3.45 | pronounBlock | Keep short a in yad and tad sites even with direct āp and affixal k
theorem pronounBlock (l : String) (r : Reading) :
    preK r {left := l, origin := .yad} = ['a'] ∧
    preK r {left := l, origin := .tad} = ['a'] := by
  exact ⟨rfl, rfl⟩

theorem pronounExamples :
    feminine "y" .yad = ["yakA"] ∧ feminine "s" .tad = ["sakA"] := by decide

-- coverage: 7.3.46 | afterYK | Shortening of feminine ā after nonradical y or k allows both i and a where ordinary a gives i
theorem afterYK (l : String) (h : l.toList.getLast? = some 'y' ∨
    l.toList.getLast? = some 'k') :
    preK .variants {left := l, origin := .shortenedAp true} = ['i', 'a'] ∧
    preK .variants {left := l} = ['i'] := by
  simp at h
  rcases h with h | h <;> simp [preK, h]

theorem shorteningExamples :
    feminine "iBy" (.shortenedAp true) = ["iByikA", "iByakA"] ∧
    feminine "cawak" (.shortenedAp true) = ["cawakikA", "cawakakA"] ∧
    feminine "aSv" (.shortenedAp true) = ["aSvikA"] := by decide

-- coverage: 7.3.47 | namedAndNegative | Ajā and anajā share optionality while after-sup contacts in aneṣā and advā block i
theorem namedAndNegative :
    feminine "aj" (.shortenedAp true) = ["ajikA", "ajakA"] ∧
    feminine "anaj" (.shortenedAp true) = ["anajikA", "anajakA"] ∧
    feminine "ajY" (.shortenedAp true) = ["ajYikA", "ajYakA"] ∧
    feminine "anez" (.shortenedAp true) .variants .afterSup = ["anezakA"] ∧
    preK .variants {left := "adv", origin := .shortenedAp true, contact := .afterSup} =
      ['a'] := by decide

-- coverage: 7.3.48 | noMasculineVariants | Two outcomes after shortening feminine ā of a base without masculine use
theorem noMasculineVariants (l : String) :
    feminine l (.shortenedAp false) .variants = [l ++ "ikA", l ++ "akA"] := by rfl

-- coverage: 7.3.49 | acaryaLength | Separate teachers' reading restores ā in the environment of 48
theorem acaryaLength (l : String) :
    feminine l (.shortenedAp false) .acarya = [l ++ "AkA"] := by rfl

theorem cotReadings :
    feminine "Kawv" (.shortenedAp false) = ["KawvikA", "KawvakA"] ∧
    feminine "Kawv" (.shortenedAp false) .acarya = ["KawvAkA"] ∧
    feminine "atiKawv" (.shortenedAp true) = ["atiKawvikA"] := by decide

/-!
## Affix-initial ṭh

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
https://vedicreader.com/v/s/7.3.51

Input to the special-case test is the stem **before** vowel deletion
triggered by ika. The final suffix is separately segmented (empty when
absent) since is/us refer to those particular suffixes. The uk inventory
here omits long ḹ. We exclude uṇādi overrides and the addition for dos.
-/

def kEndings : List (Option Char) :=
  [some 'u', some 'U', some 'f', some 'F', some 'x', some 't']

def thaSuffix (body ending : String) : List Char → List Char
  | 'W' :: rest =>
    if ending = "is" ∨ ending = "us" ∨ (body ++ ending).toList.getLast? ∈ kEndings
    then 'k' :: rest else 'i' :: 'k' :: rest
  | other => other

-- coverage: 7.3.50 | defaultIk | Affix-initial ṭh becomes ik after any unsegmented a-final stem, preserving the affix tail
theorem defaultIk (xs rest : List Char) :
    thaSuffix (String.mk (xs ++ ['a'])) "" ('W' :: rest) = 'i' :: 'k' :: rest := by
  simp [thaSuffix, kEndings]

-- coverage: 7.3.51 | shortKExact | k alone exactly with final suffix is or us or with an uk or t final in the stated inventory
theorem shortKExact (b e : String) (tail : List Char) :
    thaSuffix b e ('W' :: tail) = 'k' :: tail ↔
      e = "is" ∨ e = "us" ∨ (b ++ e).toList.getLast? ∈ kEndings := by
  simp only [thaSuffix]
  split <;> simp_all

theorem suffixControls :
    thaSuffix "sarp" "is" ['W','a'] = ['k','a'] ∧
    thaSuffix "Dan" "us" ['W','a'] = ['k','a'] ∧
    thaSuffix "mAtf" "" ['W','a'] = ['k','a'] ∧
    thaSuffix "yakft" "" ['W','a'] = ['k','a'] ∧
    thaSuffix "maTita" "" ['W','a'] = ['i','k','a'] ∧
    thaSuffix "ASiz" "" ['W','a'] = ['i','k','a'] ∧
    thaSuffix "kaW" "" ['a'] = ['a'] := by decide

/-!
## Velar substitution at the end of a root

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.52.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.53.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.59.htm
through https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.62.htm
https://avg-sanskrit.org/sutras/7-3-63.html

Ghañ represents the ghit class. The nyaṅku group is sampled by the pac
compounds with ac (a-final reading) and aṇ in the Kāśikā. We follow the
sūtra reading of 59. For 60, aj with ṇyat is outside the domain because
of earlier substitution. The scope of 62 is limited to pra and anu.
Only the final consonant is output, leaving grade, internal consonant
alternations, sandhi and 7.3.64 ff. outside this model. For instance the
absence of guṇa in bhuja is a separate fact from the retained j.
-/

def velar : Char → Char
  | 'c' => 'k'
  | 'j' => 'g'
  | 'h' => 'G'
  | x => x

inductive Affix where
  | ghan | nyat | ac | an | other
  deriving DecidableEq

inductive Sense where
  | ordinary | hand | illness | ritualPart | motion
  deriving DecidableEq

structure FinalSite where
  body : String
  last : Char
  affix : Affix
  prior : String := ""
  sense : Sense := .ordinary

def FinalSite.root (s : FinalSite) : String := s.body ++ String.mk [s.last]

def FinalSite.listed (s : FinalSite) : Bool :=
  decide (s.root = "pac" ∧
    ((s.affix = .ac ∧ s.prior ∈ ["dUre", "Pale"]) ∨
     (s.affix = .an ∧ s.prior ∈ ["Sva", "mAMsa", "kapota", "ulUka"])))

def velarSeries : List (Option Char) :=
  [some 'k', some 'K', some 'g', some 'G', some 'N']

def FinalSite.blocked (s : FinalSite) : Bool :=
  decide (s.root.toList.head? ∈ velarSeries ∨ s.root ∈ ["aj", "vraj"] ∨
    (s.affix = .ghan ∧
     ((s.root = "Buj" ∧ s.prior = "" ∧ s.sense = .hand) ∨
      (s.root = "ubj" ∧ s.prior = "ni" ∧ s.sense = .illness) ∨
      (s.root = "yaj" ∧ s.prior ∈ ["pra", "anu"] ∧ s.sense = .ritualPart))) ∨
    (s.root = "vaYc" ∧ s.sense = .motion))

def finalSound (s : FinalSite) : Char :=
  if (s.last = 'c' ∨ s.last = 'j') ∧
     (s.affix = .ghan ∨ s.affix = .nyat ∨ s.listed = true) ∧ s.blocked = false
  then velar s.last else s.last

-- coverage: 7.3.52 | changeFinalIff | Exact change criterion for c or j with ghañ or ṇyat outside the listed extension and exceptions
theorem changeFinalIff (s : FinalSite) (hl : s.listed = false) (hb : s.blocked = false) :
    finalSound s ≠ s.last ↔ (s.last = 'c' ∨ s.last = 'j') ∧
      (s.affix = .ghan ∨ s.affix = .nyat) := by
  simp only [finalSound, hl, hb]
  split
  · next h => rcases h.1 with h' | h' <;> simp_all [velar]
  · simp_all

theorem bothAffixes :
    finalSound ⟨"pa", 'c', .ghan, "", .ordinary⟩ = 'k' ∧
    finalSound ⟨"pa", 'c', .nyat, "", .ordinary⟩ = 'k' ∧
    finalSound ⟨"tya", 'j', .ghan, "", .ordinary⟩ = 'g' ∧
    finalSound ⟨"Bu", 'j', .nyat, "", .ordinary⟩ = 'g' := by decide

-- coverage: 7.3.53 | pacCompounds | Selected first members and ac or aṇ extend k to listed pac compounds
theorem pacCompounds (p : String) :
    (finalSound ⟨"pa", 'c', .ac, p, .ordinary⟩ = 'k' ↔ p = "dUre" ∨ p = "Pale") ∧
    (finalSound ⟨"pa", 'c', .an, p, .ordinary⟩ = 'k' ↔
      p ∈ ["Sva", "mAMsa", "kapota", "ulUka"]) := by
  simp [finalSound, FinalSite.listed, FinalSite.blocked, FinalSite.root, velarSeries, velar]
  constructor
  · by_cases hd : p = "dUre" <;> simp [hd]
  · by_cases hs : p = "Sva"
    · simp [hs]
    by_cases hm : p = "mAMsa"
    · simp [hm]
    by_cases hk : p = "kapota" <;> simp [hs, hm, hk]

-- coverage: 7.3.59 | initialVelarBlocks | Any root beginning in the k series keeps its final sound even with a prefix
theorem initialVelarBlocks (s : FinalSite) (h : s.root.toList.head? ∈ velarSeries) :
    finalSound s = s.last := by
  simp at h
  simp [finalSound, FinalSite.blocked, h]

theorem velarExamples :
    finalSound ⟨"kU", 'j', .ghan, "", .ordinary⟩ = 'j' ∧
    finalSound ⟨"Kar", 'j', .nyat, "", .ordinary⟩ = 'j' ∧
    finalSound ⟨"gar", 'j', .nyat, "", .ordinary⟩ = 'j' := by decide

-- coverage: 7.3.60 | ajVrajBlock | Keep j of aj under ghañ and vraj under ghañ and ṇyat independent of the preceding member
theorem ajVrajBlock (p : String) :
    finalSound ⟨"a", 'j', .ghan, p, .ordinary⟩ = 'j' ∧
    finalSound ⟨"vra", 'j', .ghan, p, .ordinary⟩ = 'j' ∧
    finalSound ⟨"vra", 'j', .nyat, p, .ordinary⟩ = 'j' := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 7.3.61 | handAndIllness | Retain j for ghañ in bhuja as hand and ni plus ubj as illness, contrasted with ordinary bhuj
theorem handAndIllness :
    finalSound ⟨"Bu", 'j', .ghan, "", .hand⟩ = 'j' ∧
    finalSound ⟨"ub", 'j', .ghan, "ni", .illness⟩ = 'j' ∧
    finalSound ⟨"Bu", 'j', .ghan, "", .ordinary⟩ = 'g' := by decide

-- coverage: 7.3.62 | yajContrast | With pra or anu and ghañ the yaj final distinguishes sacrificial components from ordinary uses
theorem yajContrast (p : String) (hp : p = "pra" ∨ p = "anu") :
    finalSound ⟨"ya", 'j', .ghan, p, .ritualPart⟩ = 'j' ∧
    finalSound ⟨"ya", 'j', .ghan, p, .ordinary⟩ = 'g' := by
  rcases hp with rfl | rfl <;> decide

-- coverage: 7.3.63 | vancContrast | In the local ghañ and ṇyat model the motion reading of vañc retains c while the default gives k
theorem vancContrast (a : Affix) (ha : a = .ghan ∨ a = .nyat) :
    finalSound ⟨"vaY", 'c', a, "", .motion⟩ = 'c' ∧
    finalSound ⟨"vaY", 'c', a, "", .ordinary⟩ = 'k' := by
  rcases ha with rfl | rfl <;> decide

/-!
## Initial consonant of the root after reduplication or under 54

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.54.htm
through https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.58.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.57.htm

The head belongs to the lexical root. Thus a ji resulting from jyā
is distinguished from ji 'conquer'. The string to its right supplies
actual adjacency after vowel deletion. Markers belong to the affix of
the root itself. The optional process is the cause of that root's own
preceding reduplicant. Outer derivatives supply neither markers nor a
reduplicant of their own to an embedded han.
-/

inductive Process where
  | san | lit | yan | can
  deriving DecidableEq

def initials (root right : String) (markers : List Char)
    (cause : Option Process) : List Char :=
  let original := root.toList.take 1
  let changed := original.map velar
  if root = "han" ∧ ('Y' ∈ markers ∨ 'R' ∈ markers ∨ right.toList.head? = some 'n'
        ∨ cause ≠ none) then changed
  else if root = "hi" ∧ cause ≠ none ∧ cause ≠ some .can then changed
  else if cause = some .san ∨ cause = some .lit then
    if root = "ji" then changed
    else if root = "ci" then original ++ changed
    else original
  else original

def assemble (left root right : String) (markers : List Char) (cause : Option Process) :
    List String :=
  (initials root right markers cause).map fun c => left ++ String.mk [c] ++ right

-- coverage: 7.3.54 | hanWithoutReduplication | Initial h of han becomes gh for a direct ñ or ṇ marker or immediately following n
theorem hanWithoutReduplication (r : String) (m : List Char) :
    initials "han" r m none = ['G'] ↔
      'Y' ∈ m ∨ 'R' ∈ m ∨ r.toList.head? = some 'n' := by
  by_cases hy : 'Y' ∈ m <;> by_cases hr : 'R' ∈ m <;> simp [initials, velar, hy, hr]

-- coverage: 7.3.55 | ownReduplicant | A preceding reduplicant of han suffices regardless of adjacency or markers
theorem ownReduplicant (r : String) (m : List Char) (p : Process) :
    initials "han" r m (some p) = ['G'] := by
  simp [initials, velar]

-- coverage: 7.3.56 | hiExclusion | Reduplicated hi selects gh except under caṅ in the four-process inventory
theorem hiExclusion (p : Option Process) (r : String) (m : List Char) :
    initials "hi" r m p = ['G'] ↔ p ≠ none ∧ p ≠ some .can := by
  cases p with
  | none => simp [initials]
  | some p => cases p <;> simp [initials, velar]

-- coverage: 7.3.57 | jiObligatory | Only san and liṭ reduplication require g in ji 'conquer' and never in the derived ji of jyā
theorem jiObligatory (p : Option Process) (r : String) (m : List Char) :
    (initials "ji" r m p = ['g'] ↔ p = some .san ∨ p = some .lit) ∧
    initials "jyA" r m p = ['j'] := by
  cases p with
  | none => simp [initials]
  | some p => cases p <;> simp [initials, velar]

-- coverage: 7.3.58 | ciOptional | ci always preserves a c option and permits k exactly in the san and liṭ cases of ji
theorem ciOptional (p : Option Process) (r : String) (m : List Char) :
    'c' ∈ initials "ci" r m p ∧
    ('k' ∈ initials "ci" r m p ↔ initials "ji" r m p = ['g']) := by
  cases p with
  | none => simp [initials]
  | some p => cases p <;> simp [initials, velar]

theorem initialExamples :
    assemble "" "han" "nanti" [] none = ["Gnanti"] ∧
    assemble "" "han" "anti" [] none = ["hanti"] ∧
    assemble "" "han" "Atayati" ['R'] none = ["GAtayati"] ∧
    assemble "ji" "han" "AMsati" [] (some .san) = ["jiGAMsati"] ∧
    assemble "ji" "han" "ananIyizati" [] none = ["jihananIyizati"] ∧
    assemble "praji" "hi" "Izati" [] (some .san) = ["prajiGIzati"] ∧
    assemble "prAjI" "hi" "ayat" [] (some .can) = ["prAjIhayat"] ∧
    assemble "ji" "ji" "Aya" [] (some .lit) = ["jigAya"] ∧
    assemble "ci" "ci" "Izati" [] (some .san) = ["cicIzati", "cikIzati"] ∧
    assemble "ci" "ci" "Aya" [] (some .lit) = ["cicAya", "cikAya"] := by decide

end Panini.Batch.B173
