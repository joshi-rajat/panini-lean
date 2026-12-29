import Std

/-!
# Lengthening at a boundary, Aṣṭādhyāyī 6.3.119–138

Sūtra numbers follow rows 2981–3000 of the pinned text.
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
The Kāśikāvṛtti, ad loc., supplies the readings and contrasts below. In the
Sanskrit Documents edition use the number on the Kāśikā heading, which
sometimes differs from that of the first line of the page.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.119.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.128.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.133.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.138.htm

Each call assumes saṃhitā (6.3.114) and an already analysed junction.
SLP1 strings represent the sounds at this step. Only final a, i, u and ṛ
are mutable. The lexical lists denote the cited items, excluding homonyms.
The output lists the possible **left members** from this fragment alone.
Unchanged output means no lengthening here. This does not license the
combination or predict later suffix changes, accent, or surface sandhi.
-/

namespace Panini.Batch.B150

def longSound : Char → Char
  | 'a' => 'A'
  | 'i' => 'I'
  | 'u' => 'U'
  | 'f' => 'F'
  | c => c

def stretch (sounds : List Char) : List Char :=
  match sounds.reverse with
  | [] => []
  | c :: cs => (longSound c :: cs).reverse

def lengthen (s : String) : String := String.mk (stretch s.toList)

theorem preserveInitial (xs : List Char) (c : Char) :
    stretch (xs ++ [c]) = xs ++ [longSound c] := by
  simp [stretch]

theorem preserveSize (xs : List Char) : (stretch xs).length = xs.length := by
  have h : xs.reverse.length = xs.length := List.length_reverse
  unfold stretch
  cases e : xs.reverse with
  | nil => simpa [e] using h
  | cons c cs => simpa [e] using h

def vowelCount (s : String) : Nat :=
  (s.toList.filter fun c => "aAiIuUfFxXeEoO".toList.contains c).length

def shortIk (s : String) : Bool :=
  match s.toList.reverse with
  | c :: _ => ['i', 'u', 'f'].contains c
  | [] => false

inductive Choice where
  | unchanged | long | both
  deriving DecidableEq, Repr

def Choice.forms (s : String) : Choice → List String
  | .unchanged => [s]
  | .long => [lengthen s]
  | .both => [s, lengthen s]

def whenTrue (b : Bool) : Choice := if b then .long else .unchanged

inductive Register where
  | classical | otherVedic | otherMantra | rc
  deriving BEq, Repr

def Register.mantra (r : Register) : Bool := r == .rc || r == .otherMantra

inductive Sense where
  | general | name | sage | human | artifact
  deriving BEq, Repr

def Sense.isName (x : Sense) : Bool := x == .name || x == .sage

inductive Role where
  | other | preverb | finite | particle
  deriving BEq, Repr

inductive Vibhakti where
  | nom | acc | ins | dat | abl | gen | loc
  deriving BEq, Repr

/-- The right-hand item distinguishes suffix, derivational and lexical
contexts. A bare adjacent word is used for the verse-only tests. -/
inductive Following where
  | matup
  | member (word : String)
  | ghan (derivative : String)
  | replacement (root form : String)
  | kap
  | sup (gramCase : Vibhakti)
  | sun
  | adjacent
  | anc (remaining : String)
  deriving Repr

structure Context where
  register : Register := .classical
  sense : Sense := .general
  role : Role := .other
  ending : Option String := none
  deriving Repr

/-! The ajira exceptions here use the Kāśikā examples, including
haṃsakāraṇḍava as one word. The nine śara words override the syllable
threshold. The four mantra words are an independent route to lengthening. -/

def ajiraWords := ["ajira", "Kadira", "pulina", "haMsakAraRqava", "cakravAka"]

def nameMatup (s : String) : Bool :=
  (vowelCount s > 2 && !ajiraWords.contains s) ||
  ["Sara", "vaMSa", "DUma", "ahi", "kapi", "maRi", "muni", "Suci", "hanu"].contains s

def matupChoice (c : Context) (s : String) : Choice :=
  whenTrue ((c.sense.isName && nameMatup s) ||
    (c.register.mantra && ["soma", "aSva", "indriya", "viSvadevya"].contains s))

/-! For bahulam only the following Kāśikā pairs are modelled. In
particular prāsāda/prākāra in the artificial sense are distinct from
the optional variants in prati-veśa and prati-rodha.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.122.htm
-/

def ghanChoice (c : Context) (s d : String) : Choice :=
  if c.role != .preverb || c.sense == .human || c.sense == .sage then .unchanged
  else if s == "prati" && ["veSa", "roDa"].contains d then .both
  else whenTrue ((s == "vi" && ["kleda", "mArga"].contains d) ||
                 (s == "apa" && d == "mArga") ||
                 (s == "pra" && c.sense == .artifact && ["sAda", "kAra"].contains d))

/-! Assume n-loss already reflected in aṣṭa and śva. The vaha branch
includes the Kāśikā's additional cāru exclusion. For rāṭ we require
that particular form, in accord with the contrast with viśvarājau.
For 6.3.137 the observed list is limited to seven continuations of śva.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.121.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.137.htm
-/

def memberChoice (c : Context) (s t : String) : Choice :=
  whenTrue (
    (t == "vaha" && shortIk s && !["pIlu", "cAru"].contains s) ||
    (t == "kASa" && c.role == .preverb && shortIk s) ||
    (s == "azwa" && (c.sense.isName || c.register != .classical)) ||
    (s == "viSva" &&
      (t == "vasu" || t == "rAw" || (t == "nara" && c.sense.isName) ||
       (t == "mitra" && c.sense == .sage))) ||
    (s == "Sva" &&
      ["danta", "daMzwra", "karRa", "kunda", "varAha", "pucCa", "pada"].contains t))

/-! Ṛc contexts are a subset of mantra contexts here. In 6.3.133,
the analysis of the left word supplies taṅ (the ṅit substitute for tha)
or tra when relevant. We additionally check the actual sounds and
exclude ordinary ta from this route. For 6.3.136 we
restrict to the disyllabic a-final particles of the examples' shape.
6.3.134 operates before the separate ṣatva of suñ.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.135.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.136.htm
-/

def verseChoice (c : Context) (s : String) : Choice :=
  whenTrue (c.register == .rc &&
    (["tu", "nu", "Ga", "makzu", "ku", "uruzya"].contains s ||
     (c.role == .finite && c.ending == some "taN" && s.toList.reverse.take 2 == ['a','t']) ||
     (c.ending == some "tra" && s.toList.reverse.take 3 == ['a','r','t']) ||
     ((c.role == .finite || c.role == .particle) && vowelCount s == 2 &&
       s.toList.reverse.head? == some 'a')))

/-- Select one analysed boundary at a time. For kap, the caller supplies
a compound whose final constituent is segmented as citi when so spelled.
For dā and añc the caller supplies the current form of the right member. -/
def choose (c : Context) (s : String) : Following → Choice
  | .matup => matupChoice c s
  | .member t => memberChoice c s t
  | .ghan d => ghanChoice c s d
  | .replacement root form =>
    whenTrue (c.role == .preverb && shortIk s && root == "dA" && form.toList.head? == some 't')
  | .kap => whenTrue (s.toList.reverse.take 4 == "citi".toList.reverse)
  | .sup k => whenTrue (c.register.mantra && s == "ozaDi" && k != .nom)
  | .sun => whenTrue (c.register == .rc && shortIk s)
  | .adjacent => verseChoice c s
  | .anc form => whenTrue (form == "c")

def forms (s : String) (f : Following) (c : Context := {}) : List String :=
  (choose c s f).forms s

theorem outputShape (c : Context) (s y : String) (f : Following)
    (hy : y ∈ forms s f c) : y = s ∨ y = lengthen s := by
  unfold forms at hy
  generalize choose c s f = grade at hy
  cases grade <;> simp [Choice.forms] at hy
  · exact Or.inl hy
  · exact Or.inr hy
  · exact hy

/-- In every branch, including the optional one, the only possible
change anywhere in the input string is the final sound's quantity. -/
theorem outputLocality (c : Context) (f : Following) (xs : List Char) (a : Char)
    (y : String) (hy : y ∈ forms (String.mk (xs ++ [a])) f c) :
    y.toList = xs ++ [a] ∨ y.toList = xs ++ [longSound a] := by
  rcases outputShape c _ _ f hy with h | h
  · exact Or.inl (by rw [h] <;> rfl)
  · right
    rw [h]
    exact preserveInitial xs a

def named : Context := { sense := .name }
def preverb : Context := { role := .preverb }
def verse : Context := { register := .rc }
def mantra : Context := { register := .otherMantra }

theorem regularName (s : String)
    (many : 2 < vowelCount s) (notListed : ajiraWords.contains s = false) :
    forms s .matup named = [lengthen s] := by
  have eligible : nameMatup s = true := by
    unfold nameMatup
    rw [notListed]
    simp [many]
  unfold forms choose matupChoice
  rw [eligible]
  rfl

theorem noHumanGhan (s d : String) :
    forms s (.ghan d) {preverb with sense := .human} = [s] := by rfl

-- coverage: 6.3.119 | multisyllabicName | More than two vowels before matup in names with sampled ajira exclusions
theorem multisyllabicName :
    forms "udumbara" .matup named = ["udumbarA"] ∧
    forms "amara" .matup named = ["amarA"] ∧
    forms "vrIhi" .matup named = ["vrIhi"] ∧
    forms "ajira" .matup named = ["ajira"] ∧
    forms "Kadira" .matup named = ["Kadira"] ∧
    forms "valaya" .matup = ["valaya"] := by decide

-- coverage: 6.3.120 | shortName | The śara group bypasses the vowel count only in names in ordinary speech
theorem shortName :
    vowelCount "Sara" = 2 ∧ forms "Sara" .matup named = ["SarA"] ∧
    forms "vaMSa" .matup named = ["vaMSA"] ∧ forms "muni" .matup named = ["munI"] ∧
    forms "hanu" .matup named = ["hanU"] ∧ forms "Sara" .matup = ["Sara"] := by decide

-- coverage: 6.3.121 | beforeVaha | Short ik before vaha with pīlu and cāru exclusions
theorem beforeVaha :
    forms "fzi" (.member "vaha") = ["fzI"] ∧
    forms "kapi" (.member "vaha") = ["kapI"] ∧
    forms "piRqa" (.member "vaha") = ["piRqa"] ∧
    forms "pIlu" (.member "vaha") = ["pIlu"] ∧
    forms "cAru" (.member "vaha") = ["cAru"] := by decide

-- coverage: 6.3.122 | ghanVariation | Attested fixed, sense-dependent and optional lengthening of select preverbs
theorem ghanVariation :
    forms "vi" (.ghan "mArga") preverb = ["vI"] ∧
    forms "pra" (.ghan "sAra") preverb = ["pra"] ∧
    forms "pra" (.ghan "sAda") {preverb with sense := .artifact} = ["prA"] ∧
    forms "pra" (.ghan "sAda") preverb = ["pra"] ∧
    forms "prati" (.ghan "roDa") preverb = ["prati", "pratI"] ∧
    forms "prati" (.ghan "roDa") {preverb with sense := .human} = ["prati"] := by decide

-- coverage: 6.3.123 | beforeKasa | An ik-final preverb before the independent kāśa member
theorem beforeKasa :
    forms "ni" (.member "kASa") preverb = ["nI"] ∧
    forms "anu" (.member "kASa") preverb = ["anU"] ∧
    forms "pra" (.member "kASa") preverb = ["pra"] ∧
    forms "ni" (.member "kASa") = ["ni"] := by decide

-- coverage: 6.3.124 | beforeDaReplacement | Both the root dā and the t-initial substitute are required after an ik preverb
theorem beforeDaReplacement :
    forms "ni" (.replacement "dA" "tta") preverb = ["nI"] ∧
    forms "pari" (.replacement "dA" "tta") preverb = ["parI"] ∧
    forms "pra" (.replacement "dA" "tta") preverb = ["pra"] ∧
    forms "vi" (.replacement "tf" "tIrRa") preverb = ["vi"] ∧
    forms "su" (.replacement "dA" "datta") preverb = ["su"] := by decide

-- coverage: 6.3.125 | eightNames | Aṣṭa after n-loss in names compared with an ordinary compound
theorem eightNames :
    forms "azwa" (.member "vakra") named = ["azwA"] ∧
    forms "azwa" (.member "pada") named = ["azwA"] ∧
    forms "azwa" (.member "putra") = ["azwa"] := by decide

-- coverage: 6.3.126 | vedicEight | Vedic aṣṭa before a compound member without the name condition
theorem vedicEight :
    forms "azwa" (.member "kapAla") {register := .otherVedic} = ["azwA"] ∧
    forms "azwa" (.member "hiraRyA") verse = ["azwA"] ∧
    forms "azwa" (.member "kapAla") = ["azwa"] := by decide

-- coverage: 6.3.127 | citiWithKap | Final constituent citi lengthens before kap in the cited compound pattern
theorem citiWithKap :
    forms "ekaciti" .kap = ["ekacitI"] ∧ forms "dviciti" .kap = ["dvicitI"] ∧
    forms "triciti" .kap = ["tricitI"] ∧ forms "ekaciti" (.member "ka") = ["ekaciti"] := by decide

-- coverage: 6.3.128 | visvaVasuRat | Viśva before vasu and the actual form rāṭ, excluding rājau
theorem visvaVasuRat (c : Context) :
    forms "viSva" (.member "vasu") c = ["viSvA"] ∧
    forms "viSva" (.member "rAw") c = ["viSvA"] ∧
    forms "viSva" (.member "rAjO") c = ["viSva"] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 6.3.129 | visvaNara | Viśva before nara distinguishes a name from a descriptive compound
theorem visvaNara :
    forms "viSva" (.member "nara") named = ["viSvA"] ∧
    forms "viSva" (.member "nara") = ["viSva"] := by decide

-- coverage: 6.3.130 | visvaMitra | Viśva before mitra lengthens for the sage but a name alone does not suffice
theorem visvaMitra :
    forms "viSva" (.member "mitra") {sense := .sage} = ["viSvA"] ∧
    forms "viSva" (.member "mitra") named = ["viSva"] := by decide

-- coverage: 6.3.131 | mantraMatup | Mantra extension for four specified stems before matup
theorem mantraMatup :
    forms "soma" .matup mantra = ["somA"] ∧ forms "aSva" .matup mantra = ["aSvA"] ∧
    forms "indriya" .matup mantra = ["indriyA"] ∧
    forms "viSvadevya" .matup mantra = ["viSvadevyA"] ∧
    forms "soma" .matup = ["soma"] ∧ forms "soma" .kap mantra = ["soma"] := by decide

-- coverage: 6.3.132 | osadhiCases | Oṣadhi before non-first case endings in mantras for all seven case classes
theorem osadhiCases (k : Vibhakti) :
    forms "ozaDi" (.sup k) mantra = (if k == .nom then ["ozaDi"] else ["ozaDI"]) ∧
    forms "ozaDi" (.sup k) = ["ozaDi"] := by cases k <;> decide

-- coverage: 6.3.133 | verseWords | Selected whole words, marked taṅ and tra in ṛc with non-ṛc and unmarked controls
theorem verseWords :
    forms "tu" .adjacent verse = ["tU"] ∧ forms "nu" .adjacent verse = ["nU"] ∧
    forms "Ga" .adjacent verse = ["GA"] ∧ forms "makzu" .adjacent verse = ["makzU"] ∧
    forms "ku" .adjacent verse = ["kU"] ∧ forms "uruzya" .adjacent verse = ["uruzyA"] ∧
    forms "Barata" .adjacent {verse with role := .finite, ending := some "taN"} = ["BaratA"] ∧
    forms "SfRota" .adjacent {verse with role := .finite, ending := some "ta"} = ["SfRota"] ∧
    forms "atra" .adjacent {verse with ending := some "tra"} = ["atrA"] ∧
    forms "tu" .adjacent mantra = ["tu"] := by decide

-- coverage: 6.3.134 | beforeSun | Short ik before the particle suñ in an ṛc, before retroflexion
theorem beforeSun :
    forms "aBi" .sun verse = ["aBI"] ∧ forms "u" .sun verse = ["U"] ∧
    forms "aBi" .adjacent verse = ["aBi"] ∧ forms "aBi" .sun = ["aBi"] ∧
    forms "a" .sun verse = ["a"] := by decide

-- coverage: 6.3.135 | verseFinite | Finite forms in ṛc with both two vowels and a final a
theorem verseFinite :
    forms "vidma" .adjacent {verse with role := .finite} = ["vidmA"] ∧
    forms "Bavata" .adjacent {verse with role := .finite} = ["Bavata"] ∧
    forms "vakzi" .adjacent {verse with role := .finite} = ["vakzi"] ∧
    forms "vidma" .adjacent {role := .finite} = ["vidma"] := by decide

-- coverage: 6.3.136 | verseParticles | Disyllabic a-final nipātas eva and accha in an ṛc
theorem verseParticles :
    forms "eva" .adjacent {verse with role := .particle} = ["evA"] ∧
    forms "acCa" .adjacent {verse with role := .particle} = ["acCA"] ∧
    forms "eva" .adjacent {role := .particle} = ["eva"] := by decide

-- coverage: 6.3.137 | attestedDogCompounds | Selected attested śva compounds after n-loss with a lexical boundary
theorem attestedDogCompounds :
    forms "Sva" (.member "danta") = ["SvA"] ∧ forms "Sva" (.member "karRa") = ["SvA"] ∧
    forms "Sva" (.member "pada") = ["SvA"] ∧ forms "Sva" (.member "nara") = ["Sva"] ∧
    forms "viSva" (.member "pada") = ["viSva"] := by decide

-- coverage: 6.3.138 | residualAnc | Final i and u lengthen before residual c of añc, distinguished by provenance
theorem residualAnc :
    forms "daDi" (.anc "c") = ["daDI"] ∧ forms "maDu" (.anc "c") = ["maDU"] ∧
    forms "daDi" (.anc "aYc") = ["daDi"] ∧ forms "daDi" (.member "c") = ["daDi"] := by decide

end Panini.Batch.B150
