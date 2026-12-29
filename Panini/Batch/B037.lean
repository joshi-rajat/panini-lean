import Std

/-!
# Local kṛtya formations, 3.1.102–121

Numbering and text follow the pinned sūtrapāṭha
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt .
The semantic restrictions, examples and competing forms are taken from the
Kāśikāvṛtti ad 3.1.102–121, in particular its reading of mṛṣā + vad at 114
and its discussion of the two different defaults at 120.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/

The input is a local analysis with an identified root and reading. We
compute alternatives within the specified contrasts only. An empty output
means no special formation here. The caller handles syntax and inflection.
Outputs are unaccented IAST stems. Some examples include the feminine ā.
The few stem allomorphs are local data, with no general claim about grading,
markers, accents, lexical productivity or competition with other kṛt rules.
-/

namespace Panini.Batch.B037

inductive Affix where
  | yat | kyap | nyat
  deriving DecidableEq, Repr

abbrev Form := Affix × String

/-- Each entry of the list is a segment, so e.g. dh occupies one position.
The shared realization adds t after a short vowel before the p-it affix
kyap, as in the examples of 6.1.71. See the Kāśikā and Laghu-Siddhānta-Kaumudī at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm . -/
def realize (a : Affix) (left : String) (base : List String) (fem := false) : Form :=
  let insertT := a = .kyap ∧ base.getLast? ∈ [some "a", some "i", some "u", some "ṛ", some "ḷ"]
  (a, left ++ String.join base ++ (if insertT then "t" else "") ++
    (if fem then "yā" else "ya"))

def replaceFinal (base : List String) (x : String) : List String :=
  base.dropLast ++ [x]

theorem replaceFinal_preserves (xs : List String) (x y : String) :
    replaceFinal (xs ++ [x]) y = xs ++ [y] := by
  simp [replaceFinal]

/-! ## Restricted yat, 102–105

The three frames distinguish a bare root, a single upa and privative nañ.
The first-pregnancy reading is feminine. The association reading is agentive.
The timing flag is relevant only in 104. -/

inductive YRoot where
  | vah | r | sr | jr
  deriving DecidableEq

inductive Frame where
  | bare | upa | negative
  deriving DecidableEq

inductive Reading where
  | instrument | owner | vaisya | firstConception | association | other
  deriving DecidableEq

def yatSpecial (root : YRoot) (f : Frame) (s : Reading) (timely : Bool) : Option Form :=
  match root, f with
  | .vah, .bare =>
    if s = .instrument then some (realize .yat "" ["v","a","h"]) else none
  | .r, .bare =>
    if s = .owner ∨ s = .vaisya then some (realize .yat "" ["a","r"]) else none
  | .sr, .upa =>
    if s = .firstConception ∧ timely then some (realize .yat "upa" ["s","a","r"] true) else none
  | .jr, .negative =>
    if s = .association then some (realize .yat "a" ["j","a","r"]) else none
  | _, _ => none

-- coverage: 3.1.102 | instrumentalVah | The unprefixed instrumental reading alone gives the special short-vowel vahya in three frames.
theorem instrumentalVah (f : Frame) (s : Reading) :
    yatSpecial .vah f s false = some (.yat, "vahya") ↔
      f = .bare ∧ s = .instrument := by
  cases f <;> cases s <;> decide

-- coverage: 3.1.103 | twoAryaReadings | Both the owner and vaiśya readings yield arya from bare ṛ, ignoring accent.
theorem twoAryaReadings (f : Frame) (s : Reading) :
    yatSpecial .r f s false = some (.yat, "arya") ↔
      f = .bare ∧ (s = .owner ∨ s = .vaisya) := by
  cases f <;> cases s <;> decide

-- coverage: 3.1.104 | timelyConception | Feminine upasaryā requires upa, readiness and the first-conception reading.
theorem timelyConception (f : Frame) (s : Reading) (ready : Bool) :
    yatSpecial .sr f s ready = some (.yat, "upasaryā") ↔
      f = .upa ∧ s = .firstConception ∧ ready = true := by
  cases f <;> cases s <;> cases ready <;> decide

-- coverage: 3.1.105 | privativeAssociation | For the agentive use, require both privative nañ and association to form ajarya.
theorem privativeAssociation (f : Frame) (s : Reading) :
    yatSpecial .jr f s false = some (.yat, "ajarya") ↔
      f = .negative ∧ s = .association := by
  cases f <;> cases s <;> decide

/-! ## A shared upapada condition, 106–108 and the exception in 114

Represent only the illustrated left members, with final a or ā. The vad
branch uses the reduced base ud before kyap, with a/ā + u coalescing to o.
We leave the debate over the semantic role of vad aside and test bhāva
explicitly for bhū and han. For the comparison see
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.106.htm .
-/

inductive Nominal where
  | brahma | satya | mrsa | deva | asva
  deriving DecidableEq

def Nominal.onset : Nominal → String
  | .brahma => "brahm"
  | .satya => "saty"
  | .mrsa => "mṛṣ"
  | .deva => "dev"
  | .asva => "aśv"

def Nominal.full (n : Nominal) : String :=
  n.onset ++ (if n = .mrsa then "ā" else "a")

def withSup (n : Option Nominal) (prefixed : Bool) (make : Nominal → List Form) : List Form :=
  match n with
  | none => []
  | some z => if prefixed then [] else make z

def vadForms (n : Option Nominal) (prefixed : Bool) : List Form :=
  withSup n prefixed fun z =>
    let kyap := realize .kyap z.onset ["o","d"]
    let yat := realize .yat z.full ["v","a","d"]
    if z = .mrsa then [kyap] else [kyap, yat]

inductive ActionRoot where
  | bhu | han
  deriving DecidableEq

def actionForms (r : ActionRoot) (n : Option Nominal) (prefixed bhava : Bool) : List Form :=
  withSup n prefixed fun z =>
    if bhava then
      match r with
      | .bhu => [realize .kyap z.full ["bh","ū"]]
      | .han => [realize .kyap z.full (replaceFinal ["h","a","n"] "t") true]
    else []

-- coverage: 3.1.106 | vadDoublet | Kyap and yat alternate for the ordinary unprefixed suP cases, subject to the mṛṣā restriction.
theorem vadDoublet (n : Option Nominal) (p : Bool) :
    ((vadForms n p).map Prod.fst = [.kyap, .yat] ↔
      n ≠ none ∧ p = false ∧ n ≠ some .mrsa) ∧
    (vadForms n p = [] ↔ n = none ∨ p = true) := by
  cases n with
  | none => cases p <;> decide
  | some z => cases z <;> cases p <;> decide

theorem ordinaryVadStems :
    vadForms (some .brahma) false = [(.kyap, "brahmodya"), (.yat, "brahmavadya")] ∧
    vadForms (some .satya) false = [(.kyap, "satyodya"), (.yat, "satyavadya")] := by
  decide

theorem actionGate (r : ActionRoot) (n : Option Nominal) (p b : Bool) :
    ((actionForms r n p b).map Prod.fst = [.kyap] ↔
      n ≠ none ∧ p = false ∧ b = true) ∧
    .yat ∉ (actionForms r n p b).map Prod.fst := by
  cases n with
  | none => simp [actionForms, withSup]
  | some z =>
    cases r <;> cases p <;> cases b <;> simp [actionForms, withSup, realize]

-- coverage: 3.1.107 | bhuBhava | With brahma or deva and bhū, require bhāva and no preverb, giving just kyap.
theorem bhuBhava (p b : Bool) :
    (actionForms .bhu (some .brahma) p b = [(.kyap, "brahmabhūya")] ↔
      p = false ∧ b = true) ∧
    actionForms .bhu (some .deva) false true = [(.kyap, "devabhūya")] ∧
    actionForms .bhu none p b = [] := by
  cases p <;> cases b <;> decide

-- coverage: 3.1.108 | hanBhava | Under the bhāva and suP conditions replace final n by t before kyap, with feminine realization.
theorem hanBhava (p b : Bool) :
    (actionForms .han (some .brahma) p b = [(.kyap, "brahmahatyā")] ↔
      p = false ∧ b = true) ∧
    actionForms .han (some .asva) false true = [(.kyap, "aśvahatyā")] ∧
    actionForms .han none p b = [] := by
  cases p <;> cases b <;> decide

/-- The mṛṣā + vad member of 114 suppresses the competing yat of 106. -/
theorem mrsaOverridesVad (n : Nominal) :
    ((vadForms (some n) false).map Prod.fst = [.kyap] ↔ n = .mrsa) ∧
    vadForms (some .mrsa) false = [(.kyap, "mṛṣodya")] := by
  cases n <;> decide

/-! ## Selection by root and by penultimate segment, 109–113, 120

At 109 the upapada, preverb and bhāva restrictions of 108 cease. We use
the Kāśikā's distinction between vṛñ and vṛṅ, read śiṣ as the prepared
allomorph of śās and take the illustrated ā + dṛṅ.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.109.htm
-/

inductive ListedRoot where
  | iN | stu | sas | vrNj | vrNg | drNg | jus
  deriving DecidableEq

def listedKyap (root : ListedRoot) : Option Form :=
  let base := match root with
    | .iN => ["i"]
    | .stu => ["s","t","u"]
    | .sas => ["ś","i","ṣ"]
    | .vrNj | .vrNg => ["v","ṛ"]
    | .drNg => ["d","ṛ"]
    | .jus => ["j","u","ṣ"]
  if root = .vrNg then none else
    some (realize .kyap (if root = .drNg then "ā" else "") base)

-- coverage: 3.1.109 | listedStems | Realize kyap including t after short final vowels, with vṛñ accepted and the homophonous vṛṅ excluded.
theorem listedStems (root : ListedRoot) :
    (listedKyap root = none ↔ root = .vrNg) ∧
    ([.iN, .stu, .sas, .vrNj, .drNg, .jus].filterMap listedKyap =
      [(.kyap, "itya"), (.kyap, "stutya"), (.kyap, "śiṣya"), (.kyap, "vṛtya"),
       (.kyap, "ādṛtya"), (.kyap, "juṣya")]) := by
  constructor
  · cases root <;> decide
  · decide

/-- Use underlying kṛp before lateralization, as in the Nyāsa ad 110.
The two exception spellings here identify single roots in this fragment.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.110.htm -/
def upadhaKyap (xs : List String) : Bool :=
  decide (xs.reverse[1]? = some "ṛ" ∧ xs ≠ ["k","ṛ","p"] ∧ xs ≠ ["c","ṛ","t"])

-- coverage: 3.1.110 | penultimateShortR | Detect a short ṛ one segment before the end with the two lexical exceptions, before optionality.
theorem penultimateShortR (xs : List String) (v last : String) :
    upadhaKyap (xs ++ [v, last]) = true ↔
      v = "ṛ" ∧ xs ++ [v, last] ≠ ["k","ṛ","p"] ∧ xs ++ [v, last] ≠ ["c","ṛ","t"] := by
  simp [upadhaKyap]

inductive RRoot where
  | vrt | vrdh | krp | crt | longKrt | mrj | kr | vrs
  deriving DecidableEq

def RRoot.segments : RRoot → List String
  | .vrt => ["v","ṛ","t"]
  | .vrdh => ["v","ṛ","dh"]
  | .krp => ["k","ṛ","p"]
  | .crt => ["c","ṛ","t"]
  | .longKrt => ["k","ṝ","t"]
  | .mrj => ["m","ṛ","j"]
  | .kr => ["k","ṛ"]
  | .vrs => ["v","ṛ","ṣ"]

/-- Prepared grades for ṇyat. The two regular vṛt and vṛdh entries are
unreachable in the ṇyat branch of the local selector. -/
def RRoot.nyatBase : RRoot → List String
  | .vrt => ["v","a","r","t"]
  | .vrdh => ["v","a","r","dh"]
  | .krp => ["k","a","l","p"]
  | .crt => ["c","a","r","t"]
  | .longKrt => ["k","ī","r","t"]
  | .mrj => ["m","ā","r","g"]
  | .kr => ["k","ā","r"]
  | .vrs => ["v","a","r","ṣ"]

def RRoot.initial (root : RRoot) : Affix :=
  if upadhaKyap root.segments then .kyap else .nyat

def RRoot.choices (root : RRoot) : List Affix :=
  match root with
  | .mrj | .kr | .vrs => [.kyap, .nyat]
  | _ => [root.initial]

def RRoot.stems (root : RRoot) (left : String) : List Form :=
  root.choices.map fun a =>
    realize a left (if a = .kyap then root.segments else root.nyatBase)

theorem regularAndExcluded :
    RRoot.vrt.stems "" = [(.kyap, "vṛtya")] ∧
    RRoot.vrdh.stems "" = [(.kyap, "vṛdhya")] ∧
    RRoot.krp.stems "" = [(.nyat, "kalpya")] ∧
    RRoot.crt.stems "" = [(.nyat, "cartya")] ∧
    RRoot.longKrt.stems "" = [(.nyat, "kīrtya")] ∧
    upadhaKyap ["ṛ"] = false := by
  decide

theorem optionalityPreservesDefault (root : RRoot) :
    root.initial ∈ root.choices ∧ root.choices.Nodup ∧
    (root.choices.length = 2 ↔ root = .mrj ∨ root = .kr ∨ root = .vrs) := by
  cases root <;> decide

-- coverage: 3.1.113 | mrjOptional | The penultimate ṛ first selects kyap for mṛj, then optionality adds the ṇyat alternative with pari.
theorem mrjOptional :
    RRoot.mrj.initial = .kyap ∧
    RRoot.mrj.stems "pari" = [(.kyap, "parimṛjya"), (.nyat, "parimārgya")] := by
  decide

-- coverage: 3.1.120 | twoDefaults | Kṛ and vṛṣ have opposite initial suffixes but both offer kyap and ṇyat after the optional rule.
theorem twoDefaults :
    RRoot.kr.initial = .nyat ∧ RRoot.vrs.initial = .kyap ∧
    RRoot.kr.stems "" = [(.kyap, "kṛtya"), (.nyat, "kārya")] ∧
    RRoot.vrs.stems "" = [(.kyap, "vṛṣya"), (.nyat, "varṣya")] := by
  decide

/-- The local a + ī contraction following replacement of final n in khan.
See the Nyāsa at https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.111.htm . -/
def contractFinal (base : List String) : List String :=
  match base.reverse with
  | "ī" :: "a" :: xs => xs.reverse ++ ["e"]
  | _ => base

def khanBase := replaceFinal ["kh","a","n"] "ī"

-- coverage: 3.1.111 | khanReplacement | In khan replace final n with ī, contract a plus ī, then realize kheya with kyap.
theorem khanReplacement (xs : List String) :
    contractFinal (replaceFinal (xs ++ ["a","n"]) "ī") = xs ++ ["e"] ∧
    khanBase = ["kh","a","ī"] ∧
    realize .kyap "" (contractFinal khanBase) = (.kyap, "kheya") := by
  constructor
  · simp [contractFinal, replaceFinal]
  · decide

/-- The simple masculine contrast of the Kāśikā. Excludes sam + bhṛ
and the separate discussion of feminine bhāryā. -/
def bhrStem (name : Bool) : Form :=
  if name then realize .nyat "" ["bh","ā","r"] else realize .kyap "" ["bh","ṛ"]

-- coverage: 3.1.112 | bhrCommon | For bare bhṛñ contrast masculine common bhṛtya and the name Bhārya.
theorem bhrCommon (name : Bool) :
    (bhrStem name = (.kyap, "bhṛtya") ↔ name = false) ∧
    (bhrStem name = (.nyat, "bhārya") ↔ name = true) := by
  cases name <;> decide

/-! ## The lexical series at 114

The inputs identify the root, left member and use. The long vowel in
rājasūya and the two analyses of sūrya are local to these lexical items.
Here the sṛ analysis bundles the vocalic change, accompanying r and
lengthening together. For the saṃjñā of gup and the contrast between
karmakartṛ and ordinary karman in pac see the Kāśikā and Bālamanoramā at
https://avg-sanskrit.org/sutras/3-1-114.html .
-/

inductive FixedRoot where
  | su | longSu | sr | vad | ruc | gup | pac | vyath
  deriving DecidableEq

inductive LeftMember where
  | bare | raja | mrsa | krsta | negative
  deriving DecidableEq

inductive FixedUse where
  | sacrifice | solar | speech | agent | designation | patientAgent | patient
  deriving DecidableEq

def lexicalSeries (root : FixedRoot) (left : LeftMember) (s : FixedUse) : List Form :=
  match root, left, s with
  | .su, .raja, .sacrifice => [realize .kyap "rāja" (replaceFinal ["s","u"] "ū")]
  | .longSu, .bare, .solar => [realize .kyap "" (["s","ū"] ++ ["r"])]
  | .sr, .bare, .solar => [realize .kyap "" (replaceFinal ["s","ṛ"] "ū" ++ ["r"])]
  | .vad, .mrsa, .speech => vadForms (some .mrsa) false
  | .ruc, .bare, .agent => [realize .kyap "" ["r","u","c"]]
  | .gup, .bare, .designation => [realize .kyap "" ("k" :: ["g","u","p"].tail)]
  | .gup, .bare, .patient => [realize .nyat "" ["g","o","p"]]
  | .pac, .krsta, .patientAgent => [realize .kyap "kṛṣṭa" ["p","a","c"]]
  | .pac, .krsta, .patient => [realize .nyat "kṛṣṭa" ["p","ā","k"]]
  | .vyath, .negative, .agent => [realize .kyap "a" ["v","y","a","th"]]
  | _, _, _ => []

theorem lexicalRoleContrast (s : FixedUse) :
    (lexicalSeries .gup .bare s = [(.kyap, "kupya")] ↔ s = .designation) ∧
    (lexicalSeries .pac .krsta s = [(.kyap, "kṛṣṭapacya")] ↔ s = .patientAgent) ∧
    (lexicalSeries .vyath .negative s = [(.kyap, "avyathya")] ↔ s = .agent) ∧
    (lexicalSeries .ruc .bare s = [(.kyap, "rucya")] ↔ s = .agent) := by
  cases s <;> decide

theorem lexicalFrameContrast (left : LeftMember) :
    (lexicalSeries .su left .sacrifice = [(.kyap, "rājasūya")] ↔ left = .raja) ∧
    (lexicalSeries .vad left .speech = [(.kyap, "mṛṣodya")] ↔ left = .mrsa) ∧
    (lexicalSeries .vyath left .agent = [(.kyap, "avyathya")] ↔ left = .negative) := by
  cases left <;> decide

-- coverage: 3.1.114 | lexicalKyap | Seven fixed kyap stems in selected frames, with two solar analyses and ordinary gup and pac controls.
theorem lexicalKyap :
    lexicalSeries .su .raja .sacrifice = [(.kyap, "rājasūya")] ∧
    lexicalSeries .longSu .bare .solar = [(.kyap, "sūrya")] ∧
    lexicalSeries .sr .bare .solar = lexicalSeries .longSu .bare .solar ∧
    lexicalSeries .vad .mrsa .speech = [(.kyap, "mṛṣodya")] ∧
    lexicalSeries .ruc .bare .agent = [(.kyap, "rucya")] ∧
    lexicalSeries .gup .bare .designation = [(.kyap, "kupya")] ∧
    lexicalSeries .pac .krsta .patientAgent = [(.kyap, "kṛṣṭapacya")] ∧
    lexicalSeries .vyath .negative .agent = [(.kyap, "avyathya")] ∧
    lexicalSeries .gup .bare .patient = [(.nyat, "gopya")] ∧
    lexicalSeries .pac .krsta .patient = [(.nyat, "kṛṣṭapākya")] := by
  decide

/-! ## Lexical contrasts, 115–117

The two river names have agent readings. The nakṣatra names have locus
readings. We use the spelling siddhya of the pinned text and prepare the
exceptional clusters of uddhya and siddhya lexically. Compare
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.115.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.116.htm .
-/

inductive NameRoot where
  | bhid | ujjh | pus | sidh
  deriving DecidableEq

inductive Denotation where
  | river | nakshatra | other
  deriving DecidableEq

inductive Role where
  | agent | locus | patient
  deriving DecidableEq

def namedKyap (root : NameRoot) (d : Denotation) (role : Role) : Option Form :=
  let fits : Bool := match root with
    | .bhid | .ujjh => d == .river && role == .agent
    | .pus | .sidh => d == .nakshatra && role == .locus
  let base := match root with
    | .bhid => ["bh","i","d"]
    | .ujjh => ["u","d","dh"]
    | .pus => ["p","u","ṣ"]
    | .sidh => ["s","i","d","dh"]
  if fits = true then some (realize .kyap "" base) else none

-- coverage: 3.1.115 | riverNames | Agentive river uses select bhidya and the irregular uddhya, excluding the other denotations and roles.
theorem riverNames (d : Denotation) (role : Role) :
    (namedKyap .bhid d role = some (.kyap, "bhidya") ↔ d = .river ∧ role = .agent) ∧
    (namedKyap .ujjh d role = some (.kyap, "uddhya") ↔ d = .river ∧ role = .agent) := by
  cases d <;> cases role <;> decide

-- coverage: 3.1.116 | mansionNames | Require the locus reading of a lunar mansion for the special puṣya and siddhya stems.
theorem mansionNames (d : Denotation) (role : Role) :
    (namedKyap .pus d role = some (.kyap, "puṣya") ↔ d = .nakshatra ∧ role = .locus) ∧
    (namedKyap .sidh d role = some (.kyap, "siddhya") ↔ d = .nakshatra ∧ role = .locus) := by
  cases d <;> cases role <;> decide

inductive ObjectRoot where
  | pu | ni | ji
  deriving DecidableEq

inductive Referent where
  | munja | kalka | hali | other
  deriving DecidableEq

/-- Pair the two lists in order, with vi limited to the first two roots.
Only the patient reading and the exceptional kyap series are treated.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.117.htm -/
def objectPairs : List ((Bool × ObjectRoot) × Referent) :=
  List.zip [(true, .pu), (true, .ni), (false, .ji)] [.munja, .kalka, .hali]

def objectKyap (vi : Bool) (root : ObjectRoot) (ref : Referent) : Option Form :=
  let base := match root with
    | .pu => ["p","ū"]
    | .ni => ["n","ī"]
    | .ji => ["j","i"]
  if ((vi, root), ref) ∈ objectPairs then
    some (realize .kyap (if vi then "vi" else "") base)
  else none

-- coverage: 3.1.117 | matchedObjects | Compute the three ordered correspondences and reject mismatched meanings or misplaced vi.
theorem matchedObjects (vi : Bool) (ref : Referent) :
    (objectKyap vi .pu ref = some (.kyap, "vipūya") ↔ vi = true ∧ ref = .munja) ∧
    (objectKyap vi .ni ref = some (.kyap, "vinīya") ↔ vi = true ∧ ref = .kalka) ∧
    (objectKyap vi .ji ref = some (.kyap, "jitya") ↔ vi = false ∧ ref = .hali) := by
  cases vi <;> cases ref <;> decide

/-! ## Two ways to license grah + kyap, 118–119

The register condition in 118 does not restrict the semantic cases in 119.
The feminine condition applies to the outside reading. We supply only the
preverb, leaving any nominal compounded on the left and further suffixes
outside this calculation. See the Kāśikā and Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.119.htm .
-/

inductive Preverb where
  | absent | pra | ava | prati | api
  deriving DecidableEq

def Preverb.text : Preverb → String
  | .absent => ""
  | .pra => "pra"
  | .ava => "ava"
  | .prati => "prati"
  | .api => "api"

inductive GrahUse where
  | ordinary | word | dependent | outside | partisan
  deriving DecidableEq

def grahAffix (pre : Preverb) (s : GrahUse) (vedic fem : Bool) : Affix :=
  let byRegister := vedic && (pre == .prati || pre == .api)
  let bySense := match s with
    | .ordinary => false
    | .word | .dependent | .partisan => true
    | .outside => fem
  if byRegister || bySense then .kyap else .nyat

def grahStem (pre : Preverb) (s : GrahUse) (vedic fem : Bool) : Form :=
  let a := grahAffix pre s vedic fem
  realize a pre.text (if a = .kyap then ["g","ṛ","h"] else ["g","r","ā","h"]) fem

-- coverage: 3.1.118 | vedicGrah | For ordinary grah require Vedic usage and prati or api, comparing gṛhya with grāhya.
theorem vedicGrah (pre : Preverb) (vedic : Bool) :
    (grahAffix pre .ordinary vedic false = .kyap ↔
      vedic = true ∧ (pre = .prati ∨ pre = .api)) ∧
    grahStem .prati .ordinary true false = (.kyap, "pratigṛhya") ∧
    grahStem .api .ordinary true false = (.kyap, "apigṛhya") ∧
    grahStem .prati .ordinary false false = (.nyat, "pratigrāhya") ∧
    grahStem .api .ordinary false false = (.nyat, "apigrāhya") := by
  constructor
  · cases pre <;> cases vedic <;> decide
  · decide

-- coverage: 3.1.119 | semanticGrah | The four semantic uses are independent of Vedic licensing, with a feminine restriction on the outside use.
theorem semanticGrah (s : GrahUse) (fem : Bool) (pre : Preverb) :
    (grahAffix pre s false fem = .kyap ↔
      s = .word ∨ s = .dependent ∨ s = .partisan ∨ (s = .outside ∧ fem = true)) ∧
    grahStem .pra .word false false = (.kyap, "pragṛhya") ∧
    grahStem .ava .word false false = (.kyap, "avagṛhya") ∧
    grahStem .absent .outside false true = (.kyap, "gṛhyā") := by
  constructor
  · cases s <;> cases fem <;> cases pre <;> decide
  · decide

/-! ## Yuj, 121

Compare the transport use with ordinary yogya. Both branches show a
velar, while the special kyap branch retains u. -/

inductive YujUse where
  | meansOfTransport | suitable
  deriving DecidableEq

def yujStem (s : YujUse) : Form :=
  let a : Affix := if s = .meansOfTransport then .kyap else .nyat
  let graded := ["y", if a = .kyap then "u" else "o", "j"]
  realize a "" (replaceFinal graded "g")

-- coverage: 3.1.121 | transportYuj | Yuj gives yugya for a means of transport and yogya for ordinary suitability, with j replaced by g.
theorem transportYuj (s : YujUse) :
    (yujStem s = (.kyap, "yugya") ↔ s = .meansOfTransport) ∧
    (yujStem s = (.nyat, "yogya") ↔ s = .suitable) := by
  cases s <;> decide

end Panini.Batch.B037
