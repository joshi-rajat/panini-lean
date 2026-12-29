import Std

/-!
# The end of 6.4 and the first substitutions of 7.1

Text and numbering follow the pinned sūtrapāṭha
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

The interpretation and the contrasted examples follow the Kāśikāvṛtti on
the individual sūtras. Selected links appear at the relevant definitions.
The domain is analysed, unaccented stems and already licensed affixes.
We assume bha where required. These are local edits, before inflection,
general sandhi, and retroflexion of n. Empty sets of special forms make no
claim about independent derivations. The tests distinguish the loss of the
whole ṭi from other changes such as loss of just the a of an.

Spelling uses SLP1 with one character per sound. In particular f = ṛ,
A/I/U = ā/ī/ū, E/O = ai/au, S/z = ś/ṣ, N/R = ṅ/ṇ, w/q = ṭ/ḍ,
and capitals of stop letters stand for aspirates (e.g. T = th, W = ṭh).
-/

namespace Panini.Batch.B159

abbrev Form := List Char

def w (s : String) : Form := s.toList

inductive Register where
  | ordinary | vedic
  deriving DecidableEq

def vowel (c : Char) : Bool := (w "aAiIuUfFxXeEoO").contains c

def consonant (c : Char) : Bool :=
  (w "kKgGNcCjJYwWqQRtTdDnpPbBmyrlvSzsh").contains c

/-- Drop from the last vowel through the end. Inputs here have a vowel. -/
def cutTi (x : Form) : Form :=
  (x.reverse.dropWhile (fun c => !vowel c)).tail.reverse

/-! ## The three affixes of 6.4.154

For 6.4.160 take the jya substitute as already given. For 6.4.161
we follow the Kāśikā's restriction to six stems. We check the shape
consonant–ṛ–single consonant–vowel at the occurrence being changed.
The control kṛṣṇa has a cluster and kṛta is outside the named group.
The inputs sraj and sruc in 6.4.163 are the residues after earlier loss
of vin or mat. We only model the competition with ṭi deletion (6.4.155).
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.155.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.160.htm
https://sanskritdictionary.com/panini/6-4-161
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.162.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.163.htm
-/

inductive Degree where
  | istha | iman | iyas
  deriving DecidableEq

def Degree.sounds : Degree → Form
  | .istha => w "izWa"
  | .iman => w "iman"
  | .iyas => w "Iyas"

def degreeEnding (x : Form) (d : Degree) : Form :=
  if x = w "jya" ∧ d = .iyas then 'A' :: d.sounds.tail else d.sounds

-- coverage: 6.4.160 | afterJya | Only the initial ī of īyas changes to ā after the already selected jya substitute.
theorem afterJya (x : Form) (d : Degree) :
    degreeEnding x d = w "Ayas" ↔ x = w "jya" ∧ d = .iyas := by
  by_cases hx : x = w "jya"
  · subst x
    cases d <;> decide
  · simp only [degreeEnding, hx, false_and, if_false]
    cases d <;> decide

def lightRa : Form → Form
  | [] => []
  | c :: cs =>
    match cs with
    | 'f' :: k :: a :: rest =>
      if consonant c && consonant k && vowel a then
        c :: 'r' :: 'a' :: k :: a :: rest
      else c :: lightRa cs
    | _ => c :: lightRa cs

def raGroup : List Form :=
  ["pfTu", "mfdu", "BfSa", "kfSa", "dfQa", "parivfQa"].map w

def degreeBases (reg : Register) (x : Form) : List Form :=
  if (x.filter vowel).length = 1 then [x]
  else if x ∈ raGroup then [cutTi (lightRa x)]
  else if reg = .vedic ∧ x = w "fju" then
    [cutTi x, cutTi (w "ra" ++ x.tail)]
  else [cutTi x]

/-- Retain the morpheme boundary, including in jya + āyas. -/
def degreePairs (reg : Register) (x : Form) (d : Degree) : List (Form × Form) :=
  (degreeBases reg x).map fun b => (b, degreeEnding x d)

-- coverage: 6.4.161 | lightRaGroup | The six listed light ṛ stems undergo ra substitution and final ṭi loss in the degree environment.
theorem lightRaGroup (reg : Register) :
    (raGroup.map (degreeBases reg)) =
      (["praT", "mrad", "BraS", "kraS", "draQ", "parivraQ"].map fun s => [w s]) ∧
    lightRa (w "kfzRa") = w "kfzRa" ∧
    degreeBases reg (w "kfta") = [w "kft"] := by
  cases reg <;> decide

example : degreePairs .ordinary (w "pfTu") .istha = [(w "praT", w "izWa")] ∧
    degreePairs .ordinary (w "mfdu") .iman = [(w "mrad", w "iman")] ∧
    degreePairs .ordinary (w "kfzRa") .iyas = [(w "kfzR", w "Iyas")] := by decide

-- coverage: 6.4.162 | rjuOption | The Vedic use of ṛju adds raj beside ṛj before each of the three affixes.
theorem rjuOption (d : Degree) :
    degreePairs .vedic (w "fju") d = [(w "fj", d.sounds), (w "raj", d.sounds)] ∧
    degreePairs .ordinary (w "fju") d = [(w "fj", d.sounds)] := by
  cases d <;> decide

-- coverage: 6.4.163 | ekacSurvives | A bha input with exactly one vowel survives the local degree edits intact.
theorem ekacSurvives (reg : Register) (x : Form) (d : Degree)
    (h : (x.filter vowel).length = 1) :
    degreePairs reg x d = [(x, degreeEnding x d)] := by
  simp [degreePairs, degreeBases, h]

example : degreePairs .ordinary (w "sraj") .iyas = [(w "sraj", w "Iyas")] ∧
    degreePairs .ordinary (w "sruc") .istha = [(w "sruc", w "izWa")] ∧
    degreePairs .ordinary (w "pawu") .istha = [(w "paw", w "izWa")] ∧
    degreePairs .ordinary (w "jya") .iyas = [(w "jya", w "Ayas")] := by decide

/-! ## Affix operations

The expansion of initial consonants is also used below in deriving the
kha and phak forms. As in the Kāśikā on 7.1.1, nasalization of the glide
is supplied by the analysis of the affix. Bare spelling yu is insufficient.
For 7.1.3 carry forward the affix restriction, dropping the initial-position
restriction. The jh operation is restricted here to contexts where the
further exceptions (including 7.1.5 and jus) do not intervene. The two
parts in a doubled base are supplied by a prior abhyasta analysis.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.3.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.4.htm
-/

def glideAffix (nasal : Bool) (aff : Form) : Form :=
  if nasal then
    match aff with
    | ['y', 'u'] => w "ana"
    | ['v', 'u'] => w "aka"
    | _ => aff
  else aff

-- coverage: 7.1.1 | nasalGlides | Nasal yu and vu yield ana and aka, with identity on every unmarked affix.
theorem nasalGlides (stem aff : Form) :
    stem ++ glideAffix true (w "yu") = stem ++ w "ana" ∧
    stem ++ glideAffix true (w "vu") = stem ++ w "aka" ∧
    stem ++ glideAffix false aff = stem ++ aff := by
  exact ⟨rfl, rfl, rfl⟩

example : w "nand" ++ glideAffix true (w "yu") = w "nandana" ∧
    w "kAr" ++ glideAffix true (w "vu") = w "kAraka" ∧
    w "UrRA" ++ glideAffix false (w "yu") = w "UrRAyu" := by decide

def expandInitial : Form → Form
  | 'P' :: xs => w "Ayan" ++ xs
  | 'Q' :: xs => w "ey" ++ xs
  | 'K' :: xs => w "In" ++ xs
  | 'C' :: xs => w "Iy" ++ xs
  | 'G' :: xs => w "iy" ++ xs
  | xs => xs

-- coverage: 7.1.2 | fiveInitials | Ph, ḍh, kh, ch and gh expand in affix-initial position, preserving the entire tail.
theorem fiveInitials (xs : Form) :
    expandInitial ('P' :: xs) = w "Ayan" ++ xs ∧
    expandInitial ('Q' :: xs) = w "ey" ++ xs ∧
    expandInitial ('K' :: xs) = w "In" ++ xs ∧
    expandInitial ('C' :: xs) = w "Iy" ++ xs ∧
    expandInitial ('G' :: xs) = w "iy" ++ xs ∧
    expandInitial ('a' :: xs) = 'a' :: xs := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

inductive VerbalBase where
  | simple (stem : Form)
  | doubled (first second : Form)

def VerbalBase.sounds : VerbalBase → Form
  | .simple x => x
  | .doubled x y => x ++ y

def jhEdit (v : VerbalBase) (aff : Form) : Form :=
  aff.flatMap fun c =>
    if c = 'J' then
      match v with
      | .simple _ => w "ant"
      | .doubled _ _ => w "at"
    else [c]

def attachJh (v : VerbalBase) (aff : Form) : Form := v.sounds ++ jhEdit v aff

-- coverage: 7.1.3 | jhAnt | A jh within an affix expands to ant after a simple base in the default environment.
theorem jhAnt (x left right : Form) :
    attachJh (.simple x) (left ++ 'J' :: right) =
      x ++ jhEdit (.simple x) left ++ w "ant" ++ jhEdit (.simple x) right := by
  simp [attachJh, VerbalBase.sounds, jhEdit, List.flatMap_append, List.append_assoc]

-- coverage: 7.1.4 | jhAt | The doubled abhyasta base overrides ant with at in the same affix positions.
theorem jhAt (x y left right : Form) :
    attachJh (.doubled x y) (left ++ 'J' :: right) =
      x ++ y ++ jhEdit (.doubled x y) left ++ w "at" ++ jhEdit (.doubled x y) right := by
  simp [attachJh, VerbalBase.sounds, jhEdit, List.flatMap_append, List.append_assoc]

example : attachJh (.simple (w "kurv")) (w "Ji") = w "kurvanti" ∧
    attachJh (.doubled (w "da") (w "d")) (w "Ji") = w "dadati" ∧
    attachJh (.doubled (w "da") (w "D")) (w "Ju") = w "daDatu" ∧
    attachJh (.simple (w "ujJ")) (w "itum") = w "ujJitum" := by decide

/-! ## Ṭi deletion and competing retention rules

Each constructor of NStem takes the material preceding the last vowel
and n. The default loss of that pair is 6.4.144. This local domain excludes
its additional lexical supplements and competing rules outside this batch.
The cluster test in 6.4.166 inspects the two sounds immediately before in,
as illustrated by śaṅkhin, madrin and vajrin. We include the Kāśikā's
optional treatment of hitanāman and the two-part reading of 6.4.171.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.144.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.164.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.165.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.166.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.167.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.168.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.169.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.170.htm
-/

inductive NStem where
  | i (body : Form)
  | a (body : Form)

def NStem.sounds : NStem → Form
  | .i x => x ++ ['i', 'n']
  | .a x => x ++ ['a', 'n']

def NStem.body : NStem → Form
  | .i x | .a x => x

theorem nStemCut (s : NStem) : cutTi s.sounds = s.body := by
  cases s with
  | i x =>
    unfold cutTi NStem.sounds NStem.body
    rw [List.reverse_append]
    change x.reverse.reverse = x
    exact List.reverse_reverse x
  | a x =>
    unfold cutTi NStem.sounds NStem.body
    rw [List.reverse_append]
    change x.reverse.reverse = x
    exact List.reverse_reverse x

inductive AnSense where
  | other | descendant | jatiDescendant
  deriving DecidableEq

inductive YaSense where
  | bhava | karman | other
  deriving DecidableEq

/-- Distinguish aṇ, a y-initial taddhita, kha, habitual ṇa, phak and añ.
Affix identity survives even when the residual sounds coincide. -/
inductive Taddhita where
  | an (sense : AnSense)
  | ya (sense : YaSense)
  | kha | habitualNa | phak | anj

def clusterBefore (x : Form) : Bool :=
  match x.reverse with
  | c :: d :: _ => consonant c && consonant d
  | _ => false

def gathinGroup : List Form := ["gAT", "vidaT", "keS", "gaR", "paR"].map w

/-- The output lists the available bases at the ṭi step, before any
affix expansion. The narrow phak exception is from 6.4.174. -/
def nBases (s : NStem) (t : Taddhita) : List Form :=
  let keep := [s.sounds]
  let cut := [s.body]
  match s, t with
  | .i x, .an sense =>
    if sense = .other ∨ x ∈ gathinGroup ∨ clusterBefore x then keep else cut
  | .a x, .an sense =>
    if x = w "brahm" then
      if sense = .jatiDescendant then keep else cut
    else if x = w "ukz" then
      if sense = .other then cut else keep
    else if sense = .other then keep
    else if x = w "hitanAm" then cut ++ keep
    else if x.getLast? = some 'm' ∧ ¬ (w "varm").isSuffixOf x then cut
    else keep
  | .a _, .ya sense => if sense = .other then keep else cut
  | .a x, .kha => if x = w "Atm" ∨ x = w "aDv" then keep else cut
  | .i x, .phak => if x = w "daRq" ∨ x = w "hast" then keep else cut
  | _, _ => cut

-- coverage: 6.4.164 | nonPatronymicIn | All analysed in stems retain in before non-patronymic aṇ, contrasted with the default before añ.
theorem nonPatronymicIn (x : Form) :
    nBases (.i x) (.an .other) = [x ++ w "in"] ∧
    nBases (.i x) .anj = [x] := by
  simp [nBases, NStem.sounds, NStem.body]
  <;> rfl

-- coverage: 6.4.165 | fiveInStems | All five listed in stems also retain the pair for patronymic aṇ.
theorem fiveInStems (x : Form) (h : x ∈ gathinGroup) :
    nBases (.i x) (.an .descendant) = [x ++ w "in"] := by
  simp [nBases, NStem.sounds, h]
  <;> rfl

-- coverage: 6.4.166 | clusterIn | Two consonants immediately preceding in allow retention even with patronymic aṇ.
theorem clusterIn (x : Form) (h : clusterBefore x = true) :
    nBases (.i x) (.an .descendant) = [x ++ w "in"] := by
  simp [nBases, NStem.sounds, h]
  <;> rfl

example : nBases (.i (w "meDAv")) (.an .descendant) = [w "meDAv"] ∧
    nBases (.i (w "meDAv")) (.an .other) = [w "meDAvin"] ∧
    nBases (.i (w "paR")) (.an .descendant) = [w "paRin"] ∧
    nBases (.i (w "SaNK")) (.an .descendant) = [w "SaNKin"] ∧
    nBases (.i (w "madr")) (.an .descendant) = [w "madrin"] ∧
    nBases (.i (w "vajr")) (.an .descendant) = [w "vajrin"] := by decide

-- coverage: 6.4.167 | regularAn | Outside named and m-preceded exceptions, an survives aṇ in both patronymic and other uses.
theorem regularAn (x : Form) (sense : AnSense)
    (hb : x ≠ w "brahm") (hu : x ≠ w "ukz") (hh : x ≠ w "hitanAm")
    (hm : x.getLast? ≠ some 'm') :
    nBases (.a x) (.an sense) = [x ++ w "an"] := by
  cases sense <;> simp [nBases, NStem.sounds, hb, hu, hh, hm] <;> rfl

-- coverage: 6.4.168 | yaMeanings | Before a y-initial taddhita the bhāva and karman senses restore ṭi deletion on an stems.
theorem yaMeanings (x : Form) :
    nBases (.a x) (.ya .other) = [x ++ w "an"] ∧
    nBases (.a x) (.ya .bhava) = [x] ∧ nBases (.a x) (.ya .karman) = [x] := by
  exact ⟨rfl, rfl, rfl⟩

example : nBases (.a (w "rAj")) (.ya .bhava) = [w "rAj"] ∧
    nBases (.a (w "sAm")) (.ya .other) = [w "sAman"] := by decide

/-- Only the selected taddhitas with residual a and the two expanded
initials are used in the spelling examples below. -/
def Taddhita.exponent : Taddhita → Form
  | .kha => expandInitial (w "Ka")
  | .phak => expandInitial (w "Pa")
  | .ya _ => w "ya"
  | _ => w "a"

def joinBases (s : NStem) (t : Taddhita) (edit : Form → Form) : List Form :=
  (nBases s t).map fun x => edit x ++ t.exponent

-- coverage: 6.4.169 | khaPair | Preserving an before kha and expanding kh to īn gives ātmanīna and adhvanīna.
theorem khaPair :
    joinBases (.a (w "Atm")) .kha id = [w "AtmanIna"] ∧
    joinBases (.a (w "aDv")) .kha id = [w "aDvanIna"] ∧
    nBases (.a (w "ah")) .kha = [w "ah"] := by decide

-- coverage: 6.4.170 | manException | Patronymic aṇ cuts m-preceded an except after varman, allowing for separately treated lexical cases.
theorem manException (x : Form) (hm : x.getLast? = some 'm')
    (hb : x ≠ w "brahm") (hu : x ≠ w "ukz") (hh : x ≠ w "hitanAm") :
    nBases (.a x) (.an .descendant) =
      (if (w "varm").isSuffixOf x then [x ++ w "an"] else [x]) ∧
    nBases (.a x) (.an .other) = [x ++ w "an"] := by
  cases h : (w "varm").isSuffixOf x <;>
    simp [nBases, NStem.sounds, NStem.body, hm, hb, hu, hh, h] <;> rfl

example : nBases (.a (w "candrasAm")) (.an .descendant) = [w "candrasAm"] ∧
    nBases (.a (w "carm")) (.an .other) = [w "carman"] ∧
    nBases (.a (w "cakravarm")) (.an .descendant) = [w "cakravarman"] ∧
    nBases (.a (w "hitanAm")) (.an .descendant) =
      [w "hitanAm", w "hitanAman"] := by decide

/-! ## Selected exceptional formations at the end of 6.4

For 6.4.171, the jāti exception is specific to a patronymic. For 6.4.172,
we compare habitual ṇa (4.4.61) with relational aṇ. As the Kāśikā notes,
the short form in ṇa already follows from regular ṭi deletion. We do not
infer other properties of ṇa from this example. For 6.4.173 the retained
patronymic an is examined before independent a loss and ṇatva.
For 6.4.174 we derive the two phak forms and the gold adjective only.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.171.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.172.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.173.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.174.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.175.htm
-/

/-- Auxiliary initial vṛddhi for the a, i and u series used here.
No license to perform strengthening is inferred by this function. -/
def strengthen : Form → Form
  | [] => []
  | c :: cs =>
    if vowel c then
      match c with
      | 'a' | 'A' => 'A' :: cs
      | 'i' | 'I' | 'e' => 'E' :: cs
      | 'u' | 'U' | 'o' => 'O' :: cs
      | _ => c :: cs
    else c :: strengthen cs

-- coverage: 6.4.171 | brahmanJati | Brahman loses an before aṇ except in a jāti-denoting patronymic.
theorem brahmanJati (sense : AnSense) :
    joinBases (.a (w "brahm")) (.an sense) strengthen =
      (if sense = .jatiDescendant then [w "brAhmana"] else [w "brAhma"]) := by
  cases sense <;> decide

-- coverage: 6.4.172 | habitualKarman | The habitual ṇa formation yields kārma, against retained an with relational aṇ before retroflexion.
theorem habitualKarman :
    joinBases (.a (w "karm")) .habitualNa strengthen = [w "kArma"] ∧
    joinBases (.a (w "karm")) (.an .other) strengthen = [w "kArmana"] := by decide

-- coverage: 6.4.173 | uksanContrast | Non-patronymic aṇ gives aukṣa while the patronymic avoids deletion of the whole ṭi.
theorem uksanContrast :
    joinBases (.a (w "ukz")) (.an .other) strengthen = [w "Okza"] ∧
    nBases (.a (w "ukz")) (.an .descendant) = [w "ukzan"] := by decide

inductive SpecialAffix where
  | yat | an | feminineAn | mayat
  deriving DecidableEq

/-- The ordinary hiraṇmaya removes ya from the stem. The separate
Vedic hiraṇyaya removes ma from the suffix. -/
def ordinaryGold (x : Form) (t : SpecialAffix) : Option Form :=
  if x = w "hiraRya" ∧ t = .mayat then
    some (x.dropLast.dropLast ++ w "maya")
  else none

-- coverage: 6.4.174 | phakAndMayat | Daṇḍin and hastin preserve in before expanded phak, and hiraṇya loses ya before mayat.
theorem phakAndMayat :
    joinBases (.i (w "daRq")) .phak strengthen = [w "dARqinAyana"] ∧
    joinBases (.i (w "hast")) .phak strengthen = [w "hAstinAyana"] ∧
    nBases (.i (w "daRq")) .anj = [w "daRq"] ∧
    ordinaryGold (w "hiraRya") .mayat = some (w "hiraRmaya") := by decide

/-- Only the special forms added by 6.4.175. For the four u stems
we replace just the last sound by v. The feminine exponent includes
the final ī of the cited example. -/
def verseSpecial (reg : Register) (x : Form) (t : SpecialAffix) : Option Form :=
  if reg = .vedic then
    let glide := x.dropLast ++ ['v']
    match t with
    | .yat =>
      if x = w "ftu" ∨ x = w "vAstu" then some (glide ++ w "ya") else none
    | .an =>
      if x = w "vastu" then some (strengthen glide ++ w "a") else none
    | .feminineAn =>
      if x = w "maDu" then some (strengthen glide ++ w "I") else none
    | .mayat =>
      if x = w "hiraRya" then some (x ++ (w "maya").drop 2) else none
  else none

-- coverage: 6.4.175 | verseOnly | All five special spellings arise by final u gliding or suffix-initial ma loss, restricted to the Vedic register.
theorem verseOnly (x : Form) (t : SpecialAffix) :
    verseSpecial .ordinary x t = none ∧
    verseSpecial .vedic (w "ftu") .yat = some (w "ftvya") ∧
    verseSpecial .vedic (w "vAstu") .yat = some (w "vAstvya") ∧
    verseSpecial .vedic (w "vastu") .an = some (w "vAstva") ∧
    verseSpecial .vedic (w "maDu") .feminineAn = some (w "mADvI") ∧
    verseSpecial .vedic (w "hiraRya") .mayat = some (w "hiraRyaya") := by
  exact ⟨rfl, by decide⟩

example : verseSpecial .vedic (w "vastu") .yat = none ∧
    verseSpecial .vedic (w "vAstu") .an = none ∧
    verseSpecial .vedic (w "maDu") .an = none ∧
    verseSpecial .vedic (w "hiraRya") .yat = none := by decide

end Panini.Batch.B159
