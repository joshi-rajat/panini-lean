import Std

/-!
# The end of 3.4 and the beginning of 4.1

The units here are *intermediate* affixes and stems in normalized IAST.
In particular, retaining jhi means only that 3.4.108–112 have not changed it.
There is no claim that the retained affix is pronounced as written.

Sūtra numbering follows the pinned text in
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
Interpretation follows the Kāśikāvṛtti ad loc., especially
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.109.htm
https://sanskritdictionary.com/panini/3-4-110
https://sanskritdictionary.com/panini/3-4-111
https://sanskritdictionary.com/panini/3-4-112
For 3.4.110 this uses the restriction on *elided* sic, leaving audible sic
alone. For 3.4.111–112 the two opinions are kept separate.
-/

namespace Panini.Batch.B063

inductive Count where
  | sg | du | pl
  deriving DecidableEq, Repr

inductive Pada where
  | parasmai | atmane
  deriving DecidableEq, Repr

inductive Person where
  | third | second | first
  deriving DecidableEq, Repr

structure Slot where
  pada : Pada
  person : Person
  count : Count
  deriving DecidableEq, Repr

/-- The coordinate of jhi in the tiṅ paradigm of 3.4.78. -/
def jhi : Slot := ⟨.parasmai, .third, .pl⟩

inductive Ending where
  | original (slot : Slot)
  | jus
  deriving DecidableEq, Repr

inductive Tradition where
  | sakatayana | others
  deriving DecidableEq, Repr

inductive Sense where
  | injunction | blessing
  deriving DecidableEq, Repr

/-- Only the immediate neighbor of the ending counts. The direct roots in
this fragment have no intervening vikaraṇa. Here vid denotes √vid 'know'.
The abhyasta designation is supplied by earlier rules, including 6.1.6. -/
inductive Neighbor where
  | direct (root : String)
  | abhyasta (stem : String)
  | interveningShap
  deriving DecidableEq, Repr

inductive Sic where
  | audible | luk
  deriving DecidableEq, Repr

/-- A fragment of the lakāras. Only sic aorists are included in luṅ.
The root string for luk is the stem exposed to jhi by deletion. -/
inductive Origin where
  | lat | lot | lit
  | ling (sense : Sense)
  | lang (left : Neighbor)
  | lung (stem : String) (sic : Sic)
  deriving DecidableEq, Repr

/-- The vowels relevant here are single precomposed IAST characters. -/
def endsIn (x : String) (c : Char) : Bool := x.toList.getLast? == some c

def useJus (opinion : Tradition) : Origin → Bool
  | .ling _ => true
  | .lung _ .audible => true
  | .lung x .luk => endsIn x 'ā'
  | .lang (.abhyasta _) => true
  | .lang (.direct x) =>
      x == "vid" || (opinion == .sakatayana && (endsIn x 'ā' || x == "dviṣ"))
  | _ => false

def substitute (t : Tradition) (o : Origin) (s : Slot) : Ending :=
  if s = jhi ∧ useJus t o = true then .jus else .original s

theorem preservesOtherSlots (t : Tradition) (o : Origin) (s : Slot) (h : s ≠ jhi) :
    substitute t o s = .original s := by
  simp [substitute, h]

-- coverage: 3.4.108 | lingJus | In both modeled senses of liṅ exactly third plural parasmaipada takes jus.
theorem lingJus (t : Tradition) (m : Sense) (s : Slot) :
    substitute t (.ling m) s = .jus ↔ s = jhi := by
  by_cases h : s = jhi <;> simp [substitute, useJus, h]

-- coverage: 3.4.109 | sicAbhyastaVid | Audible sic in luṅ and immediate abhyasta or vid in laṅ, excluding intervening śap and loṭ.
theorem sicAbhyastaVid (t : Tradition) (x : String) :
    substitute t (.lung x .audible) jhi = .jus ∧
    substitute t (.lang (.abhyasta x)) jhi = .jus ∧
    substitute t (.lang (.direct "vid")) jhi = .jus ∧
    substitute t (.lang .interveningShap) jhi = .original jhi ∧
    substitute t .lot jhi = .original jhi := by
  simp [substitute, useJus]

-- coverage: 3.4.110 | deletedSic | In the sic-luk aorist only an exposed final ā permits the jhi replacement.
theorem deletedSic (t : Tradition) (x : String) :
    substitute t (.lung x .luk) jhi = .jus ↔ endsIn x 'ā' = true := by
  cases h : endsIn x 'ā' <;> simp [substitute, useJus, h]

example : substitute .others (.lung "sthā" .luk) jhi = .jus ∧
    substitute .others (.lung "bhū" .luk) jhi = .original jhi ∧
    substitute .others (.lung "kṛ" .audible) jhi = .jus := by decide

-- coverage: 3.4.111 | longAImperfect | The two analyses of jhi immediately after a non-abhyasta root ending in ā in genuine laṅ.
theorem longAImperfect (x : String) (ha : endsIn x 'ā' = true) :
    substitute .sakatayana (.lang (.direct x)) jhi = .jus ∧
    substitute .others (.lang (.direct x)) jhi = .original jhi := by
  have hv : x ≠ "vid" := by
    intro h
    subst x
    exact (by decide : endsIn "vid" 'ā' ≠ true) ha
  simp [substitute, useJus, ha, hv]

example : substitute .sakatayana (.lang (.direct "yā")) jhi = .jus ∧
    substitute .sakatayana .lot jhi = .original jhi := by decide

-- coverage: 3.4.112 | dvisImperfect | The school-dependent choice also applies to directly preceding dviṣ in laṅ.
theorem dvisImperfect (t : Tradition) :
    substitute t (.lang (.direct "dviṣ")) jhi = .jus ↔ t = .sakatayana := by
  cases t <;> decide

/-!
## Affix designations

See https://www.learnsanskrit.org/vyakarana/tinanta/tin-siddhi/ and
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.117.htm

Affixes taught under dhātoḥ are distinguished from nominal affixes even
when both contain a ś marker. The it letters come from prior analysis.
In Vedic usage we give the two possible designations across contexts as in
the Kāśikā. We do not decide their distribution in individual passages.
-/

inductive Affix where
  | ting (origin : Origin) (ending : Ending)
  | otherVerbal (name : String) (markers : List Char)
  | nominal (name : String)
  deriving DecidableEq, Repr

inductive Register where
  | ordinary | vedic
  deriving DecidableEq, Repr

inductive Class where
  | sarvadhatuka | ardhadhatuka
  deriving DecidableEq, Repr

def personal (t : Tradition) (o : Origin) (s : Slot) : Affix :=
  .ting o (substitute t o s)

def classes : Register → Affix → List Class
  | _, .nominal _ => []
  | .vedic, _ => [.sarvadhatuka, .ardhadhatuka]
  | .ordinary, .ting .lit _ | .ordinary, .ting (.ling .blessing) _ => [.ardhadhatuka]
  | .ordinary, .ting _ _ => [.sarvadhatuka]
  | .ordinary, .otherVerbal _ marks =>
      if 'ś' ∈ marks then [.sarvadhatuka] else [.ardhadhatuka]

-- coverage: 3.4.113 | ordinaryTingAndSit | Ordinary tiṅ outside liṭ and benedictive liṅ, plus verbal affixes bearing it letter ś.
theorem ordinaryTingAndSit (t : Tradition) (s : Slot) (o : Origin)
    (hp : o ≠ .lit) (hb : o ≠ .ling .blessing)
    (x : String) (marks : List Char) (hm : 'ś' ∈ marks) :
    classes .ordinary (personal t o s) = [.sarvadhatuka] ∧
    classes .ordinary (.otherVerbal x marks) = [.sarvadhatuka] := by
  constructor
  · cases o with
    | lit => contradiction
    | ling m => cases m <;> first | contradiction | rfl
    | _ => rfl
  · simp [classes, hm]

-- coverage: 3.4.114 | remainingVerbal | The non-tiṅ verbal remainder is ārdhadhātuka exactly when ś is absent as a marker.
theorem remainingVerbal (x : String) (marks : List Char) :
    classes .ordinary (.otherVerbal x marks) = [.ardhadhatuka] ↔ 'ś' ∉ marks := by
  by_cases h : 'ś' ∈ marks <;> simp [classes, h]

example : classes .ordinary (.otherVerbal "śap" ['ś', 'p']) = [.sarvadhatuka] ∧
    classes .ordinary (.otherVerbal "kta" ['k']) = [.ardhadhatuka] ∧
    classes .ordinary (.nominal "śas") = [] := by decide

-- coverage: 3.4.115 | perfectOverride | All personal endings of liṭ in ordinary usage have only the ārdhadhātuka designation.
theorem perfectOverride (t : Tradition) (s : Slot) :
    classes .ordinary (personal t .lit s) = [.ardhadhatuka] := rfl

-- coverage: 3.4.116 | lingOverride | The same substituted jus receives different designations according to the sense of liṅ.
theorem lingOverride (t : Tradition) :
    substitute t (.ling .blessing) jhi = substitute t (.ling .injunction) jhi ∧
    classes .ordinary (personal t (.ling .blessing) jhi) = [.ardhadhatuka] ∧
    classes .ordinary (personal t (.ling .injunction) jhi) = [.sarvadhatuka] :=
  ⟨rfl, rfl, rfl⟩

-- coverage: 3.4.117 | vedicScope | Vedic candidate designations extend across both verbal affix kinds and exclude nominal suffixes.
theorem vedicScope (a : Affix) :
    classes .vedic a = [.sarvadhatuka, .ardhadhatuka] ↔ classes .ordinary a ≠ [] := by
  cases a with
  | nominal => simp [classes]
  | otherVerbal x m => by_cases h : 'ś' ∈ m <;> simp [classes, h]
  | ting o e =>
    cases o with
    | ling m => cases m <;> simp [classes]
    | _ => simp [classes]

/-!
## Entry to the nominal section

See the Kāśikā on 4.1.1–3, e.g.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.1.htm
and the splitting of 4.1.2 into seven triples in
https://www.learnsanskrit.org/vyakarana/subanta/sup/

Case and number are supplied. Strings are technical names including it
letters, with nasalization left unwritten as in the Kāśikā's enumeration.
We record the morphological boundary, before any replacements or sandhi.
Of the ṅī and āp families we implement just ṅīp and ṭāp.
-/

inductive Stri where
  | ngip | tap
  deriving DecidableEq, Repr

inductive Base where
  | plain (stem : String)
  | extended (stem : String) (suffix : Stri)
  | root (name : String)
  | inflected (word : String)
  deriving DecidableEq, Repr

inductive Case where
  | nom | acc | instr | dat | abl | gen | loc
  deriving DecidableEq, Repr

def sup : Case → Count → String
  | .nom,   .sg => "su"    | .nom,   .du => "au"    | .nom,   .pl => "jas"
  | .acc,   .sg => "am"    | .acc,   .du => "auṭ"   | .acc,   .pl => "śas"
  | .instr, .sg => "ṭā"    | .instr, .du => "bhyām" | .instr, .pl => "bhis"
  | .dat,   .sg => "ṅe"    | .dat,   .du => "bhyām" | .dat,   .pl => "bhyas"
  | .abl,   .sg => "ṅasi"  | .abl,   .du => "bhyām" | .abl,   .pl => "bhyas"
  | .gen,   .sg => "ṅas"   | .gen,   .du => "os"    | .gen,   .pl => "ām"
  | .loc,   .sg => "ṅi"    | .loc,   .du => "os"    | .loc,   .pl => "sup"

def attach (c : Case) (n : Count) (b : Base) : Option (Base × Affix) :=
  match b with
  | .plain _ | .extended _ _ => some (b, .nominal (sup c n))
  | _ => none

-- coverage: 4.1.1 | supDomain | Sup attaches to prātipadikas and modeled ṅī and āp extensions, excluding roots and completed words.
theorem supDomain (c : Case) (n : Count) (b : Base) :
    attach c n b = some (b, .nominal (sup c n)) ↔
      (∃ x, b = .plain x) ∨ (∃ x, b = .extended x .ngip) ∨ (∃ x, b = .extended x .tap) := by
  cases b with
  | extended x a => cases a <;> simp [attach]
  | _ => simp [attach]

def allCells : List (Case × Count) :=
  ([.nom, .acc, .instr, .dat, .abl, .gen, .loc] : List Case).flatMap
    fun c => ([.sg, .du, .pl] : List Count).map fun n => (c, n)

/-- Recover all possible coordinates, keeping each occurrence of a shared name. -/
def readSup (name : String) : List (Case × Count) :=
  allCells.filter fun cn => sup cn.1 cn.2 == name

-- coverage: 4.1.2 | readSupIff | Exact inverse membership for the 21 case-number positions, retaining ambiguous affix names.
theorem readSupIff (x : String) (c : Case) (n : Count) :
    (c, n) ∈ readSup x ↔ sup c n = x := by
  have h : (c, n) ∈ allCells := by cases c <;> cases n <;> decide
  simp [readSup, h]

theorem sharedSupNames :
    allCells.length = 21 ∧
    readSup "bhyām" = [(.instr, .du), (.dat, .du), (.abl, .du)] ∧
    readSup "bhyas" = [(.dat, .pl), (.abl, .pl)] ∧
    readSup "os" = [(.gen, .du), (.loc, .du)] ∧
    readSup "au" = [(.nom, .du)] ∧ readSup "auṭ" = [(.acc, .du)] := by decide

theorem noNominalVerbalClass (r : Register) (c : Case) (n : Count) :
    classes r (.nominal (sup c n)) = [] := by cases r <;> rfl

/-!
## Feminine formation through 4.1.10

See the Kāśikā, especially the consonant-final ajādi examples at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
and the restrictions and examples at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.6.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.7.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.8.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.9.htm
https://sanskritdictionary.com/panini/4-1-10

We use the stem before it undergoes changes triggered by these suffixes,
except for the explicit n → r of 4.1.7. In particular, the later shortening
of pād to pad and substitution of r for ṛ are outside the operation.
No downstream override (e.g. the prohibition for man in 4.1.11) is resolved.
An empty list makes no proposal. A plain base in the list records the
explicit possibility of proceeding without an added feminine suffix.
-/

inductive Gender where
  | masculine | feminine | neuter
  deriving DecidableEq, Repr

inductive Referent where
  | ordinary | rcVerse
  deriving DecidableEq, Repr

/-- Inputs are already analyzed prātipadikas. Markers of a regular stem
belong to a non-root final constituent. The van constructor is for
suffixal van in the regular, obligatory setting (excluding haś and
bahuvrīhi qualifications). The pād member has undergone samāsānta.
Numerals are supplied before final n deletion, omitting the ḍati class. -/
inductive Stem where
  | regular (text : String) (markers : List Char)
  | numeral (text : String)
  | van (beforeVan : String)
  | padCompound (beforePad : String) (sense : Referent)
  deriving DecidableEq, Repr

def ajadiSample : List String := ["aja", "aśva", "kruñc", "uṣṇih", "devaviś"]

def svasradi : List String :=
  ["svasṛ", "duhitṛ", "nanāndṛ", "yātṛ", "mātṛ", "tisṛ", "catasṛ"]

def regularChoice (x : String) (marks : List Char) : List Base :=
  if x ∈ svasradi then [.plain x]
  else if 'u' ∈ marks ∨ 'ṛ' ∈ marks ∨ 'ḷ' ∈ marks ∨
      endsIn x 'ṛ' = true ∨ endsIn x 'n' = true then [.extended x .ngip]
  else if endsIn x 'a' = true ∨ x ∈ ajadiSample then [.extended x .tap]
  else []

def proposals : Gender → Stem → List Base
  | .feminine, .regular x marks => regularChoice x marks
  | .feminine, .numeral x =>
      if endsIn x 'n' || endsIn x 'ṣ' then [.plain x] else regularChoice x []
  | .feminine, .van pre => [.extended (pre ++ "var") .ngip]
  | .feminine, .padCompound pre .ordinary =>
      [.plain (pre ++ "pād"), .extended (pre ++ "pād") .ngip]
  | .feminine, .padCompound pre .rcVerse => [.extended (pre ++ "pād") .tap]
  | _, _ => []

-- coverage: 4.1.3 | feminineScope | Every proposal from this fragment requires the feminine reading, independently of the following sup.
theorem feminineScope (g : Gender) (s : Stem) (b : Base)
    (h : b ∈ proposals g s) : g = .feminine := by
  cases g <;> simp_all [proposals]

-- coverage: 4.1.4 | tapShortA | Unmarked ordinary short-a stems and three consonant-final ajādi examples receive ṭāp.
theorem tapShortA (x : String) (ha : x.toList.getLast? = some 'a')
    (hb : x ∉ svasradi) :
    proposals .feminine (.regular x []) = [.extended x .tap] ∧
    proposals .feminine (.regular "kruñc" []) = [.extended "kruñc" .tap] ∧
    proposals .feminine (.regular "uṣṇih" []) = [.extended "uṣṇih" .tap] ∧
    proposals .feminine (.regular "devaviś" []) = [.extended "devaviś" .tap] := by
  constructor
  · change x.data.getLast? = some 'a' at ha
    simp [proposals, regularChoice, endsIn, ha, hb]
  · decide

example : proposals .masculine (.regular "aja" []) = [] ∧
    proposals .feminine (.regular "aja" []) = [.extended "aja" .tap] ∧
    proposals .feminine (.regular "kīlālapā" []) = [] := by decide

-- coverage: 4.1.5 | rOrN | Ordinary stems ending in ṛ or n outside svasrādi get ṅīp at this stage.
theorem rOrN (x : String) (hb : x ∉ svasradi)
    (h : endsIn x 'ṛ' = true ∨ endsIn x 'n' = true) :
    proposals .feminine (.regular x []) = [.extended x .ngip] := by
  simp [proposals, regularChoice, hb, h]

-- coverage: 4.1.6 | ugit | A non-root final constituent with u, ṛ or ḷ as it triggers ṅīp outside svasrādi.
theorem ugit (x : String) (marks : List Char) (hb : x ∉ svasradi)
    (h : 'u' ∈ marks ∨ 'ṛ' ∈ marks ∨ 'ḷ' ∈ marks) :
    proposals .feminine (.regular x marks) = [.extended x .ngip] := by
  rcases h with h | h | h <;> simp [proposals, regularChoice, hb, h]

example : proposals .feminine (.regular "kartṛ" []) = [.extended "kartṛ" .ngip] ∧
    proposals .feminine (.regular "daṇḍin" []) = [.extended "daṇḍin" .ngip] ∧
    proposals .feminine (.regular "pacat" ['ś', 'ṛ']) = [.extended "pacat" .ngip] ∧
    proposals .feminine (.regular "pacat" []) = [] := by decide

-- coverage: 4.1.7 | vanToVar | Regular suffixal van gives var plus ṅīp and preserves the preceding string through sup attachment.
theorem vanToVar (pre : String) (c : Case) (n : Count) :
    (proposals .feminine (.van pre)).map (attach c n) =
      [some (.extended (pre ++ "var") .ngip, .nominal (sup c n))] := rfl

example : proposals .feminine (.van "dhī") = [.extended "dhīvar" .ngip] := by decide

-- coverage: 4.1.8 | optionalPad | Ordinary compounds ending in the reduced member pād allow both bare and ṅīp analyses.
theorem optionalPad (pre : String) (b : Base) :
    b ∈ proposals .feminine (.padCompound pre .ordinary) ↔
      b = .plain (pre ++ "pād") ∨ b = .extended (pre ++ "pād") .ngip := by
  simp [proposals]

-- coverage: 4.1.9 | versePad | For the ṛc denotation only ṭāp survives, excluding both alternatives from the ordinary pād compound.
theorem versePad (pre : String) :
    proposals .feminine (.padCompound pre .rcVerse) = [.extended (pre ++ "pād") .tap] ∧
    ∀ b ∈ proposals .feminine (.padCompound pre .rcVerse),
      b ∉ proposals .feminine (.padCompound pre .ordinary) := by
  simp [proposals]

-- coverage: 4.1.10 | noSuffix | The svasrādi list and numerals ending in n or ṣ block new feminine affixes.
theorem noSuffix (x y : String) (marks : List Char) (hx : x ∈ svasradi)
    (hy : endsIn y 'n' = true ∨ endsIn y 'ṣ' = true) :
    proposals .feminine (.regular x marks) = [.plain x] ∧
    proposals .feminine (.numeral y) = [.plain y] := by
  simp [proposals, regularChoice, hx, hy]

example : proposals .feminine (.regular "mātṛ" []) = [.plain "mātṛ"] ∧
    proposals .feminine (.numeral "pañcan") = [.plain "pañcan"] ∧
    proposals .feminine (.numeral "ṣaṣ") = [.plain "ṣaṣ"] := by decide

/-- Every emitted alternative, including an unextended one, has the right
category for nominal inflection. This says nothing about which case or
number is semantically available for a particular noun. -/
theorem proposalsTakeSup (g : Gender) (s : Stem) (b : Base)
    (h : b ∈ proposals g s) (c : Case) (n : Count) :
    attach c n b = some (b, .nominal (sup c n)) := by
  have hg := feminineScope g s b h
  subst g
  cases s with
  | padCompound pre sense =>
    cases sense <;> simp [proposals] at h
    · rcases h with rfl | rfl <;> rfl
    · subst b
      rfl
  | van pre =>
    simp [proposals] at h
    subst b
    rfl
  | regular | numeral =>
    simp only [proposals, regularChoice] at h
    split at h <;> repeat first | split at h | simp at h | subst b | rfl

end Panini.Batch.B063
