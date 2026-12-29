import Std

/-!
# Initial jh, its augment, and nominal ending substitutions (7.1.5–24)

Text and inherited terms follow rows 3181–3200 of the pinned sūtrapāṭha
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt .
Commentary guide: Kāśikāvṛtti ad 7.1.5–24, indexed on pp. 774–778 at
https://www.sanskritlibrary.org/kasika.html . More specific links occur below.

This is a local rewrite on *already selected* affixes and analyzed stems.
The spelling at the boundary, lexical origin, gender and technical designations
are inputs. In particular no pronoun designation, middle licensing or earlier
stem alternation is inferred here. Words are unaccented IAST in NFC. Only
the final character is inspected for short a, long ā, ṣ or n. Each is one
character in this encoding. The list of results records alternatives.
We stop before subsequent marker deletion, sandhi and changes to the base.
The Vedic branches illustrate individual attested extensions or retentions.
They do not predict a free choice throughout the Vedic corpus.
-/

namespace Panini.Batch.B160

abbrev Word := List Char

inductive Usage where
  | ordinary | vedic
  deriving DecidableEq, Repr

inductive Pada where
  | active | middle
  deriving DecidableEq, Repr

inductive Tense where
  | present | imperfect
  deriving DecidableEq, Repr

/-!
## 7.1.5–8

Only directly adjacent initial jh in non-reduplicated environments is
considered. The default ant comes from 7.1.3. The input tail is what follows
the initial phoneme in the ending. The output prepends r to *at*, retaining
that tail. The illustrative bases distinguish the two roots called vid.

* https://sanskritdictionary.com/panini/7-1-5 (middle and active contrasts)
* https://www.premabase.com/siddhanta-kaumudi/p45/textbook/index.html (SK 2442)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.7.htm
* https://vedicreader.com/v/s/7.1.8 (Kāśikā on imperfect duh, before 7.1.41)
-/

inductive Verb where
  | regular (base : Word)
  | shiN | vidAdadi | vidRudhadi | duh
  deriving Repr

def Verb.stem : Verb → Word
  | .regular w => w
  | .shiN => "śī".toList
  | .vidAdadi => "vid".toList
  | .vidRudhadi => "vind".toList
  | .duh => "duh".toList

def ruT (u : Usage) (t : Tense) : Verb → List Word
  | .shiN => [['r']]
  | .vidAdadi => [[], ['r']]
  | .duh => if u = .vedic ∧ t = .imperfect then [[], ['r']] else [[]]
  | _ => [[]]

def rewriteJh (u : Usage) (t : Tense) (p : Pada) (v : Verb) (tail : Word) : List Word :=
  if p = .middle ∧ v.stem.getLast? ≠ some 'a' then
    (ruT u t v).map (fun pre => pre ++ ('a' :: 't' :: tail))
  else ['a' :: 'n' :: 't' :: tail]

-- coverage: 7.1.5 | middleAtIff | Exactly middle plus non-short-a gives at for adjacent initial jh on regular non-reduplicated stems.
theorem middleAtIff (u : Usage) (t : Tense) (p : Pada) (w tail : Word) :
    rewriteJh u t p (.regular w) tail = ['a' :: 't' :: tail] ↔
      p = .middle ∧ w.getLast? ≠ some 'a' := by
  by_cases h : p = .middle ∧ w.getLast? ≠ some 'a' <;>
    simp only [rewriteJh, Verb.stem, h, ↓reduceIte, ruT] <;> simp

-- coverage: 7.1.6 | shiRequiresR | In the ordinary middle with śīṅ, r precedes at and the rest of the ending is preserved.
theorem shiRequiresR (t : Tense) (tail : Word) :
    rewriteJh .ordinary t .middle .shiN tail = ['r' :: 'a' :: 't' :: tail] := by
  rfl

-- coverage: 7.1.7 | vidContrast | Optional ruṭ for middle adādi vid, absent for the rudhādi homonym.
theorem vidContrast (t : Tense) (tail : Word) :
    rewriteJh .ordinary t .middle .vidAdadi tail =
      ['a' :: 't' :: tail, 'r' :: 'a' :: 't' :: tail] ∧
    rewriteJh .ordinary t .middle .vidRudhadi tail = ['a' :: 't' :: tail] := by
  constructor <;> rfl

-- coverage: 7.1.8 | vedicDuh | The Vedic imperfect middle of duh admits the r-augmented path alongside bare at before later t deletion.
theorem vedicDuh (tail : Word) :
    rewriteJh .vedic .imperfect .middle .duh tail =
      ['a' :: 't' :: tail, 'r' :: 'a' :: 't' :: tail] ∧
    rewriteJh .ordinary .imperfect .middle .duh tail = ['a' :: 't' :: tail] := by
  constructor <;> rfl

/-!
## Shared nominal vocabulary

Direct cases are kept separate up to the rewrite. Their singular, dual,
plural pairs are respectively su/am, au/auṭ and jas/śas. The remaining
constructors are the individual affixes needed in 7.1.9–16. A retained
ending, an explicit substitution (including am for am) and luk are distinct.
The string of a substitute is its grammatical citation, including any markers.
-/

inductive Direct where
  | nom | acc
  deriving DecidableEq, Repr

inductive Count where
  | sg | du | pl
  deriving DecidableEq, Repr

inductive Sup where
  | direct (d : Direct) (n : Count)
  | bhis | Ta | Ne | Nasi | Nas | Ni
  deriving DecidableEq, Repr

inductive Ending where
  | keep (s : Sup)
  | replace (citation : String)
  | luk
  deriving DecidableEq, Repr

def Sup.citation : Sup → String
  | .direct .nom .sg => "su"
  | .direct .acc .sg => "am"
  | .direct .nom .du => "au"
  | .direct .acc .du => "auṭ"
  | .direct .nom .pl => "jas"
  | .direct .acc .pl => "śas"
  | .bhis => "bhis"
  | .Ta => "ṭā"
  | .Ne => "ṅe"
  | .Nasi => "ṅasi"
  | .Nas => "ṅas"
  | .Ni => "ṅi"

def Ending.spelling : Ending → String
  | .keep s => s.citation
  | .replace c => c
  | .luk => ""

inductive Demonstrative where
  | idam | adas
  deriving DecidableEq, Repr

/-- For the two deictics, the k flag records an inserted k. A numeral
    retains its original citation even when its inflectional base changes.
    Only simple primary numerals and ḍati derivatives are intended here. -/
inductive Kind where
  | common | pronoun | feminineAp
  | deictic (origin : Demonstrative) (insertedK : Bool)
  | numeral (citation : Word)
  | dati
  deriving DecidableEq, Repr

structure Nominal where
  stem : Word
  kind : Kind
  neuter : Bool
  deriving Repr

def Kind.pronominal : Kind → Bool
  | .pronoun | .deictic .. => true
  | _ => false

def Kind.blocksAis : Kind → Bool
  | .deictic _ false => true
  | _ => false

/-!
## 7.1.9–17

The Vedic bhis witnesses are deva, sarva and nadī as in Kāśikā 7.1.10.
For idam and adas an a-final base is assumed at this stage as appropriate.
The nine names only have the optional ablative and locative path when
designated sarvanāman in the given use. For jas such a designation must
already have been settled separately.

* https://sanskritdictionary.com/panini/7-1-9
* https://sanskritdictionary.com/panini/7-1-10
* https://vedicreader.com/v/s/7.1.11
* https://sanskritvidya.com/panini/7/1/12
* https://avg-sanskrit.org/sutras/7-1-13.html
* https://vedicreader.com/v/s/7.1.14
* https://ashtadhyayi.com/sutraani/lsk153
* https://akshara.ru/sutraani/7/1/16
* https://vedicreader.com/v/s/7.1.17
-/

def bhisChoices (u : Usage) (b : Nominal) : List Ending :=
  if b.kind.blocksAis then [.keep .bhis]
  else if u = .vedic ∧
      ((b.kind = .common ∧ b.stem = "deva".toList) ∨
       (b.kind = .pronoun ∧ b.stem = "sarva".toList) ∨
       (b.kind = .common ∧ b.stem = "nadī".toList)) then
    [.replace "ais", .keep .bhis]
  else if b.stem.getLast? = some 'a' then [.replace "ais"] else [.keep .bhis]

def purvaNine : List Word :=
  ["pūrva", "para", "avara", "dakṣiṇa", "uttara", "apara", "adhara", "sva", "antara"].map
    String.toList

theorem nineDistinct : purvaNine.length = 9 ∧ purvaNine.Nodup := by
  decide

theorem nineEndInA (w : Word) (h : w ∈ purvaNine) : w.getLast? = some 'a' := by
  simp [purvaNine] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def ordinaryOblique : Sup → Ending
  | .Ta => .replace "ina"
  | .Nasi => .replace "āt"
  | .Nas => .replace "sya"
  | .Ne => .replace "ya"
  | s => .keep s

def pronounOblique (w : Word) (s : Sup) : List Ending :=
  let special := fun (form : String) =>
    if w ∈ purvaNine then [Ending.replace form, ordinaryOblique s]
    else [.replace form]
  match s with
  | .Ne => [.replace "smai"]
  | .Nasi => special "smāt"
  | .Ni => special "smin"
  | _ => [ordinaryOblique s]

/-!
## 7.1.18–24

Only feminine āp, ordinary neuter direct forms and uncompounded numeral
uses are included. The numeral test looks for final ṣ or n in the original
form (1.1.24), or ḍati (1.1.25). 7.1.21 preempts 7.1.22 only for the long
base of aṣṭan supplied after 7.2.84. Later special neuter rules such as
7.1.25 are outside the domain.

* https://www.premabase.com/siddhanta-kaumudi/p09/index.html (SK 287)
* https://jyotisha.vedicreader.com/v/s/7.1.19
* https://ashtadhyayi.com/sutraani/7/1/20
* https://jyotisha.vedicreader.com/v/s/7.1.21
* https://avg-sanskrit.org/sutras/7-1-22.html
* https://vedicreader.com/v/s/1.1.24 and https://vedicreader.com/v/s/1.1.25
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.23.htm
* https://ashtadhyayi.com/sutraani/7/1/24
-/

def numeralPlural (w : Word) : Kind → Option Ending
  | .numeral original =>
    if original = "aṣṭan".toList ∧ w = "aṣṭā".toList then some (.replace "auś")
    else if original.getLast? = some 'ṣ' ∨ original.getLast? = some 'n' then some .luk
    else none
  | .dati => some .luk
  | _ => none

def directEnding (b : Nominal) (d : Direct) (n : Count) : Ending :=
  let old := Ending.keep (.direct d n)
  match n with
  | .sg =>
    if b.neuter then
      if b.stem.getLast? = some 'a' then .replace "am" else .luk
    else old
  | .du =>
    if b.neuter ∨ (b.kind = .feminineAp ∧ b.stem.getLast? = some 'ā') then
      .replace "śī"
    else old
  | .pl =>
    (numeralPlural b.stem b.kind).getD (
      if b.neuter then .replace "śi"
      else if d = .nom ∧ b.kind.pronominal ∧ b.stem.getLast? = some 'a' then
        .replace "śī"
      else old)

/-- All nominal theorems below evaluate this same entry point. -/
def rewriteSup (u : Usage) (b : Nominal) (s : Sup) : List Ending :=
  match s with
  | .direct d n => [directEnding b d n]
  | .bhis => bhisChoices u b
  | _ =>
    if b.stem.getLast? = some 'a' then
      if b.kind.pronominal then pronounOblique b.stem s else [ordinaryOblique s]
    else [.keep s]

-- coverage: 7.1.9 | ordinaryAisIff | Ordinary common nouns replace bhis by ais exactly after short a, independent of neuter gender.
theorem ordinaryAisIff (w : Word) (g : Bool) :
    rewriteSup .ordinary ⟨w, .common, g⟩ .bhis = [.replace "ais"] ↔
      w.getLast? = some 'a' := by
  by_cases h : w.getLast? = some 'a' <;>
    simp [rewriteSup, bhisChoices, Kind.blocksAis, h]

-- coverage: 7.1.10 | vedicBhisWitnesses | Retention of bhis with deva and sarva, extension of ais to nadī, and ordinary controls.
theorem vedicBhisWitnesses :
    let deva : Nominal := ⟨"deva".toList, .common, false⟩
    let sarva : Nominal := ⟨"sarva".toList, .pronoun, false⟩
    let nadi : Nominal := ⟨"nadī".toList, .common, false⟩
    .keep .bhis ∈ rewriteSup .vedic deva .bhis ∧
    .keep .bhis ∈ rewriteSup .vedic sarva .bhis ∧
    .replace "ais" ∈ rewriteSup .vedic nadi .bhis ∧
    .keep .bhis ∉ rewriteSup .ordinary deva .bhis ∧
    .replace "ais" ∉ rewriteSup .ordinary nadi .bhis := by
  decide

-- coverage: 7.1.11 | demonstrativeBlock | Both deictics block ais on short-a bases unless k is inserted.
theorem demonstrativeBlock (w : Word) (h : w.getLast? = some 'a')
    (origin : Demonstrative) (g : Bool) :
    rewriteSup .ordinary ⟨w, .deictic origin false, g⟩ .bhis = [.keep .bhis] ∧
    rewriteSup .ordinary ⟨w, .deictic origin true, g⟩ .bhis = [.replace "ais"] := by
  simp [rewriteSup, bhisChoices, Kind.blocksAis, h]

-- coverage: 7.1.12 | orderedTriple | The three ordinary short-a singular obliques give ina, āt, sya respectively, while other finals retain their inputs here.
theorem orderedTriple (u : Usage) (w : Word) (g : Bool) :
    [Sup.Ta, .Nasi, .Nas].map (rewriteSup u ⟨w, .common, g⟩) =
      if w.getLast? = some 'a' then [[.replace "ina"], [.replace "āt"], [.replace "sya"]]
      else [[.keep .Ta], [.keep .Nasi], [.keep .Nas]] := by
  by_cases h : w.getLast? = some 'a' <;>
    simp [rewriteSup, Kind.pronominal, ordinaryOblique, h]

-- coverage: 7.1.13 | commonDativeIff | Ordinary noun ṅe becomes ya exactly on a short-a base.
theorem commonDativeIff (u : Usage) (w : Word) (g : Bool) :
    rewriteSup u ⟨w, .common, g⟩ .Ne = [.replace "ya"] ↔ w.getLast? = some 'a' := by
  by_cases h : w.getLast? = some 'a' <;>
    simp [rewriteSup, Kind.pronominal, ordinaryOblique, h]

-- coverage: 7.1.14 | pronominalDativeIff | With sarvanāman designation smai displaces ya for ṅe after short a, including the nine.
theorem pronominalDativeIff (u : Usage) (w : Word) (g : Bool) :
    rewriteSup u ⟨w, .pronoun, g⟩ .Ne = [.replace "smai"] ↔ w.getLast? = some 'a' := by
  by_cases h : w.getLast? = some 'a' <;>
    simp [rewriteSup, Kind.pronominal, pronounOblique, h]

-- coverage: 7.1.15 | fixedPronounPair | Short-a pronouns outside the nine give only smāt and smin for ṅasi and ṅi respectively.
theorem fixedPronounPair (u : Usage) (w : Word) (g : Bool)
    (ha : w.getLast? = some 'a') (hn : w ∉ purvaNine) :
    rewriteSup u ⟨w, .pronoun, g⟩ .Nasi = [.replace "smāt"] ∧
    rewriteSup u ⟨w, .pronoun, g⟩ .Ni = [.replace "smin"] := by
  simp [rewriteSup, Kind.pronominal, pronounOblique, ha, hn]

-- coverage: 7.1.16 | nineOptions | Each of the nine in a pronominal use has ablative āt and retained locative ṅi alongside smāt and smin.
theorem nineOptions (u : Usage) (w : Word) (g : Bool) (h : w ∈ purvaNine) :
    rewriteSup u ⟨w, .pronoun, g⟩ .Nasi = [.replace "smāt", .replace "āt"] ∧
    rewriteSup u ⟨w, .pronoun, g⟩ .Ni = [.replace "smin", .keep .Ni] := by
  have ha := nineEndInA w h
  simp [rewriteSup, Kind.pronominal, pronounOblique, ordinaryOblique, ha, h]

-- coverage: 7.1.17 | pronounJasOnly | A designated non-neuter pronoun in short a changes jas to śī and preserves śas at this stage.
theorem pronounJasOnly (u : Usage) (w : Word) (h : w.getLast? = some 'a') :
    rewriteSup u ⟨w, .pronoun, false⟩ (.direct .nom .pl) = [.replace "śī"] ∧
    rewriteSup u ⟨w, .pronoun, false⟩ (.direct .acc .pl) = [.keep (.direct .acc .pl)] := by
  simp [rewriteSup, directEnding, numeralPlural, Kind.pronominal, h]

-- coverage: 7.1.18 | apDualContrast | Feminine āp yields śī in both direct duals, a long ā alone does not suffice.
theorem apDualContrast (u : Usage) (d : Direct) (w : Word) (h : w.getLast? = some 'ā') :
    rewriteSup u ⟨w, .feminineAp, false⟩ (.direct d .du) = [.replace "śī"] ∧
    rewriteSup u ⟨w, .common, false⟩ (.direct d .du) = [.keep (.direct d .du)] := by
  simp [rewriteSup, directEnding, h]

-- coverage: 7.1.19 | neuterDual | Both direct dual endings of neuters receive long śī regardless of the final.
theorem neuterDual (u : Usage) (d : Direct) (w : Word) (k : Kind) :
    rewriteSup u ⟨w, k, true⟩ (.direct d .du) = [.replace "śī"] := by
  simp [rewriteSup, directEnding]

-- coverage: 7.1.20 | neuterPlural | Both direct plurals of neuters take short śi outside numeral exceptions, even for pronouns.
theorem neuterPlural (u : Usage) (d : Direct) (w : Word) (k : Kind)
    (h : k = .common ∨ k = .pronoun) :
    rewriteSup u ⟨w, k, true⟩ (.direct d .pl) = [.replace "śi"] := by
  rcases h with rfl | rfl <;> rfl

-- coverage: 7.1.21 | eightContrast | Long aṣṭā gives auś for jas and śas before numeral luk, while unaltered aṣṭan has luk.
theorem eightContrast (u : Usage) (d : Direct) (g : Bool) :
    let eight := Kind.numeral "aṣṭan".toList
    rewriteSup u ⟨"aṣṭā".toList, eight, g⟩ (.direct d .pl) = [.replace "auś"] ∧
    rewriteSup u ⟨"aṣṭan".toList, eight, g⟩ (.direct d .pl) = [.luk] := by
  constructor <;> rfl

-- coverage: 7.1.22 | numeralLuk | Simple numerals with original final ṣ or n and ḍati derivatives lose jas and śas, excluding the long eight branch.
theorem numeralLuk (u : Usage) (d : Direct) (w original : Word) (g : Bool)
    (hs : original.getLast? = some 'ṣ' ∨ original.getLast? = some 'n')
    (he : ¬ (original = "aṣṭan".toList ∧ w = "aṣṭā".toList)) :
    rewriteSup u ⟨w, .numeral original, g⟩ (.direct d .pl) = [.luk] ∧
    rewriteSup u ⟨w, .dati, g⟩ (.direct d .pl) = [.luk] := by
  simp only [rewriteSup, directEnding, numeralPlural, if_neg he, if_pos hs]
  constructor <;> rfl

/-- The ending of the citation alone does not determine numeral behavior.
    Rājan and pañcan both end in n, while kati has the ḍati provenance. -/
theorem numeralContrast (d : Direct) :
    rewriteSup .ordinary ⟨"rājan".toList, .common, false⟩ (.direct d .pl) =
      [.keep (.direct d .pl)] ∧
    rewriteSup .ordinary ⟨"pañcan".toList, .numeral "pañcan".toList, false⟩
      (.direct d .pl) = [.luk] ∧
    rewriteSup .ordinary ⟨"kati".toList, .dati, false⟩ (.direct d .pl) = [.luk] := by
  cases d <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 7.1.23 | neuterLukIff | In the modeled neuter direct singulars luk applies exactly outside the short-a exception.
theorem neuterLukIff (u : Usage) (d : Direct) (w : Word) (k : Kind) :
    rewriteSup u ⟨w, k, true⟩ (.direct d .sg) = [.luk] ↔ w.getLast? ≠ some 'a' := by
  by_cases h : w.getLast? = some 'a' <;> simp [rewriteSup, directEnding, h]

-- coverage: 7.1.24 | neuterAmIff | Am replaces either direct singular exactly for a short-a neuter before further lexical exceptions.
theorem neuterAmIff (u : Usage) (d : Direct) (b : Nominal) :
    rewriteSup u b (.direct d .sg) = [.replace "am"] ↔
      b.neuter = true ∧ b.stem.getLast? = some 'a' := by
  by_cases g : b.neuter = true <;> by_cases h : b.stem.getLast? = some 'a' <;>
    simp [rewriteSup, directEnding, g, h]

/-- The independent singular, dual and plural rules jointly force
    nominative/accusative syncretism in every modeled neuter paradigm. -/
theorem neuterSyncretism (u : Usage) (w : Word) (k : Kind) (n : Count) :
    rewriteSup u ⟨w, k, true⟩ (.direct .nom n) =
    rewriteSup u ⟨w, k, true⟩ (.direct .acc n) := by
  cases n <;> simp [rewriteSup, directEnding]

/-- A comparison at all three numbers. Only direct case suffix material
    is shown, so the empty string denotes the contribution after luk. -/
theorem neuterParadigms (d : Direct) :
    let suffixes := fun (w : Word) =>
      [Count.sg, .du, .pl].map fun n =>
        (rewriteSup .ordinary ⟨w, .common, true⟩ (.direct d n)).map Ending.spelling
    suffixes "kuṇḍa".toList = [["am"], ["śī"], ["śi"]] ∧
    suffixes "dadhi".toList = [[""], ["śī"], ["śi"]] := by
  constructor <;> rfl

/-- The only source of nominal branching in ordinary usage in this
    fragment is the intersection of the two cases and the designated nine.
    The short-a condition follows from the lexical list. -/
theorem ordinaryBranchingIff (b : Nominal) (s : Sup) :
    (rewriteSup .ordinary b s).length = 2 ↔
      (s = .Nasi ∨ s = .Ni) ∧ b.kind.pronominal = true ∧ b.stem ∈ purvaNine := by
  cases s with
  | direct => simp [rewriteSup]
  | bhis =>
    by_cases hk : b.kind.blocksAis = true <;>
      by_cases ha : b.stem.getLast? = some 'a' <;>
      simp [rewriteSup, bhisChoices, hk, ha]
  | _ =>
    by_cases hn : b.stem ∈ purvaNine
    · have ha := nineEndInA _ hn
      by_cases hp : b.kind.pronominal = true <;>
        simp [rewriteSup, pronounOblique, ha, hn, hp]
    · by_cases ha : b.stem.getLast? = some 'a' <;>
        by_cases hp : b.kind.pronominal = true <;>
        simp [rewriteSup, pronounOblique, ha, hn, hp]

/-- Even with the Vedic examples, each input has either one or two
    distinct nominal outputs. In particular luk is a result, not failure. -/
theorem distinctAlternatives (u : Usage) (b : Nominal) (s : Sup) :
    let xs := rewriteSup u b s
    xs.Nodup ∧ (xs.length = 1 ∨ xs.length = 2) := by
  cases s with
  | direct => simp [rewriteSup]
  | bhis =>
    simp only [rewriteSup, bhisChoices]
    split
    · simp
    split
    · simp
    split <;> simp
  | _ =>
    by_cases ha : b.stem.getLast? = some 'a' <;>
      by_cases hp : b.kind.pronominal = true <;>
      by_cases hn : b.stem ∈ purvaNine <;>
      simp [rewriteSup, pronounOblique, ordinaryOblique, ha, hp, hn]

end Panini.Batch.B160
