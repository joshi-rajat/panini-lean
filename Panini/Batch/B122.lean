import Std

/-!
# Bahuvrīhi endings, Aṣṭādhyāyī 5.4.141–160

Inputs are already analysed possessive bahuvrīhis (2.2.24). The left member
is a list of constituents, so *kuḍmala + agra* can be distinguished from
an unrelated spelling. The right member is a stem in normalized IAST before
inflection. The meaning, Vedic register, gender of the external referent
and number of the internal final member are supplied, never inferred from
surface spelling. Only the readings distinguished below are considered.
Assume no earlier samāsānta outside this window is prescribed.

Outputs are alternatives at the compound boundary. Each records the new
right stem, a separate suffix if any, and the marker of this operation.
There is no sandhi, final devoicing, feminine formation, shortening,
n-deletion or case inflection. In particular, *dat* here precedes num,
*kakud* precedes *kakut*, and *pravāṇī* precedes shortening to *pravāṇi*.
The ordering of alternatives carries no preference.

Text and inherited terms, rows 2421–2440 of the project source:
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
Readings and examples throughout follow the Kāśikāvṛtti, 5.4.141–160:
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
Additional references and scope restrictions appear beside the definitions.
-/

namespace Panini.Batch.B122

inductive Sense where
  | plain | age | condition | name | namedPeak | friend | enemy
  | praise | bodyPart | newCloth
  deriving DecidableEq, Repr

inductive Count where
  | one | two | many
  deriving DecidableEq, Repr

structure Compound where
  left : List String
  right : String
  sense : Sense := .plain
  feminine : Bool := false
  vedic : Bool := false
  count : Count := .one
  deriving DecidableEq, Repr

structure Ending where
  stem : String
  suffix : List String
  marker : Option Char
  deriving DecidableEq, Repr

def bare (stem : String) : Ending := ⟨stem, [], none⟩
def dat : Ending := ⟨"dat", [], some 'ṛ'⟩
def withKap (stem : String) : Ending := ⟨stem, ["ka"], some 'p'⟩

/-- Keep the pre-sandhi segmentation, including any compound-final suffix. -/
def pieces (c : Compound) (e : Ending) : List String :=
  c.left ++ (e.stem :: e.suffix)

/-- Simple first members for the examples. -/
def pair (first last : String) (meaning : Sense := .plain) : Compound :=
  { left := [first], right := last, sense := meaning }

/-!
## Replacements and deletions

5.4.141 inherits the numeral or su restriction from 5.4.140. The numeral
sample is dvi, tri and catur. The Vedic extension releases that restriction.
For 5.4.144 we retain saṃjñā following the Kāśikā, but release the feminine
condition following the Nyāsa. We test the non-feminine naming cases.
5.4.145 uses the four explicit simple words and a final constituent agra,
with no further words inferred from ca. We stay outside overlapping
optional and mandatory dental environments.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.141.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.144.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.145.htm
-/

def isName (s : Sense) : Bool := s == .name || s == .namedPeak

def simpleMember (xs : List String) (words : List String) : Bool :=
  match xs with
  | [w] => words.contains w
  | _ => false

def dental (c : Compound) : Option (List Ending) :=
  if c.vedic ||
     (c.sense == .age && simpleMember c.left ["dvi", "tri", "catur", "su"]) ||
     (isName c.sense && c.feminine) then some [dat]
  else if c.left.getLast? == some "agra" ||
     simpleMember c.left ["śuddha", "śubhra", "vṛṣa", "varāha"] ||
     (isName c.sense && simpleMember c.left ["śyāva", "aroka"]) then
    some [dat, bare c.right]
  else none

/-- The short-a *kakuda* denotes a hump or peak, long-ā *kākuda*
a palate. The mountain sense selects the specific name, excluding a mere
description of three peaks. We write dur in its combining form before h.
A returned list, even with an unchanged alternative, records that a
samāsānta was prescribed. Only none leaves the issue open for 5.4.154. -/
def special (c : Compound) : Option (List Ending) :=
  let deleted := bare (c.right.dropRight 1)
  if c.right == "danta" then dental c
  else if c.right == "kakuda" &&
    (c.sense == .age || c.sense == .condition ||
     (c.sense == .namedPeak && c.left == ["tri"])) then some [deleted]
  else if c.right == "kākuda" && simpleMember c.left ["ud", "vi"] then
    some [deleted]
  else if c.right == "kākuda" && c.left == ["pūrṇa"] then
    some [deleted, bare c.right]
  else if c.right == "hṛdaya" &&
    ((c.sense == .friend && c.left == ["su"]) ||
     (c.sense == .enemy && c.left == ["dur"])) then
    some [bare "hṛd"]
  else none

-- coverage: 5.4.141 | ageTeeth | In an age reading dvi, tri, catur or su before danta gives marked dat, unlike a plain two-toothed description.
theorem ageTeeth :
    (["dvi", "tri", "catur", "su"].map fun x =>
      special (pair x "danta" .age)) = List.replicate 4 (some [dat]) ∧
    special (pair "dvi" "danta") = none ∧
    special (pair "su" "danta") = none ∧
    special (pair "sama" "danta" .age) = none := by decide

-- coverage: 5.4.142 | vedicTeeth | Vedic danta loses the requirement of age and a numeral or su first member.
theorem vedicTeeth (xs : List String) (s : Sense) (f : Bool) :
    special { left := xs, right := "danta", sense := s, feminine := f,
              vedic := true } = some [dat] := by rfl

-- coverage: 5.4.143 | feminineNames | A feminine designation has dat even without a numeral, with independent gender and naming controls.
theorem feminineNames (xs : List String) :
    special { left := xs, right := "danta", sense := .name,
              feminine := true } = some [dat] ∧
    special { pair "sama" "danta" with feminine := true } = none ∧
    special (pair "phāla" "danta" .name) = none := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 5.4.144 | colorNames | The Kāśikā naming reading permits both stem choices after śyāva and aroka in non-feminine names.
theorem colorNames :
    special (pair "śyāva" "danta" .name) = some [dat, bare "danta"] ∧
    special (pair "aroka" "danta" .name) = some [dat, bare "danta"] ∧
    special (pair "śyāva" "danta") = none ∧
    special (pair "aroka" "danta") = none := by decide

-- coverage: 5.4.145 | tipTeeth | The last constituent agra, or one of four specified simple first members, licenses both dat and danta.
theorem tipTeeth (xs : List String) :
    special { left := xs ++ ["agra"], right := "danta" } =
      some [dat, bare "danta"] ∧
    (["śuddha", "śubhra", "vṛṣa", "varāha"].map fun w =>
      special (pair w "danta")) =
      List.replicate 4 (some [dat, bare "danta"]) ∧
    special { left := ["agra", "kuḍmala"], right := "danta" } = none := by
  refine ⟨?_, by decide⟩
  change dental { left := xs ++ ["agra"], right := "danta" } = _
  simp [dental, isName]

-- coverage: 5.4.146 | humpCondition | Final a is lost from kakuda in stage or condition readings, with a plain color description as a control.
theorem humpCondition (xs : List String) :
    special { left := xs, right := "kakuda", sense := .condition } =
      some [bare "kakud"] ∧
    special { left := xs, right := "kakuda", sense := .age } =
      some [bare "kakud"] ∧
    special (pair "śveta" "kakuda") = none := by exact ⟨rfl, rfl, rfl⟩

-- coverage: 5.4.147 | particularPeak | Only tri with the specific mountain naming sense produces trikakud among the peak examples.
theorem particularPeak :
    special (pair "tri" "kakuda" .namedPeak) = some [bare "kakud"] ∧
    special (pair "tri" "kakuda") = none ∧
    special (pair "dvi" "kakuda" .namedPeak) = none := by decide

-- coverage: 5.4.148 | palateDeletion | Both ud and vi delete the final a of kākuda, with short-a kakuda as a control.
theorem palateDeletion :
    special (pair "ud" "kākuda") = some [bare "kākud"] ∧
    special (pair "vi" "kākuda") = some [bare "kākud"] ∧
    special (pair "ud" "kakuda") = none ∧
    special (pair "vi" "kakuda") = none := by decide

-- coverage: 5.4.149 | fullPalate | Pūrṇa permits retained and deleted a of kākuda, contrasting with obligatory deletion in the age reading of kakuda.
theorem fullPalate :
    special (pair "pūrṇa" "kākuda") = some [bare "kākud", bare "kākuda"] ∧
    special (pair "pūrṇa" "kakuda" .age) = some [bare "kakud"] ∧
    special (pair "pūrṇa" "kakuda") = none := by decide

-- coverage: 5.4.150 | pairedHeart | Su and dur require the matching friend or enemy sense to replace hṛdaya by hṛd.
theorem pairedHeart :
    special (pair "su" "hṛdaya" .friend) = some [bare "hṛd"] ∧
    special (pair "dur" "hṛdaya" .enemy) = some [bare "hṛd"] ∧
    special (pair "su" "hṛdaya" .enemy) = none ∧
    special (pair "dur" "hṛdaya" .friend) = none ∧
    special (pair "su" "hṛdaya") = none ∧
    special (pair "dur" "hṛdaya") = none := by decide

/-!
## Scope of kap and its prohibitions

In 5.4.151 the five forms cited with case endings have a singular
restriction on the final member in the expansion. We use normalized stems
and follow the Tattvabodhinī's restricted reading of lakṣmī, keeping
non-singular lakṣmī out of the general nadī path. The nañ condition on
artha is checked against the analysed left member.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.151.htm

The nadī sample is lexical, evaluated on the final constituent before
compound-level gender operations. We model the īyas prohibition with
śreyas and its feminine śreyasī, for which 5.4.156 blocks distinct paths.
Only the name prohibition in 5.4.155 is confined to the residual rule.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.153.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.154.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.155.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.156.htm
-/

def urasGroup (c : Compound) : Bool :=
  ["uras", "sarpis", "upānah", "dadhi", "madhu", "śāli"].contains c.right ||
  (c.count == .one &&
    ["puṃs", "anaḍuh", "nau", "payas", "lakṣmī"].contains c.right) ||
  (c.right == "artha" && c.left == ["nañ"])

def nadiSample (stem : String) : Bool :=
  ["kumārī", "brahmabandhū", "nāḍī", "tantrī", "pravāṇī", "śreyasī"].contains stem

/-- Test the right edge on characters, including precomposed ṛ. -/
def endsInIn (stem : String) : Bool :=
  stem.toList.reverse.take 2 == ['n', 'i']

def endsInR (stem : String) : Bool :=
  stem.toList.getLast? == some 'ṛ'

/-- Mandatory sources before the prohibitions of 5.4.156–160. -/
def required (c : Compound) : Bool :=
  urasGroup c || (c.feminine && endsInIn c.right) ||
  nadiSample c.right || endsInR c.right

/-- The exceptional niṣpravāṇi is represented by nis + pravāṇī in
the sense of newly finished cloth with the weaver's implement removed.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.160.htm -/
def prohibits (c : Compound) : Bool :=
  (c.vedic && endsInR c.right) ||
  ["śreyas", "śreyasī"].contains c.right ||
  (c.right == "bhrātṛ" && c.sense == .praise) ||
  (c.sense == .bodyPart && ["nāḍī", "tantrī"].contains c.right) ||
  (c.sense == .newCloth && c.left == ["nis"] && c.right == "pravāṇī")

/-- Apply only after other samāsāntas have been ruled out. -/
def kapChoices (c : Compound) : List Ending :=
  if prohibits c then [bare c.right]
  else if required c then [withKap c.right]
  else if isName c.sense then [bare c.right]
  else [withKap c.right, bare c.right]

def endings (c : Compound) : List Ending :=
  (special c).getD (kapChoices c)

def forms (c : Compound) : List (List String) :=
  (endings c).map (pieces c)

/-- Any specific substitution or deletion, even optional, preempts the
residual branch. This works for an arbitrary list of licensed outcomes. -/
theorem specificFirst (c : Compound) (es : List Ending)
    (h : special c = some es) : endings c = es := by
  simp [endings, h]

/-- A prohibition cannot be undone by the fallback with optional kap. -/
theorem noRevival (c : Compound) (h : prohibits c = true) :
    kapChoices c = [bare c.right] := by simp [kapChoices, h]

/-- Exact test for the two alternatives in the residual branch. -/
theorem optionalIff (c : Compound) :
    (kapChoices c).length = 2 ↔
      prohibits c = false ∧ required c = false ∧ isName c.sense = false := by
  cases h : prohibits c <;> cases j : required c <;> cases k : isName c.sense <;>
    simp [kapChoices, h, j, k]

-- coverage: 5.4.151 | urasAndNumber | Uras takes kap independently of number, while puṃs has a singular restriction and artha distinguishes nañ from apa.
theorem urasAndNumber (n : Count) :
    endings { pair "vyūḍha" "uras" with count := n } = [withKap "uras"] ∧
    endings (pair "eka" "puṃs") = [withKap "puṃs"] ∧
    endings { pair "dvi" "puṃs" with count := .two } =
      [withKap "puṃs", bare "puṃs"] ∧
    endings { pair "bahu" "puṃs" with count := .many } =
      [withKap "puṃs", bare "puṃs"] ∧
    endings (pair "nañ" "artha") = [withKap "artha"] ∧
    endings (pair "apa" "artha") = [withKap "artha", bare "artha"] := by
  exact ⟨rfl, by decide⟩

theorem lakshmiRestriction :
    endings (pair "akṛśa" "lakṣmī") = [withKap "lakṣmī"] ∧
    endings { pair "akṛśa" "lakṣmī" with count := .many } =
      [withKap "lakṣmī", bare "lakṣmī"] := by decide

-- coverage: 5.4.152 | feminineIn | With daṇḍin at the right edge, feminine external reference forces kap where non-feminine reference allows omission.
theorem feminineIn (xs : List String) :
    endings { left := xs, right := "daṇḍin", feminine := true } =
      [withKap "daṇḍin"] ∧
    endings { left := xs, right := "daṇḍin" } =
      [withKap "daṇḍin", bare "daṇḍin"] ∧
    endings { left := xs, right := "svāmin", feminine := true } =
      [withKap "svāmin"] := by exact ⟨rfl, rfl, rfl⟩

-- coverage: 5.4.153 | nadiAndR | Two nadī stems and an ṛ-final stem each have the sole segmented output with ka in plain non-Vedic use.
theorem nadiAndR (xs : List String) :
    forms { left := xs, right := "kumārī" } = [xs ++ ["kumārī", "ka"]] ∧
    forms { left := xs, right := "brahmabandhū" } = [xs ++ ["brahmabandhū", "ka"]] ∧
    forms { left := xs, right := "kartṛ" } = [xs ++ ["kartṛ", "ka"]] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 5.4.154 | residualAlternatives | Optional kap on unspecialized yaśas, with a prior optional deletion preempting both suffix alternatives.
theorem residualAlternatives :
    forms (pair "mahā" "yaśas") =
      [["mahā", "yaśas", "ka"], ["mahā", "yaśas"]] ∧
    forms (pair "pūrṇa" "kākuda") =
      [["pūrṇa", "kākud"], ["pūrṇa", "kākuda"]] ∧
    forms (pair "tri" "danta" .age) = [["tri", "dat"]] := by decide

-- coverage: 5.4.155 | nameGate | Designation blocks residual kap on yaśas but leaves specifically required kap on a nadī example.
theorem nameGate :
    endings (pair "viśva" "yaśas" .name) = [bare "yaśas"] ∧
    endings (pair "viśva" "yaśas") = [withKap "yaśas", bare "yaśas"] ∧
    endings (pair "viśva" "kumārī" .name) = [withKap "kumārī"] := by decide

-- coverage: 5.4.156 | comparativeBlock | Śreyas and śreyasī block the residual and the otherwise mandatory nadī paths respectively.
theorem comparativeBlock (xs : List String) :
    required { left := xs, right := "śreyas" } = false ∧
    required { left := xs, right := "śreyasī" } = true ∧
    endings { left := xs, right := "śreyas" } = [bare "śreyas"] ∧
    endings { left := xs, right := "śreyasī" } = [bare "śreyasī"] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 5.4.157 | praisedBrother | Praise blocks the ṛ-final path specifically for bhrātṛ, with a non-praising brother and another kin stem as controls.
theorem praisedBrother :
    endings (pair "su" "bhrātṛ" .praise) = [bare "bhrātṛ"] ∧
    endings (pair "mūrkha" "bhrātṛ") = [withKap "bhrātṛ"] ∧
    endings (pair "su" "pitṛ" .praise) = [withKap "pitṛ"] := by decide

-- coverage: 5.4.158 | vedicR | Any Vedic input ending in ṛ loses the otherwise required kap at the suffix stage.
theorem vedicR (c : Compound) (v : c.vedic = true)
    (r : endsInR c.right = true) :
    required c = true ∧ kapChoices c = [bare c.right] := by
  constructor
  · simp [required, r]
  · apply noRevival
    simp [prohibits, v, r]

theorem vedicContrast :
    forms { pair "hata" "mātṛ" with vedic := true } = [["hata", "mātṛ"]] ∧
    forms (pair "hata" "mātṛ") = [["hata", "mātṛ", "ka"]] ∧
    forms { pair "bahu" "kumārī" with vedic := true } = [["bahu", "kumārī", "ka"]] := by
  decide

-- coverage: 5.4.159 | anatomy | Body-part readings suppress kap for both nāḍī and tantrī, with non-anatomical senses retaining it.
theorem anatomy (xs : List String) :
    endings { left := xs, right := "nāḍī", sense := .bodyPart } = [bare "nāḍī"] ∧
    endings { left := xs, right := "tantrī", sense := .bodyPart } = [bare "tantrī"] ∧
    endings { left := xs, right := "nāḍī" } = [withKap "nāḍī"] ∧
    endings { left := xs, right := "tantrī" } = [withKap "tantrī"] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 5.4.160 | finishedWeaving | Nis plus pravāṇī for finished cloth blocks specifically licensed nadī kap before shortening.
theorem finishedWeaving :
    required (pair "nis" "pravāṇī" .newCloth) = true ∧
    forms (pair "nis" "pravāṇī" .newCloth) = [["nis", "pravāṇī"]] ∧
    forms (pair "bahu" "pravāṇī") = [["bahu", "pravāṇī", "ka"]] := by decide

end Panini.Batch.B122
