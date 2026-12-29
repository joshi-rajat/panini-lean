import Panini.Derivation.Feminine
import Panini.Derivation.FeminineActions
import Panini.Derivation.FeminineStems
import Panini.Batch.B157
import Panini.Batch.B199
import Panini.Batch.B200

/-!
# Class terms, names and feminine compounds at 4.1.60–72

We take an analysed principal base in feminine use. Jāti, restriction to
feminine use, naming and comparison are semantic inputs. The alternatives
of an affix rule are distinct from hypotheses about the intended meaning.
The outputs are unaccented IAST. Inflection covers ordinary, regular,
nonvocative nominatives and accusatives at pause. The Vedic comparison
stops at stem formation. The caller supplies the lexical identities and
the combining forms unless an operation below explicitly joins them.
There is no inference of class membership from spelling alone.

Kāśikā and Nyāsa on the conditions, vārttikas and counterexamples

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.60.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.61.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.62.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.63.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.64.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.65.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.69.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.72.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.149.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.109.htm
* https://www.learnsanskrit.org/guide/nominals/i-and-u-stems/
* https://www.learnsanskrit.org/guide/nominals/aa-ii-and-uu-stems/
-/

namespace Panini.Derivation.FeminineJati

open Batch Grammar
open B160 (Direct Count)

/-! ## Common inflection

The retained front excludes the final vowel. We distinguish ṅīp and ṅīṣ
through selection. Their regular segmental inflection uses one ī paradigm.
For u and ū, the same śas merger gives ūḥ, but only short u receives
guṇa before jas and contraction before the dual endings.
-/

inductive Ending where
  | tap | ngip | ngis | shortI | shortU | ung
  deriving DecidableEq, Repr

def ofAffix : B066.Affix → Ending
  | .tap => .tap
  | .ngip => .ngip
  | .ngis => .ngis
  | .ung => .ung

structure Path where
  front : String
  ending : Ending
  deriving DecidableEq, Repr

def Path.stem (p : Path) :=
  match p.ending with
  | .tap => Feminine.stem p.front .tap
  | .ngis | .ngip => p.front ++ "ī"
  | .shortI => p.front ++ "i"
  | .shortU => FeminineStems.stem p.front .bare
  | .ung => FeminineStems.stem p.front .ung

def finishU : B128.Segments → List String
  | ['u','s'] => Paradigm.pause "us"
  | ['U','s'] => Paradigm.pause "ūs"
  | ['u','m'] => ["um"]
  | ['U','m'] => ["ūm"]
  | ['U'] => ["ū"]
  | ['U','O'] => VowelJunction.surfaces "" .internal false .uu .au ""
  | ['U','a','s'] =>
    (VowelJunction.surfaces "" .internal false .uu .a "s").flatMap Paradigm.pause
  | ['u','a','s'] =>
    (B176.decline (.short "" .u .fem) .jas).flatMap fun f =>
      if f.last = "o" ∧ f.ending = "as" then
        (VowelJunction.surfaces "" .internal false .o .a "s").flatMap Paradigm.pause
      else []
  | _ => []

def uCells (q : B128.Qty) (d : Direct) (n : Count) :=
  let stem := [B128.vocalic .u q]
  let e := B160.directEnding ⟨stem, .common, false⟩ d n
  (Feminine.localSup? e).toList.flatMap fun s =>
    (B128.nominal .u q s .fem .ordinary).flatMap finishU

def Path.words (p : Path) (d : Direct) (n : Count) : List String :=
  match p.ending with
  | .tap => Feminine.inflect p.front .tap d n
  | .ngip | .ngis => Feminine.inflect p.front .ngip d n
  | .shortI => FeminineActions.decline p.front .shortI d n
  | .shortU => (uCells .short d n).map (p.front ++ ·)
  | .ung => (uCells .long d n).map (p.front ++ ·)

def tail : Ending → Direct → Count → String
  | .tap, d, n => Feminine.tail .tap d n
  | .ngip, d, n | .ngis, d, n => Feminine.tail .ngip d n
  | .shortI, d, n => FeminineActions.tail .shortI d n
  | .shortU, .nom, .sg => "uḥ"
  | .shortU, .acc, .sg => "um"
  | .shortU, _, .du => "ū"
  | .shortU, .nom, .pl => "avaḥ"
  | .ung, .nom, .sg => "ūḥ"
  | .ung, .acc, .sg => "ūm"
  | .ung, _, .du => "vau"
  | .ung, .nom, .pl => "vaḥ"
  | .shortU, .acc, .pl | .ung, .acc, .pl => "ūḥ"

-- coverage: 7.3.109 | direct_cells | In ordinary feminine u stems, jas yields avaḥ after short u by guṇa, but vaḥ after long ū.
-- connects: Panini.Batch.B128 | Panini.Batch.B176 | direct_cells | Only the unmerged short-u jas sequence calls for the short-vowel grade.
-- connects: Panini.Derivation.Feminine | Panini.Derivation.FeminineActions | direct_cells | Ordinary long ā and ī as well as bare i use the existing direct inflections.
theorem direct_cells (p : Path) (d : Direct) (n : Count) :
    p.words d n = [p.front ++ tail p.ending d n] := by
  obtain ⟨b,r⟩ := p
  cases r with
  | tap => exact Feminine.inflect_eq b .tap d n
  | ngip | ngis => exact Feminine.inflect_eq b .ngip d n
  | shortI => exact FeminineActions.cells b .shortI d n
  | _ => cases d <;> cases n <;> rfl

-- connects: Panini.Derivation.FeminineStems | Panini.Batch.B128 | singular_agreement | Both quantities in the new case-number computation give the same direct singular words as the seven-case parser.
theorem singular_agreement (b : String) (d : Direct) :
    (Path.mk b .shortU).words d .sg = FeminineStems.inflect b .bare (Feminine.row d) ∧
    (Path.mk b .ung).words d .sg = FeminineStems.inflect b .ung (Feminine.row d) := by
  simp only [direct_cells, FeminineStems.paradigm]
  cases d <;> exact ⟨rfl,rfl⟩

def Ending.vowel : Ending → B127.V
  | .ngip | .ngis => .ii
  | .tap => .aa
  | .shortI => .i
  | .shortU => .u
  | .ung => .uu

def Ending.series : Ending → B128.Series
  | .ngip | .ngis | .shortI => .i
  | .tap => .a
  | .shortU | .ung => .u

private theorem cancel (b x y : String) : b ++ x = b ++ y ↔ x = y := by
  constructor
  · intro h
    have hh := congrArg String.data h
    rw [String.data_append, String.data_append] at hh
    exact congrArg String.mk (List.append_cancel_left hh)
  · rintro rfl
    rfl

theorem same_cell (b : String) (r s : Ending) (d : Direct) (n : Count) :
    (Path.mk b r).words d n = (Path.mk b s).words d n ↔
      r.vowel = s.vowel ∨ (r.series = s.series ∧ d = .acc ∧ n = .pl) := by
  simp only [direct_cells, List.cons.injEq, and_true, cancel]
  cases r <;> cases s <;> cases d <;> cases n <;> decide

def words (ps : List Path) (d : Direct) (n : Count) :=
  ps.flatMap fun p => p.words d n

def recover (ps : List Path) (d : Direct) (n : Count) (w : String) :=
  ps.filter fun p => decide (w ∈ p.words d n)

theorem recover_iff (ps : List Path) (p : Path) (d : Direct) (n : Count) (w : String) :
    p ∈ recover ps d n w ↔ p ∈ ps ∧ w = p.front ++ tail p.ending d n := by
  simp [recover, direct_cells]

/-! ## The jāti branch

The basic test uses the final constituent, whereas the first member
also matters in the ajādi exclusions. In the regular domain short a has
the ṭāp fallback, and short i and u can remain unextended. Exclude separate
overriding prescriptions. The small supplementary lists follow the
Kāśikā's discussion at 63 and 66, including the inanimate alābu and
karkandhu but excluding rajju and hanu. At 63 we take three of the
exceptional y stems. This does not decide between the list at 63 and
the gaurādi account of matsya in the commentary at 6.4.149.
-/

open B066 (Base Denotation)

def supplement : Base → Denotation → Bool → Option Ending
  | .simple w, .otherClass, f =>
    if f = false ∧ w ∈ ["haya","gavaya","matsya"] then some .ngis
    else if w ∈ ["alābu","karkandhu"] then some .ung else none
  | _, _, _ => none

def fallback : Option Char → Option Ending
  | some 'a' => some .tap
  | some 'i' => some .shortI
  | some 'u' => some .shortU
  | _ => none

def choose (b : Base) (j : Denotation) (femOnly : Bool) :=
  supplement b j femOnly <|>
    (B066.classAffix b j femOnly).map ofAffix <|> fallback b.finalSound

/-- The first member is supplied in its combining spelling except
for nañ before mūla. On the right we only inspect the final a or i,
and lexical matsya, all in the shared ASCII subset of IAST and SLP1. -/
def initial : Base → String
  | .simple _ => ""
  | .compound _ "nañ" "mūla" => "a"
  | .compound _ a _ => a

def makeClass (b : Base) (e : Ending) : Path :=
  let last := b.lastWord.toList
  let front := if e = .ngis then B158.yaEdit .lexical .feminineI last
    else last.dropLast
  ⟨initial b ++ String.mk front, e⟩

def classPaths (b : Base) (j : Denotation) (femOnly : Bool) :=
  (choose b j femOnly).toList.map (makeClass b)

-- coverage: 4.1.63 | ordinary_a | Ordinary a-final jāti use requires freedom from feminine restriction and a non-y penult. Otherwise the regular ṭāp alternative survives.
theorem ordinary_a (b : Base) (j : Denotation) (f : Bool)
    (a : b.finalSound = some 'a') (h : supplement b j f = none)
    (p : B066.pakaEnd b = false) (e : B066.ajadiException b = false) :
    choose b j f =
      if j ≠ .nonClass ∧ f = false ∧ b.penult ≠ some 'y' then some .ngis
      else some .tap := by
  simp [choose, h, B066.classAffix, a, p, e]
  split <;> rfl

-- coverage: 4.1.64 | restricted_a | For feminine-only a-final terms the prescribed last member overcomes the restriction unless an ajādi exception applies.
theorem restricted_a (b : Base) (j : Denotation) (a : b.finalSound = some 'a') :
    choose b j true =
      if j ≠ .nonClass ∧ B066.ajadiException b = false ∧ B066.pakaEnd b = true
      then some .ngis else some .tap := by
  have h : supplement b j true = none := by
    cases b with
    | compound => rfl
    | simple w =>
      have hu : w ∉ ["alābu","karkandhu"] := by
        intro hw
        simp at hw
        rcases hw with rfl | rfl <;> contradiction
      cases j <;> simp only [supplement, hu] <;> rfl
  simp [choose, h, B066.classAffix, a]
  split <;> rfl

-- coverage: 4.1.65 | human_vowels | Short i permits ṅīṣ even after y given the human class reading.
-- coverage: 4.1.66 | human_vowels | Human short u requires a non-y penult for ūṅ, with the separate inanimate supplement set aside.
theorem human_vowels (b : Base) (j : Denotation) (f : Bool)
    (h : supplement b j f = none) :
    (b.finalSound = some 'i' → choose b j f =
      some (if j = .humanClass then .ngis else .shortI)) ∧
    (b.finalSound = some 'u' → choose b j f =
      some (if j = .humanClass ∧ b.penult ≠ some 'y' then .ung else .shortU)) := by
  constructor <;> intro hx <;> simp [choose, h, B066.classAffix, hx] <;> split <;> rfl

-- coverage: 6.4.149 | y_contrast | In the cited additions at 4.1.63, matsya loses y before ī, while haya and gavaya retain it.
-- connects: Panini.Batch.B066 | Panini.Batch.B158 | y_contrast | The ordinary y restriction and supplementary selection precede the lexical edit, excluding a mechanical matsyī.
theorem y_contrast :
    B066.classAffix (.simple "matsya") .otherClass false = none ∧
    (["haya","gavaya","matsya"].map fun w =>
      (classPaths (.simple w) .otherClass false).map Path.stem) =
      [["hayī"],["gavayī"],["matsī"]] ∧
    words (classPaths (.simple "matsya") .otherClass false) .acc .sg = ["matsīm"] ∧
    words (classPaths (.simple "kṣatriya") .humanClass false) .nom .sg = ["kṣatriyā"] := by
  decide

theorem botanical :
    let plant := fun a z =>
      words (classPaths (.compound .possessive a z) .otherClass true) .nom .sg
    plant "śāla" "parṇa" = ["śālaparṇī"] ∧
    plant "śaṅkha" "puṣpa" = ["śaṅkhapuṣpī"] ∧ plant "sat" "puṣpa" = ["satpuṣpā"] ∧
    plant "dāsī" "phala" = ["dāsīphalī"] ∧ plant "tri" "phala" = ["triphalā"] ∧
    plant "darbha" "mūla" = ["darbhamūlī"] ∧ plant "nañ" "mūla" = ["amūlā"] := by
  decide

theorem simple_examples :
    words (classPaths (.simple "kukkuṭa") .otherClass false) .nom .sg = ["kukkuṭī"] ∧
    words (classPaths (.simple "makṣika") .otherClass true) .nom .sg = ["makṣikā"] ∧
    words (classPaths (.simple "audameyi") .humanClass false) .nom .sg = ["audameyī"] ∧
    words (classPaths (.simple "tittiri") .otherClass false) .nom .sg = ["tittiriḥ"] ∧
    words (classPaths (.simple "adhvaryu") .humanClass false) .nom .sg = ["adhvaryuḥ"] ∧
    words (classPaths (.simple "kuru") .humanClass false) .nom .sg = ["kurūḥ"] ∧
    words (classPaths (.simple "alābu") .otherClass false) .nom .sg = ["alābūḥ"] ∧
    words (classPaths (.simple "rajju") .otherClass false) .nom .sg = ["rajjuḥ"] := by
  decide

/-! ## Direction and lexical prescriptions

For a body-part compound the input is the left member in its surface
spelling before the chosen body part. We hold that spelling fixed when
comparing the two affix algorithms. Differences of accent are excluded.
-/

def partPaths (left : String) (f : B066.First) (p : B066.Part) (s : B066.Sense)
    (name : Bool) : List Path :=
  let front := left ++ String.mk (String.join (B066.sounds p)).toList.dropLast
  (B066.body f p s name false).map fun a => ⟨front, ofAffix a⟩

-- coverage: 4.1.60 | direction_segmental | Replacing the available ṅīṣ path with ṅīp leaves all six unaccented cells and their alternants unchanged for the same front.
-- connects: Panini.Batch.B066 | Panini.Derivation.Feminine | direction_segmental | All body-part prohibitions and alternatives survive directional replacement through direct inflection.
theorem direction_segmental (l : String) (p : B066.Part) (s : B066.Sense)
    (name : Bool) (d : Direct) (n : Count) :
    words (partPaths l .direction p s name) d n =
      words (partPaths l .other p s name) d n := by
  simp only [words, partPaths, B066.direction_preserves_blocks, List.flatMap_map]
  apply congrArg (fun f => (B066.body .other p s name false).flatMap f)
  funext a
  cases a <;> rfl

/-- The Kāśikā's nasal variant of prāg before m and n, and the oral
spelling before the stops of the three negative controls. -/
def east (next : Sound) : String :=
  let stop := B200.before .velar true false next
  let choices := B199.nasalChoices true .velar .third next
  if .«ṅ» ∈ choices then "prāṅ"
  else if stop = .k then "prāk" else "prāg"

theorem directional_examples (name : Bool) :
    (partPaths (east .m) .direction .mukha .subordinatePart name).map Path.ending =
      (if name then [.tap] else [.ngip,.tap]) ∧
    words (partPaths (east .m) .direction .mukha .subordinatePart name) .nom .sg =
      (if name then ["prāṅmukhā"] else ["prāṅmukhī","prāṅmukhā"]) ∧
    words (partPaths (east .n) .direction .nasika .subordinatePart name) .nom .sg =
      ["prāṅnāsikī","prāṅnāsikā"] ∧
    words (partPaths (east .g) .direction .gulpha .subordinatePart name) .nom .sg =
      ["prāggulphā"] ∧
    words (partPaths (east .k) .direction .kroda .subordinatePart name) .nom .sg =
      ["prākkroḍā"] ∧
    words (partPaths (east .j) .direction .jaghana .subordinatePart name) .nom .sg =
      ["prāgjaghanā"] := by
  cases name <;> decide

/-- Input to this branch is a ṇvi-derived upapada compound with
short-a first member. The special ūṭ is retained as a source tag
through the vowel junction. An ordinary initial ū would give o. -/
def carrier (front : String) : List Path :=
  match (B157.vocalize "" "h" true).toList with
  | 'U' :: rest => (B127.realize front (.internal .short) .uuth (String.mk rest)).map
      fun f => ⟨f,.ngis⟩
  | _ => []

-- coverage: 4.1.61 | carrier_agreement | A short-a first member plus ṇvi vāh yields auhī via the special ūṭ contact, excluding ordinary ohī.
-- connects: Panini.Batch.B157 | Panini.Batch.B127 | carrier_agreement | Vocalization of the vāh member supplies a marked long u at the preceding short a.
-- connects: Panini.Batch.B066 | Panini.Batch.B157 | carrier_agreement | The explicit two-stage change reconstructs the lexical upapada output for every such first member.
theorem carrier_agreement (front : String) (r : B066.Register) :
    (carrier front).map Path.stem = [front ++ "auhī"] ∧
    B066.lexical r (.compound .upapada (front ++ "a") "vāh") =
      some (.ngis, front ++ "auhī") ∧
    B127.realize front (.internal .short) (.plain .uu) "hī" = [front ++ "ohī"] := by
  have h : carrier front = [⟨front ++ "auh", .ngis⟩] := by
    change [Path.mk (String.join [front,"au","h"]) .ngis] = _
    simp [String.join, String.append_assoc]
  rw [h]
  simp [Path.stem, B066.lexical, String.toList, String.data_append,
    List.getLast?_append, String.append_assoc]
  change [String.join [front,"o","hī"]] = _
  simp [String.join, String.append_assoc]

def spoken (r : B066.Register) (b : Base) : List Path :=
  match b with
  | .simple "sakhi" | .compound .possessive "nañ" "śiśu" =>
    (B066.lexical r b).toList.map fun x => ⟨x.2.dropRight 1,ofAffix x.1⟩
  | _ => []

-- coverage: 4.1.62 | spoken_paths | The spoken prescription gives sakhī and possessive aśiśvī. The determinative and the Vedic context receive no result from this rule.
-- connects: Panini.Batch.B066 | Panini.Derivation.FeminineStems | spoken_paths | The v of aśiśvī agrees with the independently computed u plus ī contact.
theorem spoken_paths (r : B066.Register) (k : B066.Formation) :
    (spoken r (.simple "sakhi")).map Path.stem =
      (if r = .bhasa then [String.mk (B158.aiEdit .feminineI "sakhi".toList) ++ "ī"] else []) ∧
    (spoken r (.compound k "nañ" "śiśu")).map Path.stem =
      (if r = .bhasa ∧ k = .possessive then [FeminineStems.stem "aśiś" .ngis] else []) := by
  cases r <;> cases k <;> decide

/-! ## Ūṅ in compounds and names

Treat bāhu and ūru as whole final constituents of non-jāti possessives.
The bāhu branch takes the complete left member. For ūru we take the text
before the last short a of the left member, so the lexical test sees
the intact word before the a plus ū junction. The two further initials
sahita and saha are treated as the supplementary prescription cited at
70. The regular unextended controls follow vṛttabāhuḥ and vṛttoruḥ.
-/

inductive UBase where
  | arm (left : String)
  | thigh (beforeA : String)
  | pangu | kadru | kamandalu
  deriving DecidableEq, Repr

def UBase.analysis : UBase → Base
  | .arm s => .compound .possessive s "bāhu"
  | .thigh x => .compound .possessive (x ++ "a") "ūru"
  | .pangu => .simple "paṅgu"
  | .kadru => .simple "kadru"
  | .kamandalu => .simple "kamaṇḍalu"

def UBase.front : UBase → String
  | .arm s => s ++ "bāh"
  | .thigh x => x ++ FeminineStems.contact .a .uu ++ "r"
  | .pangu => "paṅg"
  | .kadru => "kadr"
  | .kamandalu => "kamaṇḍal"

def moreInitials : List String := ["sahita","saha"]

def usesU (q : UBase) (vedic name comparison : Bool) : Bool :=
  match q with
  | .kadru | .kamandalu =>
    (B067.uStem (q.front ++ "u") vedic name).isSome
  | _ =>
    let prescribed := B066.additionalU name comparison q.analysis
    decide (prescribed = some .ung) ||
      match q with
      | .thigh x => decide (x ++ "a" ∈ moreInitials)
      | _ => false

def uPath (q : UBase) (vedic name comparison : Bool) : Path :=
  ⟨q.front, if usesU q vedic name comparison then .ung else .shortU⟩

-- coverage: 4.1.67 | arms | On the bāhu-final name path ūṅ gives -bāhū. Descriptive use preserves short u.
-- connects: Panini.Batch.B066 | Panini.Derivation.FeminineStems | arms | The name test feeds the u plus ū merger on the whole bāhu compound.
theorem arms (s : String) (v name cmp : Bool) :
    (uPath (.arm s) v name cmp).stem = s ++ (if name then "bāhū" else "bāhu") := by
  cases name <;> simp [uPath, usesU, UBase.analysis, UBase.front, B066.additionalU,
    Path.stem, FeminineStems.stem, String.append_assoc] <;> rfl

-- coverage: 4.1.68 | pangu | The lexical ūṅ has no name or comparison condition, and yields distinct direct dual and plural forms.
theorem pangu (v name cmp : Bool) :
    (uPath .pangu v name cmp).stem = "paṅgū" ∧
    (uPath .pangu false name cmp).words .nom .du = ["paṅgvau"] ∧
    (uPath .pangu false name cmp).words .nom .pl = ["paṅgvaḥ"] := by
  exact ⟨rfl,rfl,rfl⟩

def fixed (x : String) : Bool := decide (x ++ "a" ∈ B066.four ++ moreInitials)

-- coverage: 4.1.69 | thighs | A comparison licenses ūṅ after ūru. A larger last constituent merely ending in ūru fails the same test.
-- coverage: 4.1.70 | thighs | Four named initials plus two separately documented vārttika initials retain ūṅ without comparison.
-- connects: Panini.Batch.B066 | Panini.Grammar.VowelJunction | thighs | Test the first member before coalescence, then compute the internal o and final quantity independently.
theorem thighs (x : String) (v name cmp : Bool) :
    usesU (.thigh x) v name cmp = (cmp || fixed x) ∧
    (uPath (.thigh x) v name cmp).stem =
      x ++ (if cmp || fixed x then "orū" else "oru") ∧
    B066.additionalU name cmp (.compound .possessive (x ++ "a") "svāmyūru") = none := by
  have he : usesU (.thigh x) v name cmp = (cmp || fixed x) := by
    rw [Bool.eq_iff_iff]
    simp [usesU, UBase.analysis, B066.additionalU, fixed, or_assoc]
  refine ⟨he, ?_, rfl⟩
  simp only [uPath, he, UBase.front]
  cases cmp || fixed x <;> simp [Path.stem, FeminineStems.stem, String.append_assoc] <;> rfl

-- coverage: 4.1.71 | two_registers | Kadru and kamaṇḍalu have the long stem in Vedic use irrespective of naming.
-- coverage: 4.1.72 | two_registers | In ordinary use these two bases take long ū only in names. The name marked bāhu compound has no corresponding Vedic override.
-- connects: Panini.Batch.B066 | Panini.Batch.B067 | two_registers | Distinguish three name-conditioned bases by changing register while holding the naming flag fixed.
theorem two_registers (v name cmp : Bool) (s : String) :
    (uPath .kadru v name cmp).stem = (if v || name then "kadrū" else "kadru") ∧
    (uPath .kamandalu v name cmp).stem =
      (if v || name then "kamaṇḍalū" else "kamaṇḍalu") ∧
    (uPath (.arm s) v name cmp).stem = (uPath (.arm s) false name cmp).stem := by
  rw [arms, arms]
  cases v <;> cases name <;> exact ⟨rfl,rfl,rfl⟩

/-! ## Recovering semantic conditions from an ordinary word

Keep the two boolean tests independent. A compatible flag assignment
means it survives these morphological tests, without any additional
claim about what a given proper name can mean.
-/

structure Meaning where
  name : Bool
  comparison : Bool
  deriving DecidableEq, Repr

def meanings : List Meaning := [⟨false,false⟩,⟨true,false⟩,⟨false,true⟩,⟨true,true⟩]

def criterion (q : UBase) (m : Meaning) : Bool :=
  match q with
  | .pangu => true
  | .thigh x => m.comparison || fixed x
  | _ => m.name

def reading (q : UBase) (m : Meaning) : Path := uPath q false m.name m.comparison

theorem reading_eq (q : UBase) (m : Meaning) :
    reading q m = ⟨q.front, if criterion q m then .ung else .shortU⟩ := by
  have h : usesU q false m.name m.comparison = criterion q m := by
    cases q with
    | thigh x => exact (thighs x false m.name m.comparison).1
    | arm s => simp [usesU, UBase.analysis, B066.additionalU, criterion]
    | pangu => rfl
    | _ => obtain ⟨n,c⟩ := m; cases n <;> rfl
  rw [reading, uPath, h]

def interpret (q : UBase) (d : Direct) (n : Count) (w : String) : List Meaning :=
  meanings.filter fun m => decide (w ∈ (reading q m).words d n)

theorem same_word (q : UBase) (m t : Meaning) (d : Direct) (n : Count) :
    (reading q m).words d n = (reading q t).words d n ↔
      criterion q m = criterion q t ∨ (d = .acc ∧ n = .pl) := by
  rw [reading_eq, reading_eq, same_cell]
  cases criterion q m <;> cases criterion q t <;> simp [Ending.vowel, Ending.series]

-- connects: Panini.Batch.B066 | Panini.Batch.B128 | recover_meaning | In this regular ūṅ inventory the accusative plural admits all four flag assignments even when a direct singular would distinguish the readings.
-- connects: Panini.Batch.B067 | Panini.Batch.B176 | recover_meaning | The same criterion distinguishes the ordinary kadru pair in the nominative plural through the guṇa of short u.
theorem recover_meaning (q : UBase) (m t : Meaning) (d : Direct) (n : Count)
    (w : String) (hw : w ∈ (reading q m).words d n) :
    t ∈ interpret q d n w ↔
      criterion q m = criterion q t ∨ (d = .acc ∧ n = .pl) := by
  have ht : t ∈ meanings := by obtain ⟨x,y⟩ := t; cases x <;> cases y <;> decide
  rw [← same_word]
  simp [interpret, ht, direct_cells] at hw ⊢
  rw [hw]

theorem different_cells (b : String) (d e : Direct) (n k : Count) :
    (Path.mk b .shortU).words d n = (Path.mk b .ung).words e k ↔
    d = .acc ∧ n = .pl ∧ ((e = .acc ∧ k = .pl) ∨ (e = .nom ∧ k = .sg)) := by
  simp only [direct_cells, List.cons.injEq, and_true, cancel]
  cases d <;> cases e <;> cases n <;> cases k <;> decide

theorem compound_examples :
    interpret (.arm "bhadra") .nom .sg "bhadrabāhūḥ" = [⟨true,false⟩,⟨true,true⟩] ∧
    interpret (.arm "bhadra") .acc .pl "bhadrabāhūḥ" = meanings ∧
    interpret (.arm "vṛtta") .nom .sg "vṛttabāhuḥ" = [⟨false,false⟩,⟨false,true⟩] ∧
    interpret (.thigh "karabh") .nom .sg "karabhorūḥ" = [⟨false,true⟩,⟨true,true⟩] ∧
    interpret (.thigh "vṛtt") .nom .sg "vṛttoruḥ" = [⟨false,false⟩,⟨true,false⟩] ∧
    interpret (.thigh "vām") .nom .sg "vāmorūḥ" = meanings ∧
    interpret (.thigh "vām") .nom .sg "vāmoruḥ" = [] ∧
    interpret .kadru .nom .pl "kadravaḥ" = [⟨false,false⟩,⟨false,true⟩] ∧
    interpret .kadru .nom .pl "kadrvaḥ" = [⟨true,false⟩,⟨true,true⟩] := by decide

end Panini.Derivation.FeminineJati
