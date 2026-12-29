import Panini.Batch.B008
import Panini.Batch.B036
import Panini.Batch.B037
import Panini.Batch.B038
import Panini.Batch.B126
import Panini.Batch.B170
import Panini.Grammar.Scheduler
import Panini.Integration.Nasal
import Panini.Integration.Strong

/-!
# Competing kṛtya suffixes on eight roots

Use the eight lexical analyses of B037.RRoot. Short ṛ in kṛp is tested
before lateralization. B036 supplies the early offers for the root, B038
the productive ṇyat candidate, and B037 the test for penultimate ṛ. We
compare suffixes whose residue is ya. An explicit option can reopen a
branch that the ordinary competition would exclude. The strengths below
encode these local general-to-special relations, without assuming a global
ordering. The three other kṛtyas from 3.1.96 remain separate analyses.
We work outside the striyām section, without any additional restrictions
on 3.1.94. No extra lexical or Vedic formations are inferred.

Sources for the comparisons
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.96.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.97.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.110.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.120.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.124.htm
-/

namespace Panini.Derivation.Krtya

open Batch Grammar.Scheduler Integration
open B037 (RRoot Affix)

/-- The root at the boundary, before the suffix conditions any grade. -/
def phones : RRoot → B126.Form
  | .vrt => [.p .v, .p .«ṛ», .p .t]
  | .vrdh => [.p .v, .p .«ṛ», .p .dh]
  | .krp => [.p .k, .p .«ṛ», .p .p]
  | .crt => [.p .c, .p .«ṛ», .p .t]
  | .longKrt => [.p .k, .rr, .p .t]
  | .mrj => [.p .m, .p .«ṛ», .p .j]
  | .kr => [.p .k, .p .«ṛ»]
  | .vrs => [.p .v, .p .«ṛ», .p .«ṣ»]

def standard : B126.Phone → B163.Phone
  | .p sound => .listed sound
  | .aa => .aa
  | .ii => .ii
  | .uu => .uu
  | .rr => .rr

def tokens (xs : B126.Form) := xs.map (Nasal.iast ∘ standard)
def code (r : RRoot) := (phones r).map (Strong.slp ∘ standard)
def base (r : RRoot) := B036.Base.dhatu (code r)

def suffix : Affix → B036.Affix
  | .yat => .yat
  | .kyap => .kyap
  | .nyat => .nyat

-- coverage: 3.1.97 | early_and_productive | Among these roots the early yat is proposed only for vowel-final kṛ.
-- coverage: 3.1.124 | early_and_productive | All eight also qualify for ṇyat in the restricted ṛ-final and consonant-final comparison.
-- connects: Panini.Batch.B036 | Panini.Batch.B038 | early_and_productive | The same SLP1 boundary yields a provisional yat on kṛ and a competing ṇyat on every root.
-- connects: Panini.Integration.Nasal | Panini.Batch.B037 | early_and_productive | Encoding the original phones gives the exact lexical segment list, with dh in one position.
theorem early_and_productive (r : RRoot) :
    tokens (phones r) = r.segments ∧
    (.yat ∈ B036.proposals (base r) [] ↔ r = .kr) ∧
    B038.yaChoice "" (String.mk (code r)) false = some .nyat := by
  cases r <;> decide

/-- The bare queries below also suffice for a supplied left context.
Neither module's preverb-dependent exceptions match these eight spellings. -/
-- connects: Panini.Batch.B036 | Panini.Batch.B038 | context_independent | Neither the early root proposals nor the productive ṇyat here require a particular preverb.
theorem context_independent (r : RRoot) (ps : List B036.Sounds) (p : String) (needed : Bool) :
    B036.proposals (base r) ps = B036.proposals (base r) [] ∧
    B038.yaChoice p (String.mk (code r)) needed = some .nyat := by
  constructor
  · cases r <;> cases ps <;> rfl
  · unfold B038.yaChoice B038.exceptionalYa
    cases hp : p == "A" <;> cases r <;> cases needed <;> decide

/-- Keep the earlier candidate visible even if it loses to a more
specific condition. No calls to B037.initial or B037.choices occur here. -/
def fallback (r : RRoot) : List (Candidate Affix) :=
  (if .yat ∈ B036.proposals (base r) [] then
    [⟨⟨3, 1, 97⟩, by decide, 0, .yat, none⟩] else []) ++
  (if B038.yaChoice "" (String.mk (code r)) false = some .nyat then
    [⟨⟨3, 1, 124⟩, by decide, 1, .nyat, none⟩] else [])

def ordinary (r : RRoot) : List (Candidate Affix) :=
  fallback r ++
  (if B037.upadhaKyap (tokens (phones r)) then
    [⟨⟨3, 1, 110⟩, by decide, 2, .kyap, none⟩] else [])

/-- The citation authorizes a choice. In the absence of kyap the
separately checked productive ṇyat becomes available. -/
def optionRule (r : RRoot) : List (Candidate Affix) :=
  let other := (resolve .strengthThenLater (fallback r)).head?
  match r with
  | .mrj => [⟨⟨3, 1, 113⟩, by decide, 3, .kyap, other⟩]
  | .kr | .vrs => [⟨⟨3, 1, 120⟩, by decide, 3, .kyap, other⟩]
  | _ => []

def pool (r : RRoot) := ordinary r ++ optionRule r
def select (r : RRoot) := resolve .strengthThenLater (pool r)

-- coverage: 3.1.94 | fallback_eq | For kṛ the equally realized ṇyat blocks the provisional yat when explicitly supplied as its exception.
-- connects: Panini.Batch.B036 | Panini.Grammar.Scheduler | fallback_eq | The fallback is a singleton, so taking its head as the optional alternative drops no competing result.
theorem fallback_eq (r : RRoot) :
    resolve .strengthThenLater (fallback r) = [.nyat] ∧
    (resolve .strengthThenLater (fallback r)).map suffix =
      (if .yat ∈ B036.proposals (base r) [] then B036.compete (base r) false .yat .nyat
       else [.nyat]) := by
  cases r <;> decide

-- coverage: 3.1.110 | ordinary_eq | Short penultimate ṛ selects kyap except for kṛp and cṛt, with a long ṝ control.
-- connects: Panini.Grammar.Scheduler | Panini.Batch.B037 | ordinary_eq | Selecting among cited candidates before optionality reconstructs the independent initial affix.
theorem ordinary_eq (r : RRoot) :
    resolve .strengthThenLater (ordinary r) = [r.initial] := by
  cases r <;> decide

-- coverage: 3.1.113 | select_eq | For mṛj the optional proposal adds ṇyat alongside the initial kyap.
-- coverage: 3.1.120 | select_eq | The two outputs for kṛ and vṛṣ preserve opposite defaults, with no extra yat.
-- connects: Panini.Grammar.Scheduler | Panini.Batch.B037 | select_eq | The resolved alternatives agree with the independent root-specific choice list, including its order.
theorem select_eq (r : RRoot) : select r = r.choices := by
  cases r <;> decide

theorem option_exact (r : RRoot) :
    r.initial ∈ select r ∧ (select r).Nodup ∧
      ((select r).length = 2 ↔ r = .mrj ∨ r = .kr ∨ r = .vrs) := by
  rw [select_eq]
  exact B037.optionalityPreservesDefault r

-- connects: Panini.Grammar.Scheduler | Panini.Batch.B038 | later_iff | Taking the latest citation always retains the productive ṇyat alone, losing every kyap branch.
theorem later_iff (r : RRoot) :
    resolve .later (pool r) = [.nyat] ∧
    (resolve .later (pool r) = select r ↔ r = .krp ∨ r = .crt ∨ r = .longKrt) := by
  cases r <;> decide

/-! ## What survives outside the shared ya residue? -/

/-- Keep an earlier affix just when it survives every selected ya
competitor in the local B036 comparison. Require the same analysed root. -/
def menu (b : B036.Base) (r : RRoot) : List B036.Affix :=
  if b = base r then
    let chosen := (select r).map suffix
    let survivors := (B036.proposals b []).filter fun a =>
      chosen.all (fun s => decide (a ∈ B036.compete b false a s))
    survivors ++ chosen
  else []

-- coverage: 3.1.94 | menu_eq | In this non-striyām competition the different residues persist, while the early yat on kṛ is removed.
-- coverage: 3.1.96 | menu_eq | The two tavya citations and anīyar all survive as distinct technical alternatives.
-- connects: Panini.Batch.B036 | Panini.Batch.B037 | menu_eq | Resolve same-residue suffixes and restore precisely the three independent earlier alternatives for the matching root.
theorem menu_eq (b : B036.Base) (r : RRoot) :
    menu b r = if b = base r then
      [.tavyat, .tavya, .aniyar] ++ r.choices.map suffix else [] := by
  unfold menu
  rw [select_eq]
  by_cases h : b = base r
  · subst b
    cases r <;> decide
  · simp [h]

theorem admitted_iff (b : B036.Base) (r : RRoot) :
    menu b r ≠ [] ↔ b = base r := by
  rw [menu_eq]
  split <;> simp_all

-- coverage: 3.1.91 | licenses | Every surviving option attaches to the actual supplied root with its original SLP1 segments.
-- coverage: 3.1.93 | licenses | Every retained analysis is a kṛt suffix in B036's inventory.
-- coverage: 3.1.95 | licenses | Every retained technical affix falls inside the kṛtya designation.
-- connects: Panini.Batch.B036 | Panini.Batch.B037 | licenses | All outcomes after the competition attach and pass both inherited designation checks.
theorem licenses {b : B036.Base} {r : RRoot} {a : B036.Affix} (h : a ∈ menu b r) :
    B036.attach b a = some (code r, a) ∧ B036.krt b a = true ∧ B036.krtya b a = true := by
  have eq := (admitted_iff b r).mp (List.ne_nil_of_mem h)
  subst b
  have all : ∀ x ∈ menu (base r) r,
      B036.attach (base r) x = some (code r, x) ∧
      B036.krt (base r) x = true ∧ B036.krtya (base r) x = true := by
    rw [menu_eq, if_pos rfl]
    cases r <;> decide
  exact all a h

theorem technical_count (r : RRoot) :
    (menu (base r) r).Nodup ∧
    (menu (base r) r).length = (if r = .mrj ∨ r = .kr ∨ r = .vrs then 5 else 4) := by
  rw [menu_eq, if_pos rfl]
  cases r <;> decide

/-!
## Reading the markers before attaching ya

Feed the taught non-taddhita, non-inflectional forms through B008.
Pass the removed markers and audible body separately to the tuk operation.
The transcription below is intentionally partial outside these citations.
See the Kāśikā on the short vowel and p-it conditions at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm .
-/

def taught : Affix → List B008.Phone
  | .yat => [.c .y, B008.oral .a, .c (.stop .dental .voiceless)]
  | .kyap => [.c (.stop .velar .voiceless), .c .y, B008.oral .a,
      .c (.stop .labial .voiceless)]
  | .nyat => [.c (.stop .retroflex .nasal), .c .y, B008.oral .a,
      .c (.stop .dental .voiceless)]

def readSound : B008.Phone → Option Sound
  | .c .y => some .y
  | .v .a .unspecified false => some .a
  | .c (.stop .velar .voiceless) => some .k
  | .c (.stop .labial .voiceless) => some .p
  | .c (.stop .retroflex .nasal) => some .«ṇ»
  | .c (.stop .dental .voiceless) => some .t
  | _ => none

def analysed (r : RRoot) (a : Affix) : B126.Affix :=
  let pieces := B008.analyse (.affix false false) (taught a)
  let markers := (pieces.flatMap B008.Piece.lost).filterMap readSound
  let body := (pieces.flatMap B008.Piece.overt).filterMap readSound
  ⟨if B036.krt (base r) (suffix a) then .krt else .other, markers, body.map B126.Phone.p⟩

-- coverage: 1.3.3 | marker_exact | The non-inflectional final t or p is recognized from each taught ya affix.
-- coverage: 1.3.7 | marker_exact | Initial ṇ of ṇyat survives as an indicatory sound in the marker list only.
-- coverage: 1.3.8 | marker_exact | Initial k of non-taddhita kyap is identified separately from its p.
-- coverage: 1.3.9 | marker_exact | All three overt residues agree with the same ya while their markers differ.
-- connects: Panini.Batch.B008 | Panini.Batch.B126 | marker_exact | Transcribing the lost and overt pieces succeeds without dropping any unrecognized sound.
-- connects: Panini.Batch.B008 | Panini.Batch.B036 | marker_exact | Spelling the retained sounds independently recovers each markerless residue.
theorem marker_exact (r : RRoot) (a : Affix) :
    let pieces := B008.analyse (.affix false false) (taught a)
    let aff := analysed r a
    (pieces.flatMap B008.Piece.lost).mapM readSound = some aff.markers ∧
    (B008.surface (.affix false false) (taught a)).mapM readSound = some [.y, .a] ∧
    aff.body = [.p .y, .p .a] ∧ String.join (tokens aff.body) = (suffix a).residue ∧
    aff.family = .krt ∧ aff.markers = (match a with
      | .yat => [.t] | .kyap => [.k, .p] | .nyat => [.«ṇ», .t]) := by
  cases r <;> cases a <;> decide

-- coverage: 6.1.71 | tuk_iff | Across the three analysed ya affixes only kyap triggers tuk after a short final vowel.
-- connects: Panini.Batch.B008 | Panini.Batch.B126 | tuk_iff | The extracted markers control the actual t insertion for an arbitrary root-final boundary.
theorem tuk_iff (pre : B126.Form) (x : B126.Phone) (r : RRoot) (a : Affix) :
    B126.beforeKrt pre x (analysed r a) = pre ++ [x, .p .t] ↔
      x.short = true ∧ a = .kyap := by
  obtain ⟨family, markers⟩ := (marker_exact r a).2.2.2.2
  rw [B126.krt_tuk_iff, family, markers]
  cases a <;> simp

def augmented (r : RRoot) (a : Affix) : B126.Form :=
  match (phones r).reverse with
  | [] => []
  | x :: xs => B126.beforeKrt xs.reverse x (analysed r a)

theorem augmented_eq (r : RRoot) (a : Affix) :
    augmented r a = if r = .kr ∧ a = .kyap then phones r ++ [.p .t] else phones r := by
  cases r <;> cases a <;> decide

/-- The markerless suffix alone cannot determine the stem operation,
even if the root is fixed and both affixes have actually won. -/
-- connects: Panini.Grammar.Scheduler | Panini.Batch.B126 | body_insufficient | The two resolved kṛ branches share an overt body but require incompatible tuk decisions.
theorem body_insufficient :
    ¬ ∃ f : B126.Form → B126.Form, ∀ a ∈ select .kr,
      f (analysed .kr a).body = augmented .kr a := by
  rintro ⟨f, h⟩
  have one := h .kyap (by decide)
  have two := h .nyat (by decide)
  have impossible : augmented .kr .kyap = augmented .kr .nyat := one.symm.trans two
  exact absurd impossible (by decide)

/-!
## From the selected analysis to an unaccented stem

For kṛ use B170's ordinary grade calculation and its handling of postvocalic
r. For the consonant-final roots use B037's prepared ṇyat grades. No
general computation of those grades, accent, word junction or inflection
is asserted. The left string is copied unchanged. Only the ya series is
realized here, with the other three affixes available separately in menu.
See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.115.htm .
-/

def gradeMarker (a : Affix) : B170.Marker :=
  if (analysed .kr a).markers.contains .«ṇ» then .nit else .plain

-- coverage: 7.2.115 | grade_eq | At an unblocked final ṛ the ṇ marker of ṇyat triggers ār, with yat and kyap as negative marker controls.
-- connects: Panini.Batch.B008 | Panini.Batch.B170 | grade_eq | Test the marker read from the taught suffix on an arbitrary ṛ-final input to ordinary vṛddhi.
theorem grade_eq (xs : B170.Sounds) (a : Affix) :
    B170.strengthen (.ordinary (gradeMarker a)) (xs ++ ['f']) =
      (if a = .nyat then xs ++ ['A', 'r'] else xs ++ ['f']) := by
  cases a with
  | nyat => exact B170.marked_final xs 'f' .nit (.inr rfl) (by decide)
  | yat | kyap => rfl

def krBranch (a : Affix) : B170.Sounds :=
  B170.strengthen (.ordinary (gradeMarker a))
    ((augmented .kr a).map (Strong.slp ∘ standard))

-- connects: Panini.Batch.B126 | Panini.Batch.B170 | kr_branches | The kyap path inserts t and retains ṛ, while the ṇyat path produces ār without t.
-- connects: Panini.Batch.B170 | Panini.Batch.B038 | kr_branches | The marked branch computes the same SLP1 grade as B038 before adding ya.
theorem kr_branches :
    krBranch .kyap = "kft".toList ∧
    krBranch .nyat = "kAr".toList ∧
    krBranch .nyat = (B038.yaBase (String.mk (code .kr)) .nyat).toList := by decide

/-- In the two kṛ outputs only f and A require a spelling change. -/
private def krLetter : Char → String
  | 'f' => "ṛ"
  | 'A' => "ā"
  | letter => String.singleton letter

def finish (r : RRoot) (a : Affix) : String :=
  let prepared :=
    if r = .kr then (krBranch a).map krLetter
    else if (analysed r a).markers.contains .«ṇ» then r.nyatBase
    else tokens (augmented r a)
  String.join prepared ++ String.join (tokens (analysed r a).body)

def asYa : B036.Affix → Option Affix
  | .yat => some .yat
  | .kyap => some .kyap
  | .nyat => some .nyat
  | _ => none

def derive (b : B036.Base) (r : RRoot) (left : String) : List B037.Form :=
  ((menu b r).filterMap asYa).map fun a => (a, left ++ finish r a)

theorem projection (r : RRoot) : (menu (base r) r).filterMap asYa = select r := by
  rw [menu_eq, if_pos rfl, select_eq]
  cases r <;> rfl

private theorem finish_eq (r : RRoot) (a : Affix) (h : a ∈ r.choices) :
    (a, finish r a) =
      B037.realize a "" (if a = .kyap then r.segments else r.nyatBase) := by
  revert h
  cases r <;> cases a <;> decide

-- connects: Panini.Batch.B036 | Panini.Batch.B037 | derive_eq | On the matching root the entire surviving ya list gives precisely the earlier stem alternatives, with no output on mismatched bases.
-- connects: Panini.Batch.B126 | Panini.Batch.B037 | derive_eq | Realizing the selected suffixes via marker-dependent tuk reproduces B037's direct spelling procedure for any copied left string.
-- connects: Panini.Grammar.Scheduler | Panini.Batch.B037 | derive_eq | Optionality survives through affix selection, extraction from the full menu and ordered stem formation.
theorem derive_eq (b : B036.Base) (r : RRoot) (left : String) :
    derive b r left = if b = base r then r.stems left else [] := by
  by_cases h : b = base r
  · subst b
    rw [derive, projection, select_eq, if_pos rfl, B037.RRoot.stems]
    apply List.map_inj_left.mpr
    intro a ha
    have eq := congrArg Prod.snd (finish_eq r a ha)
    simp only [B037.realize, String.empty_append] at eq
    simp only [eq, B037.realize, String.append_assoc]
  · simp [derive, menu_eq, h]

theorem examples :
    derive (base .mrj) .mrj "pari" = [(.kyap, "parimṛjya"), (.nyat, "parimārgya")] ∧
    derive (base .kr) .kr "" = [(.kyap, "kṛtya"), (.nyat, "kārya")] ∧
    derive (base .vrs) .vrs "" = [(.kyap, "vṛṣya"), (.nyat, "varṣya")] ∧
    derive (base .krp) .krp "" = [(.nyat, "kalpya")] ∧
    derive (.nominal (code .kr)) .kr "" = [] ∧ derive (base .vrt) .kr "" = [] := by
  simp only [derive_eq]
  decide

/-!
## Recovering the analysis within the sample

The residue alone loses the distinction, but the complete stems in these
eight frames distinguish all eleven analyses. Use pari with mṛj as in
the commentary. No uniqueness is claimed for a larger vocabulary.
-/

def roots : List RRoot := [.vrt, .vrdh, .krp, .crt, .longKrt, .mrj, .kr, .vrs]

def frame (r : RRoot) : String := if r = .mrj then "pari" else ""

private def search (emit : RRoot → List B037.Form) (s : String) : List (RRoot × Affix) :=
  roots.flatMap fun r =>
    ((emit r).filter fun form => form.2 == s).map fun form => (r, form.1)

def recognize := search (fun r => derive (base r) r (frame r))

private theorem search_eq :
    recognize = search (fun r => r.stems (frame r)) := by
  unfold recognize
  apply congrArg search
  funext r
  rw [derive_eq, if_pos rfl]

-- connects: Panini.Batch.B037 | Panini.Grammar.Scheduler | recognize_iff | Reverse search through the scheduled derivations neither loses nor adds analyses relative to the earlier stem lists.
theorem recognize_iff (s : String) (r : RRoot) (a : Affix) :
    (r, a) ∈ recognize s ↔ (a, s) ∈ r.stems (frame r) := by
  rw [search_eq, search, List.mem_flatMap]
  constructor
  · rintro ⟨u, _, hu⟩
    obtain ⟨⟨x, y⟩, hf, eq⟩ := List.mem_map.mp hu
    obtain ⟨h, he⟩ := List.mem_filter.mp hf
    change (u, x) = (r, a) at eq
    have ys : y = s := beq_iff_eq.mp he
    cases eq
    exact ys ▸ h
  · intro h
    refine ⟨r, ?_, List.mem_map.mpr ⟨(a, s), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩⟩
    cases r <;> decide

theorem unique_analysis {s : String} {r : RRoot} {a : Affix} (h : (r, a) ∈ recognize s) :
    recognize s = [(r, a)] := by
  have each : ∀ f ∈ r.stems (frame r), recognize f.2 = [(r, f.1)] := by
    rw [search_eq]
    cases r <;> decide
  exact each (a, s) ((recognize_iff s r a).mp h)

theorem spelling_count :
    let all := roots.flatMap fun r => (derive (base r) r (frame r)).map Prod.snd
    all.Nodup ∧ all.length = 11 := by
  simp only [derive_eq, if_pos rfl]
  decide

end Panini.Derivation.Krtya
