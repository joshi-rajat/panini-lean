import Panini.Batch.B008
import Panini.Batch.B023
import Panini.Batch.B042
import Panini.Batch.B134
import Panini.Batch.B148
import Panini.Batch.B150
import Panini.Batch.B152
import Panini.Batch.B157
import Panini.Batch.B163
import Panini.Batch.B192
import Panini.Batch.B199
import Panini.Grammar.Paradigm

/-!
# Which sound remains of añc?

We derive a small family of upapada compounds in the non-worship sense
of añc with kvin. Three masculine slots suffice to observe a strong dual
and two weak forms. Before c alone a short i or u lengthens. Applying
yaṇ prematurely, while a is still visible, would destroy that input.
The strong dual instead retains a, restores a nasal by num and permits
yaṇ. Tiras and ud illustrate separate consequences of the same decision.

The inputs are lexical analyses. A nominal companion here means the
sup-bearing analysis required for this route, including the supplied
indeclinables. A prefix label by itself does not supply that analysis.
The semantic link and any prior treatment of the internal sup are given.
No claim about other suffixes or senses follows from a rejected query.
The i of kvin is omitted as a recitation aid, as in the explanation
of 3.2.59. We use B152's pre-assimilation spelling anc, coding a silent
k-marked vi suffix as .kvi for the nasal test. B157 uses SLP1. The
displayed words use IAST at pause without accent. We check one local
accent assignment separately. No taddhita or special Vedic options.

Kāśikāvṛtti and related commentaries
* https://ashtadhyayi.com/sutraani/3/2/59
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.30.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.92.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.93.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.95.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.138.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.139.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.138.htm
  (Nyāsa on the order relative to yaṇ)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.222.htm
-/

namespace Panini.Derivation.CompoundEdit

open Batch Grammar

inductive Member where
  | visvak | deva | tad | yad | sam | tiras | saha | dadhi | madhu | ud
  deriving DecidableEq, Repr

def Member.lemma : Member → String
  | .visvak => "viṣvak" | .deva => "deva" | .tad => "tad" | .yad => "yad"
  | .sam => "sam" | .tiras => "tiras" | .saha => "saha"
  | .dadhi => "dadhi" | .madhu => "madhu" | .ud => "ud"

inductive Slot where
  | nomDual | accPlural | instrumental
  deriving DecidableEq, Repr

def Slot.suffix : Slot → B157.Suffix
  | .nomDual => .au | .accPlural => .sas | .instrumental => .ta

def Slot.ending : Slot → B163.Ending
  | .nomDual => .au | .accPlural => .shas | .instrumental => .taa

def Slot.citation : Slot → String
  | .nomDual => B063.sup .nom .du
  | .accPlural => B063.sup .acc .pl
  | .instrumental => B063.sup .instr .sg

-- connects: Panini.Batch.B157 | Panini.Batch.B163 | opposite_grades | In precisely these three cells the bha environment and non-neuter num eligibility are complementary.
theorem opposite_grades (s : Slot) :
    s.suffix.bha = !B163.strong false s.ending ∧
      (s.suffix.bha = false ↔ s = .nomDual) := by
  cases s <;> decide

inductive Link where
  | subanta (role : B042.Role)
  | prefixOnly | missing
  deriving DecidableEq, Repr

def Link.left (x : Member) : Link → B042.Left
  | .subanta r => .nominal x.lemma r
  | .prefixOnly => .preverb x.lemma
  | .missing => .bare

structure Request where
  link : Link
  finite : Bool := false
  worship : Bool := false
  deriving Repr

def authorized (q : Request) (x : Member) : Bool :=
  (B042.choices .anc (q.link.left x) .ordinary []).contains .kvin &&
    B023.analyze (.upapada (if q.finite then .finite else .declinableKrt)) ==
      some (.tatpurusa, .required)

-- coverage: 3.2.59 | authorized_iff | Only the supplied subanta analysis yields kvin for añc in this fragment.
-- coverage: 2.2.19 | authorized_iff | A declined kṛt derivative with this upapada licenses a compulsory compound, unlike a finite verb.
-- connects: Panini.Batch.B042 | Panini.Batch.B023 | authorized_iff | The selected kvin route and the upapada construction require both a subanta companion and a nonfinite head.
theorem authorized_iff (q : Request) (x : Member) :
    authorized q x = true ↔ (∃ r, q.link = .subanta r) ∧ q.finite = false := by
  cases q with
  | mk l f _ =>
    cases l <;> cases f <;> simp [authorized, Link.left, B042.choices,
      B023.upapada_boundary.1, B023.upapada_boundary.2]

def ka : B008.Phone := .c (.stop .velar .voiceless)
def na : B008.Phone := .c (.stop .dental .nasal)
def pieces := B008.analyse (.affix false false) [ka, .c .v, na]

/-- Use the marked k and the actual survivor independently. -/
def silentKit : Bool :=
  pieces.contains (.marker ka) &&
    match pieces.flatMap B008.Piece.overt with
    | [.c .v] => (B126.viResidue [.p .v]).isEmpty
    | _ => false

def roots (worship : Bool) : List String :=
  if silentKit then B152.stems "anc" .kvi (if worship then .worship else .ordinary)
  else []

-- coverage: 1.3.8 | kvin | Initial k remains available as a marker of the non-taddhita affix.
-- coverage: 1.3.3 | kvin | Final n is a marker in this noninflectional affix.
-- coverage: 1.3.9 | kvin | Both affix markers disappear before singleton v loss.
-- coverage: 6.1.67 | kvin | The one surviving v disappears in this vi-family suffix.
-- coverage: 6.4.24 | kvin | In the non-worship reading the k-marked suffix licenses loss of the root nasal.
-- coverage: 6.4.30 | kvin | The worship control retains its root nasal with the same affix.
-- connects: Panini.Batch.B008 | Panini.Batch.B126 | kvin | Separate the two it markers before testing the one remaining consonant.
-- connects: Panini.Batch.B126 | Panini.Batch.B152 | kvin | A zero audible suffix with a k marker triggers the ordinary nasal edit but respects its sense restriction.
theorem kvin : pieces = [.marker ka, .kept (.c .v), .marker na] ∧ silentKit = true ∧
    roots false = ["ac"] ∧ roots true = ["anc"] := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Compute the right member before resolving the two sides together -/

/-- Transliteration limited to the words at the stages below. -/
def encode : List Char → List Char
  | [] => []
  | 'd' :: 'h' :: xs => 'D' :: encode xs
  | 'ṣ' :: xs => 'z' :: encode xs
  | c :: xs => c :: encode xs

def slp (s : String) := String.mk (encode s.toList)

def iast (s : String) := String.join (s.toList.map fun c => match c with
  | 'D' => "dh" | 'z' => "ṣ" | 'S' => "ś" | 'Y' => "ñ"
  | 'I' => "ī" | 'U' => "ū" | _ => String.singleton c)

def residues (x : Member) (s : Slot) (worship : Bool) : List String :=
  let left := slp x.lemma
  (roots worship).flatMap fun root =>
    (B157.nominal s.suffix (.anc left (root == "anc"))).map (fun w => w.drop left.length)

def residue (x : Member) (s : Slot) : String :=
  if s = .nomDual then "ac" else if x = .ud then "Ic" else "c"

-- coverage: 6.4.138 | residues_eq | Only the nasal-less root loses a before the two weak endings, subject to the ud exception.
-- coverage: 6.4.139 | residues_eq | After ud the weak form of ac begins with long ī instead.
-- connects: Panini.Batch.B152 | Panini.Batch.B157 | residues_eq | Feed the actual nasal decision to the bha operation with the complete left member available.
theorem residues_eq (x : Member) (s : Slot) (worship : Bool) :
    residues x s worship = [if worship then "aYc" else residue x s] := by
  cases worship <;> cases x <;> cases s <;> rfl

def substitute (x : Member) (right : String) :=
  B148.directionalLeft x.lemma (.ancKvin (right == "ac"))

def quantities (x : Member) (right : String) :=
  B150.forms (slp (substitute x right)) (.anc right)

def previous (x : Member) (s : Slot) : String :=
  match x with
  | .visvak => "viṣvadri" | .deva => "devadri" | .tad => "tadri" | .yad => "yadri"
  | .sam => "sami" | .tiras => if s = .nomDual then "tiri" else "tiras"
  | .saha => "sadhri" | _ => x.lemma

def lengthens (x : Member) (s : Slot) : Bool :=
  s != .nomDual && x != .ud && x != .tiras

-- coverage: 6.3.92 | substitution | The four selected adri substitutions precede both residual c and intact ac.
-- coverage: 6.3.93 | substitution | Sam supplies sami for both grades of the following member.
-- coverage: 6.3.94 | substitution | Tiras supplies tiri only in the strong dual where a survives.
-- coverage: 6.3.95 | substitution | Saha supplies sadhri even when a has been lost.
-- connects: Panini.Batch.B157 | Panini.Batch.B148 | substitution | The computed bha outcome controls the applicability of tiri among the four substitution families.
theorem substitution (x : Member) (s : Slot) :
    (residues x s false).map (substitute x) = [previous x s] := by
  cases x <;> cases s <;> rfl

-- coverage: 6.3.138 | quantity_iff | Exactly eight of the ten first members show actual lengthening in each weak slot. Tiras and ud behave differently.
-- connects: Panini.Batch.B148 | Panini.Batch.B150 | quantity_iff | The lengthening operation sees the substituted first member and the actual residue, including the unchanged s of tiras.
theorem quantity_iff (x : Member) (s : Slot) :
    (quantities x (residue x s) ≠ [slp (previous x s)] ↔
      s ≠ .nomDual ∧ x ≠ .ud ∧ x ≠ .tiras) ∧
    quantities x (residue x s) =
      [if lengthens x s then B150.lengthen (slp (previous x s)) else slp (previous x s)] := by
  cases x <;> cases s <;> decide

/-! ## Strong nasal and the junction

In the strong dual ac itself contains the last vowel. Weak c does not
receive num. The B163 input may therefore be restricted to the root
window. For its n we use the internal nasal rules. In weak tiras
the final s instead meets c directly.
-/

def nasal : List Char :=
  (B192.nasals .internal [.vowel .a] .dental (.stop .palatal .tenuis) []).flatMap
    fun z => if z = .anusvara then
      (B200.parasavarna .anusvara .c false).filterMap fun
        | .bare phone => some (B175.code phone)
        | _ => none
    else []

def readRight : B163.Stem → List String
  | [.listed .a, .listed .n, .listed .c] => nasal.map fun n => String.mk ['a', n, 'c']
  | [.listed .a, .listed .c] => ["ac"]
  | [.ii, .listed .c] => ["Ic"]
  | [.listed .c] => ["c"]
  | _ => []

def inflectRight (s : Slot) (r : String) : List String :=
  let phones : B163.Stem := match r with
    | "ac" => [.listed .a, .listed .c]
    | "c" => [.listed .c]
    | "Ic" => [.ii, .listed .c]
    | _ => []
  (B163.nonNeuter phones .anc s.ending).flatMap fun f => readRight f.body

-- coverage: 7.1.70 | nasal_grade | Only the strong dual restores a nasal at the end of the root vowel.
-- coverage: 8.3.24 | nasal_grade | Internal dental n of num gives anusvāra before c.
-- coverage: 8.4.58 | nasal_grade | Internal anusvāra before c produces its palatal nasal in the strong forms.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | nasal_grade | The internal nasal result supplies the input of obligatory homorganic substitution.
-- connects: Panini.Batch.B157 | Panini.Batch.B163 | nasal_grade | The grade selected by the same ending gives nasal restoration exactly on intact ac.
theorem nasal_grade (x : Member) (s : Slot) :
    nasal = ['Y'] ∧
    (residues x s false).flatMap (inflectRight s) =
      [if s = .nomDual then "aYc" else residue x s] := by
  cases x <;> cases s <;> exact ⟨rfl, rfl⟩

def glide (left : String) : String :=
  let change := fun (xs : List Char) (vowel : Sound) =>
    String.mk (xs.reverse ++ (B126.beforeVowel (.p vowel)).map fun p => B175.code p.radical)
  match left.toList.reverse with
  | 'i' :: xs => change xs .i
  | 'u' :: xs => change xs .u
  | _ => left

def join (l r : String) : String :=
  if r = "aYc" then glide l ++ r
  else if r = "c" ∧ l.toList.getLast? = some 's' then
    let sc := B199.contact .internal .dental .sib .palatal (.stop .first)
    String.mk (l.toList.dropLast ++ [B175.code sc.1, B175.code sc.2])
  else l ++ r

-- coverage: 8.4.40 | tiras_contrast | In the weak grade s remains available for palatal assimilation before c.
-- connects: Panini.Batch.B148 | Panini.Batch.B199 | tiras_contrast | Retention of a decides whether tiri feeds yaṇ or unaltered tiras feeds sibilant assimilation.
theorem tiras_contrast (s : Slot) :
    let r := residue .tiras s
    (quantities .tiras r).flatMap (fun l => (inflectRight s r).map (fun t => iast (join l t))) =
      [if s = .nomDual then "tiryañc" else "tiraśc"] := by
  cases s <;> rfl

/-! ## From a technical sup citation to the word at pause -/

def endingPhones : String → List B008.Phone
  | "au" => [B008.oral .au]
  | "śas" => [.c .sh, B008.oral .a, .c .s]
  | "ṭā" => [.c (.stop .retroflex .voiceless), B008.oral .aa]
  | _ => []

def ending (s : Slot) : Option String :=
  match B008.surface (.affix false true) (endingPhones s.citation) with
  | [.v .au _ false] => some "au"
  | [.v .a _ false, .c .s] => some "as"
  | [.v .aa _ false] => some "ā"
  | _ => none

-- coverage: 1.3.4 | surviving_endings | The final s of the inflection śas survives initial marker removal.
-- coverage: 1.3.7 | surviving_endings | Initial ṭ disappears from instrumental singular ṭā.
-- connects: Panini.Batch.B063 | Panini.Batch.B008 | surviving_endings | The three actual sup citations give au, as and ā before pause treatment.
theorem surviving_endings :
    ending .nomDual = some "au" ∧ ending .accPlural = some "as" ∧
    ending .instrumental = some "ā" := ⟨rfl, rfl, rfl⟩

structure Trace where
  residue : String
  substituted : String
  measured : String
  right : String
  stem : String
  word : String
  deriving Repr, DecidableEq

/-- B163's añc origin presupposes prior nasal loss. Stop before that
operation if the original nasal survived. Display all stages in IAST. -/
def assemble (x : Member) (s : Slot) (r : String) : List Trace :=
  if r = "aYc" then [] else
  (quantities x r).flatMap fun left =>
    (inflectRight s r).flatMap fun right =>
      let stem := iast (join left right)
      (ending s).toList.flatMap fun tail =>
        (Paradigm.pause (stem ++ tail)).map fun word =>
          ⟨iast r, substitute x r, iast left, iast right, stem, word⟩

def derive (q : Request) (x : Member) (s : Slot) : List Trace :=
  if authorized q x then
    (residues x s q.worship).flatMap (assemble x s)
  else []

def forms (q : Request) (x : Member) (s : Slot) : List String :=
  (derive q x s).map Trace.word

/-! ## Independent spellings and exact acceptance -/

def stems : Member → String × String
  | .visvak => ("viṣvadryañc", "viṣvadrīc")
  | .deva => ("devadryañc", "devadrīc")
  | .tad => ("tadryañc", "tadrīc")
  | .yad => ("yadryañc", "yadrīc")
  | .sam => ("samyañc", "samīc")
  | .tiras => ("tiryañc", "tiraśc")
  | .saha => ("sadhryañc", "sadhrīc")
  | .dadhi => ("dadhyañc", "dadhīc")
  | .madhu => ("madhvañc", "madhūc")
  | .ud => ("udañc", "udīc")

def expectedStem (x : Member) (s : Slot) :=
  if s = .nomDual then (stems x).1 else (stems x).2

def expectedWord (x : Member) (s : Slot) :=
  expectedStem x s ++ match s with
    | .nomDual => "au" | .accPlural => "aḥ" | .instrumental => "ā"

def expected (x : Member) (s : Slot) : Trace :=
  let before := previous x s
  let after := if lengthens x s then
    B148.omitLast before ++ (if x = .madhu then "ū" else "ī") else before
  let r := if s = .nomDual then "ac" else if x = .ud then "īc" else "c"
  ⟨r, before, after, if s = .nomDual then "añc" else r,
    expectedStem x s, expectedWord x s⟩

-- coverage: 6.1.77 | assembled | In the dual the resulting i or u becomes y or v before the preserved a of añc.
-- connects: Panini.Batch.B126 | Panini.Batch.B150 | assembled | First grade the member, then perform vowel contact exactly when the right member has kept a.
-- connects: Panini.Batch.B163 | Panini.Grammar.Paradigm | assembled | The strong and weak stems are checked with their own case endings, including the accusative plural at pause.
theorem assembled (x : Member) (s : Slot) :
    assemble x s (residue x s) = [expected x s] := by
  cases x <;> cases s <;> rfl

abbrev Licensed (q : Request) :=
  ((∃ r, q.link = .subanta r) ∧ q.finite = false) ∧ q.worship = false

-- connects: Panini.Batch.B042 | Panini.Batch.B157 | derive_exact | The entire trace requires the upapada licence and prior loss of the root nasal. The surviving root grade then determines the seam.
theorem derive_exact (q : Request) (x : Member) (s : Slot) (t : Trace) :
    t ∈ derive q x s ↔ Licensed q ∧ t = expected x s := by
  by_cases h : authorized q x = true
  · rw [derive, if_pos h, residues_eq]
    have hm := (authorized_iff q x).mp h
    cases hw : q.worship
    · simp [hw, Licensed, hm, assembled]
    · have he : assemble x s "aYc" = [] := rfl
      simp [hw, Licensed, he]
  · rw [derive, if_neg h]
    simp [Licensed, mt (authorized_iff q x).mpr h]

theorem forms_iff (q : Request) (x : Member) (s : Slot) (word : String) :
    word ∈ forms q x s ↔ Licensed q ∧ word = expectedWord x s := by
  rw [forms, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hl, rfl⟩ := (derive_exact q x s t).mp ht
    exact ⟨hl, rfl⟩
  · rintro ⟨hl, rfl⟩
    exact ⟨_, (derive_exact q x s _).mpr ⟨hl, rfl⟩, rfl⟩

theorem rejected_iff (q : Request) (x : Member) (s : Slot) :
    forms q x s = [] ↔ ¬ Licensed q := by
  rw [List.eq_nil_iff_forall_not_mem]
  simp only [forms_iff]
  exact ⟨fun h l => h _ ⟨l, rfl⟩, fun h _ a => h a.1⟩

-- connects: Panini.Batch.B148 | Panini.Batch.B163 | dual_agreement | The seven substituted members give exactly B148's dual, now with the nasal computed by num.
theorem dual_agreement {q : Request} (hq : Licensed q) (x : Member)
    (hx : x ∈ [.visvak, .deva, .tad, .yad, .sam, .tiras, .saha]) :
    forms q x .nomDual = [B148.directionalDual x.lemma] := by
  rw [forms, derive, if_pos ((authorized_iff ..).mpr hq.1), residues_eq, hq.2]
  simp only [Bool.false_eq_true, if_false, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, assembled]
  cases x <;> first | rfl | simp at hx

/-- Competing order: treating ac as irrevocably vowel-initial would
select the strong substitute and apply yaṇ before testing the bha slot.
The rest of the procedure, including the ud exception, is unchanged. -/
def premature (x : Member) (s : Slot) : List String :=
  let before := glide (slp (substitute x "ac"))
  let r := residue x s
  (B150.forms before (.anc r)).flatMap fun l =>
    (inflectRight s r).map fun t => iast (join l t)

-- connects: Panini.Batch.B148 | Panini.Batch.B150 | order_iff | Early yaṇ loses either the lengthening input or the weak tiras alternation for every weak cell except ud.
theorem order_iff (x : Member) (s : Slot) :
    premature x s = [expectedStem x s] ↔ s = .nomDual ∨ x = .ud := by
  cases x <;> cases s <;> decide

-- coverage: 6.1.222 | weak_accent | Dadhī and madhū receive the final-vowel accent before reduced c on the two weak routes.
-- connects: Panini.Batch.B134 | Panini.Batch.B150 | weak_accent | The local accent test reads the measured member and residue of a successful trace, with the taddhita exclusion.
theorem weak_accent {q : Request} {x : Member} {s : Slot} {t : Trace}
    (ht : t ∈ derive q x s) (hx : x = .dadhi ∨ x = .madhu) (secondary : Bool) :
    B134.ancAccent t.measured .anc t.residue secondary =
      if s ≠ .nomDual ∧ secondary = false then some (B134.acute 2) else none := by
  rw [((derive_exact q x s t).mp ht).2]
  rcases hx with rfl | rfl <;> cases s <;> cases secondary <;> rfl

/-! ## Inversion within this vocabulary -/

abbrev Cell := Member × Slot

def inventory : List Cell :=
  ([.visvak, .deva, .tad, .yad, .sam, .tiras, .saha, .dadhi, .madhu, .ud] :
    List Member).flatMap fun x =>
      ([.nomDual, .accPlural, .instrumental] : List Slot).map fun s => (x, s)

def inverse (q : Request) (word : String) : List Cell :=
  inventory.filter fun p => decide (word ∈ forms q p.1 p.2)

theorem inverse_iff (q : Request) (x : Member) (s : Slot) (word : String) :
    (x, s) ∈ inverse q word ↔ Licensed q ∧ word = expectedWord x s := by
  have h : (x, s) ∈ inventory := by cases x <;> cases s <;> decide
  simp [inverse, h, forms_iff]

private theorem unique_spelling (x : Member) (s : Slot) :
    inventory.filter (fun p => expectedWord x s == expectedWord p.1 p.2) = [(x, s)] := by
  cases x <;> cases s <;> decide

/-- The surface recovers both original member and slot, even across
contraction, lengthening, palatalization and the ud exception. The role
of the nominal companion is given and not inferred from spelling. -/
theorem round_trip {q : Request} {x : Member} {s : Slot} {w : String}
    (h : w ∈ forms q x s) : inverse q w = [(x, s)] := by
  obtain ⟨hl, rfl⟩ := (forms_iff q x s w).mp h
  rw [inverse, ← unique_spelling x s]
  apply congrArg (fun p => inventory.filter p)
  funext p
  rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, forms_iff]
  exact and_iff_right hl

def sample : Request := ⟨.subanta .object, false, false⟩

theorem strong_weak :
    derive sample .sam .nomDual = [⟨"ac", "sami", "sami", "añc", "samyañc", "samyañcau"⟩] ∧
    derive sample .sam .instrumental = [⟨"c", "sami", "samī", "c", "samīc", "samīcā"⟩] ∧
    forms sample .saha .accPlural = ["sadhrīcaḥ"] ∧
    forms sample .tiras .instrumental = ["tiraścā"] ∧
    forms sample .ud .instrumental = ["udīcā"] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem controls :
    forms { sample with link := .missing } .deva .nomDual = [] ∧
    forms { sample with link := .prefixOnly } .sam .nomDual = [] ∧
    forms { sample with finite := true } .dadhi .accPlural = [] ∧
    forms { sample with worship := true } .madhu .instrumental = [] ∧
    inverse sample "madhūcā" = [(.madhu, .instrumental)] ∧
    "dadhycā" ∉ forms sample .dadhi .instrumental := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact round_trip (x := .madhu) (s := .instrumental) List.mem_cons_self
  · rw [forms_iff]
    exact fun h => (by decide : "dadhycā" ≠ expectedWord .dadhi .instrumental) h.2

end Panini.Derivation.CompoundEdit
