import Panini.Initial
import Panini.Batch.B127
import Panini.Fruit

/-!
# Agreement of the local vowel models

`Initial` classifies thirteen vowels and represents a grade by a nucleus
and a possible following liquid. `Batch.B127` uses its own vowel alphabet
and lists of unaccented IAST replacements. `Fruit` keeps only the mutable
part of a neuter short-a stem with its ending. This file compares the
existing algorithms without modifying any of their rules.

The comparison uses the correspondence table `Initial.substitute?`.
It does not run the implicit-locus resolver on 6.1.87–88. Those sandhi
rules specify their own operands. The common input for the correspondence
table is ik, while a following ec requires a separate output-class check.
See the source notes in the three modules and the distinction drawn in
https://sanskritvidya.com/panini/1/1/3.
-/

namespace Panini.GradeAgreement

-- connects: Panini.Initial | Panini.Batch.B127 | ik_agreement | Guṇa uses the same nucleus and possible following liquid on the common ik domain.
-- connects: Panini.Fruit | Panini.Batch.B127 | checked_dual_agreement | Any checked dual trace ends with the independent vowel contraction.

open Batch.B127

/-- Translate each B127 input, preserving quantity and the two vocalic liquids. -/
def toInitial : V → Initial.Vowel
  | .a => .a
  | .aa => .«ā»
  | .i => .i
  | .ii => .«ī»
  | .u => .u
  | .uu => .«ū»
  | .r => .«ṛ»
  | .rr => .«ṝ»
  | .l => .«ḷ»
  | .e => .e
  | .ai => .ai
  | .o => .o
  | .au => .au

def toSandhi : Initial.Vowel → V
  | .a => .a
  | .«ā» => .aa
  | .i => .i
  | .«ī» => .ii
  | .u => .u
  | .«ū» => .uu
  | .«ṛ» => .r
  | .«ṝ» => .rr
  | .«ḷ» => .l
  | .e => .e
  | .ai => .ai
  | .o => .o
  | .au => .au

theorem sandhi_roundtrip (v : V) : toSandhi (toInitial v) = v := by cases v <;> rfl

theorem initial_roundtrip (v : Initial.Vowel) : toInitial (toSandhi v) = v := by
  cases v <;> rfl

-- coverage: 1.1.1 | vrddhi_fixed | Exactly the vṛddhi vowels retain their own IAST spelling under B127's vṛddhi table.
theorem vrddhi_fixed (v : V) :
    v.vrddhi = v.text ↔ Initial.vrddhi (toInitial v) = true := by
  cases v <;> decide

-- coverage: 1.1.2 | guna_agreement | The two independently defined guṇa tests agree after translating any of the thirteen vowels.
theorem guna_agreement (v : V) : v.isGuna = Initial.guna (toInitial v) := by
  cases v <;> decide

/-- The only tails in the grade table are empty, r and l. Fail explicitly
on other tails, so dropping a liquid cannot make the string tests pass. -/
def spell? (s : Initial.Substitute) : Option String :=
  let nucleus := (toSandhi s.nucleus).text
  match s.trailing with
  | [] => some nucleus
  | [.r] => some (nucleus ++ "r")
  | [.l] => some (nucleus ++ "l")
  | _ => none

def gradeSpans (g : Initial.Grade) (v : V) : List String :=
  ((Initial.substitute? g (toInitial v)).bind spell?).toList

-- coverage: 1.1.3 | grade_domain | The rendering of either implicit-target correspondence table succeeds precisely on ik, before any prohibitions.
theorem grade_domain (g : Initial.Grade) (v : V) :
    gradeSpans g v ≠ [] ↔ Initial.ik (toInitial v) = true := by
  cases g <;> cases v <;> decide

theorem grade_witness {g : Initial.Grade} {v : V} {out : String}
    (h : out ∈ gradeSpans g v) :
    ∃ s, Initial.substitute? g (toInitial v) = some s ∧
      g.accepts s.nucleus = true ∧ spell? s = some out := by
  unfold gradeSpans at h
  cases hs : Initial.substitute? g (toInitial v) with
  | none => simp [hs] at h
  | some s =>
    refine ⟨s, rfl, Initial.substitute_grade _ _ hs, ?_⟩
    cases he : spell? s <;> simp [hs, he] at h ⊢
    exact h.symm

/-! ## Ordinary and exceptional boundaries -/

-- coverage: 6.1.87 | ik_agreement | At a plain ik onset, a and ā agree with the guṇa correspondence table both internally and across a word boundary.
theorem ik_agreement (q : Quantity) (v : V) (h : Initial.ik (toInitial v) = true) :
    alternatives (.pada q) (.plain v) = gradeSpans .guna v ∧
    alternatives (.internal q) (.plain v) = gradeSpans .guna v := by
  cases v <;> cases q <;> first | decide | contradiction

/-- Outside ik, identical empty lists correspond to a/ā on the right.
B127 explicitly leaves those external pairs to 6.1.101. -/
theorem external_empty_iff (q : Quantity) (v : V) :
    alternatives (.pada q) (.plain v) = [] ↔ v = .a ∨ v = .aa := by
  cases q <;> cases v <;> decide

/-- The ec interval is exactly where the ordinary external output differs
from the partial guṇa table. The latter has no entry for those vowels. -/
theorem external_difference_iff (q : Quantity) (v : V) :
    alternatives (.pada q) (.plain v) ≠ gradeSpans .guna v ↔
      (toInitial v).base ∈ decode .e 4 := by
  cases q <;> cases v <;> decide

-- coverage: 6.1.88 | ec_agreement | For external a or ā plus any ec vowel, the unique output is vṛddhi with the right vowel's oral place.
theorem ec_agreement (q : Quantity) (v : V) (h : (toInitial v).base ∈ decode .e 4) :
    ∃ w : V, alternatives (.pada q) (.plain v) = [w.text] ∧
      Initial.vrddhi (toInitial w) = true ∧
      Initial.place (toInitial v).base = Initial.place (toInitial w).base := by
  have hec : v = .e ∨ v = .ai ∨ v = .o ∨ v = .au := by
    cases v <;> first | decide | contradiction
  rcases hec with rfl | rfl | rfl | rfl
  · exact ⟨.ai, rfl, rfl, rfl⟩
  · exact ⟨.ai, rfl, rfl, rfl⟩
  · exact ⟨.au, rfl, rfl, rfl⟩
  · exact ⟨.au, rfl, rfl, rfl⟩

-- coverage: 6.1.90 | augment_agreement_iff | Āṭ with a plain onset agrees with the partial vṛddhi table exactly on ik. B127 also handles the remaining onsets.
theorem augment_agreement_iff (v : V) :
    alternatives .augmentAat (.plain v) = gradeSpans .vrddhi v ↔
      Initial.ik (toInitial v) = true := by
  cases v <;> decide

-- coverage: 6.1.92 | denominative_agreement | A preverb before a denominative in ṛ or ḷ gives both grade spans, including their final liquids, in B127 order.
theorem denominative_agreement (q : Quantity) (v : V) (h : v = .r ∨ v = .l) :
    alternatives (.upasarga q) (.denominative v) =
      gradeSpans .guna v ++ gradeSpans .vrddhi v := by
  rcases h with rfl | rfl <;> rfl

-- coverage: 6.1.97 | internal_difference_iff | For plain onsets, the internal and external choices differ exactly after short a before a vowel classified as guṇa.
theorem internal_difference_iff (q : Quantity) (v : V) :
    alternatives (.internal q) (.plain v) ≠ alternatives (.pada q) (.plain v) ↔
      q = .short ∧ Initial.guna (toInitial v) = true := by
  cases q <;> cases v <;> simp <;> decide

/-!
## The boundary in phale

A Fruit state with long ī comes from the dual śī after marker deletion.
The stem-final short a is internal, so the B127 input uses `.internal`.
No earlier step is inferred from the spelling of the boundary.
-/

def fruitVowel : Fruit.Vowel → Initial.Vowel
  | .a => .a
  | .longA => .«ā»
  | .e => .e

/-- Characterize every guṇa-labelled transition, even for Fruit states
that have not been shown reachable from a particular number. -/
theorem fruit_transition_iff (prior final : Fruit.State) :
    Fruit.step prior = some (.guna, final) ↔
      prior = {ending := .longI} ∧ final = {vowel := .e, ending := .absorbed} := by
  constructor
  · intro hs
    rcases prior with ⟨v, nasal, ending⟩
    cases v <;> cases nasal <;> cases ending <;> cases hs
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every such transition has the input vowels of the chosen sandhi
boundary, the grade nucleus prescribed by Initial and a single surface
span in B127. Arbitrary left context survives the contraction. -/
theorem fruit_step_agreement {prior final : Fruit.State}
    (hs : Fruit.step prior = some (.guna, final)) (base : String) :
    prior.stemTail = (Left.internal .short).text ∧
    prior.ending.text = V.ii.text ∧
    Initial.substitute? .guna (toInitial .ii) = some ⟨fruitVowel final.vowel, []⟩ ∧
    Initial.guna (fruitVowel final.vowel) = true ∧
    gradeSpans .guna .ii = [final.tail] ∧
    realize base (.internal .short) (.plain .ii) "" = [base ++ final.tail] := by
  obtain ⟨rfl, rfl⟩ := (fruit_transition_iff prior final).mp hs
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  change String.join [base, "e", ""] :: [] = [base ++ "e"]
  simp [String.join]

/-- A checked trace ends at the guṇa step precisely in the dual. -/
theorem last_guna_iff {n : Fruit.Number} {xs : Fruit.Trace}
    (h : Fruit.complete (Fruit.start n) xs = true) :
    xs.getLast?.map Prod.fst = some .guna ↔ n = .dual := by
  rw [(Fruit.complete_iff n xs).mp h]
  cases n <;> decide

/-- Recover both sides of the actual last transition of *any* validated
dual trace. Relate the surface of that transition to both other models. -/
theorem checked_dual_agreement (base : String) {xs : Fruit.Trace}
    (h : Fruit.complete (Fruit.start .dual) xs = true) :
    ∃ prior final, xs.drop (xs.length - 2) = [(.eraseMarker, prior), (.guna, final)] ∧
      Fruit.step prior = some (.guna, final) ∧
      prior.ending.text = V.ii.text ∧
      gradeSpans .guna .ii = [final.tail] ∧
      realize base (.internal .short) (.plain .ii) "" = [base ++ final.tail] ∧
      base ++ final.tail = Fruit.form base .dual := by
  rw [(Fruit.complete_iff .dual xs).mp h]
  let prior : Fruit.State := {ending := .longI}
  let final : Fruit.State := {vowel := .e, ending := .absorbed}
  have hs : Fruit.step prior = some (.guna, final) := by rfl
  obtain ⟨_, he, _, _, hg, hr⟩ := fruit_step_agreement hs base
  exact ⟨prior, final, rfl, hs, he, hg, hr, rfl⟩

theorem dual_realization (base : String) :
    realize base (.internal .short) (.plain .ii) "" = [Fruit.form base .dual] := by
  obtain ⟨_, _, _, _, _, _, hr, hf⟩ :=
    checked_dual_agreement base (Fruit.trace_complete .dual)
  rw [hr, hf]

/-- Agreement lifts through Fruit's conservative whole-stem input guard. -/
theorem derive_dual {stem base : String} (h : Fruit.base? stem = some base) :
    (Fruit.derive? stem 2).toList = realize base (.internal .short) (.plain .ii) "" := by
  rw [dual_realization, (Fruit.derive_iff h 2 .dual).mpr rfl]
  rfl

theorem phale_agreement :
    (Fruit.derive? "phala" 2).toList = realize "phal" (.internal .short) (.plain .ii) "" ∧
    realize "phal" (.internal .short) (.plain .ii) "" = ["phale"] ∧
    gradeSpans .guna .ii = ["e"] := by
  exact ⟨derive_dual (by decide), by decide, by decide⟩

/-- A negative control. Feeding plural short i directly into plain sandhi
would predict the dual form. Fruit instead classifies śi and inserts n,
so that this bare vowel boundary is never contracted in the plural. -/
theorem plural_control (base : String) :
    Fruit.step {ending := .shortI} = some (.classify, {ending := .strongI}) ∧
    Fruit.Rule.guna ∉ (Fruit.trace .plural).map Prod.fst ∧
    realize base (.internal .short) (.plain .i) "" = [Fruit.form base .dual] ∧
    realize base (.internal .short) (.plain .i) "" ≠ [Fruit.form base .plural] := by
  have hr : realize base (.internal .short) (.plain .i) "" = [Fruit.form base .dual] := by
    exact dual_realization base
  refine ⟨rfl, by decide, hr, ?_⟩
  rw [hr]
  simp [Fruit.form_eq_iff]

end Panini.GradeAgreement
