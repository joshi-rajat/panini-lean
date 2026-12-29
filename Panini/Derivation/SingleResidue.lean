import Panini.Batch.B007
import Panini.Batch.B008
import Panini.Batch.B145
import Panini.Grammar.Paradigm

/-!
# One word for two relatives

Combine the equal-form rule with the four unlike kin pairs of 1.2.68,
70 and 71. The inflectional slot is shared only if *both* position and
case agree. We keep both supplied sense identifiers in mention order.
Repeated terms stand for two coordinated individuals. Distinct senses
are allowed under 1.2.64. There is no test of an actual genealogy.

The two-stem realization is restricted to the parent and in-law dvandvas
in the cited examples. The order inside these compounds is independent
of mention order. The northern school choice affects mother + father.
Only ordinary spoken, unaccented nominative dual forms are rendered.
This excludes the additional Vedic reading of 6.3.33, other ways to
coordinate, and independent restrictions on word order. Empty output
means that this construction does not give a form in the fragment.

Kāśikā and Nyāsa, with the school variant numbered as in the pinned text
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.70.htm
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.71/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.32.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.110.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.11.htm

The ū-stem dual is also tabulated at
https://sanskritkalp.com/samskrit-shabdroop/shvashroo .
-/

namespace Panini.Derivation.SingleResidue

open Batch
open B008 (Kin Reading)

def lemma : Kin → String
  | .brother => "bhrātṛ"
  | .sister => "svasṛ"
  | .son => "putra"
  | .daughter => "duhitṛ"
  | .father => "pitṛ"
  | .mother => "mātṛ"
  | .fatherInLaw => "śvaśura"
  | .motherInLaw => "śvaśrū"

/-- The paired lists are represented independently of B008.assign. -/
def mate : Kin → Kin
  | .brother => .sister | .sister => .brother
  | .son => .daughter | .daughter => .son
  | .father => .mother | .mother => .father
  | .fatherInLaw => .motherInLaw | .motherInLaw => .fatherInLaw

def head : Kin → Kin
  | .brother | .sister => .brother
  | .son | .daughter => .son
  | .father | .mother => .father
  | .fatherInLaw | .motherInLaw => .fatherInLaw

def optional (k : Kin) : Bool := head k == .father || head k == .fatherInLaw

structure Member where
  kin : Kin
  slot : B007.Slot
  sense : Nat
  deriving DecidableEq, Repr

def Member.word (x : Member) : B007.Occurrence := ⟨lemma x.kin, x.slot, x.sense⟩

structure Interpretation where
  reading : Reading
  senses : List Nat
  deriving DecidableEq, Repr

def number : B007.Number → B008.Count
  | .singular => .sg | .dual => .du | .plural => .pl

def equal (x y : Member) : List Interpretation :=
  (B007.equalForms x.word y.word []).toList.map fun a =>
    ⟨.one (.kin x.kin) (number a.number), a.senses⟩

def unlike (x y : Member) : List Interpretation :=
  if x.slot = y.slot then
    (B008.coordinate .pair (.kin x.kin) (.kin y.kin)).map fun r =>
      ⟨r, [x.sense, y.sense]⟩
  else []

def joint (x y : Member) : List Interpretation := equal x y ++ unlike x y

def single (k : Kin) : Reading := .one (.kin k) .du

def alternatives (a b : Kin) : List Reading :=
  if a = b then [single a]
  else if b = mate a then
    if optional a then [single (head a), .both .du] else [single (head a)]
  else []

theorem lemma_injective (a b : Kin) : lemma a = lemma b ↔ a = b := by
  cases a <;> cases b <;> decide

-- coverage: 1.2.64 | equal_eq | A shared inflectional position and identical kin term suffice, independently of the two sense identifiers
theorem equal_eq (x y : Member) :
    equal x y =
      if y.kin = x.kin ∧ y.slot = x.slot then [⟨single x.kin, [x.sense, y.sense]⟩]
      else [] := by
  simp only [equal, B007.equalForms, Member.word, List.all_cons, List.all_nil, Bool.and_true,
    decide_eq_true_eq, lemma_injective]
  split <;> rfl

private theorem relatives_eq (a b : Kin) :
    (if b = a then [single a] else []) ++ B008.coordinate .pair (.kin a) (.kin b) =
      alternatives a b := by
  cases a <;> cases b <;> decide

-- coverage: 1.2.68 | joint_eq | Only aligned siblings and children have mandatory masculine retention among the unlike kin pairs
-- coverage: 1.2.70 | joint_eq | The parent pair permits a father dual or a two-member dual, with no singular option
-- coverage: 1.2.71 | joint_eq | Both orders of the in-law pair permit retention of the father-in-law or both stems
-- connects: Panini.Batch.B007 | Panini.Batch.B008 | joint_eq | Apply one shared-slot requirement to equal stems and to the ordered and optional kin rules
theorem joint_eq (x y : Member) :
    joint x y =
      if x.slot = y.slot then
        (alternatives x.kin y.kin).map fun r => ⟨r, [x.sense, y.sense]⟩
      else [] := by
  rw [joint, equal_eq, unlike]
  by_cases h : x.slot = y.slot
  · rw [if_pos h, if_pos h, ← relatives_eq, List.map_append]
    split <;> simp_all
  · simp [h, Ne.symm h]

theorem exclusive (x y : Member) :
    equal x y ≠ [] → unlike x y = [] := by
  rw [equal_eq]
  split
  · rename_i h
    rw [unlike, if_pos h.2.symm, h.1]
    cases x.kin <;> intro _ <;> rfl
  · simp

theorem all_senses (x y : Member) (z : Interpretation) (hz : z ∈ joint x y) :
    x.slot = y.slot ∧ z.senses = [x.sense, y.sense] ∧
      ((∃ k, z.reading = single k) ∨ z.reading = .both .du) := by
  rw [joint_eq] at hz
  split at hz
  · rename_i h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
    refine ⟨h, rfl, ?_⟩
    unfold alternatives at hr
    split at hr
    · simp at hr
      exact Or.inl ⟨_, hr⟩
    split at hr
    · split at hr <;> simp at hr
      · rcases hr with hr | hr
        · exact Or.inl ⟨_, hr⟩
        · exact Or.inr hr
      · exact Or.inl ⟨_, hr⟩
    · contradiction
  · contradiction

/-! ## Nominative dual

The ṛ stems pass through two distinct operations. The strong ending
first supplies ar. The length test is on that result, with a special
entry for svasar. The two adapters cover just those five ar stems.
-/

private def encodeR : List Char → List Char
  | [] => []
  | 'b' :: 'h' :: t => 'B' :: encodeR t
  | 'ā' :: t => 'A' :: encodeR t
  | c :: t => c :: encodeR t

private def decodeR (s : String) : String :=
  String.mk (s.toList.flatMap fun c =>
    match c with | 'B' => ['b', 'h'] | 'A' => ['ā'] | _ => [c])

private def rDual (base : String) : List String :=
  (B176.decline (.vocalicR base) .nomDual).flatMap fun f =>
    let graded := String.mk (encodeR (f.base ++ f.last).toList)
    (B151.noun .ordinary .au graded).map fun r => decodeR r ++ f.aug ++ f.ending

/-- Only ū + au is requested from this junction, with v as the
possible glide. Other local results have no adapter in this fragment. -/
private def uDual (base : String) : List String :=
  (B176.decline (.nadi base .u) .nomDual).flatMap fun f =>
    if f.last = "ū" ∧ f.aug = "" ∧ f.ending = "au" then
      (B126.junction true ⟨.internal, .nominal, some 0⟩ [] .uu (.p .au) []).filterMap fun cs =>
        if cs = [.p .v, .p .au] then some (f.base ++ "v" ++ f.ending) else none
    else []

def dual (k : Kin) : List String :=
  let s := (lemma k).toList
  let base := String.mk s.dropLast
  match s.getLast? with
  | some 'ṛ' => rDual base
  | some 'a' => Grammar.Paradigm.forms base .masc .nom .du
  | some 'ū' => uDual base
  | _ => []

def citation : Kin → String
  | .brother => "bhrātarau"
  | .sister => "svasārau"
  | .son => "putrau"
  | .daughter => "duhitarau"
  | .father => "pitarau"
  | .mother => "mātarau"
  | .fatherInLaw => "śvaśurau"
  | .motherInLaw => "śvaśrvau"

-- coverage: 7.3.110 | dual_eq | Five ṛ stems take ar before the nominative dual ending
-- coverage: 6.4.11 | dual_eq | Of the five ar stems only svasar lengthens the a in the lexical kinship readings
-- coverage: 6.1.77 | dual_eq | The ū of śvaśrū gives v before au when the mother-in-law term itself is retained
-- connects: Panini.Batch.B176 | Panini.Batch.B151 | dual_eq | The lexical length test sees the ar furnished by strong-case guṇa
-- connects: Panini.Batch.B176 | Panini.Batch.B126 | dual_eq | The intact nadī ending meets the actual dual vowel in the ū-stem branch
theorem dual_eq (k : Kin) : dual k = [citation k] := by
  cases k <;> decide

/-- This branch is used only after the decision to express both
members. The final word is declined by exactly the one-stem routine. -/
def both (northern : Bool) (k : Kin) : List String :=
  let m := head k
  let f := mate m
  let first := if northern && m == .father then B145.replaceFinal (lemma f) "ara"
    else B145.relationDvandva ⟨lemma f, .kin⟩ ⟨lemma m, .kin⟩
  if optional k then (dual m).map (first ++ ·) else []

-- coverage: 6.3.25 | parents_dual | The ordinary mother-first dvandva uses mātā before the independently declined father
-- coverage: 6.3.32 | parents_dual | The northern variant replaces just the first member by mātara
-- connects: Panini.Batch.B145 | Panini.Batch.B176 | parents_dual | Computing rather than supplying pitarau reproduces the two spoken compound forms
theorem parents_dual (north : Bool) :
    both north .mother = B145.parents north .speech ∧
    both north .father = B145.parents north .speech ∧
    both north .fatherInLaw = ["śvaśrūśvaśurau"] := by
  cases north <;> decide

def render (north : Bool) (k : Kin) : Reading → List String
  | .one (.kin h) .du => dual h
  | .both .du => both north k
  | _ => []

def forms (north : Bool) (x y : Member) : List String :=
  if x.slot.role = .nominative then
    (joint x y).flatMap fun z => render north x.kin z.reading
  else []

/-- Reference list for a retained pair, indexed by either term. -/
def compound (north : Bool) (k : Kin) : List String :=
  match head k with
  | .father => if north then ["mātarapitarau"] else ["mātāpitarau"]
  | .fatherInLaw => ["śvaśrūśvaśurau"]
  | _ => []

def expected (north : Bool) (a b : Kin) : List String :=
  if a = b then [citation a]
  else if b = mate a then citation (head a) :: compound north a
  else []

private theorem flatten (north : Bool) (a b : Kin) :
    (alternatives a b).flatMap (render north a) = expected north a b := by
  have hb : both north a = compound north a := by cases north <;> cases a <;> decide
  have ho : optional a = false → compound north a = [] := by
    cases north <;> cases a <;> decide
  unfold alternatives expected
  split
  · simp [single, render, dual_eq]
  split
  · cases he : optional a
    · simp [single, render, dual_eq, ho he]
    · simp [single, render, dual_eq, hb]
  · rfl

-- coverage: 1.2.68 | forms_eq | Unlike siblings and unlike children give only bhrātarau and putrau respectively in a common nominative slot
-- coverage: 1.2.70 | forms_eq | Pitarau and one school-specific two-term form are alternatives for a mother and father
-- coverage: 1.2.71 | forms_eq | Śvaśurau and the two-term dual remain available in either school
-- connects: Panini.Batch.B008 | Panini.Batch.B145 | forms_eq | Only optional retention of both permits an internal dvandva change, independent of mention order
-- connects: Panini.Batch.B008 | Panini.Grammar.Paradigm | forms_eq | The short-a son and father-in-law survivors use the ordinary masculine dual inflection
theorem forms_eq (north : Bool) (x y : Member) :
    forms north x y =
      if x.slot = y.slot ∧ x.slot.role = .nominative then expected north x.kin y.kin
      else [] := by
  rw [forms, joint_eq]
  by_cases h : x.slot = y.slot
  · by_cases hr : x.slot.role = .nominative
    · simp only [if_pos h, if_pos hr, if_pos (And.intro h hr), List.flatMap_map]
      exact flatten north x.kin y.kin
    · simp [hr]
  · simp [h]

theorem reversal (x y : Member) :
    joint y x = (joint x y).map fun z => {z with senses := z.senses.reverse} := by
  have comm (a b : Kin) : alternatives b a = alternatives a b := by
    cases a <;> cases b <;> decide
  rw [joint_eq, joint_eq, comm y.kin x.kin]
  by_cases h : x.slot = y.slot
  · simp [h, Function.comp_def]
  · simp [h, Ne.symm h]

theorem mention_order (north : Bool) (x y : Member) : forms north x y = forms north y x := by
  have comm (a b : Kin) : expected north a b = expected north b a := by
    cases north <;> cases a <;> cases b <;> decide
  rw [forms_eq, forms_eq, comm]
  by_cases h : x.slot = y.slot
  · simp [h]
  · simp [h, Ne.symm h]

/-! ## Inverse questions -/

private theorem licensed_pair (north : Bool) (a b : Kin) (s : String)
    (h : s ∈ expected north a b) : b = a ∨ b = mate a := by
  unfold expected at h
  split at h
  · exact Or.inl (by symm; assumption)
  split at h
  · exact Or.inr (by assumption)
  · contradiction

def terms : List Kin :=
  [.brother, .sister, .son, .daughter, .father, .mother, .fatherInLaw, .motherInLaw]

/-- Return ordered lexical pairs. Neither sense identifiers nor the
position of the shared slot can be inferred from a word. -/
def analyze (north : Bool) (s : String) : List (Kin × Kin) :=
  terms.flatMap fun a =>
    ([a, mate a].filter fun b => s ∈ expected north a b).map (fun b => (a, b))

theorem analyze_iff (north : Bool) (s : String) (x y : Member) :
    s ∈ forms north x y ↔
      x.slot = y.slot ∧ x.slot.role = .nominative ∧ (x.kin, y.kin) ∈ analyze north s := by
  rw [forms_eq]
  constructor
  · intro h
    split at h
    · rename_i e
      have hm : y.kin ∈ [x.kin, mate x.kin] := by
        simpa using licensed_pair _ _ _ _ h
      have mem (a : Kin) : a ∈ terms := by cases a <;> decide
      refine ⟨e.1, e.2, List.mem_flatMap.mpr ⟨_, mem x.kin, ?_⟩⟩
      exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hm, decide_eq_true h⟩, rfl⟩
    · contradiction
  · rintro ⟨hs, hn, hp⟩
    rw [if_pos ⟨hs, hn⟩]
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hp
    obtain ⟨b, hb, e⟩ := List.mem_map.mp ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact of_decide_eq_true (List.mem_filter.mp hb).2

private theorem separated (north : Bool) (k a : Kin) : citation k ∉ compound north a := by
  cases north <;> cases k <;> cases a <;> decide

theorem citation_injective (k a : Kin) : citation k = citation a ↔ k = a := by
  cases k <;> cases a <;> decide

/-- The lexical dual itself cannot reveal whether the second term
disappeared by identity or by the special paired rule. -/
-- coverage: 1.2.64 | short_inverse | Equal terms give the same spoken dual as certain unlike pairs but remain a distinct analysis
-- coverage: 1.2.68 | short_inverse | A short sibling or child dual permits the corresponding unlike pair exactly with the masculine survivor
-- connects: Panini.Batch.B007 | Panini.Batch.B008 | short_inverse | Recover the two possible sources of a one-term form with their shared-slot conditions
theorem short_inverse (north : Bool) (x y : Member) (k : Kin) :
    citation k ∈ forms north x y ↔ x.slot = y.slot ∧ x.slot.role = .nominative ∧
      ((x.kin = y.kin ∧ k = x.kin) ∨ (y.kin = mate x.kin ∧ k = head x.kin)) := by
  have hm (a : Kin) : a ≠ mate a := by cases a <;> decide
  rw [forms_eq]
  by_cases h : x.slot = y.slot ∧ x.slot.role = .nominative
  · rw [if_pos h]
    by_cases he : x.kin = y.kin
    · simp [h.1.symm, h.2, expected, he, hm, citation_injective]
    · by_cases ha : y.kin = mate x.kin
      · simp [h.1.symm, h.2, expected, hm, ha, separated, citation_injective]
      · simp [h.1.symm, h.2, expected, he, ha]
  · rw [if_neg h]
    simp only [List.not_mem_nil, false_iff]
    exact fun e => h ⟨e.1, e.2.1⟩

/-- Counting both orders of an unlike pair, each masculine short form
has three analyses. Each feminine short form has just one. -/
theorem ambiguity (north : Bool) (k : Kin) :
    (analyze north (citation k)).length = if k = head k then 3 else 1 := by
  cases north <;> cases k <;> decide

def subject (k : Kin) (position meaning : Nat) : Member :=
  ⟨k, ⟨position, .nominative⟩, meaning⟩

/-- When the entire set of possible utterances is known, unlike
siblings still cannot be distinguished from two brothers, or unlike
children from two sons. The optional compounds separate the parents. -/
-- coverage: 1.2.70 | indistinguishable | The additional compound distinguishes the parent pair from two fathers in both school readings
-- coverage: 1.2.71 | indistinguishable | The two-member option distinguishes the in-law pair from two fathers-in-law
theorem indistinguishable (north : Bool) (k : Kin) (p i j : Nat) :
    forms north (subject k p i) (subject k p j) =
      forms north (subject k p i) (subject (mate k) p j) ↔ k = .brother ∨ k = .son := by
  rw [forms_eq, forms_eq]
  simp only [subject, and_self, if_true]
  cases k <;> cases north <;> decide

example :
    forms false (subject .mother 3 7) (subject .father 3 9) = ["pitarau", "mātāpitarau"] ∧
    forms true (subject .father 3 9) (subject .mother 3 7) = ["pitarau", "mātarapitarau"] ∧
    forms false (subject .mother 3 7) (subject .father 4 9) = [] ∧
    forms false (subject .brother 3 7) (subject .daughter 3 9) = [] := by decide

example :
    analyze false "bhrātarau" = [(.brother,.brother), (.brother,.sister), (.sister,.brother)] ∧
    analyze true "mātāpitarau" = [] ∧ analyze false "svasarau" = [] ∧
    analyze true "svasārau" = [(.sister,.sister)] := by decide

end Panini.Derivation.SingleResidue
