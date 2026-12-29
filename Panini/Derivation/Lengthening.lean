import Panini.Batch.B138
import Panini.Batch.B149
import Panini.Batch.B150
import Panini.Batch.B197

/-!
# What changes after a first member lengthens?

At a forest name in -vana the lengthened member can enter the list in
8.4.4. At a mountain name in -giri the first-member accent of 6.2.94
falls on the *same vowel position* after lengthening. The same
designation test is used throughout. Aṣṭa gives an independent route
to long ā under 6.3.125–126.

Readings follow the Kāśikāvṛtti on
[6.2.94](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.94.htm),
[6.3.114, 117, 125–126](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/)
and [8.4.3–6](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/).
For agaḥ and plant restrictions see the two readings in B197.

The input is an already licensed compound in saṃhitā. SLP1 represents
the first member before these lengthenings, but after any n-loss as
in aṣṭa. The first member is a whole lexical item. We assume the given
reading and no unrepresented competing rule. We extend the B149 sample
by puraga and sidhraka from the quoted Koṭarādi list. We do not decide
the sārikā/śārikā variants. Unlisted items must be outside the omitted
classes. The semantic plant tag is supplied for the -vana option only.

The results are uninflected SLP1 stems, with R for ṇ. Only the focal
second-member n and first-member quantity are changed. The accent query
isolates 6.2.94 and uses zero-based vowel indices. It does not assign
a general pitch pattern or simulate other sandhi.
-/

namespace Panini.Derivation.Lengthening

open Panini.Batch

inductive Head where
  | forest | mountain
  deriving DecidableEq, Repr

def Head.text : Head → String
  | .forest => "vana"
  | .mountain => "giri"

structure Context where
  name : Bool := false
  vedic : Bool := false
  plant : B197.Plant := .other
  scope : B197.GScope := .finalG
  deriving DecidableEq, Repr

def named : Context := { name := true }

def Context.boundary (c : Context) (h : Head) : B149.Boundary :=
  .compound h.text (if c.name then .properName else .description)

def Context.later (c : Context) : B150.Context :=
  { register := if c.vedic then .otherVedic else .classical
    sense := if c.name then .name else .general }

/-- These four lexical inputs alone cross from SLP1 to IAST in B149. -/
def iast? (s : String) : Option String :=
  if s = "kowara" then some "koṭara"
  else if s = "miSraka" then some "miśraka"
  else if s = "aYjana" then some "añjana"
  else if s = "lohita" then some "lohita"
  else none

private def back (w : String) : String :=
  String.mk (w.toList.map fun c => match c with
    | 'ā' => 'A'
    | 'ṭ' => 'w'
    | 'ś' => 'S'
    | 'ñ' => 'Y'
    | c => c)

def primary (s : String) (h : Head) (c : Context) : String :=
  match iast? s with
  | some w => back (B149.stretch true w (c.boundary h))
  | none =>
    if c.name ∧ h = .forest ∧ s ∈ ["puraga", "siDraka"]
    then B150.lengthen s else s

/-- Compound-member rules have only one result on these two heads. -/
def first (s : String) (h : Head) (c : Context) : String :=
  let x := primary s h c
  (B150.forms x (.member h.text) c.later).headD x

def classOf : Head → List String
  | .forest => ["kowara", "miSraka", "puraga", "siDraka"]
  | .mountain => ["aYjana", "lohita"]

abbrev lengthens (s : String) (h : Head) (c : Context) : Prop :=
  (c.name = true ∧ s ∈ classOf h) ∨
  (s = "azwa" ∧ (c.name = true ∨ c.vedic = true))

/-- 8.4.4–6 see the actual first member available at this stage. -/
def vanaN (s : String) (c : Context) : List Char :=
  B197.compound s (.vana c.name c.plant) c.scope

def forms (s : String) (h : Head) (c : Context := {}) : List String :=
  let x := first s h c
  match h with
  | .forest => B197.fill (x ++ "va") "a" (vanaN x c)
  | .mountain => [x ++ "giri"]

def pitch (s : String) (h : Head) (n : Bool) : Option Nat :=
  B138.accent s (.stem h.text) (if n then .name else .ordinary)

/-- Carry the earlier instruction forward to the realized first member. -/
def accented (s : String) (h : Head) (c : Context) : Option B138.Focus :=
  (pitch s h c.name).bind (B138.focus (first s h c).toList)

/-! ## Exact scope of the two lengthenings -/

-- coverage: 6.3.117 | primary_eq | Paired -vana and -giri classes in names alone, with the stated four plus two entries.
-- connects: Panini.Batch.B149 | Panini.Batch.B150 | primary_eq | The IAST lexical lengthening with the two added forest entries is exactly final SLP1 lengthening on this domain.
theorem primary_eq (s : String) (h : Head) (c : Context) :
    primary s h c = if c.name = true ∧ s ∈ classOf h then B150.lengthen s else s := by
  by_cases hs : s ∈ ["kowara", "miSraka", "aYjana", "lohita"]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain ⟨n, v, p, g⟩ := c
    rcases hs with rfl | rfl | rfl | rfl <;> cases h <;> cases n <;> rfl
  · simp at hs
    obtain ⟨a, b, d, e⟩ := hs
    cases h <;> simp [primary, iast?, classOf, a, b, d, e]

theorem member_eq (s : String) (h : Head) (c : Context) :
    B150.forms s (.member h.text) c.later =
      [if s = "azwa" ∧ (c.name = true ∨ c.vedic = true) then B150.lengthen s else s] := by
  obtain ⟨n, v, p, g⟩ := c
  cases h <;> cases n <;> cases v <;>
    simp [B150.forms, B150.choose, B150.memberChoice, Head.text, Context.later,
      B150.Sense.isName, B150.whenTrue, B150.Choice.forms]
  all_goals by_cases hs : s = "azwa" <;> simp [hs, B150.Choice.forms]
  all_goals decide

private theorem class_facts {s : String} {h : Head} (hs : s ∈ classOf h) :
    s ≠ "azwa" ∧ B150.lengthen s ≠ "azwa" ∧ B150.lengthen s ≠ s := by
  cases h <;> simp only [classOf, List.mem_cons, List.not_mem_nil, or_false] at hs
  · rcases hs with rfl | rfl | rfl | rfl <;> decide
  · rcases hs with rfl | rfl <;> decide

-- coverage: 6.3.125 | first_eq | Aṣṭa lengthens in names independently of both lexical classes.
-- coverage: 6.3.126 | first_eq | Vedic use removes the name requirement for aṣṭa before either head.
-- connects: Panini.Batch.B149 | Panini.Batch.B150 | first_eq | The later rule never lengthens a result already changed by 6.3.117.
theorem first_eq (s : String) (h : Head) (c : Context) :
    first s h c = if lengthens s h c then B150.lengthen s else s := by
  simp only [first, member_eq, primary_eq, List.headD_cons, lengthens]
  by_cases hs : c.name = true ∧ s ∈ classOf h
  · simp [hs, (class_facts hs.2).2.1]
  · simp only [if_neg hs, hs, false_or, if_false]

theorem changed_iff (s : String) (h : Head) (c : Context) :
    first s h c ≠ s ↔ lengthens s h c := by
  rw [first_eq]
  split
  · rename_i hlen
    refine iff_of_true ?_ hlen
    rcases hlen with ⟨_, hs⟩ | ⟨rfl, _⟩
    · exact (class_facts hs).2.2
    · decide
  · simp_all

theorem changes_only_final (s : String) (h : Head) (c : Context)
    (hc : first s h c ≠ s) :
    ∃ p, s.toList = p ++ ['a'] ∧ (first s h c).toList = p ++ ['A'] := by
  have hl := (changed_iff ..).mp hc
  rw [first_eq, if_pos hl]
  have ha : s.toList.getLast? = some 'a' := by
    rcases hl with ⟨_, hs⟩ | ⟨rfl, _⟩
    · cases h <;> simp only [classOf, List.mem_cons, List.not_mem_nil, or_false] at hs
      · rcases hs with rfl | rfl | rfl | rfl <;> rfl
      · rcases hs with rfl | rfl <;> rfl
    · rfl
  obtain ⟨p, hp⟩ := List.getLast?_eq_some_iff.mp ha
  refine ⟨p, hp, ?_⟩
  change B150.stretch s.toList = _
  rw [hp, B150.preserveInitial]
  rfl

/-! ## What is invariant, and what is not -/

theorem stable_count (s : String) (h : Head) (c : Context) :
    B138.countV (first s h c) = B138.countV s := by
  by_cases he : first s h c = s
  · rw [he]
  obtain ⟨p, ha, hA⟩ := changes_only_final s h c he
  simp only [B138.countV, B138.nuclei, ha, hA]
  simp [show B138.isVowel 'a' = true by decide, show B138.isVowel 'A' = true by decide]

-- connects: Panini.Batch.B149 | Panini.Batch.B197 | stable_trigger | Changing the length of the final vowel never alters access to the earlier trigger, even under the stronger g test.
theorem stable_trigger (s : String) (h : Head) (c : Context) (beforeN : String)
    (g : B197.GScope) :
    B197.link (first s h c) beforeN g = B197.link s beforeN g := by
  by_cases he : first s h c = s
  · rw [he]
  obtain ⟨p, ha, hA⟩ := changes_only_final s h c he
  simp only [B197.link, ha, hA]
  cases g <;> simp [B197.scan, B197.transparent, B197.trigger, B197.vowel] <;> rfl

/-- In the final-g reading puragā qualifies. In the variant excluding
an intervening g the same vowel lengthening applies but the g blocks ṇ. -/
abbrev feeds (s : String) (c : Context) : Prop :=
  c.name = true ∧
    (s ∈ ["kowara", "miSraka", "siDraka"] ∨ (s = "puraga" ∧ c.scope = .finalG))

-- coverage: 8.4.4 | ordering | Precisely which sampled vana names enter the restricted list through lengthening, including the two interpretations of agaḥ.
-- connects: Panini.Batch.B149 | Panini.Batch.B197 | ordering | Running the vana calculation before lengthening loses exactly the indicated name-specific ṇ outcomes.
theorem ordering (s : String) (c : Context) :
    vanaN (first s .forest c) c ≠ vanaN s c ↔ feeds s c := by
  rw [first_eq]
  split
  · rename_i hlen
    rcases hlen with ⟨hn, hs⟩ | ⟨rfl, _⟩
    · simp only [classOf, List.mem_cons, List.not_mem_nil, or_false] at hs
      obtain ⟨n, v, p, g⟩ := c
      change n = true at hn
      subst n
      rcases hs with rfl | rfl | rfl | rfl <;> cases g <;> simp [feeds]
      all_goals first | rfl | exact nofun
    · simp [feeds]
      rfl
  · rename_i hlen
    have hn : ¬feeds s c := by
      rintro ⟨hn, hs⟩
      apply hlen
      refine Or.inl ⟨hn, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with (rfl | rfl | rfl) | ⟨rfl, _⟩ <;> decide
    simp [hn]

theorem new_nasal (s : String) (c : Context) (h : feeds s c) :
    vanaN s c = ['n'] ∧ vanaN (first s .forest c) c = ['R'] := by
  have hl := (ordering s c).mpr h
  rw [first_eq] at hl ⊢
  split
  · obtain ⟨n, v, p, g⟩ := c
    obtain ⟨hn, hs⟩ := h
    change n = true at hn
    subst n
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with (rfl | rfl | rfl) | ⟨rfl, hg⟩
    all_goals cases g <;> first | exact ⟨rfl, rfl⟩ | contradiction
  · rename_i no
    rw [if_neg no] at hl
    contradiction

/-! ## Complete forest outcomes in the selected fragment -/

def fixed (s : String) (n : Bool) : Bool :=
  ["pra", "nir", "antar", "Sara", "ikzu", "plakza", "Amra", "kArzya",
    "Kadira", "pIyUkzA"].contains s ||
  (n && ["puragA", "miSrakA", "siDrakA", "SArikA", "kowarA", "agre"].contains s)

/-- The two- or three-syllable botanical option excludes designations
and two lexical exceptions. -/
def botanical (s : String) (c : Context) : Bool :=
  !c.name && c.plant != .other &&
  (B138.countV s == 2 || B138.countV s == 3) &&
  !["irikA", "mirikA"].contains s

theorem vana_eq (s : String) (c : Context) :
    vanaN (first s .forest c) c =
    if B197.link s "va" c.scope then
      if fixed (first s .forest c) c.name then ['R']
      else if botanical (first s .forest c) c then ['n', 'R'] else ['n']
    else ['n'] := by
  unfold vanaN B197.compound
  rw [stable_trigger]
  rfl

-- coverage: 8.4.5 | forest_eq | The ten unrestricted members force ṇ whenever phonologically accessible, even outside names.
-- coverage: 8.4.6 | forest_eq | Botanical alternatives require the phonological trigger, absence of a stronger prescription and the stated botanical restrictions.
-- connects: Panini.Batch.B138 | Panini.Batch.B197 | forest_eq | The same vowel count used for accent gives the syllable threshold for both botanical alternatives.
theorem forest_eq (s : String) (c : Context) :
    let x := first s .forest c
    forms s .forest c =
      if B197.link s "va" c.scope then
        if fixed x c.name then [x ++ "vaRa"]
        else if botanical x c then [x ++ "vana", x ++ "vaRa"] else [x ++ "vana"]
      else [x ++ "vana"] := by
  dsimp only [forms]
  rw [vana_eq]
  repeat' split
  all_goals simp [B197.fill, String.append_assoc]
  all_goals first | rfl | exact ⟨rfl, rfl⟩

theorem forest_distinct (x : String) : x ++ "vana" ≠ x ++ "vaRa" := by
  intro e
  have hd := congrArg String.toList e
  simp at hd

theorem optional_iff (s : String) (c : Context) :
    let x := first s .forest c
    (forms s .forest c).Nodup ∧
      ((forms s .forest c).length = 2 ↔
        B197.link s "va" c.scope = true ∧ fixed x c.name = false ∧ botanical x c = true) := by
  rw [forest_eq]
  dsimp only
  split
  · rename_i hl
    split
    · rename_i hf
      simp [hl, hf]
    · rename_i hf
      cases hb : botanical (first s .forest c) c <;> simp [hl, hf, forest_distinct]
  · rename_i hl
    simp [hl]

/-! ## Accent before and after the quantity change -/

-- coverage: 6.2.94 | pitch_eq | In the two-head fragment only a mountain name takes the first member's final accent.
theorem pitch_eq (s : String) (h : Head) (name : Bool) :
    pitch s h name =
    if h = .mountain ∧ name = true ∧ 0 < B138.countV s
    then some (B138.countV s - 1) else none := by
  cases h <;> cases name <;>
    simp [pitch, Head.text, B138.accent, B138.site, B138.underAntah,
      B138.earlier, B138.ghosha, B138.listedPair, B138.initialIf, B138.indexAt]
  all_goals rfl

-- connects: Panini.Batch.B138 | Panini.Batch.B149 | same_accent | Lengthening never changes the selected vowel index, including crossed lexical classes.
theorem same_accent (s : String) (h : Head) (c : Context) :
    pitch (first s h c) h c.name = pitch s h c.name ∧
    accented s h c = B138.locate (first s h c) (.stem h.text)
      (if c.name then .name else .ordinary) := by
  have same : pitch (first s h c) h c.name = pitch s h c.name := by
    rw [pitch_eq, pitch_eq, stable_count]
  refine ⟨same, ?_⟩
  rw [accented, ← same]
  rfl

/-- Among lengthened mountain names the located vowel is precisely
the final a that became ā. This includes aṣṭa even outside the gaṇa. -/
-- connects: Panini.Batch.B138 | Panini.Batch.B150 | accent_on_changed_vowel | The index remains fixed while the letter at it changes, including the independent aṣṭa branch.
theorem accent_on_changed_vowel (s : String) (c : Context) (hn : c.name = true)
    (hl : first s .mountain c ≠ s) :
    ∃ p, B138.locate s (.stem "giri") .name = some (p, 'a', []) ∧
         accented s .mountain c = some (p, 'A', []) := by
  have hc := (changed_iff ..).mp hl
  rw [accented, first_eq, if_pos hc, hn]
  rcases hc with ⟨_, hs⟩ | ⟨rfl, _⟩
  · simp only [classOf, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨"aYjan".toList, rfl, rfl⟩
    · exact ⟨"lohit".toList, rfl, rfl⟩
  · exact ⟨"azw".toList, rfl, rfl⟩

/-! ## Consequences observable in whole stems -/

/-- A comparison only. Keep the eventual quantity, but consult the
forest rules on the first member *before* the lengthening. -/
def premature (s : String) (c : Context) : List String :=
  B197.fill (first s .forest c ++ "va") "a" (vanaN s c)

theorem stem_order_iff (s : String) (c : Context) :
    forms s .forest c ≠ premature s c ↔ feeds s c := by
  constructor
  · intro h
    apply (ordering s c).mp
    intro eq
    apply h
    rw [forms, premature, eq]
  · intro h
    obtain ⟨hd, hr⟩ := new_nasal s c h
    simp only [forms, premature, hd, hr, B197.fill, List.map_cons,
      List.map_nil, String.append_assoc, ne_eq, List.cons.injEq, and_true]
    exact Ne.symm (forest_distinct _)

/-- Aṣṭa puts ṭ between ṣ and the target. This blocks ṇ even if a
plant tag were supplied. The other lengthenings all require a name. -/
private theorem unlengthened {s x : String} {c : Context}
    (hl : B197.link s "va" c.scope = true) (hb : botanical x c = true) :
    first s .forest c = s := by
  have hn : c.name = false := by
    simp only [botanical, Bool.and_eq_true, Bool.not_eq_true'] at hb
    exact hb.1.1.1
  rw [first_eq]
  apply if_neg
  rintro (⟨hc, _⟩ | ⟨rfl, _⟩)
  · rw [hn] at hc
    contradiction
  · have no : B197.link "azwa" "va" c.scope = false := by cases c.scope <;> rfl
    rw [no] at hl
    contradiction

-- connects: Panini.Batch.B150 | Panini.Batch.B197 | two_implies_unchanged | The botanical option cannot coincide with first-member lengthening, even for Vedic aṣṭa.
theorem two_implies_unchanged (s : String) (c : Context)
    (h : (forms s .forest c).length = 2) : first s .forest c = s := by
  obtain ⟨hl, _, hb⟩ := (optional_iff s c).2.mp h
  exact unlengthened hl hb

/-- A criterion on the *original* spelling for the two forms. -/
theorem two_original_iff (s : String) (c : Context) :
    (forms s .forest c).length = 2 ↔
      B197.link s "va" c.scope = true ∧ fixed s c.name = false ∧ botanical s c = true := by
  constructor
  · intro h
    have a := (optional_iff s c).2.mp h
    rwa [two_implies_unchanged s c h] at a
  · rintro ⟨hl, hf, hb⟩
    apply (optional_iff s c).2.mpr
    rw [unlengthened hl hb]
    exact ⟨hl, hf, hb⟩

theorem forest_names :
    forms "kowara" .forest named = ["kowarAvaRa"] ∧
    premature "kowara" named = ["kowarAvana"] ∧
    forms "miSraka" .forest named = ["miSrakAvaRa"] ∧
    forms "siDraka" .forest named = ["siDrakAvaRa"] ∧
    forms "puraga" .forest named = ["puragAvaRa"] ∧
    forms "puraga" .forest {named with scope := .interveningG} = ["puragAvana"] ∧
    forms "kowara" .forest = ["kowaravana"] ∧
    forms "asipatra" .forest named = ["asipatravana"] ∧
    forms "kubera" .forest named = ["kuberavana"] := by
  repeat' apply And.intro
  all_goals rfl

theorem botanical_controls :
    forms "Amra" .forest {plant := .tree} = ["AmravaRa"] ∧
    forms "dUrvA" .forest {plant := .herb} = ["dUrvAvana", "dUrvAvaRa"] ∧
    forms "SirIza" .forest {plant := .tree} = ["SirIzavana", "SirIzavaRa"] ∧
    forms "dUrvA" .forest {named with plant := .herb} = ["dUrvAvana"] ∧
    forms "irikA" .forest {plant := .herb} = ["irikAvana"] ∧
    forms "devadAru" .forest {plant := .tree} = ["devadAruvana"] := by
  repeat' apply And.intro
  all_goals rfl

theorem mountain_controls :
    forms "aYjana" .mountain named = ["aYjanAgiri"] ∧
    accented "aYjana" .mountain named = some ("aYjan".toList, 'A', []) ∧
    forms "aYjana" .mountain = ["aYjanagiri"] ∧
    accented "aYjana" .mountain {} = none ∧
    forms "kowara" .mountain named = ["kowaragiri"] ∧
    accented "kowara" .mountain named = some ("kowar".toList, 'a', []) ∧
    forms "aYjana" .forest named = ["aYjanavana"] ∧
    forms "azwa" .mountain = ["azwagiri"] ∧
    forms "azwa" .mountain {vedic := true} = ["azwAgiri"] ∧
    forms "azwa" .forest named = ["azwAvana"] := by
  repeat' apply And.intro
  all_goals rfl

end Panini.Derivation.Lengthening
