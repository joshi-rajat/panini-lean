import Std

/-!
# Aṣṭādhyāyī 5.3.80–99

Restricted taddhita operations. The grammatical source for the readings,
contrasts and Sanskrit examples below is Jayāditya and Vāmana's Kāśikā
on 5.3.76–99, especially the notes on 83, 84, 91, 93 and 95–99.

* https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
* On tanutva as weakening of the defining characteristic, see the Nyāsa
  https://sa.wikisource.org/wiki/काशिकाविवरणपञ्जिका/पञ्चमोऽध्यायः/तृतीयः_पादः
* For the underlying upa member and bahvac, see
  https://ashtadhyayi.com/sutraani/5.3.80

These functions compute local derivational choices given a lexical and
semantic analysis. Positive results license a branch. Unless specified,
other branches, accent, subsequent phonology and inflection are outside
the model. We include the options ascribed to the eastern grammarians.
-/

namespace Panini.Batch.B113

inductive Affix where
  | ka | kan | «ṭhac» | ghan | ilac | «aḍac» | vuc | ra | «ḍupac» | «ṣṭarac» | «ḍatarac» | «ḍatamac»
  deriving DecidableEq, Repr

/-! ## Affectionate human names

Inputs are unsandhied, precomposed lower-case IAST, restricted to names
without ai or au and without a sandhi adjustment or a compound vowel
at the cut. A name is simple or has two members. A class term used as
a personal name is distinguished from a literal animal name. We model
direct sympathy (5.3.76), excluding the indirect nīti case, extra
vārttika options and phonology after clipping. The ka and kan branches
are distinct even when their audible forms coincide. -/

def vowel (c : Char) : Bool := "aāiīuūṛṝḷḹeo".toList.contains c

def vowelCount : List Char → Nat
  | [] => 0
  | c :: cs => if vowel c then vowelCount cs + 1 else vowelCount cs

/-- Keep through the nth vowel, without any consonants following it. -/
def through : Nat → List Char → List Char
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, c :: cs => c :: through (if vowel c then n else n + 1) cs

theorem through_split (p q : List Char) (a : Char) (ha : vowel a = true) :
    through (vowelCount p + 1) (p ++ a :: q) = p ++ [a] := by
  induction p with
  | nil => simp [through, vowelCount, ha]
  | cons c p ih =>
    cases hc : vowel c <;> simp [through, vowelCount, hc, ih]

structure Personal where
  first : String
  second : Option String := none
  human : Bool := true
  sympathy : Bool := true
  classTerm : Bool := false
  deriving Repr

def Personal.letters (n : Personal) : List Char :=
  n.first.toList ++ (n.second.getD "").toList

/-- The 80 branch keeps the inherited choices from 78–79. We track the
kan options of 81–82 separately and do not resolve overlaps between
those two derivational paths and other optional affixes. -/
def longChoices (n : Personal) : List Affix :=
  if n.human && n.sympathy && decide (2 < vowelCount n.letters) then
    (if n.first = "upa" then [.«aḍac», .vuc] else []) ++ [.ghan, .ilac, .«ṭhac», .ka]
  else []

-- coverage: 5.3.80 | upa_choices_iff | Both added options alongside inherited choices for a long human name beginning with the member upa in direct sympathy.
theorem upa_choices_iff (n : Personal) :
    longChoices n = [.«aḍac», .vuc, .ghan, .ilac, .«ṭhac», .ka] ↔
      n.human = true ∧ n.sympathy = true ∧ 2 < vowelCount n.letters ∧ n.first = "upa" := by
  unfold longChoices
  by_cases hu : n.first = "upa" <;> simp [hu, and_assoc]
  split <;> simp

def kanName (n : Personal) : Option (String × Affix) :=
  if n.human && n.sympathy then
    if n.second = some "ajina" then some (n.first, .kan)
    else if n.classTerm then some (n.first ++ n.second.getD "", .kan) else none
  else none

-- coverage: 5.3.81 | simple_class_iff | Simple class term used as a human name licenses kan under sympathy without the long-name threshold.
theorem simple_class_iff (s : String) (person affection species : Bool) :
    kanName ⟨s, none, person, affection, species⟩ = some (s, .kan) ↔
      person = true ∧ affection = true ∧ species = true := by
  cases person <;> cases affection <;> cases species <;>
    simp [kanName, Personal.letters]

-- coverage: 5.3.82 | drop_ajina_iff | For non-class compounds the kan branch drops exactly a final ajina member in sympathetic human naming.
theorem drop_ajina_iff (s t : String) (person affection : Bool) :
    kanName ⟨s, some t, person, affection, false⟩ = some (s, .kan) ↔
      person = true ∧ affection = true ∧ t = "ajina" := by
  cases person <;> cases affection <;> simp [kanName]

/-- The ṭha-initial option and the vowel-initial options after affix
substitution (including iya and aka) undergo clipping. -/
def clipping : List Affix := [.«ṭhac», .ghan, .ilac, .«aḍac», .vuc]

def thirdMembers : List String := ["śevala", "supari", "viśāla", "varuṇa", "aryaman"]

/-- Base preparation, conditional on a suffix already selected in the
name context. For 81–82 use kanName directly. -/
def prepared (n : Personal) (a : Affix) : List Char :=
  if a ∈ clipping then
    through (if n.first ∈ thirdMembers then 3 else 2) n.letters
  else n.letters

-- coverage: 5.3.83 | second_vowel_cut | Retains the second vowel and deletes every following segment for the five shortening options outside the exception list.
theorem second_vowel_cut (n : Personal) (f : Affix) (p q : List Char) (a : Char)
    (hf : f ∈ clipping) (hn : n.first ∉ thirdMembers)
    (hs : n.letters = p ++ a :: q) (hv : vowel a = true) (hp : vowelCount p = 1) :
    prepared n f = p ++ [a] := by
  have h := through_split p q a hv
  rw [hp] at h
  simpa [prepared, hf, hn, hs] using h

-- coverage: 5.3.84 | third_vowel_cut | Overrides the second-vowel cut with the third for five specified initial members before sandhi.
theorem third_vowel_cut (n : Personal) (f : Affix) (p q : List Char) (a : Char)
    (hf : f ∈ clipping) (hn : n.first ∈ thirdMembers)
    (hs : n.letters = p ++ a :: q) (hv : vowel a = true) (hp : vowelCount p = 2) :
    prepared n f = p ++ [a] := by
  have h := through_split p q a hv
  rw [hp] at h
  simpa [prepared, hf, hn, hs] using h

theorem name_contrasts :
    longChoices {first := "upa"} = [] ∧
    longChoices {first := "upa", second := some "gupta"} =
      [.«aḍac», .vuc, .ghan, .ilac, .«ṭhac», .ka] ∧
    kanName {first := "siṃha", classTerm := true} =
      kanName {first := "siṃha", second := some "ajina"} ∧
    kanName {first := "siṃha", human := false, classTerm := true} = none ∧
    kanName {first := "siṃhājina"} = none ∧
    prepared {first := "deva", second := some "datta"} .«ṭhac» = "deva".toList ∧
    prepared {first := "deva", second := some "datta"} .ka = "devadatta".toList ∧
    prepared {first := "śevala", second := some "datta"} .ilac = "śevala".toList ∧
    prepared {first := "aryaman", second := some "datta"} .ghan = "aryama".toList := by
  decide

/-! ## Small amounts, short objects and attenuated characteristics

Use ordinary nominal bases (excluding the special pronominal, verbal
and indeclinable cases). Measurements and context-dependent reference
levels are in like units. Strict comparison models a relative deficiency,
without prescribing a linguistic threshold. The three lexical exceptions
are tested in descriptive uses only. For naming based on shortness we
claim results only for the other stems. -/

inductive Scale where
  | amount | length
  deriving DecidableEq, Repr

def raStems : List String := ["kuṭī", "śamī", "śuṇḍā"]
def spearBag : List String := ["kāsū", "goṇī"]

def shortAffix (s : String) (naming : Bool) : Affix :=
  if s ∈ raStems then .ra
  else if s = "kutū" then .«ḍupac»
  else if s ∈ spearBag then .«ṣṭarac»
  else if naming then .kan else .ka

def measure (s : String) (axis : Scale) (value norm : Nat) (naming : Bool) : Option Affix :=
  if value < norm then some (match axis with
    | .amount => .ka
    | .length => shortAffix s naming)
  else none

def Ordinary (s : String) : Prop :=
  s ∉ raStems ∧ s ≠ "kutū" ∧ s ∉ spearBag

-- coverage: 5.3.85 | small_amount_iff | Ordinary nominal ka compares quantity to a supplied reference independently of the special short-object stems.
theorem small_amount_iff (s : String) (x r : Nat) :
    measure s .amount x r false = some .ka ↔ x < r := by simp [measure]

-- coverage: 5.3.86 | short_object_iff | Ordinary descriptive shortness selects ka precisely below the supplied reference length.
theorem short_object_iff (s : String) (x r : Nat) (hs : Ordinary s) :
    measure s .length x r false = some .ka ↔ x < r := by
  simp [measure, shortAffix, hs.1, hs.2.1, hs.2.2]

-- coverage: 5.3.87 | short_name_iff | For an ordinary stem kan replaces ka only in a name motivated by shortness.
theorem short_name_iff (s : String) (x r : Nat) (naming : Bool) (hs : Ordinary s) :
    measure s .length x r naming = some .kan ↔ x < r ∧ naming = true := by
  cases naming <;> simp [measure, shortAffix, hs.1, hs.2.1, hs.2.2]

-- coverage: 5.3.88 | ra_iff | Descriptive ra requires shortness and one of the three specified lexical stems.
theorem ra_iff (s : String) (x r : Nat) :
    measure s .length x r false = some .ra ↔ x < r ∧
      (s = "kuṭī" ∨ s = "śamī" ∨ s = "śuṇḍā") := by
  have h : shortAffix s false = .ra ↔ s ∈ raStems := by
    unfold shortAffix
    split
    · next hm => exact iff_of_true rfl hm
    · next hm =>
      rw [iff_false_intro hm]
      split
      · decide
      · split <;> decide
  by_cases hr : x < r
  · simp only [measure, if_pos hr, Option.some.injEq, h]
    simp [raStems, hr]
  · simp [measure, hr]

-- coverage: 5.3.89 | container_short | A short kutū takes ḍupac while deficiency in amount at the same values still takes ka.
theorem container_short (x r : Nat) (h : x < r) :
    measure "kutū" .length x r false = some .«ḍupac» ∧
    measure "kutū" .amount x r false = some .ka := by
  simp only [measure, if_pos h]
  decide

-- coverage: 5.3.90 | spear_bag_short | Both kāsū and goṇī select ṣṭarac under descriptive shortness exactly below the supplied length.
theorem spear_bag_short (s : String) (x r : Nat) (h : s = "kāsū" ∨ s = "goṇī") :
    measure s .length x r false = some .«ṣṭarac» ↔ x < r := by
  have he : shortAffix s false = .«ṣṭarac» := by
    rcases h with rfl | rfl <;> decide
  simp [measure, he]

/-- The age classes are ordinal stages in the Kāśikā, not years.
The supplied stem fixes the animal under discussion. Thinness in
body by itself does not supply any of these four predicates. -/
structure Animal where
  stage : Nat
  damHorse : Bool
  sireHorse : Bool
  loadCapacity : Nat
  normalLoad : Nat

def weakened (s : String) (a : Animal) : Option Affix :=
  if (s == "vatsa" && a.stage == 2) ||
     (s == "ukṣan" && a.stage == 3) ||
     (s == "aśva" && a.damHorse && !a.sireHorse) ||
     (s == "ṛṣabha" && decide (a.loadCapacity < a.normalLoad)) then some .«ṣṭarac»
  else none

-- coverage: 5.3.91 | weakened_iff | Four Kāśikā cases of diminished defining qualities select ṣṭarac independently of physical shortness.
theorem weakened_iff (s : String) (a : Animal) :
    weakened s a = some .«ṣṭarac» ↔
      (s = "vatsa" ∧ a.stage = 2) ∨ (s = "ukṣan" ∧ a.stage = 3) ∨
      (s = "aśva" ∧ a.damHorse = true ∧ a.sireHorse = false) ∨
      (s = "ṛṣabha" ∧ a.loadCapacity < a.normalLoad) := by
  have gate (b : Bool) :
      (if b then some Affix.«ṣṭarac» else none) = some .«ṣṭarac» ↔ b = true := by
    cases b <;> decide
  rw [weakened, gate]
  simp [and_assoc, or_assoc]

theorem size_contrasts :
    measure "daṇḍa" .length 2 3 false = some .ka ∧
    measure "daṇḍa" .length 2 3 true = some .kan ∧
    measure "kuṭī" .length 3 3 false = none ∧
    measure "aśva" .length 2 3 false = some .ka ∧
    weakened "aśva" ⟨2, true, true, 20, 40⟩ = none ∧
    weakened "aśva" ⟨2, true, false, 20, 40⟩ = some .«ṣṭarac» ∧
    weakened "ṛṣabha" ⟨2, true, true, 20, 40⟩ = some .«ṣṭarac» := by decide

/-! ## Selecting one from a group

A criterion tests one property of each member. A valid selection
separates exactly one individual in a list of distinct identities.
For questions the supplied property describes the intended distinction,
without requiring that the speaker already know the selected identity.

We project the options to the unsuffixed, ḍatarac and ḍatamac branches.
This omits akac and the alternative reading allowing katara among many.
Following the Kāśikā on 93, jāti applies to all three pronouns, but
interrogativity is additionally required only of kim. -/

structure Member where
  identity : Nat
  kind : String
  action : String
  quality : String
  name : String

inductive Basis where
  | kind | action | quality | name
  deriving DecidableEq, Repr

structure Test where
  basis : Basis
  value : String
  question : Bool
  deriving Repr

def Test.holds (t : Test) (m : Member) : Bool :=
  (match t.basis with
    | .kind => m.kind
    | .action => m.action
    | .quality => m.quality
    | .name => m.name) == t.value

def singlesOut (xs : List Member) (t : Test) : Bool :=
  decide (xs.map Member.identity).Nodup && ((xs.filter t.holds).length == 1)

def pronouns : List String := ["kim", "yad", "tad"]

def eligibleMany (s : String) (t : Test) : Bool :=
  s == "eka" || (t.basis == .kind && (s != "kim" || t.question))

/-- The unsuffixed option is represented by none. -/
def options (s : String) (xs : List Member) (t : Test) : List (Option Affix) :=
  none ::
    (if singlesOut xs t && (s == "eka" || pronouns.contains s) then
      if xs.length = 2 then [some .«ḍatarac»]
      else if 2 < xs.length ∧ eligibleMany s t = true then [some .«ḍatamac»] else []
    else [])

theorem singlesOut_iff (xs : List Member) (t : Test) :
    singlesOut xs t = true ↔
      (xs.map Member.identity).Nodup ∧ ∃ m, xs.filter t.holds = [m] := by
  simp [singlesOut, List.length_eq_one_iff]

theorem pair_option (s : String) (xs : List Member) (t : Test) :
    some .«ḍatarac» ∈ options s xs t ↔
      singlesOut xs t = true ∧ (s = "eka" ∨ s ∈ pronouns) ∧ xs.length = 2 := by
  unfold options
  simp only [List.mem_cons, reduceCtorEq, false_or]
  split
  · next h =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    split
    · next h₂ => simp [h, h₂]
    · next h₂ => split <;> simp [h₂]
  · next h =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    simp [← and_assoc, h]

theorem many_option (s : String) (xs : List Member) (t : Test) :
    some .«ḍatamac» ∈ options s xs t ↔
      singlesOut xs t = true ∧ (s = "eka" ∨ s ∈ pronouns) ∧
      2 < xs.length ∧ eligibleMany s t = true := by
  unfold options
  simp only [List.mem_cons, reduceCtorEq, false_or]
  split
  · next h =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    split
    · next h₂ => simp [h₂]
    · next h₂ => split <;> simp_all
  · next h =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    simp [← and_assoc, h]

-- coverage: 5.3.92 | pronoun_pair | For kim, yad or tad the two-person option requires unique identity selection by any of four criteria.
theorem pronoun_pair (s : String) (xs : List Member) (t : Test) (hs : s ∈ pronouns) :
    some .«ḍatarac» ∈ options s xs t ↔
      (xs.map Member.identity).Nodup ∧ (∃ m, xs.filter t.holds = [m]) ∧ xs.length = 2 := by
  simp [pair_option, singlesOut_iff, hs, and_assoc]

-- coverage: 5.3.93 | pronoun_many | A unique class distinction among at least three licenses ḍatamac with the extra question condition on kim only.
theorem pronoun_many (s : String) (xs : List Member) (t : Test) (hs : s ∈ pronouns) :
    some .«ḍatamac» ∈ options s xs t ↔
      singlesOut xs t = true ∧ 2 < xs.length ∧ t.basis = .kind ∧
      (s ≠ "kim" ∨ t.question = true) := by
  have he : s ≠ "eka" := by
    intro eq
    subst s
    exact (by decide : "eka" ∉ pronouns) hs
  simp [many_option, hs, eligibleMany, he]

-- coverage: 5.3.94 | eka_partition | The eastern eka option distinguishes two from many without inheriting the class or question condition.
theorem eka_partition (xs : List Member) (t : Test) :
    (some .«ḍatarac» ∈ options "eka" xs t ↔ singlesOut xs t = true ∧ xs.length = 2) ∧
    (some .«ḍatamac» ∈ options "eka" xs t ↔ singlesOut xs t = true ∧ 2 < xs.length) := by
  simp [pair_option, many_option, eligibleMany]

theorem no_competing_selection (s : String) (xs : List Member) (t : Test) :
    none ∈ options s xs t ∧
      ¬ (some .«ḍatarac» ∈ options s xs t ∧ some .«ḍatamac» ∈ options s xs t) := by
  refine ⟨List.mem_cons_self, ?_⟩
  rw [pair_option, many_option]
  rintro ⟨⟨_, _, he⟩, ⟨_, _, hlt, _⟩⟩
  omega

private def group : List Member :=
  [⟨1, "kaṭha", "A", "P", "devadatta"⟩, ⟨2, "kalāpa", "B", "Q", "yajñadatta"⟩,
   ⟨3, "kalāpa", "B", "P", "somadatta"⟩]

theorem selection_contrasts :
    options "kim" (group.take 2) ⟨.name, "devadatta", true⟩ = [none, some .«ḍatarac»] ∧
    options "kim" group ⟨.name, "devadatta", true⟩ = [none] ∧
    options "eka" group ⟨.name, "devadatta", false⟩ = [none, some .«ḍatamac»] ∧
    options "kim" group ⟨.kind, "kaṭha", true⟩ = [none, some .«ḍatamac»] ∧
    options "yad" group ⟨.kind, "kaṭha", false⟩ = [none, some .«ḍatamac»] ∧
    options "kim" group ⟨.kind, "kaṭha", false⟩ = [none] ∧
    options "kim" group ⟨.kind, "kalāpa", true⟩ = [none] ∧
    options "tad" group ⟨.kind, "absent", false⟩ = [none] := by decide

/-! ## Reproach and resemblance

The reference identifiers in a rebuke are distinct when the invoked
ground and the person or thing rebuked have different referents.
The model only handles explicit grounds. Direct blame belongs to the
separate 5.3.74 context. -/

def rebuke (referent : Nat) (target : Option Nat) (grounds : List Nat) : Option Affix :=
  match target with
  | none => none
  | some y => if referent ∈ grounds ∧ referent ≠ y then some .kan else none

-- coverage: 5.3.95 | oblique_rebuke | Kan marks a ground actually invoked to disparage a different referent and excludes direct blame.
theorem oblique_rebuke (x : Nat) (target : Option Nat) (grounds : List Nat) :
    rebuke x target grounds = some .kan ↔
      x ∈ grounds ∧ ∃ y, target = some y ∧ x ≠ y := by
  cases target <;> simp [rebuke]

/-- A named lookalike and a physical replica can both resemble their
model. The human tag concerns the named referent, not the prototype.
The livelihood case here is restricted to physical representations. -/
structure Likeness where
  similar : Bool
  replica : Bool := false
  naming : Bool := false
  human : Bool := false
  livelihood : Bool := false
  forSale : Bool := false
  deriving Repr

inductive Realization where
  | overt (affix : Affix)
  | lup
  deriving DecidableEq, Repr

/-- none means no derivation here. some lup retains a derivation with
a zero exponent. Further exceptions beginning with 5.3.100 are excluded. -/
def likeness (l : Likeness) : Option Realization :=
  if l.similar && (l.replica || l.naming) then
    if l.naming && l.human || l.replica && l.livelihood && !l.forSale then some .lup
    else some (.overt .kan)
  else none

theorem likeness_licensed (l : Likeness) :
    (likeness l).isSome = true ↔ l.similar = true ∧ (l.replica = true ∨ l.naming = true) := by
  unfold likeness
  split
  · next h => split <;> simp_all
  · next h => simp_all

-- coverage: 5.3.96 | replica_branch | In ordinary unnamed uses overt kan needs both likeness and an actual replica.
theorem replica_branch (similar replica : Bool) :
    likeness {similar, replica} = some (.overt .kan) ↔
      similar = true ∧ replica = true := by
  cases similar <;> cases replica <;> decide

-- coverage: 5.3.97 | lookalike_name | A nonhuman lookalike need not be a replica when the derived form serves as its name.
theorem lookalike_name (similar naming : Bool) :
    likeness {similar, naming} = some (.overt .kan) ↔
      similar = true ∧ naming = true := by
  cases similar <;> cases naming <;> decide

-- coverage: 5.3.98 | human_name_lup | For nonreplicas the kan derivation is silent exactly with likeness, naming and a human referent.
theorem human_name_lup (l : Likeness) (h : l.replica = false) :
    likeness l = some .lup ↔ l.similar = true ∧ l.naming = true ∧ l.human = true := by
  obtain ⟨s, r, n, u, a, b⟩ := l
  simp only at h
  subst r
  cases s <;> cases n <;> cases u <;> simp [likeness]

-- coverage: 5.3.99 | livelihood_lup | An unnamed likeness used as a livelihood replica has lup precisely when it is not merchandise.
theorem livelihood_lup (l : Likeness) (h : l.naming = false) :
    likeness l = some .lup ↔ l.similar = true ∧ l.replica = true ∧
      l.livelihood = true ∧ l.forSale = false := by
  obtain ⟨s, r, n, u, a, b⟩ := l
  simp only at h
  subst n
  cases s <;> cases r <;> cases a <;> cases b <;> simp [likeness]

/-- Raw stem output in the a-final examples, prior to case endings. -/
def realizeLikeness (stem : String) (l : Likeness) : Option String :=
  match likeness l with
  | some .lup => some stem
  | some (.overt .kan) => some (stem ++ "ka")
  | _ => none

theorem resemblance_contrasts :
    realizeLikeness "aśva" {similar := true} = none ∧
    realizeLikeness "aśva" {similar := true, naming := true} = some "aśvaka" ∧
    realizeLikeness "aśva" {similar := true, replica := true} = some "aśvaka" ∧
    realizeLikeness "śiva" {similar := true, replica := true, livelihood := true} =
      some "śiva" ∧
    realizeLikeness "aśva" {similar := true, replica := true, livelihood := true, forSale := true} = some "aśvaka" ∧
    likeness {similar := true, human := true} = none ∧
    likeness {similar := true, human := true, naming := true} = some .lup := by
  decide

end Panini.Batch.B113
