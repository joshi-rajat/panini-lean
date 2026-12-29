import Panini.Grammar.Paradigm
import Panini.Grammar.Roles
import Panini.Batch.B025
import Panini.Batch.B027

/-!
# Inflecting a dependent and recovering its case

One construction supplies the possible rows of one noun. We use the
ordinary non-vocative masculine and neuter short-a paradigms, including
the full stem guard, ṇatva and both ablative spellings at pause. Each
realization retains its case and number even if another row sounds the
same. In the inverse the stem, gender and construction are given. The
count is unknown.

The constructions are alternatives supplied by the caller. There is no
inference of the correct lexical sense, event attachment or semantic
compatibility from a written string. We use bare dependents whose relation
is still to be expressed, except where an explicit input controls this.
No pronominal or Vedic inflection, address, external sandhi, or exceptional
stem is included. See https://learnsanskrit.org/guide/nominals/a-stems/
and the individual derivations documented in Panini.Grammar.Paradigm.
-/

namespace Panini.Derivation.CaseRealization

open Panini.Batch Panini.Grammar Panini.Integration
open B063 (Case Count)
open Paradigm (Cell Gender)

/-- Retain order and alternatives, first by construction, then by spelling. -/
def generate (q : Roles.Choices) (stem : String) (g : Gender) (k : Nat) :
    List (Cell × String) :=
  match Retroflex.base? stem, NumberCase.number? k with
  | some b, some n => (q (Roles.nominalCount n)).flatMap fun c =>
      (Paradigm.forms b g c n).map fun word => ((c, n), word)
  | _, _ => []

/-- Independently search the full paradigm, then check the construction
at the number of each proposed reading. The order is the table order. -/
def analyze (q : Roles.Choices) (stem : String) (g : Gender) (word : String) : List Cell :=
  (Paradigm.analyze stem g word).filter fun cn =>
    (q (Roles.nominalCount cn.2)).contains cn.1

theorem mem_analyze (q : Roles.Choices) (stem word : String) (g : Gender)
    (c : Case) (n : Count) :
    (c, n) ∈ analyze q stem g word ↔
      (c, n) ∈ Paradigm.analyze stem g word ∧ c ∈ q (Roles.nominalCount n) := by
  simp [analyze]

-- connects: Panini.Grammar.Roles | Panini.Grammar.Paradigm | generate_iff | The semantic filter on the inverse is exact for every selected count, case and pause alternative.
theorem generate_iff (q : Roles.Choices) (stem word : String) (g : Gender)
    (k : Nat) (c : Case) (n : Count) :
    ((c, n), word) ∈ generate q stem g k ↔
      NumberCase.number? k = some n ∧ (c, n) ∈ analyze q stem g word := by
  rw [mem_analyze]
  cases hb : Retroflex.base? stem with
  | none => simp [generate, Paradigm.analyze, hb]
  | some b =>
    cases hn : NumberCase.number? k with
    | none => simp [generate, hn]
    | some m =>
      simp only [generate, hb, hn, List.mem_flatMap, List.mem_map, Prod.mk.injEq,
        Option.some.injEq, Paradigm.analyze, Paradigm.mem_search_iff]
      constructor
      · rintro ⟨_, hc, _, hw, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨rfl, hw, hc⟩
      · rintro ⟨rfl, hw, hc⟩
        exact ⟨c, hc, word, hw, ⟨rfl, rfl⟩, rfl⟩

-- connects: Panini.Grammar.Roles | Panini.Integration.NumberCase | citation_iff | A licensed citation at the selected number occurs in a complete derivation of some spelling and conversely.
theorem citation_iff (q : Roles.Choices) {stem b : String} (hb : Retroflex.base? stem = some b)
    (g : Gender) (k : Nat) (c : Case) (x : String) :
    (c, x) ∈ Roles.citations q k ↔
      ∃ n word, ((c, n), word) ∈ generate q stem g k ∧ B063.sup c n = x := by
  rw [Roles.mem_citations, NumberCase.predict_eq]
  simp only [generate_iff, mem_analyze, Paradigm.analyze, hb, Paradigm.mem_search_iff]
  constructor
  · rintro ⟨hx, n, hn, hc⟩
    simp [hn] at hx
    exact ⟨n, _, ⟨hn, Paradigm.form_mem b g c n, hc⟩, hx⟩
  · rintro ⟨n, _, ⟨hn, _, hc⟩, rfl⟩
    exact ⟨by simp [hn], n, hn, hc⟩

def fixed (cs : List Case) : Roles.Choices := fun _ => cs

private theorem shared_iff (cs : List Case) {stem b : String}
    (hb : Retroflex.base? stem = some b) (g : Gender) (k : Nat) (c d : Case) (n : Count) :
    (∃ word, ((c, n), word) ∈ generate (fixed cs) stem g k ∧
      ((d, n), word) ∈ generate (fixed cs) stem g k) ↔
    NumberCase.number? k = some n ∧ c ∈ cs ∧ d ∈ cs ∧ (d, n) ∈ Paradigm.readings g c n := by
  simp only [generate_iff, mem_analyze, Paradigm.analyze, hb, Paradigm.mem_search_iff, fixed,
    ← Paradigm.syncretism_iff b]
  constructor
  · rintro ⟨word, ⟨hn, hc, hcm⟩, _, hd, hdm⟩
    exact ⟨hn, hcm, hdm, word, hc, hd⟩
  · rintro ⟨hn, hcm, hdm, word, hc, hd⟩
    exact ⟨word, ⟨hn, hc, hcm⟩, hn, hd, hdm⟩

/-! ## Two ways for distinct oblique readings to survive

With a word such as vinā, accusative, instrumental and ablative are
available. With a relation word such as svāmin, genitive and locative
are available. In each group a pair of obliques can coincide. We follow
the lexical samples and interpretation of 2.3.32 in B025. Its governor
keys are Devanagari lemmas, while the inflected dependent uses IAST.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.39.htm
-/

def middleRow : B025.Case → Case
  | .nom => .nom
  | .acc => .acc
  | .ins => .instr
  | .dat => .dat
  | .abl => .abl
  | .gen => .gen
  | .loc => .loc

def dependent (head : String) : Roles.Choices :=
  fixed ((B025.dependentCases (.plain head)).map middleRow)

def Shared (q : Roles.Choices) (stem : String) (g : Gender) (k : Nat) (c d : Case) : Prop :=
  ∃ n word, ((c, n), word) ∈ generate q stem g k ∧ ((d, n), word) ∈ generate q stem g k

private theorem dual_pair (cs : List Case) {stem b : String}
    (hb : Retroflex.base? stem = some b) (g : Gender) (k : Nat) (c d : Case)
    (h : ∀ n, (d, n) ∈ Paradigm.readings g c n ↔ n = .du) :
    Shared (fixed cs) stem g k c d ↔ k = 2 ∧ c ∈ cs ∧ d ∈ cs := by
  simp only [Shared, shared_iff cs hb, h]
  rw [← (NumberCase.count_iff k).2.2.1]
  constructor
  · rintro ⟨_, hn, hc, hd, rfl⟩
    exact ⟨hn, hc, hd⟩
  · rintro ⟨hn, hc, hd⟩
    exact ⟨.du, hn, hc, hd, rfl⟩

private theorem dep_instrument (w : String) :
    .instr ∈ (B025.dependentCases (.plain w)).map middleRow ↔ w ∈ B025.separatives := by
  rw [← (B025.separation_choices w).1, List.mem_map]
  constructor
  · rintro ⟨c, hc, he⟩
    cases c <;> first | contradiction | exact hc
  · exact fun h => ⟨.ins, h, rfl⟩

private theorem dep_locative (w : String) :
    .loc ∈ (B025.dependentCases (.plain w)).map middleRow ↔ w ∈ B025.relations := by
  have h : .loc ∈ B025.dependentCases (.plain w) ↔ w ∈ B025.relations := by
    simp [B025.dependentCases, B025.offer_iff]
  rw [← h, List.mem_map]
  constructor
  · rintro ⟨c, hc, he⟩
    cases c <;> first | contradiction | exact hc
  · exact fun hc => ⟨.loc, hc, rfl⟩

-- coverage: 2.3.32 | separation_shared | In the sampled plain lexicon instrumental and ablative share a generated dependent only in the dual under pṛthak, vinā or nānā.
-- connects: Panini.Batch.B025 | Panini.Grammar.Paradigm | separation_shared | Recover the governor class and the exact count from a common instrumental and ablative result.
theorem separation_shared (w : String) {stem b : String} (hb : Retroflex.base? stem = some b)
    (g : Gender) (k : Nat) :
    Shared (dependent w) stem g k .instr .abl ↔ k = 2 ∧ w ∈ B025.separatives := by
  rw [dependent, dual_pair _ hb g k .instr .abl (by intro n; cases n <;> cases g <;> decide),
    dep_instrument]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hk, hw⟩
    exact ⟨hk, hw, by rw [(B025.separation_choices w).2 hw]; decide⟩

-- coverage: 2.3.39 | relation_shared | The seven sampled relation words allow a shared genitive and locative spelling exactly at two.
-- connects: Panini.Batch.B025 | Panini.Grammar.Paradigm | relation_shared | Classify the full genitive and locative ambiguity of a dependent in the plain lexicon.
theorem relation_shared (w : String) {stem b : String} (hb : Retroflex.base? stem = some b)
    (g : Gender) (k : Nat) :
    Shared (dependent w) stem g k .gen .loc ↔ k = 2 ∧ w ∈ B025.relations := by
  rw [dependent, dual_pair _ hb g k .gen .loc (by intro n; cases n <;> cases g <;> decide),
    dep_locative]
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · rintro ⟨hk, hw⟩
    exact ⟨hk, by rw [(B025.relational_choice w).mpr hw]; decide, hw⟩

/-- The raw dual has an additional dative reading. Separation removes
precisely that reading even though the governor also permits accusative. -/
-- connects: Panini.Batch.B025 | Panini.Grammar.Paradigm | separation_inverse | The inverse returns two of the three raw cases for every instrumental dual under a sampled separative.
theorem separation_inverse {w stem b word : String} (h : w ∈ B025.separatives)
    (hb : Retroflex.base? stem = some b) {g : Gender} (hw : word ∈ Paradigm.forms b g .instr .du) :
    analyze (dependent w) stem g word = [(.instr, .du), (.abl, .du)] := by
  rw [analyze, Paradigm.analyze_exact hb hw, dependent, (B025.separation_choices w).2 h]
  cases g <;> rfl

/-! ## Selecting from a group versus comparing with another group

The comparison standard is the inflected dependent. We count its distinct
individuals, using the same identities as the membership test in B026.
The two constructions here are a nonempty proper selection and disjoint
nonempty groups. Other overlaps receive no reading from this fragment.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.41.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.42.htm
-/

def comparison (picked standard : List Nat) : Roles.Choices :=
  fixed ((B026.comparison picked standard).map Roles.nominalRow)

/-- A comparison supplies extra information beyond the two lists of
admissible rows. The same identified standard also fixes a number. -/
def compareForms (picked standard : List Nat) (stem : String) (g : Gender) :
    List (Cell × String) :=
  generate (comparison picked standard) stem g standard.eraseDups.length

def compareReadings (picked standard : List Nat) (stem : String) (g : Gender) (word : String) :
    List Cell :=
  (analyze (comparison picked standard) stem g word).filter fun cn =>
    NumberCase.number? standard.eraseDups.length == some cn.2

-- connects: Panini.Batch.B026 | Panini.Integration.NumberCase | compare_inverse | The same standard fixes admissible case and number in both directions, with identifiers counted once.
theorem compare_inverse (picked standard : List Nat) (stem word : String)
    (g : Gender) (c : Case) (n : Count) :
    (c, n) ∈ compareReadings picked standard stem g word ↔
      ((c, n), word) ∈ compareForms picked standard stem g := by
  simp only [compareReadings, compareForms, List.mem_filter, beq_iff_eq, generate_iff, and_comm]

-- coverage: 2.3.41 | partitive_shared | The standard in a proper selection admits a common genitive and locative output precisely for two distinct members.
-- connects: Panini.Batch.B026 | Panini.Grammar.Paradigm | partitive_shared | The standard's membership determines both selection of the two rows and the count at which they coincide.
theorem partitive_shared {picked standard : List Nat} {x y : Nat} (hx : x ∈ picked)
    (hy : y ∈ standard) (inside : ∀ z ∈ picked, z ∈ standard) (outside : y ∉ picked)
    {stem b : String} (hb : Retroflex.base? stem = some b) (g : Gender) :
    Shared (comparison picked standard) stem g standard.eraseDups.length .gen .loc ↔
      standard.eraseDups.length = 2 := by
  rw [comparison, B026.partOfWhole hx hy inside outside,
    dual_pair _ hb g _ .gen .loc (by intro n; cases n <;> cases g <;> decide)]
  simp [Roles.nominalRow]

-- coverage: 2.3.42 | external_standard | For disjoint groups the comparison standard takes only ablative, preserving all spellings in the selected number.
-- connects: Panini.Batch.B026 | Panini.Grammar.Paradigm | external_standard | The same list of standard identities feeds the semantic test and ordinary morphological count.
theorem external_standard {picked standard : List Nat} {x y : Nat} (hx : x ∈ picked)
    (hy : y ∈ standard) (apart : ∀ z ∈ picked, z ∉ standard) {stem b : String}
    (hb : Retroflex.base? stem = some b) (g : Gender) (c : Case) (n : Count) (word : String) :
    ((c, n), word) ∈ generate (comparison picked standard) stem g standard.eraseDups.length ↔
      NumberCase.number? standard.eraseDups.length = some n ∧
        c = .abl ∧ word ∈ Paradigm.forms b g .abl n := by
  rw [generate_iff, mem_analyze, comparison, B026.twoSeparateGroups hx hy apart]
  simp [fixed, Roles.nominalRow, Paradigm.analyze, hb, Paradigm.mem_search_iff, and_comm]
  rintro _ rfl
  rfl

/-! ## A finite motion predicate

Use B024's unexpressed-object test and its distinction between a bodily
destination and a path traversed. An expressed object takes the intrinsic
nominal branch of Roles.rows in this simple construction.
See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.12.htm .
-/

-- coverage: 2.3.12 | motion_inverse | A dative word uniquely recovers a dative reading only for an unexpressed bodily destination outside the traversed path.
-- connects: Panini.Batch.B024 | Panini.Grammar.Paradigm | motion_inverse | The object conditions select the dative even from a three-way oblique dual or a shared plural.
theorem motion_inverse (ms : List B024.Mark) (e x : Nat) (bodily path : Bool)
    {stem b word : String} (hb : Retroflex.base? stem = some b) {g : Gender} {n : Count}
    (hw : word ∈ Paradigm.forms b g .dat n) :
    analyze (Roles.rows ms ⟨e, x, .karman⟩ (.motion bodily path)) stem g word =
        [(.dat, n)] ↔
      B024.expressed ms ⟨e, x, .karman⟩ = false ∧ bodily = true ∧ path = false := by
  rw [analyze, Paradigm.analyze_exact hb hw]
  cases he : B024.expressed ms ⟨e, x, .karman⟩ <;> cases bodily <;> cases path <;>
    cases n <;> cases g <;>
    simp [Roles.rows, he, B024.assign, B024.roleCases, B024.objectCases, B024.optionalDative,
      Roles.localRow, B026.nominal, B026.links, Roles.nominalRow, B026.inflect, Paradigm.readings]

/-! ## Dependents of kṛt formations

The head type and the governor token on each link are inputs. Siblings
are other links in the supplied analysis. For competition we follow B027's
ordinary action nouns, with at most one agent and one object per governor.
The special feminine formations and ditransitives are outside this model.
When a role on a head is closed, there is no dependent case to spell here.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.71.htm
-/

def lateRow : B027.Vibhakti → Case
  | .acc => .acc
  | .instr => .instr
  | .dat => .dat
  | .gen => .gen

def krt (h : B027.Head) (q : B027.Link) (links : List B027.Link) : Roles.Choices :=
  fixed ((B027.markKrt h q links).map lateRow)

private theorem krt_rows (h : B027.Head) (q : B027.Link) (links : List B027.Link)
    (c : Case) (hc : c ∈ (B027.markKrt h q links).map lateRow) :
    c = .acc ∨ c = .instr ∨ c = .gen := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  cases v with
  | dat =>
    have impossible : B027.Vibhakti.dat ∉ B027.markKrt h q links := by
      unfold B027.markKrt
      split
      · simp
      · cases q.role <;> simp [B027.choices, B027.choice_criterion]
        all_goals split <;> simp [B027.choices] <;> try split <;> simp
    contradiction
  | _ => simp [lateRow]

private theorem separate (cs : List Case) (hs : ∀ a ∈ cs, a = .acc ∨ a = .instr ∨ a = .gen)
    {stem b word : String} (hb : Retroflex.base? stem = some b)
    {g : Gender} {c : Case} {n : Count} (hw : word ∈ Paradigm.forms b g c n) (hc : c ∈ cs) :
    analyze (fixed cs) stem g word = [(c, n)] := by
  have h₁ : Case.nom ∉ cs := fun h => by simpa using hs _ h
  have h₂ : Case.dat ∉ cs := fun h => by simpa using hs _ h
  have h₃ : Case.abl ∉ cs := fun h => by simpa using hs _ h
  have h₄ : Case.loc ∉ cs := fun h => by simpa using hs _ h
  rw [analyze, Paradigm.analyze_exact hb hw]
  rcases hs _ hc with rfl | rfl | rfl <;> cases g <;> cases n <;>
    simp [Paradigm.readings, fixed, h₁, h₂, h₃, h₄, hc]

/-- Even when the head permits more than one case, its available cases
have disjoint surface paradigms. The inverse needs no count. -/
-- connects: Panini.Batch.B027 | Panini.Grammar.Paradigm | krt_unique | Every generated dependent of a modeled kṛt head has exactly one surviving case and number.
theorem krt_unique (h : B027.Head) (q : B027.Link) (links : List B027.Link)
    {stem word : String} {g : Gender} {k : Nat} {c : Case} {n : Count}
    (hw : ((c, n), word) ∈ generate (krt h q links) stem g k) :
    analyze (krt h q links) stem g word = [(c, n)] := by
  obtain ⟨_, ha⟩ := (generate_iff _ _ _ _ _ _ _).mp hw
  obtain ⟨hm, hc⟩ := (mem_analyze _ _ _ _ _ _).mp ha
  cases hb : Retroflex.base? stem with
  | none => simp [Paradigm.analyze, hb] at hm
  | some b =>
    rw [Paradigm.analyze, hb] at hm
    exact separate _ (krt_rows h q links) hb (Paradigm.mem_search_iff _ _ _ _ _ |>.mp hm) hc

-- coverage: 2.3.65 | action_agent | An unopposed ordinary action-noun agent takes genitive for every count and either lexical gender.
-- coverage: 2.3.66 | action_agent | Only an object with the same governor token shifts this agent to instrumental.
-- connects: Panini.Batch.B027 | Panini.Grammar.Paradigm | action_agent | The attachment of sibling dependents determines exactly which complete forms are licensed for the agent.
theorem action_agent (i : Nat) (links : List B027.Link)
    {stem b : String} (hb : Retroflex.base? stem = some b) (g : Gender) (k : Nat)
    (c : Case) (n : Count) (word : String) :
    ((c, n), word) ∈ generate (krt .action ⟨i, .agent⟩ links) stem g k ↔
      NumberCase.number? k = some n ∧ word ∈ Paradigm.forms b g c n ∧
      c = (if (⟨i, .object⟩ : B027.Link) ∈ links then .instr else .gen) := by
  rw [generate_iff, mem_analyze, Paradigm.analyze, hb, krt]
  by_cases h : (⟨i, .object⟩ : B027.Link) ∈ links
  · simp [Paradigm.mem_search_iff, (B027.local_competition i links).1.mpr h, fixed, lateRow, h]
  · simp [Paradigm.mem_search_iff, (B027.agent_genitive_if_unopposed i links).mpr h,
      fixed, lateRow, h]

/-- Suppose the spelling can be read as instrumental. Within this agent
construction it is accepted exactly when the same action noun has an
object. This also covers a dual that could otherwise be dative or ablative. -/
-- connects: Panini.Batch.B027 | Panini.Grammar.Paradigm | agent_instrumental_inverse | An instrumental reading of an ordinary action-noun agent diagnoses a competitor of the same token.
theorem agent_instrumental_inverse (i : Nat) (links : List B027.Link) {stem b word : String}
    (hb : Retroflex.base? stem = some b) {g : Gender} {n : Count}
    (hw : word ∈ Paradigm.forms b g .instr n) :
    analyze (krt .action ⟨i, .agent⟩ links) stem g word = [(.instr, n)] ↔
      (⟨i, .object⟩ : B027.Link) ∈ links := by
  constructor
  · intro ha
    have hm : (.instr, n) ∈ analyze (krt .action ⟨i, .agent⟩ links) stem g word := by
      rw [ha]
      exact List.mem_cons_self
    have hc := ((mem_analyze _ _ _ _ _ _).mp hm).2
    by_cases h : (⟨i, .object⟩ : B027.Link) ∈ links
    · exact h
    · simp [krt, fixed, (B027.agent_genitive_if_unopposed i links).mpr h, lateRow] at hc
  · intro h
    exact separate _ (krt_rows .action ⟨i, .agent⟩ links) hb hw
      (by rw [(B027.local_competition i links).1.mpr h]; decide)

-- coverage: 2.3.71 | tavya_agent | Passive tavya permits exactly the genitive and instrumental agent forms at each positive count.
-- connects: Panini.Batch.B027 | Panini.Grammar.Paradigm | tavya_agent | Both distinct agent choices survive generation through all numbers and both genders.
theorem tavya_agent (i : Nat) (links : List B027.Link) {stem b : String}
    (hb : Retroflex.base? stem = some b) (g : Gender) (k : Nat)
    (c : Case) (n : Count) (word : String) :
    ((c, n), word) ∈ generate (krt .tavya ⟨i, .agent⟩ links) stem g k ↔
      NumberCase.number? k = some n ∧ word ∈ Paradigm.forms b g c n ∧
      (c = .gen ∨ c = .instr) := by
  rw [generate_iff, mem_analyze]
  have h : B027.markKrt .tavya ⟨i, .agent⟩ links = [.gen, .instr] := by
    simp [B027.markKrt, B027.openRole, B027.candidate, B027.competingObject, B027.choices]
  simp [Paradigm.analyze, hb, Paradigm.mem_search_iff, krt, fixed, h, lateRow]

/-! ## End-to-end controls -/

theorem dual_readings :
    generate (dependent "विना") "grāma" .masc 2 =
      [((.acc, .du), "grāmau"), ((.instr, .du), "grāmābhyām"), ((.abl, .du), "grāmābhyām")] ∧
    analyze (dependent "विना") "grāma" .masc "grāmābhyām" = [(.instr, .du), (.abl, .du)] ∧
    analyze (Roles.rows [] ⟨8, 1, .karman⟩ (.motion true false))
      "grāma" .masc "grāmābhyām" = [(.dat, .du)] ∧
    analyze (Roles.rows [] ⟨8, 1, .karman⟩ (.motion true true))
      "grāma" .masc "grāmābhyām" = [] ∧
    analyze (dependent "स्वामिन्") "vana" .neuter "vanayoḥ" = [(.gen, .du), (.loc, .du)] := by
  decide +kernel

theorem comparison_examples :
    let s := [2, 3, 2]
    compareForms [3] s "deva" .masc =
      [((.gen, .du), "devayoḥ"), ((.loc, .du), "devayoḥ")] ∧
    compareForms [1] [2] "deva" .masc =
      [((.abl, .sg), "devāt"), ((.abl, .sg), "devād")] ∧
    compareForms [1, 2] s "deva" .masc = [] ∧
    compareReadings [1] [2] "deva" .masc "devād" = [(.abl, .sg)] ∧
    compareReadings [1] [2] "deva" .masc "devebhyaḥ" = [] ∧
    compareReadings [3] s "deva" .masc "devayoḥ" = [(.gen, .du), (.loc, .du)] ∧
    compareReadings [3] s "deva" .masc "devānām" = [] := by
  decide +kernel

theorem krt_examples :
    let agent : B027.Link := ⟨6, .agent⟩
    generate (krt .action agent [⟨6, .object⟩]) "rāma" .masc 1 =
      [((.instr, .sg), "rāmeṇa")] ∧
    generate (krt .action agent [⟨7, .object⟩]) "rāma" .masc 1 =
      [((.gen, .sg), "rāmasya")] ∧
    generate (krt .tavya agent []) "kumāra" .masc 2 =
      [((.gen, .du), "kumārayoḥ"), ((.instr, .du), "kumārābhyām")] ∧
    analyze (krt .tavya agent []) "kumāra" .masc "kumārayoḥ" = [(.gen, .du)] ∧
    analyze (krt .tavya agent []) "kumāra" .masc "kumārābhyām" = [(.instr, .du)] ∧
    generate (krt .tavya ⟨6, .object⟩ []) "phala" .neuter 1 = [] ∧
    generate (krt .tavya agent []) "kumāra" .masc 0 = [] ∧
    generate (krt .action agent []) "hari" .masc 1 = [] := by
  decide +kernel

end Panini.Derivation.CaseRealization
