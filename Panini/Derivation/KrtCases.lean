import Panini.Batch.B027
import Panini.Batch.B115
import Panini.Grammar.Paradigm

/-!
# What a dependent form reveals about competing genitives

Use the Kāśikā readings sampled by B027. In 62 the recipient and number
are fixed by each allocation example. We predict technical sup names
there. In 63 we check just the two singular ghṛta forms against ordinary
short-a morphology. These comparisons do not give a Vedic declension.
For 64 each record is an occurrence. We take only dvi, tri and pañca
at the intersection of B115 and B027, with an independent requirement
that the derived adverb actually be expressed.

In 65–71 the argument and its siblings have governor token identifiers.
Use B027's ordinary action nouns, one agent and one object at most,
the three stated kta readings, passive tavya and agentive geya. Exclude
the special feminine formations of 66, further vārttikas on 69 and
ditransitives. The future flag on aka is derivational. The residual
readings of 72–73 are separate hypotheses with B027's lexical samples.

An ordinary dependent is a common masculine or neuter short-a noun at
pause under Grammar.Paradigm's assumptions. Supply its base without
final a. An accepted spelling shows compatibility with the hypothesis.
It cannot identify the governor or establish semantic suitability.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.62.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.63.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.64.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.69.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.73.htm
-/

namespace Panini.Derivation.KrtCases

open Batch Grammar
open B027 (Vibhakti Head Link Role Register)
open B063 (Case Count)
open Paradigm (Gender)

def row : Vibhakti → Case
  | .acc => .acc | .instr => .instr | .dat => .dat | .gen => .gen

def citations (cs : List Vibhakti) (n : Count) : List String :=
  cs.map fun c => B063.sup (row c) n

def spell (base : String) (g : Gender) (n : Count) (cs : List Vibhakti) : List String :=
  cs.flatMap fun c => Paradigm.forms base g (row c) n

/-- Keep the actual case and number in the inverse even where two
distinct affix positions have the same spelling. -/
def recover (base : String) (g : Gender) (cs : List Vibhakti) (word : String) :=
  (Paradigm.search base g word).filter fun cn => (cs.map row).contains cn.1

theorem recover_iff (base : String) (g : Gender) (n : Count) (cs : List Vibhakti)
    (word : String) :
    word ∈ spell base g n cs ↔ ∃ c, (c, n) ∈ recover base g cs word := by
  simp only [spell, List.mem_flatMap, recover, List.mem_filter, Paradigm.mem_search_iff,
    List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨c, hc, hw⟩
    exact ⟨row c, hw, c, hc, rfl⟩
  · rintro ⟨_, hw, c, hc, rfl⟩
    exact ⟨c, hc, hw⟩

/-- A special property of these four rows. Extending the domain to
the nominative would already fail for the neuter accusative singular. -/
theorem collision (g : Gender) (c d : Vibhakti) (n m : Count) :
    (row d, m) ∈ Paradigm.readings g (row c) n ↔
      B063.sup (row c) n = B063.sup (row d) m := by
  cases g <;> cases c <;> cases d <;> cases n <;> cases m <;> decide

-- connects: Panini.Batch.B063 | Panini.Grammar.Paradigm | probe | A spelling diagnoses precisely the alternatives sharing its underlying sup name within the four selected rows.
theorem probe {base word : String} {g : Gender} {c : Vibhakti} {n : Count}
    (hw : word ∈ Paradigm.forms base g (row c) n) (m : Count) (cs : List Vibhakti) :
    word ∈ spell base g m cs ↔ B063.sup (row c) n ∈ citations cs m := by
  simp only [spell, List.mem_flatMap, ← Paradigm.mem_search_iff, Paradigm.search_exact hw,
    collision, citations, List.mem_map]
  simp only [eq_comm]

/-- Agreement of inventories ignores the order of presentation. -/
def Same (xs ys : List String) : Prop := ∀ w, w ∈ xs ↔ w ∈ ys

private theorem transfer (base : String) (g : Gender) (n m : Count)
    (cs ds : List Vibhakti) :
    (∀ w ∈ spell base g n cs, w ∈ spell base g m ds) ↔
      (∀ x ∈ citations cs n, x ∈ citations ds m) := by
  constructor
  · intro h x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have hw := Paradigm.form_mem base g (row c) n
    exact (probe hw m ds).mp (h _ (List.mem_flatMap.mpr ⟨c, hc, hw⟩))
  · intro h w hw
    obtain ⟨c, hc, hc'⟩ := List.mem_flatMap.mp hw
    exact (probe (c := c) hc' m ds).mpr (h _ (List.mem_map.mpr ⟨c, hc, rfl⟩))

theorem same_iff (base : String) (g : Gender) (n m : Count) (cs ds : List Vibhakti) :
    Same (spell base g n cs) (spell base g m ds) ↔ Same (citations cs n) (citations ds m) := by
  have eq (xs ys : List String) : Same xs ys ↔
      (∀ w ∈ xs, w ∈ ys) ∧ (∀ w ∈ ys, w ∈ xs) :=
    ⟨fun h => ⟨fun w => (h w).mp, fun w => (h w).mpr⟩,
     fun h w => ⟨h.1 w, h.2 w⟩⟩
  rw [eq, eq, transfer, transfer]

/-! ## Allocation and instrument, 62–63 -/

def recipientNumber : B027.Allocation → Count
  | .godhaGroup => .pl
  | _ => .sg

def allocation (r : Register) (a : B027.Allocation) :=
  citations (B027.contextualCases r (.allocatedTo a)) (recipientNumber a)

-- coverage: 2.3.62 | allocation_exact | Separate the candramas singular and vanaspati plural options from the two dative-only controls.
-- connects: Panini.Batch.B027 | Panini.Batch.B063 | allocation_exact | Register and the allocation select the recipient's possible underlying affixes in the four examples.
theorem allocation_exact (r : Register) (a : B027.Allocation) :
    allocation r a =
      if a = .godhaGroup then (if r = .ordinary then ["bhyas"] else ["bhyas", "ām"])
      else if r ≠ .ordinary ∧ a = .purusamrga then ["ṅe", "ṅas"] else ["ṅe"] := by
  cases r <;> cases a <;> decide

-- coverage: 2.3.63 | ghee | Compare the two attested ghṛta forms by projecting the selected cases through the ordinary singular table.
-- connects: Panini.Batch.B027 | Panini.Grammar.Paradigm | ghee | Ghṛtena is retained with ghṛtasya added only in B027's Vedic yaj frames.
theorem ghee (r : Register) (yaj : Bool) :
    spell "ghṛt" .neuter .sg (B027.contextualCases r (.gheeAsInstrument yaj)) =
      if yaj ∧ r ≠ .ordinary then ["ghṛtena", "ghṛtasya"] else ["ghṛtena"] := by
  cases r <;> cases yaj <;> decide

/-! ## From counted events to a temporal genitive -/

inductive Numeral where
  | two | three | five
  deriving DecidableEq

def Numeral.base : Numeral → String
  | .two => "dvi" | .three => "tri" | .five => "pañca"

def Numeral.value : Numeral → Nat
  | .two => 2 | .three => 3 | .five => 5

def Numeral.suffix : Numeral → B115.Ending
  | .two | .three => .suc | .five => .krtvasuc

/-- Normalize just the three supported combinations before word sandhi.
The window parameter in B115 is irrelevant for exact numerals. -/
def adverb (a : Numeral) (s : B115.CountScope) (es : List B115.Event) (spoken : Bool) :=
  if spoken = true ∧ B115.frequencies a.base s es 0 = [(a.base, a.suffix)] then
    some (a.base ++ if a.suffix = .suc then "s" else "kṛtvas")
  else none

theorem counted (a : Numeral) (s : B115.CountScope) (es : List B115.Event) :
    B115.frequencies a.base s es 0 = [(a.base, a.suffix)] ↔
      s = .frequency ∧ B115.homogeneous es = true ∧ es.length = a.value := by
  cases s with
  | frequency =>
    cases a with
    | two => exact (B115.smallNumbers es 0).1.trans (and_iff_right rfl).symm
    | three => exact (B115.smallNumbers es 0).2.1.trans (and_iff_right rfl).symm
    | five =>
      cases es with
      | nil => decide
      | cons e t =>
        simpa [Numeral.base, Numeral.suffix, Numeral.value, B115.homogeneous] using
          B115.repeatedAction "pañca" 5 e t 0 (by decide) (by decide)
  | _ => simp [B115.frequencies]

def timeCases (a : Numeral) (s : B115.CountScope) (es : List B115.Event)
    (spoken : Bool) (l : B027.Locus) (residual : Bool) :=
  B027.frequencyCase (adverb a s es spoken) l residual

-- coverage: 5.4.17 | time_cases | Pañca takes kṛtvasuc in the frequency reading of five occurrences of one action type by the same actor.
-- coverage: 5.4.18 | time_cases | Dvi and tri supply the suc forms, with counts of agents and nominal actions rejected.
-- coverage: 2.3.64 | time_cases | The computed adverb must be overt, and the dependent a residual temporal locus rather than a duration or place.
-- connects: Panini.Batch.B115 | Panini.Batch.B027 | time_cases | Scope, exact count and homogeneity determine which overt adverb reaches case selection.
theorem time_cases (a : Numeral) (s : B115.CountScope) (es : List B115.Event)
    (spoken : Bool) (l : B027.Locus) (residual : Bool) :
    timeCases a s es spoken l residual =
      if spoken = true ∧ s = .frequency ∧ B115.homogeneous es = true ∧
         es.length = a.value ∧ l = .time ∧ residual = true then [.gen] else [] := by
  rw [timeCases, adverb]
  split
  · rename_i h
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨rfl, he, hn⟩ := (counted a _ _).mp h'
    simp only [he, hn, true_and]
    cases a <;> cases l <;> cases residual <;> decide
  · rename_i h
    rw [counted] at h
    have bad : ¬ (spoken = true ∧ s = .frequency ∧ B115.homogeneous es = true ∧
        es.length = a.value ∧ l = .time ∧ residual = true) :=
      fun hh => h ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
    simp [B027.frequencyCase, bad]

/-! ## Dependents of kṛt heads -/

def forms (base : String) (g : Gender) (n : Count) (h : Head) (i : Nat)
    (r : Role) (siblings : List Link) :=
  spell base g n (B027.markKrt h ⟨i, r⟩ siblings)

private theorem gen_probe {base word : String} {g : Gender} {n : Count}
    (hw : word ∈ Paradigm.forms base g .gen n) (cs : List Vibhakti) :
    word ∈ spell base g n cs ↔ .gen ∈ cs := by
  rw [probe (c := .gen) hw, citations, List.mem_map]
  constructor
  · rintro ⟨c, hc, e⟩
    have eq : c = .gen := by cases c <;> cases n <;> simp [row, B063.sup] at *
    exact eq ▸ hc
  · exact fun h => ⟨.gen, h, rfl⟩

-- coverage: 2.3.65 | agent_genitive | Conditions under which a genitive spelling of a proposed agent survives in each sampled kṛt formation.
-- coverage: 2.3.66 | agent_genitive | Only a sibling object attached to this action noun suppresses its agent genitive.
-- coverage: 2.3.67 | agent_genitive | Present patient kta restores a genitive agent form.
-- coverage: 2.3.68 | agent_genitive | Intransitive locus kta also restores a genitive agent form.
-- connects: Panini.Batch.B027 | Panini.Grammar.Paradigm | agent_genitive | Inverse classification of all genitive agent forms in the B027 head sample.
theorem agent_genitive {base word : String} {g : Gender} {n : Count}
    (hw : word ∈ Paradigm.forms base g .gen n) (h : Head) (i : Nat) (links : List Link) :
    word ∈ forms base g n h i .agent links ↔
      (h = .action ∧ (⟨i, .object⟩ : Link) ∉ links) ∨ h = .kta .presentPatient ∨
      h = .kta .intransitivePlace ∨ h = .tavya := by
  rw [forms, gen_probe hw]
  cases h with
  | kta k => cases k <;> simp [B027.markKrt, B027.openRole, B027.candidate,
        B027.competingObject, B027.choices]
  | _ => simp [B027.markKrt, B027.candidate, B027.openRole, B027.choices,
        B027.competingObject]
         <;> split <;> simp_all

-- coverage: 2.3.69 | object_genitive | The ordinary niṣṭhā, participle, ktvā, u, uka and tṛn samples cannot license the queried object genitive.
-- coverage: 2.3.70 | object_genitive | Ordinary aka and necessity in permit the form, unlike future aka and future or debt in.
-- coverage: 2.3.71 | object_genitive | The passive tavya object is closed, while agentive geya licenses the genitive object.
theorem object_genitive {base word : String} {g : Gender} {n : Count}
    (hw : word ∈ Paradigm.forms base g .gen n) (h : Head) (i : Nat) (links : List Link) :
    word ∈ forms base g n h i .object links ↔
      h = .action ∨ h = .trc ∨ h = .aka false ∨ h = .inSuffix .necessity ∨ h = .geya := by
  rw [forms, gen_probe hw]
  cases h with
  | inSuffix s => cases s <;> simp [B027.markKrt, B027.candidate, B027.openRole]
  | aka b => cases b <;> simp [B027.markKrt, B027.candidate, B027.openRole]
  | _ => simp [B027.markKrt, B027.candidate, B027.openRole]

/-! ## Which options are distinguishable by spelling? -/

private theorem same_test (xs ys : List String) :
    Same xs ys ↔ xs.all ys.contains = true ∧ ys.all xs.contains = true := by
  simp only [List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun h => ⟨fun w => (h w).mp, fun w => (h w).mpr⟩,
    fun h w => ⟨h.1 w, h.2 w⟩⟩

private theorem optional_pair (base : String) (g : Gender) (n m : Count) (x y : Bool) :
    Same (spell base g n (B027.choices .gen .instr x))
      (spell base g m (B027.choices .gen .dat y)) ↔
      n = m ∧ x = y ∧ (x = true → n = .du) := by
  rw [same_iff, same_test]
  cases n <;> cases m <;> cases x <;> cases y <;> decide

/-- Check the four similarity words against any of the seven literal
blessing stems. Both alternatives may be observed. Even a complete
inventory of the dual spellings cannot identify the second case. -/
-- coverage: 2.3.72 | comparison_blessing | For tulā and upamā the comparison inventory is genitive alone. For tulya and sadṛśa it includes the instrumental.
-- coverage: 2.3.73 | comparison_blessing | The dative option of a blessing has the same spellings as the instrumental option precisely in the dual.
-- connects: Panini.Batch.B027 | Panini.Grammar.Paradigm | comparison_blessing | Complete agreement criterion for the two construction families, including their lexical and semantic controls.
theorem comparison_blessing (base : String) (g : Gender) (n m : Count)
    (x y : String) (hx : x ∈ B027.comparisons) (hy : y ∈ B027.blessingStems)
    (wish : Bool) :
    Same (spell base g n (B027.residualCases x false))
      (spell base g m (B027.residualCases y wish)) ↔
      n = m ∧ (wish = true ↔ x = "tulya" ∨ x = "sadṛśa") ∧
        (wish = true → n = .du) := by
  let option := decide (x = "tulya" ∨ x = "sadṛśa")
  have comparison : B027.residualCases x false = B027.choices .gen .instr option := by
    simp [B027.comparisons] at hx
    unfold option
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  rw [comparison, B027.blessing_options y hy, optional_pair]
  cases wish <;> simp [option]
  · rintro _ ht hs (e | e) <;> contradiction
  · exact fun _ h => Or.inl h

-- coverage: 2.3.71 | tavya_blessing | Passive tavya allows the same dependent spellings as a blessing only with dual agreement on both hypotheses.
theorem tavya_blessing (base : String) (g : Gender) (n m : Count)
    (i : Nat) (links : List Link) (y : String) (hy : y ∈ B027.blessingStems)
    (wish : Bool) :
    Same (forms base g n .tavya i .agent links)
      (spell base g m (B027.residualCases y wish)) ↔
      n = .du ∧ m = .du ∧ wish = true := by
  have ht : B027.markKrt .tavya ⟨i, .agent⟩ links = B027.choices .gen .instr true := by
    simp [B027.markKrt, B027.openRole, B027.candidate, B027.competingObject]
  rw [forms, ht, B027.blessing_options _ hy, optional_pair]
  constructor
  · rintro ⟨rfl, rfl, h⟩
    exact ⟨h rfl, h rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

/-- The instrumental-looking token is present in the blessing exactly
in the dual. The inverse tags that token dative in this reading. -/
theorem dual_reanalysis {base word : String} {g : Gender} {n : Count}
    (hw : word ∈ Paradigm.forms base g .instr n)
    (y : String) (hy : y ∈ B027.blessingStems) (wish : Bool) :
    recover base g (B027.residualCases y wish) word =
      if wish = true ∧ n = .du then [(.dat, .du)] else [] := by
  rw [recover, B027.blessing_options _ hy, Paradigm.search_exact hw]
  cases n <;> cases g <;> cases wish <;> decide

private def repeated : List B115.Event :=
  [⟨2, "study", 1⟩, ⟨2, "study", 8⟩, ⟨2, "study", 20⟩]

theorem frequency_controls :
    adverb .three .frequency repeated true = some "tris" ∧
    spell "mās" .masc .sg (timeCases .three .frequency repeated true .time true) =
      ["māsasya"] ∧
    timeCases .three .frequency repeated false .time true = [] ∧
    timeCases .three .frequency repeated true .duration true = [] ∧
    timeCases .two .frequency repeated true .time true = [] ∧
    timeCases .two .frequency [⟨2, "study", 1⟩, ⟨3, "study", 8⟩] true .time true = [] := by
  decide

theorem competition_examples :
    forms "devadatt" .masc .sg .action 3 .agent [⟨4, .object⟩] = ["devadattasya"] ∧
    forms "devadatt" .masc .sg .action 3 .agent [⟨3, .object⟩] = ["devadattena"] ∧
    forms "odan" .masc .sg .action 3 .object [⟨3, .agent⟩] = ["odanasya"] ∧
    forms "devadatt" .masc .sg .tavya 3 .agent [] = ["devadattasya", "devadattena"] ∧
    forms "odan" .masc .sg .tavya 3 .object [] = [] := by decide

theorem contrast_examples :
    recover "dev" .masc (B027.residualCases "tulya" false) "devābhyām" = [(.instr, .du)] ∧
    recover "dev" .masc (B027.residualCases "bhadra" true) "devābhyām" = [(.dat, .du)] ∧
    recover "dev" .masc (B027.residualCases "tulā" false) "devābhyām" = [] ∧
    recover "dev" .masc (B027.residualCases "bhadra" false) "devābhyām" = [] ∧
    spell "dev" .masc .sg (B027.residualCases "tulya" false) = ["devasya", "devena"] ∧
    spell "dev" .masc .sg (B027.residualCases "bhadra" true) = ["devasya", "devāya"] := by
  decide

end Panini.Derivation.KrtCases
