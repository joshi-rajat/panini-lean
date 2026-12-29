import Panini.Grammar.Paradigm
import Panini.Batch.B007
import Panini.Batch.B008
import Panini.Batch.B027
import Panini.Batch.B028
import Panini.Batch.B029

/-!
# Counting referents and inflecting a single surviving expression

We compare three ways of obtaining one short-a stem for a joint expression.
The inputs already license the intended joint reading and supply the
lexical senses. The case is known. We do not infer coordination from a
sentence. In particular, a spelling shared by two cases does not make
them one inflectional slot for ekaśeṣa.

We apply the ordinary masculine and neuter endings of Paradigm to the
survivor. For the compound examples we supply the already formed stem,
including its internal junction. We assume each resulting stem takes
ordinary short-a endings after compound formation. Paradigm treats
simple nouns, so this extension of its domain is an explicit assumption.
The suffix is generated. In the mixed
gender example we use the ordinary neuter short-a agreement forms of a
substantivized quality. Register, accent and external sandhi are outside
the model. Every pause alternative in Paradigm stays available.

The Kāśikā passages for the selections and examples are listed below.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.69.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.2.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.27.htm
-/

namespace Panini.Derivation.Agreement

open Batch Integration Grammar

abbrev Case := B063.Case
abbrev Number := B063.Count
abbrev Gender := Paradigm.Gender

structure Features where
  gender : Gender
  number : Number
  deriving DecidableEq, Repr

/-- The same feature choice determines the technical citation and all
the spellings. No crossing of branches is allowed. -/
structure Branch where
  features : Features
  affix : String
  words : List String
  deriving DecidableEq, Repr

def inflect (base : String) (c : Case) (f : Features) : Branch :=
  ⟨f, B063.sup c f.number, Paradigm.forms base f.gender c f.number⟩

def spellings (base : String) (c : Case) (fs : List Features) : List String :=
  (fs.map (inflect base c)).flatMap Branch.words

theorem mem_spellings (base : String) (c : Case) (fs : List Features) (word : String) :
    word ∈ spellings base c fs ↔
      ∃ f ∈ fs, word ∈ Paradigm.forms base f.gender c f.number := by
  simp [spellings, List.flatMap_map, Function.comp_def, inflect]

/-- A cardinality-only prediction can even try both genders. -/
def byCount (base : String) (c : Case) (k : Nat) (word : String) : Prop :=
  ∃ (g : Gender) (n : Number), NumberCase.number? k = some n ∧
    word ∈ Paradigm.forms base g c n

private theorem distinct_columns (c : Case) (g h : Gender) (live : Bool) :
    ∀ m ∈ [B063.Count.sg, .du, .pl], ∀ n ∈ [B063.Count.sg, .du, .pl],
      ∀ t ∈ Paradigm.tails g live c m, t ∈ Paradigm.tails h live c n → m = n := by
  cases c <;> cases g <;> cases h <;> cases live <;> decide +kernel

/-- With case fixed, a single spelling fixes number even if the listener
does not know the gender. This includes both ablative pause spellings. -/
theorem fixed_case_number {base word : String} {c : Case} {g h : Gender} {m n : Number}
    (hm : word ∈ Paradigm.forms base g c m) (hn : word ∈ Paradigm.forms base h c n) :
    m = n := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
  obtain ⟨u, hu, eq⟩ := List.mem_map.mp hn
  have hd := congrArg String.data eq
  simp only [String.data_append] at hd
  have same : u = t := congrArg String.mk (List.append_inj_right hd rfl)
  subst u
  exact distinct_columns c g h _ m (by cases m <;> decide) n (by cases n <;> decide) t ht hu

-- connects: Panini.Grammar.Paradigm | Panini.Integration.NumberCase | visible_count_iff | At fixed stem and case the surface detects a mismatch with the count-based column, even allowing either gender.
theorem visible_count_iff {base word : String} {c : Case} {g : Gender} {n : Number}
    (h : word ∈ Paradigm.forms base g c n) (k : Nat) :
    byCount base c k word ↔ NumberCase.number? k = some n := by
  constructor
  · rintro ⟨_, m, hm, hword⟩
    rw [fixed_case_number h hword]
    exact hm
  · intro hk
    exact ⟨g, n, hk, h⟩

/-- A branch preserves both the numeral prediction and the selected
underlying suffix whenever the observed number matches that prediction. -/
theorem branch_affix {base word : String} {c : Case} {f : Features} {k : Nat}
    (h : word ∈ (inflect base c f).words) (hk : byCount base c k word) :
    NumberCase.predict? c k = some (inflect base c f).affix := by
  have n := (visible_count_iff (base := base) (c := c) (g := f.gender)
    (n := f.number) h k).mp hk
  rw [NumberCase.predict_eq, n]
  rfl

/-! ## Equal forms in one slot -/

def slotCase : B007.CaseRole → Case
  | .nominative => .nom | .accusative => .acc | .instrumental => .instr
  | .dative => .dat | .ablative => .abl | .genitive => .gen | .locative => .loc

def retainedNumber : B007.Number → Number
  | .singular => .sg | .dual => .du | .plural => .pl

/-- Use the actual survivor. The length of its sense list still counts
all the occurrences, including duplicates of a sense identifier. -/
def reduce? (g : Gender) (a b : B007.Occurrence) (more : List B007.Occurrence) :
    Option (B007.Residue × Branch) := do
  let r ← B007.equalForms a b more
  let base ← Retroflex.base? r.kept.stem
  return (r, inflect base (slotCase r.kept.slot.role) ⟨g, retainedNumber r.number⟩)

-- coverage: 1.2.64 | reduction_iff | Equal stems and shared slot license one survivor, preserving all meanings before whole-stem processing.
-- connects: Panini.Batch.B007 | Panini.Grammar.Paradigm | reduction_iff | The retained stem, case role and number determine the complete branch whenever its spelling passes the short-a parser.
theorem reduction_iff (g : Gender) (a b : B007.Occurrence) (more : List B007.Occurrence)
    (r : B007.Residue) (out : Branch) :
    reduce? g a b more = some (r, out) ↔
      (∀ x ∈ b :: more, x.stem = a.stem ∧ x.slot = a.slot) ∧
      r = B007.retain a a b more ∧
      ∃ base, Retroflex.base? a.stem = some base ∧
        out = inflect base (slotCase a.slot.role) ⟨g, retainedNumber r.number⟩ := by
  rw [← B007.oneSurvivorExactly]
  constructor
  · intro h
    cases he : B007.equalForms a b more with
    | none => simp [reduce?, he] at h
    | some q =>
      have eq : q = B007.retain a a b more := by
        unfold B007.equalForms at he
        split at he
        · exact (Option.some.inj he).symm
        · contradiction
      subst q
      cases hb : Retroflex.base? a.stem with
      | none => simp [reduce?, he, B007.retain, hb] at h
      | some base =>
        simp only [reduce?, he, B007.retain, hb, Option.bind_eq_bind, Option.some_bind,
          pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl, base, rfl, rfl⟩
  · rintro ⟨he, rfl, base, hb, rfl⟩
    simp [reduce?, he, B007.retain, hb]

-- connects: Panini.Batch.B007 | Panini.Integration.NumberCase | reduction_counts | The survivor's number matches the count of all original occurrences, not just the single retained form.
theorem reduction_counts (g : Gender) (a b : B007.Occurrence) (more : List B007.Occurrence)
    {r : B007.Residue} {out : Branch} (ok : reduce? g a b more = some (r, out)) :
    r.senses = (a :: b :: more).map B007.Occurrence.sense ∧
    NumberCase.number? (more.length + 2) = some out.features.number ∧
    NumberCase.predict? (slotCase a.slot.role) (more.length + 2) = some out.affix ∧
    Paradigm.derive? a.stem g (slotCase a.slot.role) (more.length + 2) = some out.words := by
  obtain ⟨_, rfl, base, hb, rfl⟩ := (reduction_iff g a b more r out).mp ok
  have hn : NumberCase.number? (more.length + 2) =
      some (retainedNumber (B007.retain a a b more).number) := by
    cases more with
    | nil => rfl
    | cons x xs =>
      rw [(NumberCase.count_iff _).2.2.2.mpr (by simp)]
      rfl
  rw [NumberCase.predict_eq, Paradigm.derive?, hb, hn]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem repeated_trees :
    ((reduce? .masc (B007.tree 1) (B007.tree 2) []).map fun x => x.2.words)
      = some ["vṛkṣau"] ∧
    ((reduce? .masc (B007.tree 1) (B007.tree 2) [B007.tree 3]).map fun x => x.2.words)
      = some ["vṛkṣāḥ"] ∧
    reduce? .masc (B007.tree 1) { B007.tree 2 with slot := ⟨0, .accusative⟩ } [] = none := by
  decide +kernel

/-! ## Mixed-gender reduction -/

/-- Two or more referents. We exclude the special herd analysis. -/
def collection : Nat → B008.Collection
  | 0 => .pair | _ + 1 => .plurality

def ordinary : Nat → Number
  | 0 => .du | _ + 1 => .pl

theorem ordinary_count (extra : Nat) :
    NumberCase.number? (extra + 2) = some (ordinary extra) := by
  cases extra with
  | zero => rfl
  | succ m => exact (NumberCase.count_iff _).2.2.2.mpr (by omega)

def neuterChoice : B008.Reading → Option Features
  | .one (.common _ .neut) n => some ⟨.neuter, match n with
    | .sg => .sg | .du => .du | .pl => .pl⟩
  | _ => none

def mixedChoices (a b : B008.Base) (extra : Nat) : List Features :=
  (B008.coordinate (collection extra) (.common a .neut) (.common b .masc)).filterMap neuterChoice

/-- `none` denotes an unsupported stem. `some []` means that this
particular reduction does not apply. -/
def mixed? (a b : B008.Base) (extra : Nat) (c : Case) : Option (List String) := do
  let base ← Retroflex.base? a.lemma
  return spellings base c (mixedChoices a b extra)

def collective : Features := ⟨.neuter, .sg⟩

theorem mixed_choices (a b : B008.Base) (extra : Nat) :
    mixedChoices a b extra =
      if a = b then [⟨.neuter, ordinary extra⟩, collective] else [] := by
  by_cases he : a = b
  · subst b
    rw [if_pos rfl, mixedChoices, (B008.neuter_choices a .masc _ (by decide)).1]
    cases extra <;> rfl
  · simp [mixedChoices, B008.coordinate, he]

-- coverage: 1.2.69 | mixed_paths | Mixed neuter and masculine uses of one eligible base yield both the cardinally expected and the singular neuter forms, with all final alternatives.
-- connects: Panini.Batch.B008 | Panini.Grammar.Paradigm | mixed_paths | Equal lexical analyses license exactly the two neuter columns after parsing the same stem, with no reduction for distinct senses.
theorem mixed_paths {a : B008.Base} {base : String} (hb : Retroflex.base? a.lemma = some base)
    (b : B008.Base) (extra : Nat) (c : Case) :
    mixed? a b extra c = some (if a = b then
        Paradigm.forms base .neuter c (ordinary extra) ++ Paradigm.forms base .neuter c .sg
      else []) := by
  rw [mixed?, hb, mixed_choices]
  split <;> simp [spellings, inflect, collective]

/-- A property of agreement with a cardinal prediction holds for at
least one spelling exactly when it holds for at least one feature
choice. Both directions matter because a choice could in principle
fail to produce a spelling, or two choices could have merged. -/
theorem agreement_lift (base : String) (c : Case) (fs : List Features) (k : Nat)
    (p : Prop → Prop) :
    (∃ w ∈ spellings base c fs, p (byCount base c k w)) ↔
    ∃ f ∈ fs, p (NumberCase.number? k = some f.number) := by
  constructor
  · rintro ⟨w, hw, hp⟩
    obtain ⟨f, hf, h⟩ := (mem_spellings _ _ _ _).mp hw
    exact ⟨f, hf, (propext (visible_count_iff h k)) ▸ hp⟩
  · rintro ⟨f, hf, hp⟩
    have hw := Paradigm.form_mem base f.gender c f.number
    refine ⟨_, (mem_spellings _ _ _ _).mpr ⟨f, hf, hw⟩, ?_⟩
    rwa [visible_count_iff hw k]

-- connects: Panini.Batch.B008 | Panini.Integration.NumberCase | mixed_mismatch | Every successful mixed reduction admits a surface compatible with the raw count and another excluded by it, for all cases.
theorem mixed_mismatch {a : B008.Base} {base : String} (hb : Retroflex.base? a.lemma = some base)
    (extra : Nat) (c : Case) :
    ∃ ws, mixed? a a extra c = some ws ∧
      (∃ w ∈ ws, byCount base c (extra + 2) w) ∧
      (∃ w ∈ ws, ¬byCount base c (extra + 2) w) := by
  refine ⟨spellings base c (mixedChoices a a extra), by simp [mixed?, hb], ?_⟩
  rw [agreement_lift base c _ (extra + 2) (fun p => p), agreement_lift base c _ (extra + 2) Not,
      mixed_choices, ordinary_count]
  cases extra <;> simp [ordinary, collective]

def white : B008.Base := { lemma := "śukla" }

theorem mixed_white :
    mixed? white white 1 .nom = some ["śuklāni", "śuklam"] ∧
    mixed? white white 1 .abl = some ["śuklebhyaḥ", "śuklāt", "śuklād"] ∧
    mixed? white { white with sense := 1 } 1 .nom = some [] ∧
    mixed? { lemma := "śuci" } { lemma := "śuci" } 0 .nom = none := by
  decide +kernel

/-! ## Binary dvandvas

We restrict the lexical and quantity combinations together. The trees are
either one of each or populations of both kinds. The counts of ten or
about ten apply to teeth and lips. For the latter we take nine and eleven
as in the Nyāsa. For the pair of foods we count kinds. For the hands/feet
example the unit count is one occurrence of the pair.

A count is a check on the interpretation supplied by the speaker. It
cannot tell us that there are two populations, or that an accompanying
numeral is approximate. We do not generate the numeral. In the special
horse and mare compound the two readings of 2.4.12 are supplied (the
ordinary domain classifier in B028 excludes that pair). We compute
their numbers by B028 and gender by B029, including the exception.
-/

inductive Dvandva where
  | limbs
  | trees (populations : Bool)
  | foods
  | teeth (approximate : Bool)
  | horseMare (many : Bool)
  deriving DecidableEq, Repr

namespace Dvandva

/-- Supplied stem minus the short final a, including all internal changes. -/
def base : Dvandva → String
  | .limbs => "pāṇipād"
  | .trees _ => "plakṣanyagrodh"
  | .foods => "dadhighṛt"
  | .teeth _ => "dantoṣṭh"
  | .horseMare _ => "aśvavaḍav"

def quantity : Dvandva → B028.Quantity
  | .teeth true => .aboutTen
  | .teeth false => .exactlyTen
  | .trees true | .horseMare true => .groups
  | _ => .oneEach

def Fits (d : Dvandva) (k : Nat) : Prop :=
  match d with
  | .teeth true => k = 9 ∨ k = 11
  | .teeth false => k = 10
  | .trees true => 4 ≤ k
  | .horseMare true => 3 ≤ k
  | _ => k = 2

def horsePlan (q : B028.Quantity) (r : B028.Reading) : B028.Agreement :=
  let n := (B028.agreement q .fem r).number
  let kind := match n with
    | .singular => B029.Construction.collective
    | .dual => .coordinate .dual
    | .plural => .coordinate .plural
  let g := B029.compoundGender .ordinary kind .ashva .vadava
  ⟨n, match g with | .masc => .masc | .neut => .neuter | .fem => .fem⟩

def plans (d : Dvandva) : List B028.Agreement :=
  match d with
  | .limbs => B028.dvandva ⟨"pāṇi", .bodyPart, .masc⟩ ⟨"pāda", .bodyPart, .masc⟩ d.quantity
  | .trees _ => B028.dvandva ⟨"plakṣa", .tree, .masc⟩ ⟨"nyagrodha", .tree, .masc⟩ d.quantity
  | .foods => B028.dvandva ⟨"dadhi", .condiment, .neuter⟩ ⟨"ghṛta", .condiment, .neuter⟩ d.quantity
  | .teeth _ => B028.dvandva ⟨"danta", .bodyPart, .masc⟩ ⟨"oṣṭha", .bodyPart, .masc⟩ d.quantity
  | .horseMare _ => B028.Policy.optional.readings.map (horsePlan d.quantity)

def toFeatures? (a : B028.Agreement) : Option Features := do
  let g ← match a.gender with
    | .masc => some Paradigm.Gender.masc
    | .neuter => some .neuter
    | .fem => none
  return ⟨g, match a.number with | .singular => .sg | .dual => .du | .plural => .pl⟩

def choices (d : Dvandva) : List Features := d.plans.filterMap toFeatures?

def words (d : Dvandva) (c : Case) : List String := spellings d.base c d.choices

/-- An independent description of the agreement possibilities. -/
def policy : Dvandva → B028.Policy
  | .limbs => .required
  | .trees false | .teeth false => .forbidden
  | _ => .optional

def counted (d : Dvandva) : Features :=
  ⟨if d = .foods then .neuter else .masc, if d.quantity = .oneEach then .du else .pl⟩

-- coverage: 2.4.12 | choice_spec | Tree populations, curd and ghee have a collective alternative, while a single tree of each kind excludes it. The horse-mare option is supplied.
-- coverage: 2.4.15 | choice_spec | An exact count of ten in the teeth and lips example excludes the singular.
-- coverage: 2.4.16 | choice_spec | Approximate ten in the same example admits both singular and plural readings.
-- coverage: 2.4.17 | choice_spec | Every collective in the fragment has neuter singular agreement.
-- coverage: 2.4.26 | choice_spec | The noncollective trees, foods and teeth-lips compounds have the gender of the final member.
-- coverage: 2.4.27 | choice_spec | Coordinated horses and mares inflect as masculine even in the plural, while their collective is neuter.
-- connects: Panini.Batch.B028 | Panini.Batch.B029 | choice_spec | Number from the binary reading selects the construction for the exceptional gender decision. Every selected agreement maps to a supported paradigm.
theorem choice_spec (d : Dvandva) :
    d.choices.length = d.plans.length ∧
    d.choices = match d.policy with
      | .required => [collective]
      | .forbidden => [d.counted]
      | .optional => [collective, d.counted]
      | .silent => [] := by
  cases d <;> (try cases ‹Bool›) <;> decide +kernel

theorem count_column {d : Dvandva} {k : Nat} (hk : d.Fits k) :
    NumberCase.number? k = some d.counted.number := by
  cases d <;> (try cases ‹Bool›) <;> simp only [Fits] at hk
  all_goals first
    | (apply (NumberCase.count_iff _).2.2.1.mpr; omega)
    | (apply (NumberCase.count_iff _).2.2.2.mpr; omega)

/-- Expansion of both alternatives at fixed case, including pause variants.
A singular is possible exactly when collective treatment is permitted. -/
theorem word_iff (d : Dvandva) (c : Case) (w : String) :
    w ∈ d.words c ↔
    (d.policy ≠ .forbidden ∧ w ∈ Paradigm.forms d.base .neuter c .sg) ∨
    (d.policy ≠ .required ∧ w ∈ Paradigm.forms d.base d.counted.gender c d.counted.number) := by
  rw [words, mem_spellings, (choice_spec d).2]
  cases d <;> (try cases ‹Bool›) <;> simp [policy, collective, or_comm]

-- connects: Panini.Batch.B028 | Panini.Grammar.Paradigm | count_profile | Both directions of surface agreement and disagreement hold after realisation, even including both ablative pause alternatives.
-- connects: Panini.Batch.B029 | Panini.Integration.NumberCase | count_profile | Counting the referents detects exactly the noncollective number, including with exceptional masculine horse-mare agreement.
theorem count_profile {d : Dvandva} {k : Nat} (hk : d.Fits k) (c : Case) :
    ((∃ w ∈ d.words c, byCount d.base c k w) ↔ d.policy ≠ .required) ∧
    ((∃ w ∈ d.words c, ¬byCount d.base c k w) ↔ d.policy ≠ .forbidden) := by
  unfold words
  rw [agreement_lift _ c _ k (fun p => p), agreement_lift _ c _ k Not, count_column hk,
    (choice_spec d).2]
  cases d <;> (try cases ‹Bool›) <;> decide +kernel

/-- On an actually licensed surface the mismatch test recovers the
collective interpretation, even if the two readings share gender. -/
theorem collective_iff {d : Dvandva} {k : Nat} (hk : d.Fits k)
    {c : Case} {w : String} (hw : w ∈ d.words c) :
    w ∈ Paradigm.forms d.base .neuter c .sg ↔ ¬byCount d.base c k w := by
  have hne : d.counted.number ≠ .sg := by
    by_cases h : d.quantity = .oneEach <;> simp [counted, h]
  constructor
  · intro hs
    rw [visible_count_iff hs k, count_column hk]
    exact fun h => hne (Option.some.inj h)
  · intro hm
    rcases (word_iff d c w).mp hw with h | h
    · exact h.2
    · exact False.elim (hm ((visible_count_iff h.2 k).mpr (count_column hk)))

def groupNumber : B027.Number → Number
  | .singular => .sg | .dual => .du | .plural => .pl

-- coverage: 2.4.2 | limbs_agree | The single group of body parts gives the full neuter singular paradigm in every case.
-- connects: Panini.Batch.B027 | Panini.Batch.B028 | limbs_agree | Counting one hand-foot group and classifying a body-part dvandva induce identical inflected alternatives.
theorem limbs_agree (ctx : B027.Context) (c : Case) :
    ((B027.agreement ctx (B027.pair "pāṇi" "pāda") 2).map fun n =>
      Paradigm.forms limbs.base .neuter c (groupNumber n)) =
      some (limbs.words c) := by
  change some (Paradigm.forms limbs.base .neuter c .sg) =
    some (Paradigm.forms limbs.base .neuter c .sg ++ [])
  rw [List.append_nil]

theorem forest_and_food :
    (trees false).words .nom = ["plakṣanyagrodhau"] ∧
    (trees true).words .nom = ["plakṣanyagrodham", "plakṣanyagrodhāḥ"] ∧
    foods.words .nom = ["dadhighṛtam", "dadhighṛte"] ∧
    foods.words .abl = ["dadhighṛtāt", "dadhighṛtād", "dadhighṛtābhyām"] := by
  decide +kernel

theorem body_parts :
    limbs.words .nom = ["pāṇipādam"] ∧
    (teeth false).words .nom = ["dantoṣṭhāḥ"] ∧
    (teeth true).words .nom = ["dantoṣṭham", "dantoṣṭhāḥ"] ∧
    (teeth true).words .acc = ["dantoṣṭham", "dantoṣṭhān"] := by
  decide +kernel

-- connects: Panini.Batch.B029 | Panini.Grammar.Paradigm | horse_forms | The exceptional first-member gender determines the dual and plural accusatives, with the collective alternative preserved.
theorem horse_forms :
    (horseMare false).words .acc = ["aśvavaḍavam", "aśvavaḍavau"] ∧
    (horseMare true).words .acc = ["aśvavaḍavam", "aśvavaḍavān"] ∧
    (horseMare true).words .instr = ["aśvavaḍavena", "aśvavaḍavaiḥ"] ∧
    "aśvavaḍavāni" ∉ (horseMare true).words .acc := by
  decide +kernel

end Dvandva
end Panini.Derivation.Agreement
