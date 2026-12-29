import Panini.Batch.B195
import Panini.Batch.B196
import Panini.Batch.B197
import Panini.Batch.B199
import Panini.Grammar.Visarga

/-!
# Ṣatva and its consequences in selected analysed joins

We follow the Kāśikāvṛtti on
[8.3.80–85, 89–100](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/)
and [8.4.1–2, 41](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/).
The two prescriptions for names in se- are numbered 8.3.99–100 in
the pinned text. This Kāśikā edition prints them under 8.3.98.

Inputs are precomposed IAST, with the left member in its analysed
pre-sandhi form, including retained genitives and final g. The first
six bases below presuppose compounds. From 8.3.89 on, the caller
supplies a relevant lexical construction, which can include a prefix.
The independent-word control lies outside these constructions. Use
ordinary, non-Vedic readings without other licenses or prohibitions.

Output shows the right member only. Left sandhi, inflection and other
potential sites are outside this query. A proper-name reading and the
special lexical senses are supplied by the caller. Lists of gaṇa
members and asterisms use B196's samples. A lexical key identifies a
particular base. The overlap result compares the conditions on a
hypothetical naming use and makes no claim that every combination is
attested as a proper name.
-/

namespace Panini.Derivation.Satva

open Panini.Batch

inductive Se where
  | sena | seni | sevana | secana
  deriving DecidableEq, Repr

/-- Exactly the sounds before the selected n, excluding initial s/ṣ.
Here the interveners are all spelled alike in IAST and SLP1. -/
def Se.gap : Se → List Char
  | .sena | .seni => ['e']
  | .sevana => ['e','v','a']
  | .secana => ['e','c','a']

def Se.finalVowel : Se → Char
  | .seni => 'ī'
  | _ => 'a'

def Se.spell (x : Se) (retro nasal : Bool) : String :=
  String.mk ((if retro then 'ṣ' else 's') :: x.gap ++
    [if nasal then 'ṇ' else 'n', x.finalVowel])

inductive Base where
  | sanga | sthana | stut | stoma | soma | svasr
  | sna | snatam | sthala | stha | stara | staara | sthira | se (x : Se)
  deriving DecidableEq, Repr

def Base.text : Base → String
  | .sanga => "saṅga"
  | .sthana => "sthāna"
  | .stut => "stut"
  | .stoma => "stoma"
  | .soma => "soma"
  | .svasr => "svasṛ"
  | .sna => "snā"
  | .snatam => "snātam"
  | .sthala => "sthala"
  | .stha => "stha"
  | .stara => "stara"
  | .staara => "stāra"
  | .sthira => "sthira"
  | .se x => x.spell false false

inductive Reading where
  | ordinary | proficiency | sutra | lineage | leader | tree | seat | metre | proper
  deriving DecidableEq, Repr

def Reading.early : Reading → B195.Sense
  | .proficiency => .proficiency
  | .sutra => .sutra
  | .lineage => .lineage
  | .leader => .goesFirst
  | _ => .ordinary

def Reading.late : Reading → B196.Sense
  | .tree => .tree
  | .seat => .seat
  | .metre => .metre
  | .proper => .proper
  | _ => .ordinary

def fromMode : B195.Mode → B196.Choice
  | .keep => .dental
  | .required => .retroflex
  | .optional => .both

/-- For sthala and stha both groups must be checked. -/
def earlier (l : String) (r : Base) (u : Reading) : B195.Mode :=
  match r with
  | .sanga | .sthana | .stut | .stoma | .soma | .svasr => B195.compoundMode l r.text
  | .sna | .snatam | .sthala | .stha => B195.specialMode [l] r.text u.early
  | _ => .keep

def later (l : String) (r : Base) (u : Reading) : B196.Choice :=
  match r with
  | .sthala | .stha | .stara | .staara | .sthira | .se _ =>
    if B196.lexical l r.text u.late then .retroflex else B196.naming l r.text u.late
  | _ => .dental

def choice (l : String) (r : Base) (u : Reading) : B196.Choice :=
  if earlier l r u = .keep then later l r u else fromMode (earlier l r u)

/-- The initial consonant chosen by ṣatva and the adjacent dental
are input to the internal contact rule. The rank records the
aspiration of th, counted as one sound. -/
def cluster (b : Bool) (k : B199.Rank) : String :=
  let pair := B199.contact .internal (if b then .retroflex else .dental) .sib
    .dental (.stop k)
  Grammar.Visarga.iast pair.1 ++ Grammar.Visarga.iast pair.2

/-- Display the local contact only. This also gives the exact intermediate
spelling to compare with the two earlier batches. -/
def localForm (r : Base) (b : Bool) : String :=
  match r with
  | .sanga => (if b then "ṣ" else "s") ++ "aṅga"
  | .sthana => cluster b .second ++ "āna"
  | .stut => cluster b .first ++ "ut"
  | .stoma => cluster b .first ++ "oma"
  | .soma => (if b then "ṣ" else "s") ++ "oma"
  | .svasr => (if b then "ṣ" else "s") ++ "vasṛ"
  | .sna => cluster b .nasal ++ "ā"
  | .snatam => cluster b .nasal ++ "ātam"
  | .sthala => cluster b .second ++ "ala"
  | .stha => cluster b .second ++ "a"
  | .stara => cluster b .first ++ "ara"
  | .staara => cluster b .first ++ "āra"
  | .sthira => cluster b .second ++ "ira"
  | .se x => x.spell b false

/-- The n in the se- stems is a separate site **inside** the right
member. No crossing of a compound boundary is needed for its trigger.
The preceding dental s itself blocks any earlier trigger. -/
def nasal (x : Se) (b : Bool) : Bool :=
  B197.inPada ((if b then 'z' else 's') :: x.gap) == 'R'

def realize (r : Base) (b : Bool) : String :=
  match r with
  | .se x => x.spell b (nasal x b)
  | _ => localForm r b

def forms (l : String) (r : Base) (u : Reading) (joined : Bool := true) : List String :=
  let policy := if joined then choice l r u else B196.Choice.dental
  (B196.alternatives policy).map (realize r)


/-! ## Interaction between the two groups -/

-- coverage: 8.3.91 | sthala | Lineage licenses kapi-sthala independently of the four ordinary lexical joins.
-- coverage: 8.3.96 | sthala | The four ordinary first members and the lineage-only kapi are disjoint.
-- connects: Panini.Batch.B195 | Panini.Batch.B196 | sthala | The two independent tests on the same sthala input cannot both apply.
theorem sthala (l : String) (u : Reading) :
    earlier l .sthala u =
      (if l = "kapi" ∧ u = .lineage then .required else .keep) ∧
    later l .sthala u =
      (if l ∈ ["vi", "ku", "śami", "pari"] then .retroflex else .dental) := by
  have hu : u.early = .lineage ↔ u = .lineage := by cases u <;> decide
  simp [earlier, later, B195.specialMode, Base.text, B196.lexical, B196.listedJoin,
    B196.naming, show B196.begins "sthala" "se" = false by decide, hu]

-- coverage: 8.3.92 | stha | Pra-stha requires the leading sense, outside the ordinary stha list.
-- coverage: 8.3.97 | stha | The sampled stha list is independent of the special pra-stha construction.
-- connects: Panini.Batch.B195 | Panini.Batch.B196 | stha | Semantic and lexical grounds for stha compared on every left string.
theorem stha (l : String) (u : Reading) :
    earlier l .stha u =
      (if l = "pra" ∧ u = .leader then .required else .keep) ∧
    later l .stha u =
      (if l ∈ B196.sthaLeft then .retroflex else .dental) := by
  have hu : u.early = .goesFirst ↔ u = .leader := by cases u <;> decide
  simp [earlier, later, B195.specialMode, Base.text, B196.lexical, B196.listedJoin,
    B196.naming, show B196.begins "stha" "se" = false by decide, hu]

theorem disjoint (l : String) (r : Base) (u : Reading) :
    earlier l r u = .keep ∨ later l r u = .dental := by
  cases r
  case sthala =>
    rw [(sthala l u).1, (sthala l u).2]
    split
    · rename_i h
      rw [h.1]
      exact Or.inr rfl
    · exact Or.inl rfl
  case stha =>
    rw [(stha l u).1, (stha l u).2]
    split
    · rename_i h
      rw [h.1]
      exact Or.inr rfl
    · exact Or.inl rfl
  all_goals first | exact Or.inl rfl | exact Or.inr rfl

theorem order_independent (l : String) (r : Base) (u : Reading) :
    choice l r u =
      if later l r u = .dental then fromMode (earlier l r u) else later l r u := by
  rcases disjoint l r u with e | e
  · simp [choice, e]
    split <;> simp_all [fromMode]
  · simp [choice, e]
    intro h
    rw [h]
    rfl

/-! ## The phonological consequences -/

-- coverage: 8.4.41 | contact_early | Both t ranks and n in the inventory agree with the sibilant under B199 contact.
-- connects: Panini.Batch.B195 | Panini.Batch.B199 | contact_early | The actual contact computation reconstructs B195's local spelling on every base and mode.
theorem contact_early (r : Base) (m : B195.Mode) :
    (B196.alternatives (fromMode m)).map (localForm r) = B195.sForms m r.text := by
  cases r <;> cases m <;> first | rfl | (rename_i x; cases x <;> rfl)

-- connects: Panini.Batch.B196 | Panini.Batch.B199 | contact_late | The two displays agree off the sn cluster, whose n B196 does not change.
theorem contact_late (r : Base) (m : B196.Choice) (l : String)
    (hn : r ≠ .sna) (ht : r ≠ .snatam) :
    ((B196.alternatives m).map (localForm r)).map (l ++ ·) =
      B196.initial m l r.text := by
  cases r <;> first | contradiction | (cases m <;> rfl) | (rename_i x; cases x <;> cases m <;> rfl)

theorem dental_form (r : Base) : realize r false = r.text := by
  cases r <;> first | rfl | (rename_i x; cases x <;> rfl)

theorem different (r : Base) : realize r true ≠ r.text := by
  cases r <;> first | decide | (rename_i x; cases x <;> decide)

theorem free_words (l : String) (r : Base) (u : Reading) :
    forms l r u false = [r.text] := by
  exact congrArg (fun w => [w]) (dental_form r)

theorem forms_exact (l : String) (r : Base) (u : Reading) (w : String) :
    w ∈ forms l r u ↔
    (w = r.text ∧ choice l r u ≠ .retroflex) ∨
    (w = realize r true ∧ choice l r u ≠ .dental) := by
  unfold forms
  cases choice l r u <;> simp [B196.alternatives, dental_form]

theorem two_forms (l : String) (r : Base) (u : Reading) :
    (forms l r u).Nodup ∧ ((forms l r u).length = 2 ↔ choice l r u = .both) := by
  unfold forms
  cases choice l r u <;> simp [B196.alternatives, dental_form, Ne.symm (different r)]



/-! ## The se- group and the proper-name overlap -/

abbrev listed (l : String) (x : Se) : Prop :=
  (l = "nau" ∧ x = .secana) ∨ (l = "dundubhi" ∧ x = .sevana)

abbrev eligible (l : String) (u : Reading) : Prop :=
  u = .proper ∧ B196.trigger l = true ∧ B196.endsIn l 'g' = false

def stars := ["rohiṇī", "bharaṇī", "śatabhiṣag"]

theorem listed_iff (l : String) (x : Se) (u : Reading) :
    B196.lexical l (Base.se x).text u.late = true ↔ listed l x := by
  cases x <;> simp [B196.lexical, B196.listedJoin, Base.text, Se.spell, Se.gap,
    Se.finalVowel, listed]

theorem begins_se (x : Se) : B196.begins (Base.se x).text "se" = true := by
  cases x <;> decide

-- coverage: 8.3.99 | name_test | Four se-initial bases use the proper-name, trigger and final-g tests.
-- coverage: 8.3.100 | name_test | The optional branch retains the same conditions on the three supplied asterism names.
theorem name_test (l : String) (x : Se) (u : Reading) :
    B196.naming l (Base.se x).text u.late =
      if eligible l u then (if l ∈ stars then .both else .retroflex) else .dental := by
  have hu : (u.late == .proper) = true ↔ u = .proper := by cases u <;> decide
  simp [B196.naming, begins_se, eligible, hu, stars, and_assoc]

theorem se_choice (l : String) (x : Se) (u : Reading) :
    choice l (.se x) u =
      if listed l x then .retroflex
      else if eligible l u then (if l ∈ stars then .both else .retroflex)
      else .dental := by
  simp only [choice, earlier, later, ↓reduceIte, listed_iff, name_test]

-- coverage: 8.3.98 | name_overlap | On the two se- entries the lexical and naming tests coincide in proper use and agree on required ṣ.
theorem name_overlap (l : String) (x : Se) (u : Reading) :
    (B196.lexical l (Base.se x).text u.late = true ∧
      B196.naming l (Base.se x).text u.late ≠ .dental) ↔
      (listed l x ∧ u = .proper ∧ choice l (.se x) u = .retroflex) := by
  rw [listed_iff, name_test, se_choice]
  by_cases h : listed l x
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases u <;> decide
  · simp [h]

-- coverage: 8.4.1 | nasal_exact | A dental initial blocks earlier triggers while the new ṣ is a trigger within the right member.
-- coverage: 8.4.2 | nasal_exact | Across e and eva a new ṣ licenses ṇ, across eca the c blocks it, for any preceding sounds.
theorem nasal_exact (x : Se) (b : Bool) (left : List Char) :
    B197.inPada (left ++ (if b then 'z' else 's') :: x.gap) =
      (if b = true ∧ x ≠ .secana then 'R' else 'n') ∧
    nasal x b = (b && decide (x ≠ .secana)) := by
  cases x <;> cases b <;> refine ⟨?_, rfl⟩ <;>
    simp [B197.inPada, Se.gap, B197.scan, B197.trigger, B197.transparent, B197.vowel]



theorem se_injective (x : Se) (a b c d : Bool) :
    x.spell a b = x.spell c d ↔ a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> decide

-- connects: Panini.Batch.B196 | Panini.Batch.B197 | coupled | A naming alternative supplies both an onset and its downstream nasal value, excluding spurious mixed spellings.
theorem coupled (l : String) (x : Se) (u : Reading) (b n : Bool) :
    x.spell b n ∈ forms l (.se x) u ↔
      b ∈ B196.alternatives (choice l (.se x) u) ∧
      n = (b && decide (x ≠ .secana)) := by
  simp only [forms, ↓reduceIte, List.mem_map, realize, se_injective]
  constructor
  · rintro ⟨_, h, rfl, rfl⟩
    exact ⟨h, (nasal_exact x _ []).2⟩
  · rintro ⟨h, rfl⟩
    exact ⟨b, h, rfl, (nasal_exact x _ []).2⟩

/-- Erasing just the dependent retroflexion of n recovers the earlier
module's list, including its order and its final-g exclusion. -/
theorem intermediate (l : String) (x : Se) (u : Reading) :
    ((B196.alternatives (choice l (.se x) u)).map
      (localForm (.se x))).map (l ++ ·) = B196.compound l (Base.se x).text u.late := by
  rw [contact_late _ _ _ (by simp) (by simp)]
  rfl

theorem obligatory_overlap (l : String) (x : Se) (u : Reading)
    (h : listed l x) :
    B196.naming l (Base.se x).text u.late =
      (if u = .proper then .retroflex else .dental) ∧
    forms l (.se x) u = [x.spell true (decide (x ≠ .secana))] := by
  rw [name_test, forms, se_choice]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases u <;> exact ⟨rfl, rfl⟩

/-! ## Exact distribution of alternatives -/

def genitives := ["mātur", "mātuḥ", "mātus", "pitur", "pituḥ", "pitus"]

-- coverage: 8.3.85 | earlier_optional | Retaining the genitive in the kinship compound is the only early optional case on this inventory.
theorem earlier_optional (l : String) (r : Base) (u : Reading) :
    earlier l r u = .optional ↔ r = .svasr ∧ l ∈ genitives := by
  cases r
  case svasr =>
    by_cases h : l ∈ genitives
    · have hh := h
      simp only [genitives, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact iff_of_true rfl ⟨rfl, hh⟩
    · simp [genitives] at h
      simp [earlier, B195.compoundMode, Base.text, genitives, h]
      split <;> simp
  all_goals simp [earlier, B195.compoundMode, B195.specialMode, Base.text]
  all_goals split <;> simp

theorem se_optional (l : String) (x : Se) (u : Reading) :
    choice l (.se x) u = .both ↔ u = .proper ∧ l ∈ ["rohiṇī", "bharaṇī"] := by
  rw [se_choice]
  by_cases h : l ∈ stars
  · simp only [stars, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [eligible, listed, stars] <;>
      cases u <;> decide
  · have hl : l ∉ ["rohiṇī", "bharaṇī"] := by
      simp [stars] at h
      simp [h]
    rw [if_neg h]
    simp only [hl, and_false, iff_false]
    repeat' split
    all_goals decide

theorem choice_both (l : String) (r : Base) (u : Reading) :
    choice l r u = .both ↔ earlier l r u = .optional ∨ later l r u = .both := by
  rcases disjoint l r u with h | h
  · simp [choice, h]
  · unfold choice
    rw [h]
    cases earlier l r u <;> decide

-- connects: Panini.Batch.B195 | Panini.Batch.B196 | optional_iff | A retained kinship genitive and two asterism names exhaust optionality in the inventory.
theorem optional_iff (l : String) (r : Base) (u : Reading) :
    (forms l r u).length = 2 ↔
      (r = .svasr ∧ l ∈ genitives) ∨
      ((∃ x, r = .se x) ∧ u = .proper ∧ l ∈ ["rohiṇī", "bharaṇī"]) := by
  rw [(two_forms l r u).2]
  cases r
  case se x => simp [se_optional]
  all_goals
    rw [choice_both, earlier_optional]
    simp [later, B196.naming, Base.text,
      show B196.begins "sthala" "se" = false by decide,
      show B196.begins "stha" "se" = false by decide,
      show B196.begins "stara" "se" = false by decide,
      show B196.begins "stāra" "se" = false by decide,
      show B196.begins "sthira" "se" = false by decide]
  all_goals split <;> simp



/-! ## Required ṣ versus unchanged s -/

/-- Lexical criteria before applying any phonological effects. -/
def required (l : String) (u : Reading) : Base → Prop
  | .sanga => l = "aṅguli"
  | .sthana => l = "bhīru"
  | .stut => l = "agni"
  | .stoma => l ∈ ["agni", "jyotis", "āyus"]
  | .soma => l = "agnī"
  | .svasr => l ∈ ["mātṛ", "pitṛ"]
  | .sna => (l = "ni" ∨ l = "nadī") ∧ u = .proficiency
  | .snatam => l = "prati" ∧ u = .sutra
  | .sthala => (l = "kapi" ∧ u = .lineage) ∨ l ∈ ["vi", "ku", "śami", "pari"]
  | .stha => (l = "pra" ∧ u = .leader) ∨ l ∈ B196.sthaLeft
  | .stara => l = "vi" ∧ (u = .tree ∨ u = .seat)
  | .staara => l = "vi" ∧ u = .metre
  | .sthira => l = "gavi" ∨ l = "yudhi"
  | .se x => listed l x ∨ (eligible l u ∧ l ∉ stars)

theorem required_union (l : String) (r : Base) (u : Reading) :
    choice l r u = .retroflex ↔ earlier l r u = .required ∨ later l r u = .retroflex := by
  rcases disjoint l r u with h | h
  · simp [choice, h]
  · unfold choice
    rw [h]
    cases earlier l r u <;> decide

-- coverage: 8.3.80 | required_iff | Aṅguli is the sole first member forcing ṣ on saṅga in this compound inventory.
-- coverage: 8.3.81 | required_iff | Bhīru forces ṣ on sthāna, separate from the sthala and stha lists.
-- coverage: 8.3.82 | required_iff | Distinguish short agni with stut and stoma from long agnī with soma.
-- coverage: 8.3.83 | required_iff | Jyotis and āyus extend the stoma condition but not the stut condition.
-- coverage: 8.3.84 | required_iff | Bare mātṛ and pitṛ force ṣ on svasṛ, contrasting with retained genitives.
-- coverage: 8.3.89 | required_iff | Ni or nadī with snā requires the proficiency reading.
-- coverage: 8.3.90 | required_iff | Prati-snātam takes ṣ in the supplied sūtra sense alone.
-- coverage: 8.3.93 | required_iff | Tree and seat force ṣ with vi plus short stara.
-- coverage: 8.3.94 | required_iff | The metre reading forces ṣ with vi plus long stāra.
-- coverage: 8.3.95 | required_iff | Retained gavi and yudhi force ṣ on sthira among the represented joins.
-- connects: Panini.Batch.B195 | Panini.Batch.B196 | required_iff | Exact lexical criterion for the single retroflex output across the full joint inventory.
theorem required_iff (l : String) (r : Base) (u : Reading) :
    choice l r u = .retroflex ↔ required l u r := by
  cases r
  case se x =>
    rw [se_choice]
    simp only [required]
    repeat' split
    all_goals simp_all [eligible]
  case sthala =>
    rw [required_union, (sthala l u).1, (sthala l u).2]
    simp [required, Decidable.or_iff_not_imp_left]
  case stha =>
    rw [required_union, (stha l u).1, (stha l u).2]
    simp [required]
  all_goals
    rw [required_union]
    simp [required, earlier, B195.compoundMode, B195.specialMode, Base.text,
      later, B196.lexical, B196.listedJoin, B196.naming, Decidable.or_iff_not_imp_left,
      show u.early = .proficiency ↔ u = .proficiency by cases u <;> decide,
      show u.early = .sutra ↔ u = .sutra by cases u <;> decide,
      show (u.late == .tree) = true ↔ u = .tree by cases u <;> decide,
      show (u.late == .seat) = true ↔ u = .seat by cases u <;> decide,
      show (u.late == .metre) = true ↔ u = .metre by cases u <;> decide,
      show B196.begins "stara" "se" = false by decide,
      show B196.begins "stāra" "se" = false by decide,
      show B196.begins "sthira" "se" = false by decide]
  all_goals split <;> simp_all
  all_goals split <;> simp_all

theorem forced_output (l : String) (r : Base) (u : Reading) :
    forms l r u = [realize r true] ↔ required l u r := by
  rw [← required_iff]
  unfold forms
  cases choice l r u <;> simp [B196.alternatives, dental_form, Ne.symm (different r)]



theorem unchanged_iff (l : String) (r : Base) (u : Reading) :
    forms l r u = [r.text] ↔ ¬required l u r ∧
      ¬((r = .svasr ∧ l ∈ genitives) ∨
        ((∃ x, r = .se x) ∧ u = .proper ∧ l ∈ ["rohiṇī", "bharaṇī"])) := by
  rw [← required_iff, ← optional_iff, (two_forms l r u).2]
  unfold forms
  cases choice l r u <;> simp [B196.alternatives, dental_form, different r]

theorem final_g (l : String) (x : Se) (u : Reading) (h : B196.endsIn l 'g' = true) :
    forms l (.se x) u = [x.spell false false] := by
  have no : ¬listed l x := by
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact absurd h (by decide)
  rw [forms, se_choice, if_neg no, if_neg (show ¬eligible l u by simp [eligible, h])]
  exact congrArg (fun w => [w]) (dental_form (.se x))

/-- All outputs of the early compound analysis are preserved. Here the
right member contains no site requiring the second, distant operation. -/
theorem compounds (l : String) (r : Base) (u : Reading) (joined : Bool)
    (h : r ∈ [.sanga, .sthana, .stut, .stoma, .soma, .svasr]) :
    forms l r u joined = B195.nominal joined l r.text := by
  cases joined with
  | false => rw [free_words, B195.freePhrase]
  | true =>
    have eq : choice l r u = fromMode (B195.compoundMode l r.text) := by
      have prior : earlier l r u = B195.compoundMode l r.text := by
        cases r <;> first | rfl | simp at h
      have next : later l r u = .dental := by
        cases r <;> first | rfl | simp at h
      rw [order_independent, next, prior]
      rfl
    have hl : realize r = localForm r := by
      cases r <;> first | rfl | simp at h
    rw [forms, eq, hl]
    exact contact_early r _

/-! ## Positive and negative controls -/

theorem lexical_controls :
    forms "kapi" .sthala .ordinary = ["sthala"] ∧
    forms "kapi" .sthala .lineage = ["ṣṭhala"] ∧
    forms "śami" .sthala .ordinary = ["ṣṭhala"] ∧
    forms "śamī" .sthala .ordinary = ["sthala"] ∧
    forms "agni" .stha .ordinary = ["ṣṭha"] ∧
    forms "agni" .sthana .ordinary = ["sthāna"] ∧
    forms "bhīru" .sthana .ordinary = ["ṣṭhāna"] ∧
    forms "vi" .staara .tree = ["stāra"] ∧
    forms "vi" .staara .metre = ["ṣṭāra"] ∧
    forms "ni" .sna .proficiency = ["ṣṇā"] ∧
    forms "ni" .sna .ordinary = ["snā"] ∧
    forms "prati" .snatam .sutra = ["ṣṇātam"] ∧
    forms "mātuḥ" .svasr .ordinary = ["svasṛ", "ṣvasṛ"] ∧
    forms "mātuḥ" .svasr .ordinary false = ["svasṛ"] := by
  repeat' apply And.intro
  all_goals rfl

theorem nasal_controls :
    forms "hari" (.se .sena) .proper = ["ṣeṇa"] ∧
    forms "jānu" (.se .seni) .proper = ["ṣeṇī"] ∧
    forms "rohiṇī" (.se .sena) .proper = ["sena", "ṣeṇa"] ∧
    "ṣena" ∉ forms "rohiṇī" (.se .sena) .proper ∧
    "seṇa" ∉ forms "rohiṇī" (.se .sena) .proper ∧
    forms "bharaṇī" (.se .sena) .ordinary = ["sena"] ∧
    forms "śatabhiṣag" (.se .sena) .proper = ["sena"] ∧
    forms "sarva" (.se .sena) .proper = ["sena"] ∧
    forms "dundubhi" (.se .sevana) .ordinary = ["ṣevaṇa"] ∧
    forms "nau" (.se .secana) .ordinary = ["ṣecana"] := by
  repeat' apply And.intro
  all_goals first | rfl | decide


end Panini.Derivation.Satva
