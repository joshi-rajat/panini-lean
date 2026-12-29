import Std

/-!
# Compound formation in Aṣṭādhyāyī 2.1.10–29

The inputs are analysed, mutually compatible constituents (2.1.1, 2.1.4).
Each function tests one family of constructions. An empty list rules out
that analysis only. A phrase alternative preserves the intended reading.
Constituent order in a compound is implicit except in the bank example.
We do not derive case endings, sandhi, accent or the complete gaṇapāṭha.

Readings follow Jayāditya and Vāmana, Kāśikāvṛtti, ad 2.1.10–29,
https://www.textgridrep.org/browse/49kdr.0?mode=xml
https://www.wilbourhall.org/pdfs/kashika.pdf#page=49
and Jinendrabuddhi, Nyāsa, ad loc.,
https://sa.wikisource.org/wiki/काशिकाविवरणपञ्जिका/द्वितीयोऽध्यायः/प्रथमः_पादः
The numbering is that of the pinned sūtrapāṭha, rows 361–380.
-/

namespace Panini.Batch.B019

inductive CaseTag where
  | acc | instr | abl | gen | other
  deriving DecidableEq, Repr

inductive Kind where
  | avyayibhava | tatpurusa | dvigu
  deriving DecidableEq, Repr

inductive Form where
  | joined (k : Kind)
  | phrase
  deriving DecidableEq, Repr

open Form Kind

/-- Under 2.1.11, the Kāśikā excludes the phrase alternative for the special
name in 2.1.21 and the particular reproach in 2.1.26. -/
inductive Use where
  | ordinary | properName | reproach
  deriving DecidableEq, Repr

def options (k : Kind) (ok : Bool) (u : Use := .ordinary) : List Form :=
  if ok then
    match u with
    | .ordinary => [joined k, phrase]
    | .properName | .reproach => [joined k]
  else []

-- coverage: 2.1.11 | optional_iff | Free phrase alternant for ordinary productive compounds with two meaning-specific exceptions.
theorem optional_iff (k : Kind) (ok : Bool) (u : Use) :
    phrase ∈ options k ok u ↔ joined k ∈ options k ok u ∧ u = .ordinary := by
  cases ok <;> cases u <;> simp [options]

theorem joined_iff (k j : Kind) (ok : Bool) (u : Use) :
    joined j ∈ options k ok u ↔ j = k ∧ ok = true := by
  cases ok <;> cases u <;> simp [options]

/-! ### The five-stick game, before the optionality heading

For 2.1.10 a bit marks a departure from the preceding uniform winning
orientation. Reversing all five also wins. We only test the compound.
See also Laghu Siddhāntakaumudī 374 at https://akshara.ru/sutraani/2/1/10.
-/

inductive Particle where
  | apa | pari | bahis | ancFinal | ang | abhi | prati | anu | other
  deriving DecidableEq, Repr

inductive GamingTerm where
  | aksa | salaka | numeral (n : Nat) | other
  deriving DecidableEq, Repr

def GamingTerm.count : GamingTerm → Nat
  | .aksa | .salaka => 1
  | .numeral n => n
  | .other => 0

def game (w : GamingTerm) (c : CaseTag) (p : Particle) (cast : List Bool) : List Form :=
  let n := cast.count true
  if c = .instr ∧ p = .pari ∧ cast.length = 5 ∧ 0 < n ∧ n < 5 ∧ w.count = n
  then [joined avyayibhava] else []

-- coverage: 2.1.10 | gaming_iff | In the five-stick game an instrumental term with pari counts one to four sticks differing from a prior win.
theorem gaming_iff (w : GamingTerm) (c : CaseTag) (p : Particle) (cast : List Bool) :
    joined avyayibhava ∈ game w c p cast ↔
    c = .instr ∧ p = .pari ∧ cast.length = 5 ∧ 0 < w.count ∧
      w.count < 5 ∧ w.count = cast.count true := by
  unfold game
  dsimp only
  split
  · rename_i h
    obtain ⟨hc, hp, hl, hpos, hlt, he⟩ := h
    simp [hc, hp, hl, he, hpos, hlt]
  · rename_i h
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨hc, hp, hl, hpos, hlt, he⟩
    exact h ⟨hc, hp, hl, he ▸ hpos, he ▸ hlt, he⟩

theorem uniform_cast_wins (w : GamingTerm) (b : Bool) :
    game w .instr .pari (List.replicate 5 b) = [] := by
  cases b <;> simp [game]

theorem one_miss :
    game .aksa .instr .pari [true,false,false,false,false] =
      game .salaka .instr .pari [true,false,false,false,false] ∧
    game .aksa .instr .pari [true,false,false,false,false] = [joined avyayibhava] ∧
    game (.numeral 2) .instr .pari [true,false,false,false,false] = [] := by decide

/-! ### Spatial particles

The particles in 2.1.12 are already in the relevant lexical senses,
including exclusion for apa and pari. The boundary parameter concerns āṅ.
In 2.1.14–16 case assignment is external. A landmark is the reference
object, such as the river in the description of the length of a city.
See https://avg-sanskrit.org/sutras/2-1-12.html and Nyāsa 2.1.14–16.
-/

inductive Boundary where
  | exclusive | inclusive | neither
  deriving DecidableEq, Repr

def ablation (p : Particle) (c : CaseTag) (b : Boundary) : List Form :=
  let eligible := match p with
    | .apa | .pari | .bahis | .ancFinal => true
    | .ang => b != .neither
    | _ => false
  options avyayibhava (eligible && c == .abl)

-- coverage: 2.1.12 | ablative_iff | Ablative partner and four eligible particle classes in the non-āṅ branch.
theorem ablative_iff (p : Particle) (c : CaseTag) (b : Boundary) (h : p ≠ .ang) :
    joined avyayibhava ∈ ablation p c b ↔
    c = .abl ∧ p ∈ [Particle.apa, .pari, .bahis, .ancFinal] := by
  cases p <;> simp_all [ablation, joined_iff]

-- coverage: 2.1.13 | boundary_iff | Āṅ retains ablative and requires an inclusive or exclusive limit.
theorem boundary_iff (c : CaseTag) (b : Boundary) :
    ablation .ang c b = [joined avyayibhava, phrase] ↔
      c = .abl ∧ (b = .exclusive ∨ b = .inclusive) := by
  cases b <;> cases c <;> decide

inductive Relation where
  | facing | near | along | other
  deriving DecidableEq, Repr

def oriented (p : Particle) (r : Relation) (landmark : Bool) : List Form :=
  let fits := match p with
    | .abhi | .prati => r == .facing
    | .anu => r == .near || r == .along
    | _ => false
  options avyayibhava (landmark && fits)

-- coverage: 2.1.14 | facing_iff | Facing a landmark selects abhi or prati in the three spatial readings.
theorem facing_iff (p : Particle) (m : Bool) :
    joined avyayibhava ∈ oriented p .facing m ↔
      m = true ∧ (p = .abhi ∨ p = .prati) := by
  cases p <;> simp [oriented, joined_iff]

-- coverage: 2.1.15 | proximity_iff | Proximity to a landmark selects anu among the represented spatial particles.
theorem proximity_iff (p : Particle) (m : Bool) :
    oriented p .near m = [joined avyayibhava, phrase] ↔ p = .anu ∧ m = true := by
  cases p <;> cases m <;> decide

-- coverage: 2.1.16 | anu_iff | Extent along a landmark also licenses anu without a proximity requirement.
theorem anu_iff (r : Relation) (m : Bool) :
    oriented .anu r m = [joined avyayibhava, phrase] ↔
      m = true ∧ (r = .near ∨ r = .along) := by
  cases r <;> cases m <;> decide

theorem no_bare_mark (p : Particle) : oriented p .other true = [] := by
  cases p <;> decide

/-! ### Whole expressions and the two compound orders

2.1.17 is designation of whole attested expressions. The list is a sample of
time words. Each input token is a proposed immediate constituent.
2.1.18 has the extra vā which restores a genitive tatpuruṣa alongside
the avyayībhāva and the free phrase (Kāśikā and Nyāsa ad 2.1.18).
The two compound outputs give ordered bases before further morphology.
-/

def timeWords := ["तिष्ठद्गु", "आयतीगवम्", "खलेयवम्", "खलेबुसम्"]

def timeExpression : List String → List Form
  | [s] => if s ∈ timeWords then [joined avyayibhava] else []
  | _ => []

-- coverage: 2.1.17 | fixed_iff | Four attested time names as single units with no further immediate constituent.
theorem fixed_iff (xs : List String) :
    joined avyayibhava ∈ timeExpression xs ↔ ∃ s ∈ timeWords, xs = [s] := by
  match xs with
  | [] => simp [timeExpression]
  | [s] => by_cases h : s ∈ timeWords <;> simp [timeExpression, h]
  | _ :: _ :: _ => simp [timeExpression]

theorem no_expansion (w : String) :
    timeExpression ["तिष्ठद्गु"] = [joined avyayibhava] ∧
    timeExpression [w, "तिष्ठद्गु"] = [] := by
  exact ⟨by decide, rfl⟩

inductive Site where
  | bank | middle
  deriving DecidableEq, Repr

def Site.base : Site → String
  | .bank => "पार"
  | .middle => "मध्य"

def Site.eForm : Site → String
  | .bank => "पारे"
  | .middle => "मध्ये"

def siteForms (s : Site) (n : String) (c : CaseTag) : List (Form × List String) :=
  if c = .gen then
    [(joined avyayibhava, [s.eForm, n]), (joined tatpurusa, [n, s.base]),
     (phrase, [s.base, n])]
  else []

-- coverage: 2.1.18 | site_alternants | Genitive partner permits the e-form first, the reverse genitive compound, and a phrase.
theorem site_alternants (s : Site) (n : String) (c : CaseTag) :
    ((joined avyayibhava, [s.eForm, n]) ∈ siteForms s n c ∧
     (joined tatpurusa, [n, s.base]) ∈ siteForms s n c ∧
     (phrase, [s.base, n]) ∈ siteForms s n c) ↔ c = .gen := by
  cases c <;> simp [siteForms]

theorem no_reversed_avyaya (s : Site) (n : String) :
    (joined avyayibhava, [n, s.base]) ∉ siteForms s n .gen := by
  have h : s.eForm ≠ s.base := by cases s <;> decide
  simp [siteForms]
  exact fun h₁ h₂ => h (h₁.symm.trans h₂.symm)

/-! ### Lineages, river collectives, names and dvigu

The numeral flag describes the first constituent. The second denotes
a teacher, descendant, river, cattle (go) or something outside this sample.
For 2.1.19 succession can be by study or birth. In 2.1.20 we restrict
the numeral rule to aggregates as in the Kāśikā. In 2.1.21 the river
condition persists but the numeral condition drops out.

For comparison with 2.1.20 the cattle example uses the collective reading
of 2.1.51–52. We test one consequence of 2.1.23, the tatpuruṣa condition
on ṭac at 5.4.92. No suffix realization is attempted.
* https://sanskritvidya.com/panini/2/1/20
* https://avg-sanskrit.org/sutras/2-1-23.html
* https://www.premabase.com/siddhanta-kaumudi/p18/textbook/index.html
-/

inductive Noun where
  | teacher | descendant | river | cattle | other
  deriving DecidableEq, Repr

inductive Sense where
  | succession | aggregate | external (isName : Bool) | description
  deriving DecidableEq, Repr

def grouping (numeral : Bool) (n : Noun) (s : Sense) : List Form :=
  match s, n with
  | .succession, .teacher | .succession, .descendant
  | .aggregate, .river => options avyayibhava numeral
  | .aggregate, .cattle => options dvigu numeral
  | .external name, .river => options avyayibhava name .properName
  | _, _ => []

-- coverage: 2.1.19 | lineage_iff | Numeral required for succession by instruction or birth within the sampled nouns.
theorem lineage_iff (num : Bool) (n : Noun) :
    joined avyayibhava ∈ grouping num n .succession ↔
    num = true ∧ (n = .teacher ∨ n = .descendant) := by
  cases n <;> simp [grouping, joined_iff]

-- coverage: 2.1.20 | aggregate_iff | Numeral plus river collective yields avyayībhāva in contrast to the cattle dvigu.
theorem aggregate_iff (num : Bool) (n : Noun) (k : Kind) :
    joined k ∈ grouping num n .aggregate ↔
    num = true ∧ ((n = .river ∧ k = avyayibhava) ∨ (n = .cattle ∧ k = dvigu)) := by
  cases n <;> simp [grouping, joined_iff, and_comm]

-- coverage: 2.1.21 | river_name_iff | External referent and name require a river partner but no numeral and exclude the phrase.
theorem river_name_iff (num name : Bool) (n : Noun) :
    grouping num n (.external name) = [joined avyayibhava] ↔
    n = .river ∧ name = true := by
  cases n <;> cases name <;> simp [grouping, options]

theorem description_is_not_name (num : Bool) :
    grouping num .river .description = [] ∧ grouping num .river (.external false) = [] := by
  exact ⟨rfl, rfl⟩

def Form.isTatpurusa : Form → Bool
  | .joined .tatpurusa | .joined .dvigu => true
  | _ => false

def cowTac (n : Noun) (taddhitaLuk : Bool) (f : Form) : Bool :=
  f.isTatpurusa && n == .cattle && !taddhitaLuk

-- coverage: 2.1.23 | collective_ending_iff | Collective cattle dvigu inherits tatpuruṣa eligibility for ṭac outside taddhita luk.
theorem collective_ending_iff (num : Bool) (n : Noun) (luk : Bool) :
    (grouping num n .aggregate).any (cowTac n luk) = true ↔
      num = true ∧ n = .cattle ∧ luk = false := by
  cases n <;> cases num <;> cases luk <;> decide

/-! ### Tatpuruṣas under 2.1.22, with inputs for 2.1.24–29

Stems are given in citation form. The participial analysis of the second
constituent is supplied separately. We use the seven stems of 2.1.24
without vārttika extensions. The indeclinables svayam and sāmi carry no
accusative test, following Nyāsa 2.1.25 and 2.1.27. For a literal bed,
the general seven-stem rule is still tested. For reproach the phrase
cannot express the intended sense. A temporal trace has one bit per
time slot indicating whether the accompanying property holds there.
An empty trace represents missing duration data.
See also https://avg-sanskrit.org/sutras/2-1-24.html.
-/

inductive Head where
  | kta (stem : String) | other (stem : String)
  deriving DecidableEq, Repr

def Head.isKta : Head → Bool
  | .kta _ => true
  | .other _ => false

def seven := ["श्रित", "अतीत", "पतित", "गत", "अत्यस्त", "प्राप्त", "आपन्न"]

def Head.listed : Head → Bool
  | .kta w => seven.contains w
  | .other _ => false

inductive First where
  | nominal (c : CaseTag)
  | svayam
  | khatva (c : CaseTag) (reproach : Bool)
  | sami
  | duration (c : CaseTag) (trace : List Bool)
  deriving DecidableEq, Repr

def First.reading : First → Use
  | .khatva _ true => .reproach
  | _ => .ordinary

def eligible (x : First) (h : Head) : Bool :=
  match x with
  | .nominal c => c == .acc && h.listed
  | .svayam | .sami => h.isKta
  | .khatva c r => c == .acc && (h.listed || (r && h.isKta))
  | .duration c trace => c == .acc && !trace.isEmpty && (h.isKta || trace.all id)

def dependentForms (x : First) (h : Head) : List Form :=
  options tatpurusa (eligible x h) x.reading

-- coverage: 2.1.22 | governing_class | Every compound from the six dependent constructions is a tatpuruṣa and inherits the phrase policy.
theorem governing_class (x : First) (h : Head) (k : Kind)
    (ok : joined k ∈ dependentForms x h) :
    k = tatpurusa ∧ (phrase ∈ dependentForms x h ↔ x.reading = .ordinary) := by
  rw [dependentForms, joined_iff] at ok
  exact ⟨ok.1, by simp [dependentForms, optional_iff, joined_iff, ok.2]⟩

-- coverage: 2.1.24 | seven_iff | Ordinary first nominal requires accusative and a second kta stem in the seven-item text.
theorem seven_iff (c : CaseTag) (h : Head) :
    joined tatpurusa ∈ dependentForms (.nominal c) h ↔
    c = .acc ∧ ∃ s ∈ seven, h = .kta s := by
  cases h <;> simp [dependentForms, joined_iff, eligible, Head.listed]

theorem seven_distinct : seven.Nodup ∧ seven.length = 7 := by decide

theorem unlisted_kta :
    dependentForms (.nominal .acc) (.kta "कृत") = [] ∧
    dependentForms .svayam (.kta "कृत") = [joined tatpurusa, phrase] ∧
    dependentForms .sami (.kta "कृत") = [joined tatpurusa, phrase] := by decide

-- coverage: 2.1.25 | svayam_iff | Indeclinable svayam joins a kta head independently of the seven-stem list.
theorem svayam_iff (h : Head) :
    dependentForms .svayam h = [joined tatpurusa, phrase] ↔ h.isKta = true := by
  cases h <;> simp [dependentForms, eligible, options, Head.isKta, First.reading]

-- coverage: 2.1.26 | reproach_iff | Khaṭvā with kta has only the compound reading for accusative plus reproach.
theorem reproach_iff (c : CaseTag) (r : Bool) (h : Head) :
    dependentForms (.khatva c r) h = [joined tatpurusa] ↔
    c = .acc ∧ r = true ∧ h.isKta = true := by
  cases h <;> cases r <;>
    simp [dependentForms, eligible, options, Head.listed, Head.isKta, First.reading] <;>
    split <;> simp_all

theorem literal_ascent :
    dependentForms (.khatva .acc false) (.kta "आरूढ") = [] ∧
    dependentForms (.khatva .acc true) (.kta "आरूढ") = [joined tatpurusa] := by
  decide

-- coverage: 2.1.27 | sami_iff | Half-completion sāmi inherits the kta condition with no accusative condition.
theorem sami_iff (h : Head) :
    dependentForms .sami h = [joined tatpurusa, phrase] ↔ h.isKta = true := by
  exact svayam_iff h

-- coverage: 2.1.28 | duration_kta_iff | Any nonempty accusative duration trace works with a kta participle.
theorem duration_kta_iff (c : CaseTag) (trace : List Bool) (s : String) :
    joined tatpurusa ∈ dependentForms (.duration c trace) (.kta s) ↔
      c = .acc ∧ trace ≠ [] := by
  cases trace <;> simp [dependentForms, joined_iff, eligible, Head.isKta]

-- coverage: 2.1.29 | duration_other_iff | Non-kta partner allowed for an accusative duration exactly with full nonempty temporal coverage.
theorem duration_other_iff (c : CaseTag) (trace : List Bool) (s : String) :
    joined tatpurusa ∈ dependentForms (.duration c trace) (.other s) ↔
      c = .acc ∧ trace ≠ [] ∧ ∀ t ∈ trace, t = true := by
  simp [dependentForms, joined_iff, eligible, Head.isKta, and_assoc]

/-- For a non-kta companion, dividing a duration into two nonempty
intervals preserves eligibility exactly when both pass separately. -/
theorem duration_append (c : CaseTag) (s : String) (xs ys : List Bool)
    (hx : xs ≠ []) (hy : ys ≠ []) :
    joined tatpurusa ∈ dependentForms (.duration c (xs ++ ys)) (.other s) ↔
      joined tatpurusa ∈ dependentForms (.duration c xs) (.other s) ∧
      joined tatpurusa ∈ dependentForms (.duration c ys) (.other s) := by
  simp only [duration_other_iff]
  constructor
  · rintro ⟨hc, _, hall⟩
    exact ⟨⟨hc, hx, fun t h => hall t (List.mem_append_left ys h)⟩,
           ⟨hc, hy, fun t h => hall t (List.mem_append_right xs h)⟩⟩
  · rintro ⟨⟨hc, _, left⟩, ⟨_, _, right⟩⟩
    refine ⟨hc, by simp [hx], ?_⟩
    intro t ht
    exact (List.mem_append.mp ht).elim (left t) (right t)

theorem gap_matters :
    dependentForms (.duration .acc [true, false, true]) (.other "सुख") = [] ∧
    dependentForms (.duration .acc [true, true, true]) (.other "सुख") =
      [joined tatpurusa, phrase] ∧
    dependentForms (.duration .acc [true, false, true]) (.kta "प्रमित") =
      [joined tatpurusa, phrase] := by decide

end Panini.Batch.B019
