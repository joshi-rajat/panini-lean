import Panini.Table

/-!
# Aṣṭādhyāyī 1.1.11–19 · pragṛhya

The input is a nonempty spoken form *after* inflection and it-marker
deletion, with a supplied morphological analysis. We test the sounds, their
order, the analysis and the following context. We compute designations and
the optional replacement of 1.1.18. The unmarked branch leaves any further
sandhi to other rules. Neither inflection nor sandhi is implemented here.

Sources for the readings and contrastive examples

* Kāśikāvṛtti, ad 1.1.11–19
  https://sa.wikisource.org/wiki/काशिकावृत्तिः/प्रथमोध्यायः
* Siddhāntakaumudī 100–107 and 109, prakṛtibhāva
  https://sa.wikisource.org/wiki/सिद्धान्तकौमुदी/प्रकरण‌०१-१०
* Bālamanoramā on 106–107, on the interaction with 1.1.14
  https://ashtadhyayi.com/sutraani/1/1/17
* On the disputed maṇīva examples
  https://ashtadhyayi.com/sutraani/1/1/11

We take the separate-sūtra reading of 1.1.17 and 18, with three outcomes
before non-Vedic iti. We restrict 1.1.11 to ordinary dual endings and
exclude the disputed maṇīva cases from the domain. No general claim about
poetic exceptions, pluta, accent, compounds, or the historical transmission
of the text is intended.
-/

namespace Panini.Pragrhya

/-- Oral input sounds. The table gives a, i, u and ṛ in their short forms. -/
inductive Phone where
  | listed (sound : Sound)
  | longA | longI | longU | longR
  deriving DecidableEq, Repr

def Phone.base : Phone → Sound
  | .listed sound => sound
  | .longA => .a
  | .longI => .i
  | .longU => .u
  | .longR => .«ṛ»

/-- We need quantity for 1.1.11, 12 and 19. For 1.1.14 we only need aC. -/
def Vowel (x : Phone) : Prop := x.base ∈ decode .a 4

/-- The tags refer to the source of the *realized ending*. In particular
`sambuddhi` marks a final conditioned by the vocative singular ending.
`she` marks the Vedic substitute śe of 7.1.39, whose audible part is e.
The derivations supplying these tags are outside the model. -/
inductive Ending where
  | nominalDual | verbalDual | she | sambuddhi | other
  deriving DecidableEq, Repr

structure Analysis where
  ending : Ending := .other
  adas : Bool := false
  locativeSense : Bool := false
  deriving DecidableEq, Repr

/-- `particle` covers the remaining nipātas. The separate lexical cases
make āṅ distinguishable from an unmarked particle ā and uñ from other u.
The caller supplies these distinctions and the sense in 1.1.19. -/
inductive Form where
  | word (initial : List Phone) (last : Phone) (analysis : Analysis)
  | particle (initial : List Phone) (last : Phone)
  | ang | un
  deriving DecidableEq, Repr

def Form.initial : Form → List Phone
  | .word xs _ _ | .particle xs _ => xs
  | .ang | .un => []

def Form.last : Form → Phone
  | .word _ x _ | .particle _ x => x
  | .ang => .longA
  | .un => .listed .u

def Form.sounds (w : Form) : List Phone := w.initial ++ [w.last]

def Form.analysis : Form → Analysis
  | .word _ _ a => a
  | _ => {}

def Form.isParticle : Form → Bool
  | .word .. => false
  | _ => true

/-- The distinction concerns the following iti. -/
inductive Following where
  | nonVedicIti | vedicIti | other
  deriving DecidableEq, Repr

inductive Rule where
  | dual       -- 1.1.11
  | adas       -- 1.1.12
  | she        -- 1.1.13
  | single     -- 1.1.14
  | particleO  -- 1.1.15
  | vocativeO  -- 1.1.16
  | un         -- 1.1.17
  | nasal      -- 1.1.18
  | locative   -- 1.1.19
  deriving DecidableEq, Repr

/-- Declarative conditions *before* optionality. In 1.1.12 the m must
immediately precede the vowel. The inherited e is part of the condition,
though the Kāśikā knows no such example. In 1.1.14 the entire particle
consists of one vowel. In 1.1.19 the locative **sense** must survive. -/
def Ground (w : Form) (c : Following) : Rule → Prop
  | .dual =>
    (w.analysis.ending = .nominalDual ∨ w.analysis.ending = .verbalDual) ∧
    (w.last = .longI ∨ w.last = .longU ∨ w.last = .listed .e)
  | .adas =>
    w.analysis.adas = true ∧ (∃ xs, w.initial = xs ++ [.listed .m]) ∧
    (w.last = .longI ∨ w.last = .longU ∨ w.last = .listed .e)
  | .she => w.analysis.ending = .she ∧ w.last = .listed .e
  | .single =>
    w.isParticle = true ∧ w ≠ .ang ∧ w.sounds = [w.last] ∧ Vowel w.last
  | .particleO => w.isParticle = true ∧ w.last = .listed .o
  | .vocativeO =>
    w.analysis.ending = .sambuddhi ∧ w.last = .listed .o ∧ c = .nonVedicIti
  | .un | .nasal => w = .un ∧ c = .nonVedicIti
  | .locative => w.analysis.locativeSense = true ∧ (w.last = .longI ∨ w.last = .longU)

private def longIU (x : Phone) := x == .longI || x == .longU

private def longIUE (x : Phone) := longIU x || x == .listed .e

/-- Executable tests. The aC lookup uses the repository's Śivasūtra table. -/
def matchesRule (w : Form) (c : Following) : Rule → Bool
  | .dual =>
    (w.analysis.ending == .nominalDual || w.analysis.ending == .verbalDual) && longIUE w.last
  | .adas =>
    w.analysis.adas && (w.initial.getLast? == some (.listed .m)) && longIUE w.last
  | .she => w.analysis.ending == .she && w.last == .listed .e
  | .single =>
    w.isParticle && w != .ang && w.initial.isEmpty && (decode .a 4).contains w.last.base
  | .particleO => w.isParticle && w.last == .listed .o
  | .vocativeO =>
    w.analysis.ending == .sambuddhi && w.last == .listed .o && c == .nonVedicIti
  | .un | .nasal => w == .un && c == .nonVedicIti
  | .locative => w.analysis.locativeSense && longIU w.last

private def rules : List Rule :=
  [.dual, .adas, .she, .single, .particleO, .vocativeO, .un, .nasal, .locative]

def triggers (w : Form) (c : Following) : List Rule := rules.filter (matchesRule w c)

theorem matchesRule_iff (w : Form) (c : Following) (r : Rule) :
    matchesRule w c r = true ↔ Ground w c r := by
  cases r <;>
    simp [matchesRule, Ground, longIUE, longIU, Vowel, Form.sounds,
      List.getLast?_eq_some_iff, and_assoc, or_assoc]

/-- Every reported rule has its specified grounds, and all grounds are found. -/
theorem mem_triggers_iff {w : Form} {c : Following} {r : Rule} :
    r ∈ triggers w c ↔ Ground w c r := by
  have hr : r ∈ rules := by cases r <;> decide
  simp only [triggers, List.mem_filter, hr, true_and, matchesRule_iff]

theorem triggers_empty_iff {w : Form} {c : Following} :
    triggers w c = [] ↔ ¬ ∃ r, Ground w c r := by
  simp only [← mem_triggers_iff]
  cases triggers w c with
  | nil => simp
  | cons r rs =>
    have hr : ∃ s, s ∈ r :: rs := ⟨r, List.mem_cons_self⟩
    simp [hr]

theorem triggers_nodup (w : Form) (c : Following) : (triggers w c).Nodup :=
  List.Pairwise.filter _ (show rules.Nodup by decide)

/-- Three decisions prior to any further phonology. The third always
includes the designation on the replacement. -/
inductive Outcome where
  | plain | marked | nasalU
  deriving DecidableEq, Repr

/-- 1.1.17 makes the usual designation of a single-vowel particle optional
in its special context. Thus both 1.1.14 and 1.1.17 can be triggered without
forcing the marked reading. 1.1.18 supplies a further, distinct option. -/
private def resolve (rs : List Rule) : List Outcome :=
  (if rs = [] ∨ .vocativeO ∈ rs ∨ .un ∈ rs then [.plain] else []) ++
  (if rs = [] then [] else [.marked]) ++
  (if .nasal ∈ rs then [.nasalU] else [])

def outcomes (w : Form) (c : Following) : List Outcome := resolve (triggers w c)

/-- An independent specification with the special contexts written out. -/
def Licensed (w : Form) (c : Following) : Outcome → Prop
  | .plain =>
    (¬ ∃ r, Ground w c r) ∨
    (w.analysis.ending = .sambuddhi ∧ w.last = .listed .o ∧ c = .nonVedicIti) ∨
    (w = .un ∧ c = .nonVedicIti)
  | .marked => ∃ r, Ground w c r
  | .nasalU => w = .un ∧ c = .nonVedicIti

private theorem mem_if_singleton {α : Type} (p : Prop) [Decidable p] (x y : α) :
    x ∈ (if p then [y] else []) ↔ p ∧ x = y := by
  split <;> simp_all

/-- Soundness and completeness of the classifier for arbitrary finite
forms over the represented alphabet, conditional on the supplied tags. -/
theorem mem_outcomes_iff {w : Form} {c : Following} {o : Outcome} :
    o ∈ outcomes w c ↔ Licensed w c o := by
  unfold outcomes resolve
  rw [← ite_not (triggers w c = []) ([.marked] : List Outcome) []]
  simp only [List.mem_append, mem_if_singleton, triggers_empty_iff, mem_triggers_iff]
  cases o <;> simp [Licensed, Ground]

theorem outcomes_nodup (w : Form) (c : Following) : (outcomes w c).Nodup := by
  unfold outcomes resolve
  split <;> split <;> split <;> decide

/-- The two optional environments are disjoint. Outside them, even
overlapping grounds give exactly one decision. -/
theorem outcomes_shape (w : Form) (c : Following) :
    outcomes w c =
      if w = .un ∧ c = .nonVedicIti then [.plain, .marked, .nasalU]
      else if w.analysis.ending = .sambuddhi ∧ w.last = .listed .o ∧ c = .nonVedicIti
        then [.plain, .marked]
      else if triggers w c = [] then [.plain] else [.marked] := by
  by_cases hu : w = .un ∧ c = .nonVedicIti
  · obtain ⟨rfl, rfl⟩ := hu
    decide
  by_cases hv : w.analysis.ending = .sambuddhi ∧ w.last = .listed .o ∧ c = .nonVedicIti
  · have ne : triggers w c ≠ [] := by
      intro he
      exact triggers_empty_iff.mp he ⟨.vocativeO, hv⟩
    have hit : Rule.vocativeO ∈ triggers w c := mem_triggers_iff.mpr hv
    have miss : Rule.nasal ∉ triggers w c := fun h => hu (mem_triggers_iff.mp h)
    rw [if_neg hu, if_pos hv]
    simp [outcomes, resolve, hit, miss, ne]
  · by_cases he : triggers w c = [] <;>
      simp [outcomes, resolve, mem_triggers_iff, Ground, hu, hv, he]

theorem outcomes_bound (w : Form) (c : Following) :
    1 ≤ (outcomes w c).length ∧ (outcomes w c).length ≤ 3 := by
  rw [outcomes_shape]
  repeat' first | split | decide

-- coverage: 1.1.16 | vocative_options_iff | Two decisions exactly for sambuddhi-conditioned o before non-Vedic iti.
theorem vocative_options_iff {w : Form} {c : Following} :
    (outcomes w c).length = 2 ↔
      w.analysis.ending = .sambuddhi ∧ w.last = .listed .o ∧ c = .nonVedicIti := by
  rw [outcomes_shape]
  split
  · next h => obtain ⟨rfl, rfl⟩ := h; decide
  · split
    · next hv => simp [hv]
    · next hv => split <;> simp [hv]

-- coverage: 1.1.17 | un_options_iff | Optional uñ designation overrides the obligatory one-vowel reading before non-Vedic iti.
theorem un_options_iff {w : Form} {c : Following} :
    outcomes w c = [.plain, .marked, .nasalU] ↔ w = .un ∧ c = .nonVedicIti := by
  rw [outcomes_shape]
  split
  · next hu => simp [hu]
  · next hu => rw [iff_false_intro hu] <;> repeat' first | split | decide

theorem un_elsewhere (c : Following) (h : c ≠ .nonVedicIti) :
    outcomes .un c = [.marked] := by
  cases c <;> first | contradiction | decide

private theorem exists_rule {P : Rule → Prop} :
    (∃ r, P r) ↔ ∃ r ∈ rules, P r := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, by cases r <;> decide, hr⟩
  · rintro ⟨r, _, hr⟩
    exact ⟨r, hr⟩

/- The next equivalences isolate each rule in the absence of competing
analyses. For arbitrary combinations of tags use mem_triggers_iff. -/

-- coverage: 1.1.11 | dual_iff | Ordinary realized nominal or verbal dual ending, with no other trigger.
theorem dual_iff {xs : List Phone} {x : Phone} {e : Ending} {c : Following}
    (he : e = .nominalDual ∨ e = .verbalDual) :
    .marked ∈ outcomes (.word xs x {ending := e}) c ↔
      x = .longI ∨ x = .longU ∨ x = .listed .e := by
  rw [mem_outcomes_iff, Licensed, exists_rule]
  rcases he with rfl | rfl <;>
    simp [rules, Ground, Form.analysis, Form.last, Form.isParticle]

-- coverage: 1.1.12 | adas_iff | Inherited ī, ū or e immediately after m of adas, with no other trigger.
theorem adas_iff {xs : List Phone} {x : Phone} {c : Following} :
    .marked ∈ outcomes (.word xs x {adas := true}) c ↔
      (∃ ys, xs = ys ++ [.listed .m]) ∧ (x = .longI ∨ x = .longU ∨ x = .listed .e) := by
  rw [mem_outcomes_iff, Licensed, exists_rule]
  simp [rules, Ground, Form.analysis, Form.last, Form.initial, Form.isParticle]

-- coverage: 1.1.13 | she_iff | Requires supplied śe substitution and checks its audible e, with no other trigger.
theorem she_iff {xs : List Phone} {x : Phone} {c : Following} :
    .marked ∈ outcomes (.word xs x {ending := .she}) c ↔ x = .listed .e := by
  rw [mem_outcomes_iff, Licensed, exists_rule]
  simp [rules, Ground, Form.analysis, Form.last, Form.isParticle]

-- coverage: 1.1.14 | single_iff | Entire ordinary particle must be a vowel. ang_plain excludes āṅ and un_elsewhere handles uñ.
theorem single_iff {x : Phone} {c : Following} :
    .marked ∈ outcomes (.particle [] x) c ↔ Vowel x := by
  rw [mem_outcomes_iff, Licensed, exists_rule]
  simp [rules, Ground, Form.analysis, Form.last, Form.isParticle, Form.sounds, Form.initial]
  rintro rfl
  simp [Vowel, Phone.base, decode_aC]

theorem ang_plain (c : Following) : outcomes .ang c = [.plain] := by
  cases c <;> decide

-- coverage: 1.1.15 | particleO_iff | For particles of at least two sounds the final o is necessary and sufficient.
theorem particleO_iff {p x : Phone} {xs : List Phone} {c : Following} :
    .marked ∈ outcomes (.particle (p :: xs) x) c ↔ x = .listed .o := by
  rw [mem_outcomes_iff, Licensed, exists_rule]
  simp [rules, Ground, Form.analysis, Form.last, Form.isParticle, Form.sounds, Form.initial]

-- coverage: 1.1.19 | locative_iff | Locative sense supplied independently of audible case ending, with no other trigger.
theorem locative_iff {xs : List Phone} {x : Phone} {c : Following} :
    .marked ∈ outcomes (.word xs x {locativeSense := true}) c ↔
      x = .longI ∨ x = .longU := by
  rw [mem_outcomes_iff, Licensed, exists_rule]
  simp [rules, Ground, Form.analysis, Form.last, Form.isParticle]

/-- A designation on the input itself always concerns a vowel, including
when the morphological tags are supplied arbitrarily. -/
theorem marked_vowel {w : Form} {c : Following} (h : .marked ∈ outcomes w c) :
    Vowel w.last := by
  obtain ⟨r, hr⟩ := mem_outcomes_iff.mp h
  cases r <;> simp only [Ground] at hr
  · rcases hr.2 with e | e | e <;> simp [e, Vowel, Phone.base, decode_aC]
  · rcases hr.2.2 with e | e | e <;> simp [e, Vowel, Phone.base, decode_aC]
  · simp [hr.2, Vowel, Phone.base, decode_aC]
  · exact hr.2.2.2
  · simp [hr.2, Vowel, Phone.base, decode_aC]
  · simp [hr.2.1, Vowel, Phone.base, decode_aC]
  · simp [hr.1, Form.last, Vowel, Phone.base, decode_aC]
  · simp [hr.1, Form.last, Vowel, Phone.base, decode_aC]
  · rcases hr.2 with e | e <;> simp [e, Vowel, Phone.base, decode_aC]

structure Reading where
  initial : List Phone
  last : Phone
  nasalFinal : Bool
  pragrhya : Bool
  deriving DecidableEq, Repr

private def realize (w : Form) : Outcome → Reading
  | .plain => ⟨w.initial, w.last, false, false⟩
  | .marked => ⟨w.initial, w.last, false, true⟩
  | .nasalU => ⟨[], .longU, true, true⟩

/-- Spoken forms with designations, before other sandhi rules. -/
def readings (w : Form) (c : Following) : List Reading := (outcomes w c).map (realize w)

-- coverage: 1.1.18 | nasalU_iff | Exactly the designated long nasal ū replacement of uñ before non-Vedic iti.
theorem nasalU_iff {w : Form} {c : Following} :
    ⟨[], .longU, true, true⟩ ∈ readings w c ↔ w = .un ∧ c = .nonVedicIti := by
  rw [readings, List.mem_map]
  constructor
  · rintro ⟨o, ho, eq⟩
    cases o with
    | plain | marked => simp [realize] at eq
    | nasalU => exact mem_outcomes_iff.mp ho
  · intro hu
    exact ⟨.nasalU, mem_outcomes_iff.mpr hu, rfl⟩

theorem reading_invariants {w : Form} {c : Following} {y : Reading}
    (h : y ∈ readings w c) :
    y.initial = w.initial ∧ (y.pragrhya = true → Vowel y.last) ∧
    (y.nasalFinal = false ∧ y.last = w.last ∨
      w = .un ∧ c = .nonVedicIti ∧ y = ⟨[], .longU, true, true⟩) := by
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h
  cases o with
  | plain => simp [realize]
  | marked => simp [realize, marked_vowel ho]
  | nasalU =>
    have hu : w = .un ∧ c = .nonVedicIti := mem_outcomes_iff.mp ho
    obtain ⟨rfl, rfl⟩ := hu
    simp [realize, Form.initial, Vowel, Phone.base, decode_aC]

section Examples

open Phone (listed longA longI longU)

/-- agnī, vāyū, māle and pacete. The dual vṛkṣau and singular kumārī
respectively fail the ending and morphological conditions. -/
theorem dual_examples :
    outcomes (.word [listed .a, listed .g, listed .n] longI {ending := .nominalDual})
      .nonVedicIti = [.marked] ∧
    outcomes (.word [listed .v, longA, listed .y] longU {ending := .nominalDual})
      .nonVedicIti = [.marked] ∧
    outcomes (.word [listed .m, longA, listed .l] (listed .e) {ending := .nominalDual})
      .nonVedicIti = [.marked] ∧
    outcomes (.word [listed .p, listed .a, listed .c, listed .e, listed .t]
      (listed .e) {ending := .verbalDual}) .nonVedicIti = [.marked] ∧
    outcomes (.word [listed .v, listed .«ṛ», listed .k, listed .«ṣ»] (listed .au)
      {ending := .nominalDual}) .other = [.plain] ∧
    outcomes (.word [listed .k, listed .u, listed .m, longA, listed .r] longI {})
      .other = [.plain] := by decide

/-- amī, amū (overlap), amuke and śamī. The last two isolate the
adjacency and lexical conditions respectively. -/
theorem adas_examples :
    triggers (.word [listed .a, listed .m] longI {adas := true}) .other = [.adas] ∧
    triggers (.word [listed .a, listed .m] longU {adas := true, ending := .nominalDual})
      .other = [.dual, .adas] ∧
    outcomes (.word [listed .a, listed .m] longU {adas := true, ending := .nominalDual})
      .other = [.marked] ∧
    outcomes (.word [listed .a, listed .m, listed .u, listed .k] (listed .e)
      {adas := true}) .other = [.plain] ∧
    outcomes (.word [listed .«ś», listed .a, listed .m] longI {}) .other = [.plain] := by
  decide

/-- asme with the Vedic substitution, versus an ordinary e in gehe. -/
theorem she_examples :
    outcomes (.word [listed .a, listed .s, listed .m] (listed .e) {ending := .she})
      .other = [.marked] ∧
    outcomes (.word [listed .g, listed .e, listed .h] (listed .e) {locativeSense := true})
      .other = [.plain] := by decide

/-- ā and āṅ are homophones. Also contrast i, pra and aho. -/
theorem particle_examples :
    Form.ang.sounds = (Form.particle [] longA).sounds ∧
    outcomes .ang .other = [.plain] ∧
    outcomes (.particle [] longA) .other = [.marked] ∧
    outcomes (.particle [] (listed .i)) .other = [.marked] ∧
    outcomes (.particle [listed .p, listed .r] (listed .a)) .other = [.plain] ∧
    outcomes (.particle [listed .a, listed .h] (listed .o)) .other = [.marked] := by decide

private def vayo : Form :=
  .word [listed .v, longA, listed .y] (listed .o) {ending := .sambuddhi}

theorem vocative_examples :
    outcomes vayo .nonVedicIti = [.plain, .marked] ∧
    outcomes vayo .vedicIti = [.plain] ∧
    outcomes vayo .other = [.plain] ∧
    outcomes (.word [listed .g] (listed .o) {}) .nonVedicIti = [.plain] := by decide

/-- Plain u is the input to later sandhi in the viti reading. -/
theorem un_examples :
    triggers .un .nonVedicIti = [.single, .un, .nasal] ∧
    readings .un .nonVedicIti =
      [⟨[], listed .u, false, false⟩, ⟨[], listed .u, false, true⟩,
       ⟨[], longU, true, true⟩] ∧
    outcomes .un .vedicIti = [.marked] ∧ outcomes .un .other = [.marked] := by decide

/-- gaurī and tanū with locative sense, agnā without the right vowel,
and dhītī in the instrumental sense. -/
theorem locative_examples :
    outcomes (.word [listed .g, listed .au, listed .r] longI {locativeSense := true})
      .other = [.marked] ∧
    outcomes (.word [listed .t, listed .a, listed .n] longU {locativeSense := true})
      .vedicIti = [.marked] ∧
    outcomes (.word [listed .a, listed .g, listed .n] longA {locativeSense := true})
      .other = [.plain] ∧
    outcomes (.word [listed .dh, longI, listed .t] longI {}) .other = [.plain] := by decide

end Examples

end Panini.Pragrhya
