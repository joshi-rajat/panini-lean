import Panini.Derivation.Patronymic
import Panini.Batch.B008
import Panini.Batch.B170
import Panini.Grammar.Paradigm
import Panini.Grammar.VowelJunction

/-!
# What can be inferred from the surviving nominal?

We consider joint mention in one case, without accent or external sandhi.
In the lineage study both persons have separately analysed family histories.
We ask for the gotra reading of the first and the yuvan reading of the second,
even when further readings of either are possible. The elder can be a woman
in the sense of B008. Her corresponding masculine gotra stem is the input
to inflection. Every additional formal or semantic distinction
relevant to the test must
be recorded in Member.extra. Tone only licenses available designations.
We do not derive the feminine personal name or extend the dual calculation
to plurals with possible patronymic luk.

The remaining sections use one masculine non-pronoun with a masculine
pronoun, or masculine and feminine uses of one lexical base. Empty output
means no path in the indicated fragment. Lexical and semantic licensing is
assumed. In particular a shared spelling alone does not certify eligibility.

Readings and examples from the Kāśikā and Vasu, including the divided-hoof
qualification in the vārttika at 1.2.73
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.65/
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.66.htm
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.67/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.72/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.73/
-/

namespace Panini.Derivation.ResidueCases

open Batch Grammar Integration

inductive Elder where
  | man | woman
  deriving DecidableEq, Repr

structure Member where
  family : B007.Family
  history : B071.Family
  slot : B007.Slot
  sense : Nat
  extra : Nat := 0
  tone : B071.Tone := .neutral
  deriving DecidableEq, Repr

def founder : B007.Family → Patronymic.Founder
  | .garga => .garga
  | .vatsa => .vatsa

def grade : B071.Designation → B007.Grade
  | .gotra => .gotra
  | .yuvan => .yuvan

def Member.relative (m : Member) (d : B071.Designation) : B007.Relative :=
  ⟨m.family, grade d, m.extra, m.slot, m.sense⟩

/-- Query the actual derived masculine spellings, including āyana and āyaṇa.
For a woman the test concerns the corresponding masculine formation. -/
def names (m : Member) : List String :=
  (Patronymic.derive (founder m.family) m.history m.tone true).map Patronymic.Reading.stem

-- connects: Panini.Derivation.Patronymic | Panini.Batch.B007 | name_iff | A stem in the residue model occurs among the generated masculine patronymics exactly for a licensed designation in these two families.
theorem name_iff (m : Member) (d : B071.Designation) :
    (m.relative d).word.stem ∈ names m ↔ d ∈ B071.address m.history m.tone := by
  have same (e : B071.Designation) :
      (Patronymic.reference (founder m.family) e).stem = (m.relative d).word.stem ↔ e = d := by
    change (Patronymic.reference (founder m.family) e).stem =
      B007.patronymic m.family (grade d) ↔ e = d
    cases m.family <;> cases e <;> cases d <;> decide
  simp only [names, Patronymic.derive_eq, if_true, List.map_map, List.mem_map,
    Function.comp_apply, same, exists_eq_right]

def compatible (a b : Member) : Prop :=
  a.slot = b.slot ∧ a.family = b.family ∧ a.extra = b.extra

instance (a b : Member) : Decidable (compatible a b) := by
  unfold compatible
  infer_instance

def licensed (a b : Member) : Prop :=
  compatible a b ∧ B071.Designation.gotra ∈ B071.address a.history a.tone ∧
    B071.Designation.yuvan ∈ B071.address b.history b.tone

instance (a b : Member) : Decidable (licensed a b) := by
  unfold licensed
  infer_instance

def kept (a b : Member) : B007.Residue :=
  ⟨(a.relative .gotra).word, [a.sense, b.sense]⟩

/-- B008 indexes the lineage by a string. Use the gotra stem as this key,
so the resulting masculine key supplies the stem consumed by inflection. -/
def female (a b : Member) : List B007.Residue :=
  if a.slot = b.slot ∧ a.extra = b.extra then
    (B008.coordinate .pair
      (.lineage (a.relative .gotra).word.stem .olderWoman)
      (.lineage (b.relative .gotra).word.stem .junior)).filterMap fun
        | .one (.lineage s .olderMan) .du =>
          some ⟨⟨s, a.slot, a.sense⟩, [a.sense, b.sense]⟩
        | _ => none
  else []

def residues (e : Elder) (a b : Member) : List B007.Residue :=
  if (a.relative .gotra).word.stem ∈ names a ∧ (b.relative .yuvan).word.stem ∈ names b then
    match e with
    | .man => (B007.familyPair (a.relative .gotra) (b.relative .yuvan)).toList
    | .woman => female a b
  else []

private theorem female_eq (a b : Member) :
    female a b = if compatible a b then [kept a b] else [] := by
  have same :
      (a.relative .gotra).word.stem = (b.relative .gotra).word.stem ↔ a.family = b.family := by
    change B007.patronymic a.family .gotra = B007.patronymic b.family .gotra ↔ _
    cases a.family <;> cases b.family <;> decide
  by_cases hs : a.slot = b.slot <;> by_cases hf : a.family = b.family <;>
    by_cases hx : a.extra = b.extra <;>
    simp [female, compatible, hs, hx, B008.coordinate, same, hf] <;> rw [← hs] <;> rfl

-- coverage: 1.2.65 | residues_eq | In the Garga and Vatsa analyses a matching gotra and yuvan pair gives one masculine gotra residue exactly when both designations, the extra features and the case slot permit it.
-- coverage: 1.2.66 | residues_eq | The female gotra reading in either of the two lineages gives the same masculine residue with both sense keys as the male elder under the same conditions.
-- connects: Panini.Batch.B007 | Panini.Batch.B008 | residues_eq | Agreement of the two lineage reductions on features and referents after checking case, family and both chapter-four designations.
theorem residues_eq (e : Elder) (a b : Member) :
    residues e a b = if licensed a b then [kept a b] else [] := by
  unfold residues
  simp only [name_iff]
  split
  · next hs =>
      simp only [licensed, hs.1, hs.2, and_self, and_true]
      cases e with
      | woman => exact female_eq a b
      | man =>
        simp only [B007.familyPair, Member.relative, compatible, grade]
        split <;> rfl
  · next hs => simp [licensed, hs]

def toCase : B007.CaseRole → B063.Case
  | .nominative => .nom
  | .accusative => .acc
  | .instrumental => .instr
  | .dative => .dat
  | .ablative => .abl
  | .genitive => .gen
  | .locative => .loc

def body : B007.Family → String
  | .garga => "gārgy"
  | .vatsa => "vātsy"

def inflect (r : B007.Residue) : List String :=
  match Retroflex.base? r.kept.stem, r.number with
  | some s, .dual => Paradigm.forms s .masc (toCase r.kept.slot.role) .du
  | _, _ => []

def words (e : Elder) (a b : Member) : List String :=
  (residues e a b).flatMap inflect

private theorem inflect_kept (a b : Member) :
    inflect (kept a b) = Paradigm.forms (body a.family) .masc (toCase a.slot.role) .du := by
  have h : Retroflex.base? (B007.patronymic a.family .gotra) = some (body a.family) := by
    cases a.family <;> decide
  unfold inflect
  change (match Retroflex.base? (B007.patronymic a.family .gotra), B007.Number.dual with
    | some s, .dual => Paradigm.forms s .masc (toCase a.slot.role) .du
    | _, _ => []) = _
  rw [h]

/-- Inverse test for the selected two readings. An observed form must have
the right dual case analysis as well as compatible underlying histories. -/
-- connects: Panini.Batch.B007 | Panini.Grammar.Paradigm | word_iff | The retained patronymic and both sense keys give the dual cell tested by the full nominal analyser in all seven cases.
theorem word_iff (e : Elder) (a b : Member) (w : String) :
    w ∈ words e a b ↔ licensed a b ∧
      (toCase a.slot.role, B063.Count.du) ∈ Paradigm.search (body a.family) .masc w := by
  rw [words, residues_eq, Paradigm.mem_search_iff]
  split <;> simp_all [inflect_kept]

def possibleElders (a b : Member) (w : String) : List Elder :=
  [Elder.man, .woman].filter fun e => decide (w ∈ words e a b)

theorem elder_unrecoverable {a b : Member} {w : String} {e : Elder} (h : w ∈ words e a b) :
    possibleElders a b w = [.man, .woman] ∧
    Paradigm.search (body a.family) .masc w =
      Paradigm.readings .masc (toCase a.slot.role) .du := by
  rw [word_iff, Paradigm.mem_search_iff] at h
  refine ⟨?_, Paradigm.search_exact h.2⟩
  have yes (x : Elder) : w ∈ words x a b := by
    rwa [word_iff, Paradigm.mem_search_iff]
  simp [possibleElders, yes]

private def senior (f : B007.Family) : Member :=
  { family := f, history := {subject := ⟨60, true⟩, ancestors := [⟨30, true⟩, ⟨0, false⟩]},
    slot := ⟨0, .nominative⟩, sense := 13 }

private def junior (f : B007.Family) : Member :=
  { senior f with history :=
      {subject := ⟨90, true⟩, ancestors := [⟨60, true⟩, ⟨30, true⟩, ⟨0, false⟩]}, sense := 21 }

example :
    words .man (senior .garga) (junior .garga) = ["gārgyau"] ∧
    words .woman (senior .vatsa) (junior .vatsa) = ["vātsyau"] ∧
    possibleElders (senior .garga) (junior .garga) "gārgyau" = [.man, .woman] ∧
    words .woman (senior .vatsa) (junior .garga) = [] ∧
    words .woman (senior .garga) { junior .garga with extra := 1 } = [] ∧
    words .man (senior .vatsa) { junior .vatsa with slot := ⟨1, .nominative⟩ } = [] := by
  decide

/-- Assigning the second person's younger formation requires an available
yuvan reading. A respectful address can supply it in this model. -/
example :
    let b := { senior .garga with sense := 28 }
    words .man (senior .garga) b = [] ∧
    names { b with tone := .respect } = ["gārgya", "gārgyāyaṇa"] ∧
    words .man { senior .garga with tone := .respect } { b with tone := .respect } =
      ["gārgyau"] := by
  decide

/-! ## Direct cases

For the ordinary common nouns the lemma is the shared masculine short-a
form. Where the feminine survives it must have the same body with final
ā (āp). Only the masculine dual and the two plural genders can result here.
Each pronoun is principal with a live masculine dual ending. The
pronoun-pronoun competition of the vārttika is outside the input.
-/

open B160 (Direct)

/-- Only the residual contacts reached in these direct cells. The local
nominal rule can leave ā + as intact before jas. The regular vowel rule
then applies, and the pause operation handles the remaining final s. -/
def contact : List Char → List String
  | ['a', 'O'] => VowelJunction.surfaces "" .internal false .a .au ""
  | ['A', 'a', 's'] => VowelJunction.surfaces "" .internal false .aa .a "s"
  | ['A', 's'] => ["ās"]
  | ['A', 'n'] => ["ān"]
  | _ => []

def tails (q : B128.Qty) (g : B128.Gender) (ending : B160.Ending) : List String :=
  let choices := match ending with
    | .keep (.direct .nom .du) => B128.nominal .a q .au g .ordinary
    | .keep (.direct .acc .du) => B128.nominal .a q .aut g .ordinary
    | .keep (.direct .nom .pl) => B128.nominal .a q .jas g .ordinary
    | .keep (.direct .acc .pl) => B128.nominal .a q .shas g .ordinary
    | _ => []
  (choices.flatMap contact).flatMap Paradigm.pause

def pronounStem (d : Direct) : B008.Pronoun → List Char
  | .tad => B170.tyadBase (.dental .tad) .principal true
  | .yad => B170.tyadBase (.dental .yad) .principal true
  | .kim => B170.interrogative (.nominal ⟨if d = .nom then .nom else .acc, .du⟩)

def pronounDual (d : Direct) (p : B008.Pronoun) : List String :=
  let stem := pronounStem d p
  let ending := B160.directEnding ⟨stem, .pronoun, false⟩ d .du
  match stem.reverse with
  | 'a' :: rest => (tails .short .masc ending).map (String.mk rest.reverse ++ ·)
  | _ => []

def ordinaryTails (d : Direct) : B008.Gender → B008.Count → List String
  | .masc, .du => tails .short .masc (B160.directEnding ⟨['a'], .common, false⟩ d .du)
  | .masc, .pl => tails .short .masc (B160.directEnding ⟨['a'], .common, false⟩ d .pl)
  | .fem, .pl => tails .long .fem (B160.directEnding ⟨['ā'], .feminineAp, false⟩ d .pl)
  | _, _ => []

def spell (d : Direct) : B008.Reading → List String
  | .one (.pron p) .du => pronounDual d p
  | .one (.common b g) n =>
    match Retroflex.base? b.lemma with
    | some s => (ordinaryTails d g n).map (s ++ ·)
    | none => []
  | _ => []

def visible (d : Direct) (c : B008.Collection) (x y : B008.Stem) : List String :=
  (B008.coordinate c x y).flatMap (spell d)

theorem visible_comm (d : Direct) (c : B008.Collection) (x y : B008.Stem) :
    visible d c x y = visible d c y x := by
  simp only [visible, B008.coordinate_comm c x y]

def pronounWord : B008.Pronoun → String
  | .tad => "tau"
  | .yad => "yau"
  | .kim => "kau"

-- coverage: 1.2.72 | pronoun_eq | In either direct case a principal masculine tad, yad or kim coordinated with one masculine common noun gives only the pronoun dual.
-- connects: Panini.Batch.B008 | Panini.Batch.B170 | pronoun_eq | The retained pronoun conditions the choice of ta, ya or ka before a live masculine dual case suffix.
-- connects: Panini.Batch.B170 | Panini.Batch.B128 | pronoun_eq | The final a of each generated stem meets au or auṭ and the unresolved contact feeds vowel junction.
theorem pronoun_eq (d : Direct) (p : B008.Pronoun) (b : B008.Base) :
    visible d .pair (.pron p) (.common b .masc) = [pronounWord p] := by
  have h : pronounDual d p = [pronounWord p] := by cases d <;> cases p <;> decide
  simp [visible, B008.coordinate, spell, h]

/-- From a word alone, the pronoun is identifiable among these three.
Neither its companion's identity nor the direct case can be identified. -/
theorem pronoun_recovery (d d' : Direct) (p q : B008.Pronoun) (a b : B008.Base) :
    visible d .pair (.pron p) (.common a .masc) =
      visible d' .pair (.common b .masc) (.pron q) ↔ p = q := by
  rw [visible_comm d', pronoun_eq, pronoun_eq]
  cases p <;> cases q <;> decide

example :
    visible .nom .pair (.pron .tad) (.common ⟨"devadatta", 0, none⟩ .masc) = ["tau"] ∧
    visible .acc .pair (.common ⟨"vṛkṣa", 0, none⟩ .masc) (.pron .kim) = ["kau"] := by
  decide

/-! ## Mixed masculine and feminine readings

As in B008 a herd denotes at least three animals. We distinguish the
ordinary plural reading from the herd reading even if the animal features
are identical. The examples use aja / ajā. Each lexical pair is assumed
independently licensed. The āp analysis is required for the feminine
output of the goat example. The masculine controls at the end do not
require formation of the feminine. -/

def eligible (b : B008.Base) : Bool :=
  match b.animal with
  | some a => a.domestic && a.cloven && !a.young
  | none => false

theorem eligible_iff (b : B008.Base) :
    eligible b = true ↔ b.animal = some ⟨true, true, false⟩ := by
  unfold eligible
  cases b.animal with
  | none => decide
  | some a =>
    rcases a with ⟨x, y, z⟩
    cases x <;> cases y <;> cases z <;> decide

/-- Independent prediction of the audible tail. -/
def expected (b : B008.Base) : Direct → B008.Collection → String
  | _, .pair => "au"
  | .nom, _ => "āḥ"
  | .acc, .plurality => "ān"
  | .acc, .herd => if eligible b then "āḥ" else "ān"

private theorem tails_eq (d : Direct) (c : B008.Collection) (b : B008.Base) :
    ordinaryTails d (B008.mixedGender c b) c.count = [expected b d c] := by
  cases c with
  | pair | plurality => cases d <;> rfl
  | herd =>
    cases h : b.animal with
    | none => cases d <;> simp only [B008.mixedGender, eligible, expected, h] <;> rfl
    | some a =>
      cases d <;> simp only [B008.mixedGender, eligible, expected, h] <;> split <;> rfl

-- coverage: 1.2.67 | mixed_eq | For licensed short-a and āp uses of one lexical analysis the pair gives a masculine dual, and the ordinary plurality gives masculine direct plurals. Different senses block this reduction.
-- coverage: 1.2.73 | mixed_eq | Only a herd of mature domestic cloven-hoofed animals retains the feminine, with an audible difference in the accusative plural.
-- connects: Panini.Batch.B008 | Panini.Batch.B128 | mixed_eq | The selected gender and group count control the merger with jas or śas and the masculine final n.
-- connects: Panini.Batch.B128 | Panini.Grammar.VowelJunction | mixed_eq | The unmerged ā and as before feminine jas and the masculine dual a and au reach a second junction before pause.
theorem mixed_eq {a : B008.Base} {s : String} (ha : Retroflex.base? a.lemma = some s)
    (d : Direct) (c : B008.Collection) (b : B008.Base) :
    visible d c (.common a .masc) (.common b .fem) =
      if a = b then [s ++ expected a d c] else [] := by
  by_cases h : a = b
  · subst b
    simp [visible, B008.coordinate, B008.byGender, spell, ha, tails_eq]
  · simp [visible, B008.coordinate, h]

def recover (b : B008.Base) (d : Direct) (w : String) : List B008.Collection :=
  [B008.Collection.pair, .plurality, .herd].filter fun c =>
    decide (w ∈ visible d c (.common b .fem) (.common b .masc))

theorem recover_iff {b : B008.Base} {s : String} (hb : Retroflex.base? b.lemma = some s)
    (c : B008.Collection) (d : Direct) (w : String) :
    c ∈ recover b d w ↔ w = s ++ expected b d c := by
  have hc : c ∈ [B008.Collection.pair, .plurality, .herd] := by cases c <;> decide
  simp [recover, hc, visible_comm d c (.common b .fem), mixed_eq hb]

private theorem drop_body (s x y : String) : s ++ x = s ++ y ↔ x = y := by
  constructor
  · intro h
    have hd := congrArg String.data h
    simp only [String.data_append] at hd
    exact congrArg String.mk (List.append_inj_right hd rfl)
  · rintro rfl
    rfl

/-- Ordinary plurality and herd become distinguishable exactly in the
accusative when the herd qualifies. All possible group readings are
returned in the order pair, ordinary plurality, herd. -/
theorem recovered {b : B008.Base} {s : String} (hb : Retroflex.base? b.lemma = some s)
    (d : Direct) (c : B008.Collection) :
    recover b d (s ++ expected b d c) =
      if c = .pair then [.pair]
      else if d = .acc ∧ b.animal = some ⟨true, true, false⟩ then [c]
      else [.plurality, .herd] := by
  have obs (k : B008.Collection) :
      s ++ expected b d c ∈ visible d k (.common b .fem) (.common b .masc) ↔
      expected b d c = expected b d k := by
    rw [visible_comm, mixed_eq hb, if_pos rfl, List.mem_singleton, drop_body]
  simp only [recover, List.filter_cons, List.filter_nil, obs, ← eligible_iff]
  cases c <;> cases d <;> cases he : eligible b <;> simp [expected, he] <;> decide

private def goat : B008.Base := ⟨"aja", 0, some ⟨true, true, false⟩⟩

example :
    visible .nom .pair (.common goat .masc) (.common goat .fem) = ["ajau"] ∧
    visible .nom .herd (.common goat .masc) (.common goat .fem) = ["ajāḥ"] ∧
    recover goat .nom "ajāḥ" = [.plurality, .herd] ∧
    recover goat .acc "ajāḥ" = [.herd] ∧
    recover goat .acc "ajān" = [.plurality] ∧
    recover goat .acc "ajam" = [] ∧
    visible .nom .pair (.common goat .masc) (.common { goat with sense := 1 } .fem) = [] := by
  decide

/-- The three animal features are independently necessary to distinguish
the herd from the ordinary plural in the accusative. -/
example :
    recover ⟨"vatsa", 0, some ⟨true, true, true⟩⟩ .acc "vatsān" = [.plurality, .herd] ∧
    recover ⟨"aśva", 0, some ⟨true, false, false⟩⟩ .acc "aśvān" = [.plurality, .herd] ∧
    recover ⟨"pṛṣata", 0, some ⟨false, true, false⟩⟩ .acc "pṛṣatān" =
      [.plurality, .herd] := by
  decide

end Panini.Derivation.ResidueCases
