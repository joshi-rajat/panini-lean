import Panini.Batch.B163
import Panini.Substitution
import Panini.Fruit

/-!
# Nasal insertion in the ordinary short-a neuter nominative

B163 works with full stems and the original ending label, Substitution
with a marked augment, and Fruit with a small mutable boundary. We compare
the actual stem alternatives *before* lengthening. In particular, B163
uses the label jas even when Fruit has already replaced jas with śi.
B163's treatment of other singular operations is outside this comparison.

As in Fruit, the front of the stem is fixed. A front is an arbitrary list
of phones for the structural results. Lexical eligibility and absence of
further changes such as ṇatva are assumptions for linguistic use. The
concrete phala check also uses Fruit's conservative whole-word guard.
See Scharf's example and the Kāśikā passages cited in the three imports.
https://sanskrit.uohyd.ac.in/Symposium/papers/scharf.pdf#page=5
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.72.htm
-/

namespace Panini.Integration.Nasal

open Batch
open Batch.B163 (Phone Stem)

/-- B163 returns its input on a vowelless host, whereas Substitution
reports failure. Compare the two computations with that guard explicit. -/
-- coverage: 1.1.47 | placement_eq | One pronounced mit segment on any B163 host with an explicit vowel guard.
-- connects: Panini.Batch.B163 | Panini.Substitution | placement_eq | Agreement of the two last-vowel algorithms on all phone lists.
theorem placement_eq (xs : Stem) (inserted : Phone) :
    Substitution.augment B163.vowel .mit [inserted] xs =
      if xs.any B163.vowel then some (B163.insertAfterVowel inserted xs) else none := by
  change Substitution.afterLast _ _ _ = _
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases ht : xs.any B163.vowel <;> cases hx : B163.vowel x <;>
      simp [Substitution.afterLast, ih, B163.insertAfterVowel, ht, hx]

def shortA : Phone := .listed .a
def dental : Phone := .listed .n

def stem (front : Stem) : Stem := front ++ [shortA]

def place (xs : Stem) : Option Stem :=
  Substitution.augment B163.vowel .mit [dental] xs

/-- Defaulting a failed placement to the original host reconciles
the two APIs, including on the empty and consonant-only lists. -/
theorem placement_default (xs : Stem) :
    (place xs).getD xs = B163.num xs := by
  rw [place, placement_eq]
  cases ha : xs.any B163.vowel with
  | true => rfl
  | false =>
    cases xs with
    | nil => rfl
    | cons x rest =>
      rw [List.any_cons] at ha
      obtain ⟨hx, hr⟩ := Bool.or_eq_false_iff.mp ha
      simp [B163.num, B163.insertAfterVowel, hx, hr]

theorem place_short (front : Stem) :
    place (stem front) = some (B163.num (stem front)) ∧
    B163.num (stem front) = front ++ [shortA, dental] := by
  have hv : B163.vowel shortA = true := by decide
  have ha : (stem front).any B163.vowel = true := by simp [stem, List.any_append, hv]
  refine ⟨?_, B163.num_at_last_vowel front [] shortA hv rfl⟩
  rw [place, placement_eq, if_pos ha]
  rfl

/-- Translate the three original nominative labels. -/
def ending : Fruit.Number → B163.Ending
  | .singular => .su
  | .dual => .au
  | .plural => .jas

def originalLabel : Fruit.Ending → Option B163.Ending
  | .su => some .su
  | .au => some .au
  | .jas => some .jas
  | _ => none

-- coverage: 4.1.2 | attached_label | Translate the first actual nominative attachment for each of Fruit's numbers.
-- connects: Panini.Fruit | Panini.Batch.B163 | attached_label | Read the original nominative label from the head of Fruit's trace.
theorem attached_label (n : Fruit.Number) :
    (Fruit.trace n).head?.bind (fun e => originalLabel e.2.ending) = some (ending n) := by
  rw [(Fruit.first_triplet n).1]
  cases n <;> rfl

-- coverage: 1.1.42 | strong_iff | The strong neuter nominative in B163 is exactly the one classified in Fruit.
-- connects: Panini.Batch.B163 | Panini.Fruit | strong_iff | Original endings and the designation after marker removal agree.
theorem strong_iff (n : Fruit.Number) :
    B163.strong true (ending n) = true ↔
      Fruit.Rule.classify ∈ (Fruit.trace n).map Prod.fst := by
  rw [(Fruit.dual_plural_contrast n).2.1]
  cases n <;> decide

/-- Expand Fruit's boundary to a whole stem, keeping quantity explicit. -/
def expand (front : Stem) (s : Fruit.State) : Stem :=
  let v : Phone := match s.vowel with
    | .a => shortA
    | .longA => .aa
    | .e => .listed .e
  front ++ (v :: if s.nasal then [dental] else [])

/-- Inspect the state produced by the insertion step, leaving the
original stem unchanged if this trace has no insertion. -/
def fruitChoice (front : Stem) (n : Fruit.Number) : Stem :=
  let event := (Fruit.trace n).find? (fun e => e.1 == .insertNum)
  (event.map (fun e => expand front e.2)).getD (stem front)

/-- The 7.1.73 trigger in neuterBase cannot apply to a final short a.
Thus strength of the original ending suffices to request placement here. -/
def placedChoice (front : Stem) (n : Fruit.Number) : Option Stem :=
  if B163.strong true (ending n) then place (stem front) else some (stem front)

theorem batch_choice (front : Stem) (n : Fruit.Number) :
    B163.neuterBase (stem front) (ending n) =
      B163.one (if n = .plural then B163.num (stem front) else stem front) := by
  have hv : B163.vowel shortA = true := by decide
  have hi : B163.ik shortA = false := by decide
  cases n <;> simp [B163.neuterBase, ending, B163.strong, stem, List.getLast?_append, hv, hi]

theorem fruit_choice (front : Stem) (n : Fruit.Number) :
    fruitChoice front n = if n = .plural then front ++ [shortA, dental] else stem front := by
  cases n <;> rfl

-- coverage: 7.1.72 | insert_agreement | All three neuter short-a nominative numbers at the num step before lengthening.
-- connects: Panini.Batch.B163 | Panini.Fruit | insert_agreement | B163's sole stem equals the expanded insertion state or unchanged stem.
-- connects: Panini.Substitution | Panini.Fruit | insert_agreement | Conditional mit placement agrees with the actual Fruit trace for each number.
theorem insert_agreement (front : Stem) (n : Fruit.Number) :
    B163.neuterBase (stem front) (ending n) = B163.one (fruitChoice front n) ∧
    placedChoice front n = some (fruitChoice front n) := by
  obtain ⟨hp, hn⟩ := place_short front
  rw [batch_choice, fruit_choice, hn]
  cases n <;> simp [placedChoice, ending, B163.strong, hp, hn]

/-- An unchanged alternative and an augmented one differ even when
the front contains copies of the nasal. -/
theorem inserted_iff (front : Stem) (n : Fruit.Number) :
    B163.neuterBase (stem front) (ending n) = B163.one (front ++ [shortA, dental]) ↔
      n = .plural := by
  rw [(insert_agreement front n).1, fruit_choice]
  cases n <;> simp [B163.one, stem]

/-!
## Running the plural with an independently supplied insertion

Take the first four actual steps of Fruit, through classification. Test
a proposed stem against the entire B163 output. Transfer its last phone
to the nasal field of the current Fruit state and resume Fruit for one
step. No comparison with a known Fruit trace occurs in the program.
-/
def replay (front candidate : Stem) : Option Fruit.Trace :=
  if B163.neuterBase (stem front) (ending .plural) = B163.one candidate then
    let first := Fruit.run 4 (Fruit.start .plural)
    first.getLast?.map fun event =>
      let t := { event.2 with nasal := candidate.getLast? == some dental }
      first ++ (.insertNum, t) :: Fruit.run 1 t
  else none

theorem replay_eq (front candidate : Stem) :
    replay front candidate =
      if candidate = front ++ [shortA, dental] then some (Fruit.trace .plural) else none := by
  have h : B163.neuterBase (stem front) (ending .plural) =
      B163.one (front ++ [shortA, dental]) := (inserted_iff front .plural).mpr rfl
  rw [replay, h]
  by_cases he : candidate = front ++ [shortA, dental]
  · subst candidate
    have hs : (front ++ [shortA, dental]).getLast? = some dental := by
      simp [List.getLast?_append]
    rw [if_pos rfl, if_pos rfl, hs]
    rfl
  · simp [B163.one, he, Ne.symm he]

/-- The candidate for replay is generated by 1.1.47 on the stem alone. -/
def pluralTrace (front : Stem) : Option Fruit.Trace :=
  (place (stem front)).bind (replay front)

-- coverage: 6.4.8 | complete_plural | The accepted insertion feeds lengthening in the complete short-a plural trace.
-- connects: Panini.Batch.B163 | Panini.Fruit | complete_plural | Replaying the accepted B163 stem between classification and lengthening checks exactly the complete Fruit trace.
-- connects: Panini.Substitution | Panini.Fruit | complete_plural | The marked augment supplies the candidate for the intermediate insertion.
theorem complete_plural (front : Stem) :
    pluralTrace front = some (Fruit.trace .plural) ∧
      ∀ xs, pluralTrace front = some xs ↔ Fruit.complete (Fruit.start .plural) xs = true := by
  obtain ⟨hp, hn⟩ := place_short front
  have ht : pluralTrace front = some (Fruit.trace .plural) := by
    rw [pluralTrace, hp, hn, Option.some_bind, replay_eq, if_pos rfl]
  exact ⟨ht, fun xs => by rw [ht, Fruit.complete_iff, Option.some.injEq, eq_comm]⟩

/-- No insertion anywhere before the final a can pass replay. -/
theorem too_early (pre rest : Stem) :
    replay (pre ++ rest) ((pre ++ dental :: rest) ++ [shortA]) = none := by
  rw [replay_eq]
  apply if_neg
  intro eq
  have h := congrArg List.getLast? eq
  simp only [List.getLast?_append] at h
  change some shortA = some dental at h
  exact (by decide : some shortA ≠ some dental) h

/-- Including the attached i in the host moves n to the far side of i.
It cannot produce the expanded insertion state followed by that ending. -/
theorem wrong_host (front : Stem) :
    place (stem front ++ [.listed .i]) ≠
      some (fruitChoice front .plural ++ [.listed .i]) := by
  have h : place (stem front ++ [.listed .i]) =
      some (stem front ++ [.listed .i, dental]) :=
    Substitution.mit_at_last_vowel (stem front) [] (.listed .i) (by decide) (by simp)
  rw [h, fruit_choice]
  simp [stem, dental]

/-- A vowel-final example cannot distinguish the k and m placement
rules. An s-final host with a penultimate a does distinguish them. -/
theorem placement_contrast (front : Stem) :
    place (stem front) = Substitution.augment B163.vowel .kit [dental] (stem front) ∧
    place (front ++ [shortA, .listed .s]) ≠
      Substitution.augment B163.vowel .kit [dental] (front ++ [shortA, .listed .s]) := by
  refine ⟨Substitution.mit_eq_kit front shortA (by decide), ?_⟩
  have hs : place (front ++ [shortA, .listed .s]) =
      some (front ++ [shortA, dental, .listed .s]) :=
    Substitution.mit_at_last_vowel front [.listed .s] shortA (by decide)
      (by simp only [List.forall_mem_singleton]; decide)
  rw [hs]
  simp [Substitution.augment, dental]

/-!
## From phones to the Fruit spelling interface

The spelling direction needs no tokenization. In particular ph is a
single phone. Distinct lists need not have distinct concatenated spellings.
-/
def iast : Phone → String
  | .aa => "ā" | .ii => "ī" | .uu => "ū" | .rr => "ṝ"
  | .listed sound => match sound with
    | .a => "a" | .i => "i" | .u => "u" | .«ṛ» => "ṛ" | .«ḷ» => "ḷ"
    | .e => "e" | .o => "o" | .ai => "ai" | .au => "au"
    | .h => "h" | .y => "y" | .v => "v" | .r => "r" | .l => "l"
    | .«ñ» => "ñ" | .m => "m" | .«ṅ» => "ṅ" | .«ṇ» => "ṇ" | .n => "n"
    | .jh => "jh" | .bh => "bh" | .gh => "gh" | .«ḍh» => "ḍh" | .dh => "dh"
    | .j => "j" | .b => "b" | .g => "g" | .«ḍ» => "ḍ" | .d => "d"
    | .kh => "kh" | .ph => "ph" | .ch => "ch" | .«ṭh» => "ṭh" | .th => "th"
    | .c => "c" | .«ṭ» => "ṭ" | .t => "t" | .k => "k" | .p => "p"
    | .«ś» => "ś" | .«ṣ» => "ṣ" | .s => "s"

def spell (xs : Stem) : String := String.join (xs.map iast)

def pluralForm (front : Stem) : Option String := do
  let events ← pluralTrace front
  let (_, last) ← events.getLast?
  return spell front ++ last.tail

theorem plural_form (front : Stem) :
    pluralForm front = some (Fruit.form (spell front) .plural) ∧
    pluralForm front = some (spell front ++ "āni") := by
  rw [pluralForm, (complete_plural front).1]
  exact ⟨rfl, rfl⟩

-- coverage: 1.4.21 | counted_iff | For every short-a input passing Fruit's guard, exactly counts at least three realize the reconstructed plural.
-- connects: Panini.Batch.B163 | Panini.Fruit | counted_iff | Spell a B163 front and compare the replayed plural with the guarded number-sensitive derivation.
theorem counted_iff (front : Stem) (k : Nat)
    (hb : Fruit.base? (spell front ++ "a") = some (spell front)) :
    Fruit.derive? (spell front ++ "a") k = pluralForm front ↔ 3 ≤ k := by
  rw [(plural_form front).1, Fruit.derive_iff hb, (Fruit.number_iff k).2.2]

def phal : Stem := [.listed .ph, shortA, .listed .l]

-- coverage: 7.1.20 | phala_check | The phala trace substitutes śi for nominative plural jas before the shared insertion step.
theorem phala_check :
    pluralTrace phal = some
      [(.attach, { ending := .jas }), (.replaceJas, { ending := .shortShi }),
       (.eraseMarker, { ending := .shortI }), (.classify, { ending := .strongI }),
       (.insertNum, { nasal := true, ending := .strongI }),
       (.lengthen, { vowel := .longA, nasal := true, ending := .strongI })] ∧
    pluralForm phal = some "phalāni" ∧
    Fruit.derive? "phala" 3 = pluralForm phal := by
  refine ⟨?_, ?_, (counted_iff phal 3 (by decide)).mpr (by decide)⟩
  · rw [(complete_plural phal).1, Fruit.plural_steps]
  · rw [(plural_form phal).2]
    rfl

/-- Controls for the two ineligible numbers, duplicate insertion, and
the different failure conventions on a host without a vowel. -/
theorem exclusions :
    B163.neuterBase (stem phal) (ending .singular) ≠ B163.one (phal ++ [shortA, dental]) ∧
    B163.neuterBase (stem phal) (ending .dual) ≠ B163.one (phal ++ [shortA, dental]) ∧
    replay phal (phal ++ [shortA, dental, dental]) = none ∧
    place [.listed .k, .listed .t] = none ∧
    B163.num [.listed .k, .listed .t] = [.listed .k, .listed .t] := by
  rw [Ne, Ne, inserted_iff, inserted_iff, replay_eq]
  decide

end Panini.Integration.Nasal
