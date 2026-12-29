import Panini.Batch.B013
import Panini.Batch.B175
import Panini.Priority

/-!
# A short-a stem before bhyām, bhyas and su

This compares the equal-strength, later-rule calculation of B013 with
the SLP1 rewrite of B175 and the scored candidates of Conflict. We use
the analyses and worked examples cited in those modules. The comparison
ends before later phonology, including ṣatva and visarga. The extra
surface tests below use only the separate rendering supplied by Conflict.

The initial must be visible at the same stage. B013 describes original
endings after marker deletion, whereas B175 can already see substitutions.
The local comparison therefore requires agreement on initial and plurality.
It does not license an arbitrary stem and affix as a grammatical pair.
-/

namespace Panini.Integration.Competition

open Batch Conflict Conflict.Rule

/-- The fields read by the two nominal stem rules at the same boundary. -/
def Aligned (s : B013.Sup) (a : B175.Affix) : Prop :=
  a.kind.nominal = true ∧ decide (a.kind = .sup .pl) = s.plural ∧
    a.first = B175.code s.initial

-- coverage: 7.3.102 | eligibility | For matched nominal inputs the yaÑ condition agrees before either stem operation is selected.
-- coverage: 7.3.103 | eligibility | At the same visible initial and plurality the two plural jhaL tests agree.
-- connects: Panini.Batch.B013 | Panini.Batch.B175 | eligibility | The two options in B013 have exactly the guards used in B175.aReplacement.
theorem eligibility {s : B013.Sup} {a : B175.Affix} (h : Aligned s a) :
    ((a.sarva || a.kind.nominal) && B175.yanj.contains a.first) =
      (B013.lengthening s).isSome ∧
    (decide (a.kind = .sup .pl) && B175.jhal.contains a.first) =
      (B013.raising s).isSome := by
  rcases h with ⟨nom, pl, first⟩
  rw [nom, Bool.or_true, Bool.true_and, pl, first]
  cases s <;> decide

def vowel : Option B013.Change → Vowel
  | none => .a
  | some .lengthen => .longA
  | some .raise => .e

def slp : Vowel → Char
  | .a => 'a'
  | .longA => 'A'
  | .e => 'e'

-- coverage: 1.4.2 | local_resolution | In the modeled equal-strength competition the later choice gives B175's vowel on every aligned nominal input.
-- connects: Panini.Batch.B013 | Panini.Batch.B175 | local_resolution | The actual short-a rewrite preserves the prefix and realizes the selected change, including no change.
theorem local_resolution (xs : B175.Phones) {s : B013.Sup} {a : B175.Affix}
    (h : Aligned s a) :
    B175.aStem (xs ++ ['a']) a = xs ++ [slp (vowel (B013.chosenChange s))] := by
  have result : B175.aReplacement a = slp (vowel (B013.chosenChange s)) := by
    unfold B175.aReplacement
    rw [(eligibility h).1, (eligibility h).2]
    cases s <;> decide
  simp [B175.aStem, result]

/-- The three endings shared by the worked examples. -/
inductive Shared where
  | bhyam | bhyas | su
  deriving DecidableEq, Repr

def Shared.sup : Shared → B013.Sup
  | .bhyam => .instrDu
  | .bhyas => .datPl
  | .su => .locPl

def Shared.ending : Shared → Ending
  | .bhyam => .bhyam
  | .bhyas => .bhyas
  | .su => .su

def Shared.affix : Shared → B175.Affix
  | .bhyam => { kind := .sup .du, first := 'B', rest := "yAm".toList }
  | .bhyas => { kind := .sup .pl, first := 'B', rest := "yas".toList }
  | .su => { kind := .sup .pl, first := 's', rest := ['u'] }

theorem aligned (u : Shared) : Aligned u.sup u.affix := by
  unfold Aligned
  cases u <;> decide

def asRule : B013.Change → Rule
  | .lengthen => .lengthen
  | .raise => .raise

-- connects: Panini.Batch.B013 | Panini.Conflict | candidates_agree | On all three inputs, converting the proposed changes gives precisely Conflict's candidate list.
theorem candidates_agree (u : Shared) :
    candidates (start u.ending) =
      [B013.lengthening u.sup, B013.raising u.sup].filterMap
        (fun opt => opt.map (fun pair => asRule pair.2)) := by
  cases u <;> decide

def selected (u : Shared) : State := ⟨vowel (B013.chosenChange u.sup), u.ending⟩

-- connects: Panini.Batch.B013 | Panini.Conflict | selection_iff | Only bhyas constrains the relative scores when all ties are retained.
theorem selection_iff (p : Priority) (u : Shared) :
    outcomes p (start u.ending) = [selected u] ↔
      (u = .bhyas → p lengthen < p raise) := by
  cases u with
  | bhyam => exact ⟨fun _ h => Shared.noConfusion h, fun _ => (controls p).1⟩
  | bhyas => exact (bhyas_iff p).trans (by simp)
  | su => exact ⟨fun _ h => Shared.noConfusion h, fun _ => (controls p).2⟩

/-- SLP1 at the stem–affix boundary. No vowel sandhi is applied. -/
def citation : Ending → B175.Phones
  | .bhis => "Bis".toList
  | .bhyas => "Byas".toList
  | .bhyam => "ByAm".toList
  | .su => "su".toList
  | .ais => "Es".toList

def word (xs : B175.Phones) (s : State) : B175.Phones :=
  xs ++ (slp s.vowel :: citation s.ending)

private theorem word_inj (xs : B175.Phones) (s t : State) (h : word xs s = word xs t) :
    s = t := by
  have vowels : ∀ v w, slp v = slp w → v = w := by
    intro v w
    cases v <;> cases w <;> decide
  have citations : ∀ u v, citation u = citation v → u = v := by
    intro u v
    cases u <;> cases v <;> decide
  have parts := List.cons.inj (List.append_cancel_left h)
  cases s
  cases t
  rw [State.mk.injEq]
  exact ⟨vowels _ _ parts.1, citations _ _ parts.2⟩

-- connects: Panini.Batch.B013 | Panini.Batch.B175 | selected_word | Each chosen stem change yields the complete unsandhied output of withEnding for every stem prefix.
theorem selected_word (xs : B175.Phones) (u : Shared) :
    word xs (selected u) = B175.withEnding (xs ++ ['a']) u.affix := by
  rw [B175.withEnding, local_resolution xs (aligned u), List.append_assoc]
  cases u <;> rfl

/-- Ties are observable because the outcomes differ at the stem vowel. -/
theorem bhyas_outcomes (p : Priority) :
    outcomes p (start .bhyas) =
      if p lengthen < p raise then [⟨.e, .bhyas⟩]
      else if p raise < p lengthen then [⟨.longA, .bhyas⟩]
      else [⟨.longA, .bhyas⟩, ⟨.e, .bhyas⟩] := by
  simp only [outcomes, bhyas_candidates, List.filter_cons, List.all_cons,
    List.all_nil, List.filter_nil, Bool.and_eq_true, decide_eq_true_eq, Nat.le_refl,
    true_and, and_true]
  repeat' split
  all_goals first | rfl | omega

-- coverage: 7.3.102 | common_words_iff | Comparing whole words preserves lengthening on bhyām while testing its competition on bhyas.
-- coverage: 7.3.103 | common_words_iff | The plural changes on bhyas and su match exactly for priorities with raising above lengthening.
-- connects: Panini.Batch.B175 | Panini.Conflict | common_words_iff | Equality after actual affix concatenation characterizes the admissible relative scores for all prefixes.
theorem common_words_iff (p : Priority) (xs : B175.Phones) :
    (∀ u : Shared, (outcomes p (start u.ending)).map (word xs) =
      [B175.withEnding (xs ++ ['a']) u.affix]) ↔ p lengthen < p raise := by
  constructor
  · intro all
    have one := all .bhyas
    rw [← selected_word] at one
    have eq : outcomes p (start .bhyas) = [selected .bhyas] :=
      (List.map_inj_right (word_inj xs)).mp one
    exact (selection_iff p .bhyas).mp eq rfl
  · intro lt u
    rw [(selection_iff p u).mpr (fun _ => lt), List.map_singleton, selected_word]

/-- This alternative still selects the reference suffix on bhis. -/
def reversed : Priority
  | replace => 2
  | lengthen => 1
  | raise => 0

-- connects: Panini.Priority | Panini.Batch.B175 | tests_iff | The bhyas surface test alone is necessary and sufficient for all three local word predictions.
-- connects: Panini.Priority | Panini.Batch.B013 | tests_iff | Any test list omitting bhyas admits a reversal of the equal-strength choice on that input.
theorem tests_iff (tests : List Ending) :
    (∀ p, PriorityStudy.Matches tests p →
      (∀ u : Shared, outcomes p (start u.ending) =
        [⟨vowel (B013.chosenChange u.sup), u.ending⟩]) ∧
      (∀ xs (u : Shared), (outcomes p (start u.ending)).map (word xs) =
        [B175.withEnding (xs ++ ['a']) u.affix])) ↔ Ending.bhyas ∈ tests := by
  constructor
  · intro h
    by_cases present : Ending.bhyas ∈ tests
    · exact present
    · have pass : PriorityStudy.Matches tests reversed :=
        (PriorityStudy.matches_iff tests reversed).mpr
          ⟨fun _ => by decide, fun hu => absurd hu present⟩
      exact absurd ((selection_iff reversed .bhyas).mp ((h reversed pass).1 _) rfl) (by decide)
  · intro present p pass
    have order : p lengthen < p raise := by
      have good := ((PriorityStudy.matches_iff tests p).mp pass).2 present
      by_cases lt : p lengthen < p raise
      · exact lt
      · by_cases gt : p raise < p lengthen <;>
          simp [forms, bhyas_outcomes, lt, gt, display, Vowel.text] at good
    exact ⟨fun u => (selection_iff p u).mpr (fun _ => order),
      fun xs => (common_words_iff p xs).mpr order⟩

/-! ## Limits of the comparison -/

/-- B175 explicitly allows the dative singular substitute ya as input.
The original ending recorded in B013 has initial e at its own stage. -/
def dativeYa : B175.Affix := { kind := .sup .sg, first := 'y', rest := ['a'] }

-- connects: Panini.Batch.B013 | Panini.Batch.B175 | stage_matters | A supplied ya and the original dative singular differ in initial and in the short-a decision.
theorem stage_matters (xs : B175.Phones) :
    B013.Sup.initial .datSg = .e ∧ B013.chosenChange .datSg = none ∧
    ¬ Aligned .datSg dativeYa ∧ B175.aStem (xs ++ ['a']) dativeYa = xs ++ ['A'] := by
  refine ⟨rfl, by decide, ?_, ?_⟩
  · unfold Aligned
    decide
  · exact B175.nominalLength xs dativeYa .sg (by decide) rfl (by decide)

/-- A diagnostic input to the stem operation alone. B175 does not decide
whether bhis should have been replaced by ais. -/
def unreplacedBhis : B175.Affix := { kind := .sup .pl, first := 'B', rest := "is".toList }

-- connects: Panini.Priority | Panini.Batch.B175 | raw_bhis_iff | A visible unchanged bhis gives the stem-only result exactly when raising beats both other candidates.
theorem raw_bhis_iff (p : Priority) (xs : B175.Phones) :
    (outcomes p (start .bhis)).map (word xs) =
      [B175.withEnding (xs ++ ['a']) unreplacedBhis] ↔
      p lengthen < p raise ∧ p replace < p raise := by
  have raw : (outcomes serial (start .bhis)).map (word xs) =
      [B175.withEnding (xs ++ ['a']) unreplacedBhis] := by
    have winner : outcomes serial (start .bhis) = [⟨.e, .bhis⟩] := by decide
    rw [winner, B175.withEnding, B175.pluralJhal xs unreplacedBhis rfl (by decide),
      List.append_assoc]
    rfl
  rw [← raw, List.map_inj_right (word_inj xs), PriorityStudy.winners_iff]
  simp [bhis_candidates, serial]
  omega

-- coverage: 7.1.9 | fitting_bhis_differs | For a fitting priority on an ordinary short-a stem, the ais outcome excludes the unreplaced bhis calculation.
-- connects: Panini.Conflict | Panini.Batch.B175 | fitting_bhis_differs | A ranking fitting both targets cannot be extended by treating bhis as a fixed visible ending.
theorem fitting_bhis_differs {p : Priority} (h : Fits p) (xs : B175.Phones) :
    (outcomes p (start .bhis)).map (word xs) ≠
      [B175.withEnding (xs ++ ['a']) unreplacedBhis] := by
  intro same
  exact Nat.lt_asymm ((priority_iff p).mp h).2 ((raw_bhis_iff p xs).mp same).2

def tied : Priority
  | replace => 1
  | lengthen | raise => 0

-- connects: Panini.Batch.B175 | Panini.Conflict | changed_policies | On vṛkṣa with bhyas, reversing the scores or tying them changes the list of possible words.
theorem changed_policies :
    B175.withEnding "vfkza".toList Shared.bhyas.affix = "vfkzeByas".toList ∧
    (outcomes serial (start .bhyas)).map (word "vfkz".toList) = ["vfkzeByas".toList] ∧
    (outcomes reversed (start .bhyas)).map (word "vfkz".toList) = ["vfkzAByas".toList] ∧
    (outcomes tied (start .bhyas)).map (word "vfkz".toList) =
      ["vfkzAByas".toList, "vfkzeByas".toList] ∧
    outcomes reversed (start .bhis) = [⟨.a, .ais⟩] ∧
    outcomes tied (start .bhis) = [⟨.a, .ais⟩] := by decide

end Panini.Integration.Competition
