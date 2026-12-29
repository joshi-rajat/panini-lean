import Panini.DeclensionPriority
import Panini.Certified.VowelStrength
import Panini.Certified.EndingChanges

/-!
# From live endings to the small priority experiment

The small experiment treats ordinary, non-deictic forms with live
endings, or the result after one edit. Test its candidate set directly
against the three local decision procedures. A prefix can have any length.
For the second result, distinguish plain idam and adas as in 7.1.11
and use arbitrary analyses of the word before the edits. The Vedic
distribution of 7.1.10 and the later history of deictics are outside
these queries. All these claims concern eligibility at one stage.
-/
namespace Panini.Conflict.Transfer.Live

open Rule
open Batch
open Certified.EndingChanges (Instrumental aisRun bhisRun AStem Plain exactAis exactBhis)
open Certified.VowelStrength (Query Last change nominal pluralE sharedInitial)
open Certified.Designations (later)

def stemCode : Vowel → Char
  | .a => 'a'
  | .longA => 'A'
  | .e => 'e'

/-- A changed ending is no longer a live bhis target. -/
def slot : Ending → Option B161.Sup
  | .bhis => some .bhis
  | .bhyas => some .bhyas
  | .bhyam => some .bhyAm
  | .su => some .sup
  | .ais => none

def suffixEdit (xs : List Char) (s : State) :=
  (slot s.ending).any fun e =>
    aisRun ⟨xs ++ [stemCode s.vowel], e, none, [], ['E','s']⟩

/-- Flatten vowel length only in the right-hand inventory. The left
side still distinguishes short a, long ā and e. The fragment never
queries other ending classes or the deleted markers. -/
def boundary (v : Last) (u : Ending) : Query :=
  { last := v
    ending := match u with
      | .bhyam => .du .other
      | _ => .pl .other
    right := match u with
      | .bhis => [.bh,.i,.s]
      | .bhyas => [.bh,.y,.a,.s]
      | .bhyam => [.bh,.y,.a,.m]
      | .su => [.s,.u]
      | .ais => [.ai,.s]
    proposed := {} }

def stemEdits (s : State) := boundary (match s.vowel with
  | .a => .a | .longA => .aa | .e => .other) s.ending

def localTest (xs : List Char) (s : State) : Rule → Bool
  | .replace => suffixEdit xs s
  | .lengthen => nominal {stemEdits s with proposed := change .aa}
  | .raise => pluralE {stemEdits s with proposed := change .e}

-- coverage: 7.1.9 | faithful | Compare actual suffix replacement and both stem changes with the small ordinary model for all its states and arbitrary stem prefixes.
-- connects: Panini.Certified.EndingChanges | Panini.Certified.VowelStrength | faithful | Compare the three underlying decision procedures on every state in the four-ending study, including the states after edits.
theorem faithful (xs : List Char) (s : State) (r : Rule) :
    localTest xs s r = enabled s r := by
  obtain ⟨v,u⟩ := s
  cases r with
  | replace =>
    cases u <;> cases v <;>
      simp [localTest, suffixEdit, slot, aisRun, Certified.EndingChanges.hasBhis,
        Certified.EndingChanges.kind, stemCode, enabled] <;> decide
  | lengthen => cases u <;> cases v <;> rfl
  | raise => cases u <;> cases v <;> rfl

def liveChoices (xs : List Char) (s : State) := rules.filter (localTest xs s)

theorem same_choices (xs : List Char) (s : State) :
    liveChoices xs s = candidates s := by
  rw [liveChoices, funext (faithful xs s)]
  rfl

def pick (xs : List Char) (slots : Bool) (s : State) :=
  let rs := liveChoices xs s
  (rs.filter fun r => !(rs.any (displaced slots s r))).map (effect s)

-- coverage: 1.4.2 | from_local_rules | Apply the specified two-stage decision to the three local candidate tests for mantraiḥ and mantrebhyaḥ.
-- connects: Panini.DeclensionPriority | Panini.Certified.VowelStrength | from_local_rules | Reconstruct both unique outcomes with the explicit prior strict-inclusion preference.
theorem from_local_rules (slots : Bool) :
    (pick "mantr".toList slots (start .bhis)).map (display "mantr") = [some "mantraiḥ"] ∧
    (pick "mantr".toList slots (start .bhyas)).map (display "mantr") = [some "mantrebhyaḥ"] := by
  simp only [pick, same_choices]
  exact two_forms slots

/-- Change only the hypothesized output when testing either prescription. -/
def replaceable (q : Instrumental) : Bool := aisRun {q with output := ['E','s']}
def retained (q : Instrumental) : Bool := bhisRun {q with output := ['B','i','s']}

def input (q : Instrumental) : Query :=
  boundary (if q.stem.getLast? == some 'a' then .a else .other) .bhis

def lengthenable (q : Instrumental) :=
  q.ending == .bhis && nominal {input q with proposed := change .aa}
def raisable (q : Instrumental) :=
  q.ending == .bhis && pluralE {input q with proposed := change .e}

-- coverage: 7.3.102 | overlap | Both stem edits are available exactly on a short-a input with unchanged bhis in this comparison.
-- coverage: 7.3.103 | overlap | Use the shared-initial theorem to characterize the intersection before either edit.
theorem overlap (q : Instrumental) :
    (lengthenable q = true ∧ raisable q = true) ↔ AStem q := by
  simp only [lengthenable, raisable, Bool.and_eq_true, beq_iff_eq, AStem]
  rw [and_and_and_comm, and_self, sharedInitial]
  have h : (input q).last = .a ↔ ∃ xs, q.stem = xs ++ ['a'] := by
    change (if q.stem.getLast? == some 'a' then Last.a else Last.other) = Last.a ↔ _
    rw [← List.getLast?_eq_some_iff]
    split <;> simp_all
  rw [h]
  have k : ∃ k, (input q).ending = .pl k := ⟨.other, rfl⟩
  exact and_congr_right fun _ => ⟨fun w => w.1,
    fun w => ⟨w,k,.bh,[.i,.s],rfl,Or.inr rfl⟩⟩

-- coverage: 7.1.11 | split | The two overlapping stem proposals partition into ordinary replacement and the deictic prohibition. The two ending judgments cannot both apply.
-- connects: Panini.Certified.EndingChanges | Panini.Certified.VowelStrength | split | Reconcile the deictic prohibition with the intersection of both stem proposals for arbitrary input analyses.
theorem split (q : Instrumental) :
    ((lengthenable q = true ∧ raisable q = true) ↔
       replaceable q = true ∨ retained q = true) ∧
    ¬ (replaceable q = true ∧ retained q = true) := by
  simp only [overlap, replaceable, retained, exactAis.iff_spec, exactBhis.iff_spec,
    Certified.EndingChanges.Ais, Certified.EndingChanges.Bhis, and_true, AStem, Plain]
  constructor
  · constructor
    · intro a
      by_cases h : (q.deictic = some .idam ∨ q.deictic = some .adas) ∧ 'k' ∉ q.inserts
      · exact Or.inr ⟨a,h⟩
      · exact Or.inl ⟨a,h⟩
    · rintro (h|h) <;> exact h.1
  · exact fun h => h.1.2 h.2.2

/-- Tests are labelled by fresh cell numbers. No distinctness is required. -/
def extra (testCell : Instrumental → Bool) (samples : List (Nat × Instrumental)) :=
  (samples.filter fun p => testCell p.2).map Prod.fst

-- coverage: 1.4.2 | stable | No finite collection of extra live bhis analyses can give 7.1.9 a new opportunity independent of 7.3.103 at this stage.
-- connects: Panini.DeclensionPriority | Panini.Certified.EndingChanges | stable | The distinguishing cells required to change this comparison cannot arise from extra ordinary bhis inputs under the three local guards.
theorem stable (slots : Bool) (samples : List (Nat × Instrumental)) :
    later (test slots (start .bhis) replace raise
      (extra replaceable samples) (extra raisable samples)) = false := by
  rw [← Bool.not_eq_true, new_evidence]
  rintro ⟨_,i,hi,miss⟩
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp hi
  obtain ⟨mem,accepted⟩ := List.mem_filter.mp hp
  have h := ((split p.2).1.mpr (Or.inl accepted)).2
  exact miss (List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨mem,h⟩,eq⟩)

end Panini.Conflict.Transfer.Live
