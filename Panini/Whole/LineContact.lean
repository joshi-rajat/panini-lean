import Panini.Whole.ApproachGrammar
import Panini.Integration.Engine

/-!
# A line of arbitrary length with underlying -as

Each input is a supplied ordinary consonant-initial masculine
short-a stem with a singular nominative analysis. Adjacent words
are in contact, with pause at the right edge. No lexical exceptions
or compounds here. We check pronunciation, not whether the list
makes a meaningful sentence.
-/

namespace Panini.Whole.Line
open Approach Batch

structure Entry where
  stem : Stem
  onset : Consonant stem

structure Cell where
  entry : Entry
  result : Option String := none

abbrev State := List Cell

def initial (xs : List Entry) : State := xs.map fun x => ⟨x,none⟩

/-- For a one-phone body the next phone is still part of the
window. In every reachable state it is either a or o, even if
later phones of the ending cannot be stored in B126. -/
def nextVowel (c : Cell) : B126.Phone :=
  if c.result = some "o" then .p .o else .p .a

def compute (b : String) : State → List String
  | [] => Khar.Edge.say b []
  | c :: _ => joins b c.entry.stem [nextVowel c]

def predict : State → List String
  | [] => ["aḥ"]
  | c :: _ => table c.entry.stem

theorem contact (b : String) (s : State) :
    compute b s = (predict s).map (b ++ ·) := by
  cases s with
  | nil =>
    have w : Khar.Edge.next {body := b,right := []} = none := rfl
    unfold compute Khar.Edge.say
    rw [Khar.Edge.ordinary _ w,Ru.actual,Ru.schedule]
    change [b ++ ("aḥ" ++ "")] = [b ++ "aḥ"]
    simp
  | cons c cs =>
    rw [compute,predict]
    exact detach _ _ _ c.entry.onset (by unfold nextVowel; split <;> rfl)

def changes (s : State) := compute "" s

theorem changed (s : State) : changes s = predict s := by
  simp [changes,contact]

theorem neighbor (c : Cell) (s : State) (z : String) :
    changes ({c with result := some z} :: s) = changes (c :: s) := by
  rw [changed,changed]
  rfl

theorem size (s : State) : Small (predict s) := by
  cases s with
  | nil => exact Or.inl ⟨_,rfl⟩
  | cons => exact small _

theorem live (s : State) : ∃ z, z ∈ changes s := by
  rw [changed]
  rcases size s with ⟨_,e⟩|⟨_,_,e,_⟩ <;> rw [e] <;> exact ⟨_,List.mem_cons_self⟩

/-- Each possible ending at a site starts with exactly the vowel
that the left neighbor is told to read. -/
theorem initial_sound (c : Cell) (s : State) {z : String} (h : z ∈ changes s) :
    z.data.head? = (Ru.spell [nextVowel {c with result := some z}]).data.head? := by
  rw [changed] at h
  have shape : z = "o" ∨ z.data.head? = some 'a' := by
    cases s with
    | nil => rw [List.mem_singleton.mp h]; exact .inr rfl
    | cons d ds =>
      rw [predict,table] at h
      split at h
      · unfold hardTable at h
        split at h
        · rw [List.mem_singleton.mp h]; exact .inr rfl
        · split at h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h <;>
            first | (rw [h]; exact .inr rfl) | (rcases h with rfl|rfl <;> exact .inr rfl)
      · exact .inl (List.mem_singleton.mp h)
  by_cases h : z = "o"
  · subst z; rfl
  · rw [shape.resolve_left h]
    unfold nextVowel
    rw [if_neg (by simpa using h)]
    rfl

end Panini.Whole.Line
