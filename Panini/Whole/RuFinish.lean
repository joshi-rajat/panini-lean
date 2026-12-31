import Panini.Whole.RuGrade
import Panini.Whole.RuGlide
import Panini.Grammar.Phonemes
import Panini.Whole.Pass

/-!
# From the underlying ending through both junctions

Take the first two phones from the actual right form. Grammatical
identities, register, quarter indices, and the right vowel's tone
are input annotations. Empty right material represents pause.
-/

namespace Panini.Whole.Ru
open Batch Certified
open B126 (Phone)
open ConsonantChoice (PlaceInText Seen)

structure Site where
  body : String
  right : List Phone := []
  context : Recital := {}
  unj : Bool := false

def Site.onset (i : Site) := i.right.head?
def Site.recital (i : Site) :=
  {i.context with afterA := i.right.tail.head?.map Phone.radical}

def spell (xs : List Phone) := Integration.Nasal.spell (xs.map Grammar.Phonemes.from126)

inductive Treatment where
  | absorb | preserve | beforeHash | breath | glide (v : Voice)
  deriving DecidableEq, Repr

def write (i : Site) : Treatment → String
  | .absorb => i.body ++ ("o" ++ spell i.right.tail)
  | .preserve | .beforeHash => i.body ++ ("o" ++ spell i.right)
  | .breath => i.body ++ ("aḥ" ++ spell i.right)
  | .glide .lost => i.body ++ ("a" ++ spell i.right)
  | .glide _ => i.body ++ ("ay" ++ spell i.right)

def afterU (i : Site) : List Treatment :=
  let xs := [i.body]
  let ys := [spell i.right.tail]
  if i.onset = some (.p .a) then
    let z := vowels i.recital xs ys
    [Treatment.absorb,.preserve].filter fun a =>
      z == some (xs ++ "o" :: (if a = .absorb then ys else "a" :: ys))
  else if normal xs [spell i.right] then [.beforeHash] else []

def afterY (i : Site) : List Treatment :=
  i.onset.toList.flatMap fun r => (voices r i.unj).map Treatment.glide

def finish (i : Site) : Step → List Treatment
  | .u => afterU i
  | .y => afterY i
  | .visarga => [.breath]

def applyRules (p : Policy) (i : Site) :=
  (run p i.body.data i.onset).toList.flatMap (finish i)

def elision (i : Site) :=
  if (blockers i.recital).isEmpty then Treatment.absorb else .preserve

theorem elision_iff (i : Site) :
    (elision i = .absorb ↔ ∀ g, ¬ Reason i.recital g) ∧
    (elision i = .preserve ↔ ∃ g, Reason i.recital g) := by
  simp [elision,clear]
  have k := clear i.recital
  rw [List.isEmpty_iff] at k
  exact ⟨k,fun h => Classical.byContradiction fun m => h (k.mpr fun g j => m ⟨g,j⟩),
    fun ⟨g,h⟩ z => (k.mp z) g h⟩

theorem after_u (i : Site) :
    afterU i = [if i.onset = some (.p .a) then elision i else .beforeHash] := by
  simp only [afterU,grading,if_true]
  split
  · have z := final_o i.recital [i.body] [spell i.right.tail]
    have k := elision_iff i
    simp only [List.filter_cons,List.filter_nil,beq_iff_eq,↓reduceIte,
      show Treatment.preserve ≠ .absorb by decide,z.1,z.2,← k.1,← k.2]
    unfold elision
    split <;> simp
  · rfl

def fallbacks (i : Site) : List Treatment :=
  if (i.unj && i.onset.any (fun r => r.radical == .u)) || zone i.onset == .hash
  then [.glide .lost]
  else [.glide .light,.glide .full,.glide .lost]

theorem after_y (i : Site) (a : zone i.onset ≠ .hard) (b : zone i.onset ≠ .pause) :
    afterY i = fallbacks i := by
  unfold afterY fallbacks
  cases h : i.onset with
  | none => rw [h] at b; exact (b rfl).elim
  | some r =>
    rw [h] at a
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      stated r i.unj a,Option.any_some]
    split <;> rfl

def predicted (i : Site) (a : Access) : Zone → List Treatment
  | .hard | .pause => [.breath]
  | .shortA => if a.a then [elision i] else fallbacks i
  | .hash => if a.hash then [.beforeHash] else fallbacks i
  | .rest => fallbacks i

theorem is_a (r : Option Phone) : zone r = .shortA ↔ r = some (.p .a) := by
  cases r with
  | none => decide
  | some x =>
    cases x with
    | p sym => cases sym <;> decide
    | _ => decide

theorem schedule (p : Policy) (i : Site) :
    applyRules p i = predicted i (effective p) (zone i.onset) := by
  simp only [applyRules,total,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
    List.append_nil]
  have a := after_u i
  simp only [← is_a] at a
  have b := after_y i
  cases h : zone i.onset <;> simp [h] at a b <;> simp [outcome,finish,predicted,a,b]
  · cases (effective p).a <;> rfl
  · cases (effective p).hash <;> rfl

end Panini.Whole.Ru
