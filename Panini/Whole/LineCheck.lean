import Panini.Whole.LineNominal

/-!
# Initial nominal input, proposed schedule and bare spelling

The raw reference language uses a table at the next stem and
the pause ending at the last. It does not run nominal selection,
choose an order, construct any intermediate states or replay edits.
-/

namespace Panini.Whole.Line
open Approach

def after : List Stem → List String
  | [] => ["aḥ"]
  | s :: _ => table s

def reference : List Stem → List String
  | [] => [""]
  | x :: xs => prepend x.body (after xs) (reference xs)

theorem comparison (es : List Entry) : texts (initial es) = reference (es.map Entry.stem) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change texts (⟨e,none⟩ :: initial es) = _
    rw [texts,ih,List.map_cons,reference]
    have k : menu ⟨e,none⟩ (initial es) = after (es.map Entry.stem) := by cases es <;> rfl
    rw [k]

def certify (a : Bool) (xs : List Stem) (o : List Nat) (w : String) :=
  (prepare a xs).bind fun es => replay (initial es) o w

def Permitted (xs : List Stem) (o : List Nat) (w : String) :=
  (∀ x ∈ xs, Consonant x) ∧ o.Perm (List.range xs.length) ∧ w ∈ reference xs

theorem exact (a : Bool) (xs : List Stem) (o : List Nat) (w : String) :
    (certify a xs o w).isSome = true ↔ Permitted xs o w := by
  rw [Permitted,← admissible a,certify]
  cases h : prepare a xs with
  | none => simp
  | some es =>
    have e := (prepared ..).mp h
    have q : es.length = xs.length := by rw [← e,List.length_map]
    change (replay (initial es) o w).isSome = true ↔ _
    rw [success,numbered,q,scan,comparison,e]
    exact (and_iff_right rfl).symm

theorem check (a : Bool) (xs : List Stem) (o : List Nat) (w : String)
    (tr : Trace) (t : State) :
    certify a xs o w = some (tr,t) ↔
    ∃ es, es.map Entry.stem = xs ∧
      (tr,t) ∈ Integration.Engine.runs system (initial es) ∧
      tr.map Prod.fst = o ∧ display t = w := by
  simp only [certify,Option.bind_eq_some,prepared,replay_iff]

end Panini.Whole.Line
