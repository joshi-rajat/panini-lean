import Panini.Whole.StackIndex
import Panini.Whole.DivTests

/-!
# Checks on particle placement

Repeated adhi is a synthetic test for the size of the search space,
not a proposal for an attested sentence. The cases with prati test
classified meanings on otherwise identical strings.
-/

namespace Panini.Whole.Stack
open Batch Certified.Particles
open B017 (Register)

def action : Action := ⟨7,.krn,false⟩
def item : Token := {word := "adhi",sense := .authority .independent,related := [7]}
def series (n : Nat) := List.replicate n item

theorem optional_item : Choice action true item := (option ..).mp rfl

theorem test_size (n : Nat) :
    count .ordinary action true (series n) = n + 1 ∧
    count .vedic action true (series n) = 2 ^ n := by
  have h : ∀ x ∈ series n, Choice action true x := by
    intro x k
    rw [(List.mem_replicate.mp k).2]
    exact optional_item
  have k := (full_stack ..).mpr h
  have o := (option ..).mpr optional_item
  simp [series] at k
  constructor
  · exact k
  · rw [vedic_count]
    simp [optionalCount,series,List.filter_replicate,o]

theorem sample :
    solve .ordinary action true (series 3) =
      [[true,true,true],[true,true,false],[true,false,false],[false,false,false]] ∧
    solve .vedic action false (series 3) = [[false,false,false]] ∧
    (build .vedic action true (series 3)).get 5 = some [false,true,false] ∧
    (build .ordinary action true (series 3)).get 4 = none := by
  decide +kernel

end Panini.Whole.Stack

namespace Panini.Whole.DivSpan
open Batch Stack Cases Certified Genitives
open B063 (Case Count)

def spelling (x : Scene) := test.language false x Stake.gold 1

def interrupted (x : Scene) : Scene :=
  {x with before := {word := "pra",related := [1]} :: x.before}

def after (x : Scene) : Scene := {x with before := [], after := x.before}

theorem placement_controls :
    spelling (exampleAt .plain) = ["dhanasya"] ∧
    spelling (exampleAt .prefixed) = ["dhanam","dhanasya"] ∧
    spelling (exampleAt .text) = ["dhanam"] ∧
    spelling (interrupted (exampleAt .plain)) = [] ∧
    spelling (interrupted (exampleAt .prefixed)) = ["dhanam","dhanasya"] ∧
    spelling (interrupted (exampleAt .text)) = ["dhanam","dhanasya"] ∧
    spelling (after (exampleAt .prefixed)) = [] ∧
    spelling (after (trial .other .brahmana)) = ["dhanam","dhanasya"] ∧
    spelling {exampleAt .prefixed with event := 2} = [] ∧
    spelling {exampleAt .prefixed with before := [{word := "prati",related := [2]}]} =
      ["dhanasya"] := by
  decide +kernel

end Panini.Whole.DivSpan
