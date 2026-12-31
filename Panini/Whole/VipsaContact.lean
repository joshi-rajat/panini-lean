import Panini.Whole.VipsaSingular
import Panini.Whole.RuNoun

/-!
# Both final-s contacts of grāmo grāmo ramaṇīyaḥ

In this branch all three words begin with a haś sound. We use
the second contact first and prove that the first still sees
the initial sound of the copied noun. No pause on either copy.
-/

namespace Panini.Whole.Vipsa
open Batch Certified Integration Nominal
open Near (Soft first finalS)
open Construction

def connect (z : Tail) (w : String) :=
  (Ru.Noun.body? z).toList.flatMap fun b =>
    (finalS b w).flatMap (finalS b)

def display (b d : String) := (b ++ "o") ++ ((b ++ "o") ++ (d ++ "aḥ"))

theorem onset {s b} (k : BaseOf s b) (w : String) :
    first (b ++ w) = first s := by
  obtain ⟨v,j,_⟩ := k
  simp only [first,String.data_append,v]
  cases e : b.data <;> simp [e] at j ⊢

theorem twice {s b t d} (a : BaseOf s b) (f : BaseOf t d) :
    connect ⟨b,"as"⟩ (d ++ "aḥ") =
      if (first s).isSome && (first t).isSome then [display b d] else [] := by
  have r : Ru.Noun.body? ⟨b,"as"⟩ = some b := by
    simp [Ru.Noun.body?,show "as".data = ['a','s'] from rfl]
  have j := onset f "aḥ"
  have k : first (b ++ "o" ++ (d ++ "aḥ")) = first s := by
    rw [String.append_assoc]; exact onset a _
  simp only [connect,r,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,Near.outer,j]
  cases e : (first t).isSome <;> simp [Near.outer,e,k,display]

theorem speak {s t h z d} (a : BeforeWord s h z) (f : BaseOf t d) (w : String) :
    w ∈ connect z (d ++ "aḥ") ↔ Soft s ∧ Soft t ∧ w = display z.base d := by
  obtain ⟨b,u⟩ := z
  obtain ⟨_,_,g,r⟩ := singular a
  change u = "as" at r
  subst u
  rw [twice g f]
  by_cases h : (first s).isSome = true <;> by_cases k : (first t).isSome = true <;>
    simp [Soft,h,k]

end Panini.Whole.Vipsa
