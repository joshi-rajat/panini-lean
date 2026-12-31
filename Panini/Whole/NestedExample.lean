import Panini.Whole.Meanings

/-!
# Three positions and two attachment sites

Use the sense of the king, a man and a house from the discussion
of 2.3.50. The connections below are test inputs. No assertion about
the conventionality of either lexical compound is needed. In both
structures the man depends on the house. The king can depend on
the man or directly on the house in the permissive test context.
-/

namespace Panini.Whole.Nested.Example
open Certified.CompoundScope

def king : Token := ⟨1,"rājan",10,7,101,.sg⟩
def man : Token := ⟨2,"puruṣa",20,7,102,.sg⟩
def house : Token := ⟨3,"gṛha",30,7,103,.sg⟩
def input := [king,man,house]

def a := Tree.leaf king
def b := Tree.leaf man
def c := Tree.leaf house
def left := Tree.node (.node a b) c
def right := Tree.node a (.node b c)

def first : Fact := ⟨0,1,10,101⟩
def middle : Fact := ⟨0,2,20,102⟩
def lastWord : Fact := ⟨0,3,30,103⟩
def onMan : Fact := ⟨1,1,2,102⟩
def onHouse : Fact := ⟨1,1,3,103⟩
def manHouse : Fact := ⟨1,2,3,103⟩
def path := [first,middle,lastWord,manHouse,onMan]
def star := [first,middle,lastWord,manHouse,onHouse]

def links : Residual.Edges :=
  [(⟨2,[.connection]⟩,1),(⟨3,[.connection]⟩,2),(⟨3,[.connection]⟩,1)]

def exampleWith (full : List (List Fact)) (ab := true) (bc := true) : Context :=
  ⟨links,fun ids => match ids with
    | [1,2] => if ab then [[first,middle,onMan]] else []
    | [2,3] => if bc then [[lastWord,manHouse,middle]] else []
    | [1,2,3] => full
    | _ => []⟩

def ambiguous := exampleWith [path,star]
def narrowed := exampleWith [path]
def missing := exampleWith [path] false
def splitMeaning := exampleWith [[first,middle,onMan],[lastWord,manHouse]]
def inconsistent := exampleWith [onHouse :: path]
def repeated := exampleWith [path.reverse,first :: path]
def differentUnit := [king,{man with unit := 6},house]

set_option maxHeartbeats 1800000 in
theorem controls :
    compounds ambiguous input = [right,left] ∧
    ((grammar ambiguous).outputs input).length = 5 ∧
    compounds narrowed input = [left] ∧ compounds repeated input = [left] ∧
    compounds (exampleWith [star]) input = [right] ∧
    compounds missing input = [] ∧ compatible (interpretation missing left) = true ∧
    compounds splitMeaning input = [] ∧ compounds inconsistent input = [] ∧
    compounds ambiguous differentUnit = [] ∧
    (grammar ambiguous).outputs [king,king] = [] ∧
    (grammar ambiguous).outputs [] = [] ∧
    (grammar ambiguous).outputs [{king with stem := ""}] = [] ∧
    verify ambiguous input [c,.node a b] = false ∧
    verify ambiguous input [a,c] = false ∧
    verify ambiguous input [a,.node b c] = true := by
  decide +kernel

theorem sharp :
    (compounds ambiguous input).length =
    (ambiguous.readings (input.map Token.id)).length := by
  rw [controls.1]
  rfl

theorem two_moves :
    code left = [.shift,.shift,.reduce,.shift,.reduce] ∧
    code right = [.shift,.shift,.shift,.reduce,.reduce] := by decide

end Panini.Whole.Nested.Example
