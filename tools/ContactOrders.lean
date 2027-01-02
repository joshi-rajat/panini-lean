import Panini.Whole.VowelCollisions
import Panini.Whole.VowelOrders
import Panini.Whole.VowelBound
import Panini.Grammar.Visarga

open Panini Panini.Whole Panini.Whole.VowelCollisions
open Panini.Batch.B126 (Form)

private def showPhone : Batch.B126.Phone → String
  | .aa => "ā" | .ii => "ī" | .uu => "ū" | .rr => "ṝ"
  | .p x => Grammar.Visarga.iast x

private def showOutputs (ws : List Form) :=
  String.intercalate "|" (ws.map fun w => String.intercalate " " (w.map showPhone))

private def category : Kind → String
  | .same => "equal"
  | .leftSmaller => "left subset"
  | .rightSmaller => "right subset"
  | .crossing => "partial overlap"
  | .apart => "disjoint"

private def same [BEq α] (l r : List α) :=
  l.all r.contains && r.all l.contains

private def checkStack (s : VowelChain.State) : IO Unit := do
  let runs := VowelChain.run s
  let all := runs.map Prod.snd
  let out := VowelOrders.outputs s
  unless !out.isEmpty && same all out && out.length == out.eraseDups.length &&
      runs.all (fun r => r.1.length + r.2.length == s.length) do
    throw <| IO.userError s!"Changed terminal states or moves for {repr s}."

def main (args : List String) : IO Unit := do
  let report := args.contains "--report"
  if report then IO.println "first,middle,last,left_first,right_first,relation"
  let mut n := 0
  for x in VowelReader.vowels do
    for y in VowelReader.vowels do
      for z in VowelReader.vowels do
        let s := start x y z
        let l := left x y z
        let r := right x y z
        checkStack s
        let sorted := (VowelOrders.outputs s).map List.flatten
        unless same (l ++ r) sorted && decide (predict x y z = classify x y z) do
          throw <| IO.userError s!"Conflicting predictions on {repr (x,y,z)}."
        n := n + 1
        if report then
          let input := String.intercalate "," ([x,y,z].map TimedIk.writeVowel)
          IO.println s!"{input},{showOutputs l},{showOutputs r},{category (classify x y z)}"
  for s in [[],[[]],[[.p .i],[],[.p .a]],[[.p .k],[.p .y],[.p .i]],
      [[.p .i],[.p .u],[.p .a],[.p .«ṛ»],[.p .a]]] do checkStack s
  for k in [:6] do
    let s := List.replicate k (VowelBound.block [.p .«ṣ»])
    checkStack s
    unless (VowelChain.run s).length == 2^(k-1) * Line.factorial (k-1) do
      throw <| IO.userError "The repeated block did not attain the history bound."
  unless n == 2197 do throw <| IO.userError "Incomplete schedule comparison."
  unless report do
    IO.println s!"Checked both first contacts, stack results and histories on {n} triples."
    for (x,y,z) in [(Initial.Vowel.i,Initial.Vowel.i,Initial.Vowel.a),(.a,.i,.u),(.u,.a,.i)] do
      let input := String.intercalate " + " ([x,y,z].map TimedIk.writeVowel)
      IO.println s!"{input}   left first {showOutputs (left x y z)}   right first {showOutputs (right x y z)}"
