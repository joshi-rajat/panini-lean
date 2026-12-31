import Panini.Whole.CarrierReader

open Panini.Whole
open Carrier
open Gomati (Item)
open Lyap (Suffix)

private def items : List Item := [.cow,.tree,.barley]

private def checkAll : IO Unit := do
  let mut generated := 0
  let mut controls := 0
  let mut comparisons := 0
  let mut accepted := 0
  for i in items do
    for v in [false,true] do
      let x := sample i v
      let spellings := grammar.outputs x
      let expected := if v then [spelling i .ktva, spelling i .lyap] else [spelling i .lyap]
      unless spellings == expected do
        throw <| IO.userError "Incorrect ordering or multiplicity."
      for w in spellings do
        let some (j,k) := Carrier.read w | throw <| IO.userError w
        unless j == i && spelling j k == w && (v || k == .lyap) do
          throw <| IO.userError s!"Failed to recover the trace for {w}"
        generated := generated + 1
      let other := {x with owner := {x.owner with records := [(i.text,5,.ordinary)]}}
      let swapped := {x with owner := {x.owner with bearer := 5,records := [(i.text,5,.ordinary)]}}
      unless (Gomati.words swapped.owner).length == 1 &&
          (Prakrtya.run swapped.first swapped.last v).length == expected.length do
        throw <| IO.userError "The independent inputs must be admissible."
      for bad in [other,swapped,{x with motionId := 1},
          {x with first := {x.first with phase := 3}},
          {x with last := {x.last with now := 2}},
          {x with first := {x.first with word := (GatiLyap.sample "ku").word}}] do
        unless (run bad).isEmpty do throw <| IO.userError "Invalid trace admitted."
        controls := controls + 1
      for who in [4,5] do
        for earlier in [4,5] do
          for last in [4,5] do
            for n in [0,1,2,3] do
              for t in [2,3,4] do
                let y := {x with
                  owner := {x.owner with bearer := who,records := [(i.text,who,.ordinary),(i.text,who,.ordinary)]}
                  first := {x.first with agent := earlier, mainAgent := last, phase := t}
                  last := {x.last with party := ⟨last,n⟩}}
                let ok := who == last && earlier == last && n == 1 && t < 3
                unless grammar.outputs y == (if ok then expected else []) do
                  throw <| IO.userError s!"Mismatch for {i.text} at {who}, {earlier}, {last}, {n}, {t}"
                if ok then accepted := accepted + 1
                comparisons := comparisons + 1
  IO.println s!"Carrier checked {comparisons} participant, number and time combinations, {accepted} admitted. Replayed {generated} outputs and rejected {controls} altered inputs."

private def explain (w : String) : IO Unit := do
  match Carrier.read w with
  | none => IO.println "Outside these six spellings."
  | some (i,k) =>
    let ending := if k == .lyap then "lyap, both registers" else "ktvā, Vedic only"
    IO.println s!"{w}  ({i.text}, {ending})"

def main (args : List String) : IO Unit := do
  match args.filter (· != "--") with
  | ["--check-all"] => checkAll
  | [] =>
    for i in items do
      for w in grammar.outputs (sample i true) do explain w
  | xs => explain (String.intercalate " " xs)
