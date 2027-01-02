import Panini.Whole.DeclSaved

/-! Compare reverse passes with the simultaneous equations.
The display uses O for object, L for location and . for unassigned. -/

open Panini Panini.Whole

private def labels (m : DeclSettle.Labels) (n : Nat) :=
  String.join ((List.range n).map fun i =>
    match m (i+1) with
    | some .object => "O"
    | some .locus => "L"
    | none => "."
    | _ => "?")

private def run (n : Nat) (showRows : Bool) : IO Unit := do
  let f := DeclWave.line n
  let x := DeclCoupled.high
  let expected := (List.range n).filterMap fun i => if i%2 == 0 then some (i+1) else none
  let solutions := DeclEquilibria.solve x f 0 (n+1)
  unless solutions == [expected] do throw (IO.userError s!"Wrong simultaneous solution at {n}")
  for k in [0:n+2] do
    let m := DeclSaved.lookup (DeclSaved.run n k)
    let row := labels m n
    let done := (DeclChanges.choose x f 0 m).isNone
    let direct := String.join ((List.range n).map fun i =>
      if k == 0 then "." else if min (i+1) k % 2 == 1 then "O" else "L")
    unless row == direct && done == (k >= n) do
      throw (IO.userError s!"Incorrect roles after {k} passes for {n} people")
    if showRows then IO.println s!"{k}   {row}   {if done then "settled" else ""}"

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then
    for n in [1:6] do run n false
    IO.println "Checked 25 reverse-pass states against the alternating pattern and final assignment."
  else
    IO.println "O = object, L = location, . = unassigned. Each pass works from right to left."
    run 5 true
