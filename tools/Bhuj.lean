import Panini.Whole.BhujExamples

open Panini Whole Bhuj

private def moves : List (Act × Bool) :=
  [(.eat,false),(.drink,false),(.eat,true),(.drink,true)]

private def jobs : Nat → List (List (Act × Bool))
  | 0 => [[]]
  | n+1 => moves.flatMap fun g => (jobs n).map (g :: ·)

private def scenario (l : List (Act × Bool)) : Scene :=
  ⟨journey (2*l.length),l.zipIdx.map fun ((a,d),i) => prior a (2*i) d⟩

private def oracle : List (Act × Bool) → List String
  | [] => ["vrajati"]
  | (a,d) :: l =>
    let (u,v) := if a == .eat then ("bhuktvā","bhoja") else ("pītvā","pāya")
    let alt := if l.isEmpty then "v̐" else "m"
    let pieces := if d then
      [u ++ u,v ++ "ṃ" ++ v ++ "ṃ",v ++ "ṃ" ++ v ++ alt,
       v ++ "m" ++ v ++ "ṃ",v ++ "m" ++ v ++ alt]
    else [u]
    pieces.flatMap fun w => (oracle l).map (w ++ ·)

private def controls (a : Act) : IO Unit := do
  let r := exampleOf a true
  let x := r.main
  let b := prior a 0 true
  let f := episode a 1
  let yad := {b with context := [("yad",.other)]}
  let different := if a == .eat then Act.drink else Act.eat
  for z in [yad,{b with context := [("agre",.actionOrder)]},
      {b with tail := [{f with who := 3}]},{b with tail := [{f with act := different}]},
      {b with tail := [{f with primary := false}]},{b with head := {b.head with last := 1}},
      {b with tail := [{f with last := 0}]},{b with tail := [{f with last := 2}]},
      {b with tones := [.udatta]}] do
    unless (run ⟨x,[z]⟩).isEmpty do throw <| IO.userError "Bad modifier accepted."
  for y in [{x with party := ⟨5,1⟩},{x with now := 1},{x with party := ⟨7,2⟩},
      {x with book := ⟨[],[vraj]⟩},{x with book := ⟨[entry .eat],[entry .drink]⟩}] do
    unless (run ⟨y,[b]⟩).isEmpty do throw <| IO.userError "Bad motion accepted."
  unless (grammar.outputs ⟨x,[{yad with awaiting := [3]}]⟩) == grammar.outputs r do
    throw <| IO.userError "Yad with an outstanding dependency was blocked."
  let lateGap := {b with tail := [episode a 2]}
  unless (run ⟨journey 3,[lateGap]⟩).isEmpty do throw <| IO.userError "Missed a gap."

private def checkAll : IO Unit := do
  let mut total := 0
  let mut lines := 0
  for n in [:4] do
    for l in jobs n do
      let r := scenario l
      let entries := run r
      let ws := entries.map Prod.snd
      unless ws == oracle l && count r == ws.length && ws.eraseDups == ws do
        throw <| IO.userError s!"Spelling or count mismatch at {repr l}."
      lines := lines + 1
      for (cs,w) in entries do
        total := total + 1
        unless read r w == some cs && (read r (w ++ "m")).isNone do
          throw <| IO.userError s!"Reader failed on {w}."
  for a in [Act.eat,.drink] do controls a
  for w in ["bhuktvāvrajati","bhojaṃvrajati","bhuktvābhojaṃvrajati",
     "bhojaṃbhuktvāvrajati","bhojambhojamvrajati","bhujtvābhujtvāvrajati"] do
    unless (read (exampleOf .eat true) w).isNone do throw <| IO.userError s!"Accepted {w}."
  let long := String.join (List.replicate 99 "bhojambhojam") ++ "bhojambhojav̐vrajati"
  unless lines == 85 && total == 1885 && count (series 100) == 5^100 &&
      read (series 100) long == some (List.replicate 100 (.nasal true true)) do
    throw <| IO.userError s!"Totals or long reading failed at {lines} inputs, {total} paths."
  IO.println s!"Bhuj checked {lines} inputs and {total} paths, rejected {total} extensions and 36 controls. Read a 100-block spelling directly."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then checkAll
  else
    for a in [Act.eat,.drink] do
      for b in [false,true] do
        IO.println s!"{grammar.outputs (exampleOf a b)}"
    IO.println s!"Two repeated actions give {count (series 2)} joined spellings."
