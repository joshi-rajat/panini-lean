import Panini.Whole.IkChainCount
import Panini.Whole.IkChainExamples
import Panini.Whole.IkChainReplay
import Panini.Whole.TimedIkSides

open Panini Panini.Whole.IkChain Panini.Batch.B126

/-- Construct a leftmost contraction test on a string of i vowels. -/
def contractTestIs : Form → List Move
  | a :: b :: tail =>
    match assess ([],a,b,tail) with
    | none => []
    | some m => m :: contractTestIs (.ii :: tail)
  | _ => []
termination_by w => w.length
decreasing_by simp

def main (args : List String) : IO Unit := do
  let rows := summaries sameStart
  unless rows == [(2,leftFirst),(1,rightFirst)] do
    throw <| IO.userError "Unexpected schedule on i+i+a."
  if !args.contains "--check-all" then
    for r in rows do
      let out := String.join (r.2.map Whole.TimedIk.longName)
      IO.println s!"i+i+a → {out} ({r.1} edits)"
    IO.println s!"Six i vowels give {(search (List.replicate 6 (Phone.p .i))).length} histories."
    return
  for n in [2:7] do
    let w := List.replicate n (Phone.p .i)
    let rs := search w
    unless rs.length == Whole.Line.factorial (n-1) &&
        rs.all (fun r => r.1.length == n-1 && r.2 == [.ii] && check w r.1 r.2) do
      throw <| IO.userError "Incorrect history count, replay or final vowel."
  let gap : Form := [.p .i,.p .k,.p .a]
  unless check gap [] gap && summaries gap == [(0,gap)] do
    throw <| IO.userError "Edit across a consonant."
  let w := List.replicate 100 (Phone.p .i)
  let ms := contractTestIs w
  unless ms.length == 99 && check w ms [.ii] && !check w ms [.p .i] &&
      !check w ms.dropLast [.ii,.p .i] && !check w ms.reverse [.ii] do
    throw <| IO.userError "Single-history validation failed."
  IO.println "Checked two orders on i+i+a, all histories on 2–6 i vowels and one 99-step history with three corruptions."
