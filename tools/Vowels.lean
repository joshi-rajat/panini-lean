import Panini.Whole.VowelReader
import Panini.Grammar.Visarga

open Panini Panini.Whole Panini.Whole.VowelReader

private def phoneName : Batch.B126.Phone → String
  | .aa => "ā" | .ii => "ī" | .uu => "ū" | .rr => "ṝ"
  | .p x => Grammar.Visarga.iast x

private def showPair (p : Pair) :=
  TimedIk.writeVowel p.1 ++ "+" ++ TimedIk.writeVowel p.2

def main (args : List String) : IO Unit := do
  let mut count := 0
  let mut broad := 0
  if args.contains "--report" then IO.println "phones,left,right"
  for v in spans do
    let ys := v.map WordContact.oral
    let xs := interpret ys
    let s := String.intercalate " " (v.map phoneName)
    if xs.length == 9 then broad := broad + 1
    if xs.isEmpty || xs.length > 9 || xs.length != xs.eraseDups.length then
      throw <| IO.userError s!"Invalid inverse for {s}."
    if args.contains "--report" then
      for p in xs do IO.println s!"{s},{TimedIk.writeVowel p.1},{TimedIk.writeVowel p.2}"
    else if xs.length ≥ 4 then
      IO.println s!"{s} ← {String.intercalate ", " (xs.map showPair)}"
    for p in xs do
      unless (VowelEdge.outputs (request p)).contains ys do
        throw <| IO.userError s!"Did not replay {showPair p}."
    count := count + xs.length
  for p in pairs do
    let ys := VowelEdge.outputs (request p)
    unless !ys.isEmpty && ys.all (fun z => (interpret z).contains p) do
      throw <| IO.userError s!"Lost a reading for {showPair p}."
  unless count == 253 && broad == 1 && spans.length == 150 && pairs.length == 169 &&
      (interpret []).isEmpty && (interpret [WordContact.nasal .rr]).isEmpty &&
      (VowelEdge.run ⟨.word [] (.listed .k) {},.iti false,{}⟩).isEmpty do
    throw <| IO.userError "The inverse inventory or an exclusion changed."
  unless args.contains "--report" do
    IO.println s!"{pairs.length} pairs, {count} pair-output associations, {spans.length} distinct sound sequences."
