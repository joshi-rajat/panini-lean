import Panini.Whole.CliticSamples
import Panini.Whole.CliticLanguage

/-! Read short and full pronouns in three sentence contexts. -/
open Panini Panini.Whole Panini.Whole.Clitic

private def contexts : List (String × Context) :=
  [("Initial",initial),("After a verb",afterVerb),("After a noninitial nominative",afterTwo),
   ("Direct ca",withLink .direct),("Mediated ca",withLink .mediated),
   ("Knowledge",knowing .cognition),("Vision",knowing .perception),
   ("Repeated",{afterTwo with anaphoric := true}),("At a verse opening",{afterVerb with opening := .rc}),
   ("After a hidden vocative",{prior := [call]})]

private def label : Mode → String
  | .fullOnly => "full only" | .mandatory => "mandatory shortening"
  | .optional => "optional shortening"

private def row : Batch.B063.Case → String
  | .nom => "nominative" | .acc => "accusative" | .instr => "instrumental"
  | .dat => "dative" | .abl => "ablative" | .gen => "genitive" | .loc => "locative"

private def number : Batch.B063.Count → String
  | .sg => "singular" | .du => "dual" | .pl => "plural"

private def showEntry (m : Mode) (w : String) : IO Unit := do
  let readings := lookup m w
  if !readings.isEmpty then
    let names := readings.map fun x =>
      s!"{Personal.key x.person} {row x.row} {number x.number}"
    IO.println s!"  {w}   {String.intercalate ", " names}"

private def verify (c : Context) (x : Personal.Cell) : IO Unit := do
  let m := mode c
  let expected := (variants m x).map (name x)
  let raw := generate ⟨source x,c,defaultPitch x⟩
  unless raw.map (fun z => z.2.1) == expected && !expected.isEmpty &&
      expected.eraseDups.length == expected.length do
    throw <| IO.userError "Forward and inverse spellings disagree"
  for w in forms m do
    unless (lookup m w).contains x == expected.contains w do
      throw <| IO.userError s!"Failed to recover exactly the cells for {w}"

private def check : IO Unit := do
  let mut total := 0
  for (_,c) in contexts do
    for x in Personal.cells do
      verify c x
      total := total + 1
  unless total == 420 do throw <| IO.userError "Unexpected cell count."
  IO.println s!"Checked {total} contextual pronouns across ten contexts."

def main (args : List String) : IO Unit := do
  let words := args.filter (· != "--")
  if words == ["--check-all"] then
    check
    return
  IO.println "Ordinary personal pronouns before external sandhi. Only eligible cells shorten."
  for (title,c) in contexts.take 3 do
    let m := mode c
    let (paths,distinct) := tally m
    IO.println s!"{title} ({label m})   {paths} readings, {distinct} spellings"
    for w in (if words.isEmpty then ["yuvām","yuvābhyām","vām","te","tava"] else words) do
      showEntry m w
