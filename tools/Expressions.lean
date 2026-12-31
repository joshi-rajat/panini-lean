import Panini.Whole.TimeExamples
import Panini.Whole.CommandReplay

/-! Read two unaccented constructions from unsegmented IAST. -/
open Panini Panini.Whole

private def number : Batch.B063.Count → String
  | .sg => "singular"
  | .du => "dual"
  | .pl => "plural"

private def showReadings (w : String) : IO Unit := do
  IO.println w
  let times := Repetition.reader.parse w
  let commands := Oblation.parse w
  if times.isEmpty && commands.isEmpty then
    IO.println "  No reading in these two constructions."
  for (s,u) in times do
    let role := if u.relation then "genitive" else "locative"
    IO.println s!"  {s}   {role} {number u.periods}   {u.times.value} occurrences"
  for (s,u) in commands do
    let role := if u.role = .offering then "genitive offering" else "accusative object"
    IO.println s!"  {s}   {role}, {number u.number}   {Directive.target u.verb}"

private def testTimes (s : String) : IO Unit := do
  let mut grid := []
  for u in Repetition.keys do
    let q := Repetition.sample s u
    let texts := Repetition.generate false false u.relation q
    unless !texts.isEmpty && texts == Repetition.generate true true u.relation q do
      throw (IO.userError s!"Inconsistent time derivation on {s}")
    for w in texts do
      let entries := Repetition.reader.parse w
      let expected := if u.periods = .du then 2 else 1
      unless entries.contains (s,u) && entries.length == expected && (Oblation.parse w).isEmpty do
        throw (IO.userError s!"Unexpected reading on {w}")
      for (r,k) in entries do
        unless (Repetition.generate true false k.relation (Repetition.sample r k)).contains w do
          throw (IO.userError s!"Could not regenerate {w}")
      grid := w :: grid
  unless grid.length == 23 && grid.eraseDups.length == 19 do
    throw (IO.userError s!"Time spelling count changed for {s}")

private def testCommands (s : String) : IO Unit := do
  let mut grid := []
  for u in Oblation.keys do
    let q := Oblation.sample s u
    let texts := Oblation.outputs false false q
    unless !texts.isEmpty && texts == Oblation.outputs true true q do
      throw (IO.userError s!"Inconsistent command derivation on {s}")
    for (t,w) in Oblation.generate false false q do
      unless Oblation.replay false q t w && !Oblation.replay false q t (w ++ "x") &&
          Oblation.parse w == [(s,u)] && (Repetition.reader.parse w).isEmpty do
        throw (IO.userError s!"Unexpected command reading on {w}")
      grid := w :: grid
  unless grid.length == 24 && grid.eraseDups.length == 24 do
    throw (IO.userError s!"Command spelling count changed for {s}")

def main (args : List String) : IO Unit := do
  match args.filter (· != "--") with
  | ["--check-all"] =>
    for s in ["māsa","prahara"] do testTimes s
    for s in ["ghṛta","kṣīra"] do testCommands s
    for w in ["","māsāṇāṃdviḥ","māsayordvis","ghṛtāṇyanubrūhi","ghṛte’nubrūhi","ghṛtaḥpreṣya"] do
      unless (Repetition.reader.parse w).isEmpty && (Oblation.parse w).isEmpty do
        throw (IO.userError s!"False positive on {w}")
    IO.println "Recovered 94 readings across 86 spellings of commands and time expressions. Rejected six controls."
  | [] =>
    for w in ["māsasyadviḥ","māsayordviḥ","ghṛtampreṣya","ghṛtasyapreṣya"] do showReadings w
  | ws => for w in ws do showReadings w
