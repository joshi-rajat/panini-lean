import Panini.Whole.VowelReadings

open Panini Panini.Whole
open VowelClause (Sense)
open VowelReadings (Answer listen count)
open Batch.B063 (Count)

private def role : VowelCase.Role → String
  | .agent => "agent"
  | .object => "object"
  | .locus => "locus"

private def cue : DrinkGrade.Cue → String
  | .place => "atra"
  | .time => "adhunā"

private def verb : Sight.Event → String
  | .see => "see"
  | .drink => "drink"
  | .cross => "cross"

private def number : Count → String
  | .sg => "singular"
  | .du => "dual"
  | .pl => "plural"

private def summary (a : Answer) :=
  let s := a.2
  let phones := String.intercalate " " (s.body.map fun p => VowelDual.text [p])
  String.intercalate " / " [phones ++ " + a", toString s.count, role s.role,
    cue a.1, verb s.action ++ " (" ++ number s.agreement ++ ")"]

private def display (w : String) : IO Unit := do
  let k := count w
  IO.println s!"{w}    {k} formal reading{if k == 1 then "" else "s"}"
  if k > 64 then
    IO.println "  Over 64 readings. Skipping enumeration."
  else
    for a in listen w do IO.println ("  " ++ summary a)

private def replay (w : String) : IO Unit := do
  let answers := listen w
  unless answers.length == count w && answers.eraseDups.length == answers.length do
    throw <| IO.userError s!"Count or repeated reading for {w}"
  for (q,s) in answers do
    let actor := VowelClause.scene s.count s.agreement s.role
    let forward := VowelScene.run (VowelScene.plain q) s.action VowelClause.now actor s.body {}
    unless forward.map VowelPrint.showText == [w] do
      throw <| IO.userError s!"Could not reproduce {w} with {summary (q,s)}"
  IO.println (String.intercalate "\t" (w :: toString answers.length :: answers.map summary))

private def check : IO Unit := do
  for b in ["mitr","phal","kṛ","ai","aikhṭhau","sukh","pustak","bhavan"] do
    for j in ["eatra","etra","eadhunā","edhunā"] do
      for e in [Sight.Event.see,.drink,.cross] do
        for m in [Count.sg,.du,.pl] do
          let w := b ++ j ++ Sight.finite e m
          replay w
          for bad in ["?" ++ w,w ++ "x",b ++ j ++ Sight.technical e .du] do
            unless count bad == 0 && (listen bad).isEmpty do
              throw <| IO.userError s!"Unexpected reading for {bad}"
  for w in ["","eatrapaśyati","mitreatrapaśyasi","phaleatra","mitre atra paśyati",
      "phaleatrapaśyatas","mitretrapibatiḥ","phalaṃtarati"] do
    unless count w == 0 && (listen w).isEmpty do
      throw <| IO.userError s!"Unexpected reading for {w}"
  let long := String.join (List.replicate 1000 "kh") ++ "eatrapaśyataḥ"
  unless count long == 2 ^ 1001 do throw <| IO.userError "Long count changed"

def main (args : List String) : IO Unit := do
  let args := args.filter (· != "--")
  if args == ["--check-all"] then check
  else
    IO.println "Stem phones / noun count / role / adverb / verb (agent number)"
    let words := if args.isEmpty then ["mitreatrapaśyati","mitreatrapaśyataḥ",
      "mitretrapaśyataḥ","phaleatrapaśyataḥ"] else args
    for w in words do display w
