import Panini.Whole.EchoExamples

/-! Replay both length options and check inverse readings. -/
open Panini Panini.Whole Panini.Whole.Echo Certified
open Batch.B063 (Count)
open Repetition (Attitude)
open WordEndings (Line)

private def label : Attitude → String
  | .envy => "envy"
  | .approval => "approval"
  | .anger => "anger"
  | .reproach => "reproach"
  | .threat => "threat"
  | .distress => "distress"
  | .other => "other"

private def notes (xs : Line) : String := String.join (xs.map fun x =>
  let s := match x.tone with | .high => "H" | .low => "L" | .svarita => "S"
  if x.pluta then s ++ "3" else s)

private def uses := [Attitude.threat,.envy,.approval,.anger,.reproach]

private def report (c s : String) (n : Count) : IO Unit := do
  for u in [Attitude.threat,.anger] do
    for (w,o) in calls.outputs (witness c s n u) do
      let xs := Echo.read w w o
      let cs := String.intercalate ", " (xs.map Prod.fst).eraseDups
      let us := String.intercalate ", " (xs.map (fun x => label x.2.2.2)).eraseDups
      IO.println s!"{w} {w}   {notes o.1} / {notes o.2}    {cs}    {us}"

private def testAll : IO Unit := do
  let mut total := 0
  let mut many := 0
  for (c,s) in [("k","ka"),("cOr","caura"),("rAm","rāma"),("devadatt","devadatta"),
      ("aK","akha"),("akh","akha"),("Ek","aika"),("aik","aika")] do
    for n in [Count.sg,.du,.pl] do
      for u in uses do
        let q := witness c s n u
        let ys := calls.outputs q
        unless ys.length == 2 && ys.eraseDups.length == 2 do
          throw <| IO.userError s!"Wrong number of readings for {s}."
        for (w,o) in ys do
          let xs := Echo.read w w o
          unless xs == decode w w o && xs.contains (c,s,n,u) do
            throw <| IO.userError s!"Lost reading for {w}."
          if (xs.map Prod.fst).eraseDups.length > 1 then many := many + 1
          for other in [(o.1,[]),([],o.2),(o.2,o.1),(o.1,o.1),(o.2,o.2)] do
            unless Echo.read w w other == decode w w other do
              throw <| IO.userError s!"Inconsistent reader on altered tracks of {w}."
          unless (Echo.read w (w ++ "a") o).isEmpty do
            throw <| IO.userError "Accepted nonidentical spellings."
          total := total + 1
  unless total == 240 && many == 60 do
    throw <| IO.userError "Changed counts for doubled calls."
  IO.println s!"Checked {total} doubled calls, {many} with multiple phone parses, plus {6 * total} altered inputs."

def main (args : List String) : IO Unit := do
  match args.filter (· != "--") with
  | ["--check-all"] => testAll
  | _ =>
    IO.println "H high, L low, S svarita, 3 prolonged. Each line gives the compatible analyses."
    report "cOr" "caura" .sg
    report "k" "ka" .sg
    report "aK" "akha" .sg
    report "Ek" "aika" .sg
