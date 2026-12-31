import Panini.Whole.AgendaExamples

open Panini.Whole Agenda
open Panini.Integration

private def check (x : Trip.Request) : IO Nat := do
  let ordinary := Trip.run x
  for p in [(fun _ => left), (fun _ => right), (fun _ => adaptive), bySuffix] do
    let actual := sentences p x
    unless actual.length == ordinary.length && ordinary.all actual.contains &&
        (actual.map Prod.snd).eraseDups.length == actual.length do
      throw <| IO.userError "A processing order changed the sentences or their multiplicities."
  return ordinary.length

private def orders (p : Strategy) (x : Trip.Request) : List (List Nat) :=
  let paths := Engine.runs (system x.lead.last p) (initial x.blocks)
  (paths.map fun a => a.1.map Prod.fst).eraseDups

private def wrong : Trip.Request := ⟨{Trip.subject .cow true 6 with motionId := 2},[Bhuj.prior .eat 1 true]⟩
private def late : Trip.Request := ⟨Trip.subject .cow true 6,[Bhuj.prior .eat 7 false]⟩

private def checkAll : IO Unit := do
  let mut rows := 0
  for v in [false,true] do
    for d in [false,true] do
      for e in [false,true] do
        for a in [Bhuj.Act.eat,.drink] do
          for b in [Bhuj.Act.eat,.drink] do
            let x : Trip.Request :=
              ⟨Trip.subject .tree v 4,[Bhuj.prior a 1 d,Bhuj.prior b 3 e]⟩
            rows := rows + (← check x)
  let badPerson ← check wrong
  let badTime ← check late
  let valid ← check three
  unless badPerson == 0 && badTime == 0 && valid == 250 &&
      rows == 432 && orders left three == [[0,1,2]] && orders right three == [[2,1,0]] &&
      (orders adaptive three).contains [0,2,1] && (orders adaptive three).contains [0,1,2] do
    throw <| IO.userError "Incorrect enumeration, admission or trace."
  IO.println "Agenda compared four strategies on 682 input-output pairs and two invalid requests."

def main (args : List String) : IO Unit := do
  match args.filter (· != "--") with
  | ["--check-all"] => checkAll
  | _ =>
    for (name,p) in [("Left first",left),("Right first",right),("Adaptive",adaptive)] do
      let l := sentences (fun _ => p) three
      IO.println s!"{name}   {repr (orders p three)}   {l.length} sentences"
