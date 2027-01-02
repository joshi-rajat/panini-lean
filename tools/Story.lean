import Panini.Whole.DeclRiverScope
import Panini.Whole.DeclLastActor
import Panini.Whole.DeclOne

/-! Three fixed text observations. Vary which participants can be
the earlier traveler. Check the inferred patients, controller, order,
episode range, and one-past-the-end behavior of the index. -/

open Panini Panini.Whole
open DeclStory (twins line)

private def event (ids : List Nat) : DeclInfer.Input :=
  {DeclInfer.trial 4 with records := ids.map fun i => ("go",i,.ordinary)}

private def third : DeclGround.Facts :=
  {DeclCycle.chain false with
    participants := [2,1,0]
    efficacy := fun j => if j == 2 then 1 else 0}

private def check (ids : List Nat) (b : Bool) (w : String) : IO Nat := do
  let q := event ids
  let reports := DeclInfer.read q b twins w
  let total := DeclFactor.count q b twins w
  let expected := if b && w == line then
      [7,8].flatMap fun p =>
        ((ids.eraseDups.filter (· != p)).map fun i => (i,p))
    else []
  unless total == reports.length && total == expected.length do
    throw (IO.userError s!"Unexpected total {total} on {ids}, policy {b}, text {w}")
  let mut remaining := expected
  for i in [0:total] do
    let entry := DeclFactor.get q b twins w i
    unless entry == reports[i]? do throw (IO.userError s!"Index mismatch at {i}")
    let some (p,t,a,[y,z]) := entry | throw (IO.userError s!"Malformed report {i}")
    let key := (t.agent,p.id)
    unless remaining.contains key && p == y.focus && p.id == a && p.count == 1 &&
        z.focus.id == 9 && y.role == .agent && z.role == .object &&
        t.lexical == .cow && t.episodes.contains 2 do
      throw (IO.userError s!"Unexpected pair {key} or incompatible roles, counts or schedule")
    remaining := remaining.erase key
  unless remaining.isEmpty && (DeclFactor.get q b twins w total).isNone do
    throw (IO.userError "Missing report or invalid upper bound")
  return total

private def updates : IO Unit := do
  let mut solved := 0
  for x in DeclOrders.ranks do
    if DeclCycle.safe x then
      solved := solved + 1
      for f in [third,DeclCycle.ring false,DeclCycle.ring true,DeclOne.facts] do
        let js := DeclChanges.schedule x f 0
        let m := DeclSettle.pass x f 0 DeclChanges.blank js
        unless js.length ≤ 2 * f.participants.length &&
            (DeclChanges.choose x f 0 m).isNone do
          throw (IO.userError "Event did not settle within the proved bound")
        for i in f.participants do
          unless m i == DeclSettle.answer x f 0 i do
            throw (IO.userError s!"Incorrect label at {i}")
    else
      let f := DeclCycle.ring (DeclCycle.weak x)
      for n in [0:16] do
        let state := fun i => n.testBit i
        let next := DeclFeedback.advance x f 0 state
        if f.participants.all (fun i => state i == next i) then
          throw (IO.userError "Unexpected stable assignment on the three-participant cycle")
  unless solved == 8 && DeclChanges.schedule DeclOrders.catalog third 0 == [2,1,2,0] do
    throw (IO.userError "Incorrect order classification or missing correction")

private def lastActors (u : Nat) :=
  (DeclInfer.read (event [u]) true DeclLastActor.scene DeclLastActor.line).filterMap fun z =>
    (z.2.2.2.find? fun noun => noun.role == .object).map fun obj =>
      (z.1.id,z.2.2.1,obj.focus.id)

private def checkNumbers : IO Unit := do
  let q := event [4]
  for (m,n,expected) in [(1,2,[7]),(2,1,[8]),(1,1,[7,8]),(3,4,[]),(2,3,[])] do
    let r := DeclReferents.sizePair m n
    let got := (DeclInfer.read q true r line).map fun z => z.1.id
    unless got == expected do throw (IO.userError s!"Incorrect number test {m}, {n}")
    if decide (DeclReferents.Separated r) && got.length > 1 then
      throw (IO.userError "Two direct arguments retained an unexpected alternative")
  unless lastActors 4 == [(7,8,9),(7,9,8)] && lastActors 7 == [] do
    throw (IO.userError "Incorrect dual reversal or observer exclusion")

private def checkScope : IO Unit := do
  for sight in [false,true] do
    for last in [false,true] do
      let x : DeclRiverScope.Policy := ⟨sight,last⟩
      let a := DeclRiverScope.replies x
      let b := DeclRiverScope.read x DeclRiverScope.conventional
        DeclRiverScope.swapped DeclRiverScope.other
      unless a == (sight && last,last) && b.length == 2 do
        throw (IO.userError "Unexpected lexical contrast")

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then
    updates
    checkNumbers
    checkScope
    let mut total := 0
    for ids in [[],[4],[7],[8],[7,8],[4,7,8,4]] do
      total := total + (← check ids true line)
    for w in [line,"avastārovatāramatrapaśyati",line ++ "x"] do
      let _ ← check [4,7,8] (w != line) w
    IO.println s!"Checked {total} linked results across six traveler lists and three negative controls. Checked five population pairs, a dual reversal and four settings of the river exception. Checked 32 convergent runs and 256 proposed states on 16 three-participant cycles with no solution."
    return
  IO.println "Two participants, 7 and 8, are both named avatāra."
  IO.println "The observer in the second line traveled in the first."
  IO.println "The person seen in the second line is named first in the third."
  IO.println s!"  {DeclFollow.sample.trip}"
  IO.println s!"  {DeclFollow.sample.sight}"
  IO.println s!"  {line}"
  for ids in [[4],[7],[8],[4,7,8]] do
    let q := event ids
    let n := DeclFactor.count q true twins line
    IO.println s!"Possible travelers {ids}"
    for k in [0:n] do
      let some (p,t,a,_) := DeclFactor.get q true twins line k
        | throw (IO.userError "Missing index")
      IO.println s!"  Traveler {t.agent} sees {p.id}. The third actor is {a}."
  IO.println "Now the first noun is an instrument. The other two nouns are dual."
  IO.println s!"  {DeclLastActor.line}"
  for (patient,actor,target) in lastActors 4 do
    IO.println s!"  Traveler 4 sees {patient}. In the final clause group {actor} sees group {target}."
