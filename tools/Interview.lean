import Panini.Whole.DeclUniform

/-! Show how a single yes-or-no answer changes the next question.
Run with a priority order such as LUDI and two lexical bits such as 01.
The first bit controls the sighting, the second all later events. -/

open Panini.Whole
open DeclIntervention (Setting answer)
open DeclAdaptive (settings trace plan Tree ask)
open DeclSurvey (Probe query)

private def label : DeclOrders.Grant → String
  | .instrument => "I"
  | .locus => "L"
  | .desired => "D"
  | .incidental => "U"

private def bits (bs : List Bool) := String.join (bs.map fun b => if b then "1" else "0")

private def order (h : Setting) := String.join (h.order.val.map label)
private def scope (h : Setting) := bits [h.policy.sight,h.policy.last]

private def title : Probe → String
  | .il => "Location over instrument"
  | .id => "Desired object over instrument"
  | .iu => "Incidental object over instrument"
  | .ld => "Desired object over location"
  | .lu => "Incidental object over location"
  | .midL => "Later exception and location over instrument"
  | .midI => "Later exception and instrument over location"
  | .late => "River name only in the later clause"
  | .early => "River name in both clauses"

private def showPath (h : Setting) (n : Nat) : Tree Probe → IO Unit
  | .stop => pure ()
  | .ask p y z => do
    let w := query p
    let b := answer h w
    IO.println s!"{n}. {title p}   {if b then "yes" else "no"}"
    IO.println s!"   {w.input.sight}   {w.scene.text}"
    if b then showPath h (n+1) y else showPath h (n+1) z

private def check : IO Unit := do
  for h in settings do
    let path := trace ask h plan
    let some guess := DeclInterview.decode path | throw (IO.userError "No representative")
    let uniform := trace ask h DeclUniform.plan
    let some other := DeclUniform.decode uniform | throw (IO.userError "Missing uniform representative")
    let fixed := DeclFixedTests.fixed.map (answer h)
    let all := DeclSurvey.replies h
    IO.println (String.intercalate "\t" [order h,scope h,bits path,bits fixed,
      bits all,order guess,scope guess,bits uniform,order other,scope other])

def main (args : List String) : IO Unit := do
  let args := args.filter (· != "--")
  if args == ["--check-all"] then return ← check
  let uniform := args.contains "--uniform"
  let args := args.filter (· != "--uniform")
  let [priority,lexical] := if args.isEmpty then ["LUDI","01"] else args
    | throw (IO.userError "Supply a ranking such as LUDI and two bits such as 01.")
  let some h := settings.find? (fun t => order t == priority && scope t == lexical)
    | throw (IO.userError "Expected a permutation of ILDU and two bits.")
  IO.println "The journey is fixed. Each test shows the sighting and the following clause."
  IO.println "Only the yes or no answer is available to the next question."
  let plan := if uniform then DeclUniform.plan else plan
  let decode := if uniform then DeclUniform.decode else DeclInterview.decode
  showPath h 1 plan
  let path := trace ask h plan
  let some guess := decode path | throw (IO.userError "No representative")
  IO.println s!"Answers {bits path}. Representative {order guess} {scope guess}."
  IO.println "All settings with identical predictions"
  for t in settings do
    if DeclScopeChoice.key t == DeclScopeChoice.key guess then
      IO.println s!"  {order t} {scope t}"
