import Panini.Whole.EtiRead

open Panini Whole Eti

private def casesToCheck : List (Request × Bool) :=
  let x := exampleRequest
  let y : Request := {x with prior.grounds := [⟨7,12,.atmane,[.lexical 4]⟩], prior.facts := [.lexical 4]}
  [(x,true),({x with party.count := 2},false),
   ({x with associate := some ⟨.asmad,2,.understood⟩},false),
   ({x with associate := some ⟨.yusmad,3,.spoken⟩},true),
   ({x with adadi := [⟨"iṅ",[Batch.B008.oral .i,.c (.stop .velar .nasal)]⟩]},false),
   ({x with time.now := 9},false),({x with time.now := 5},false),
   ({x with time.more := [⟨7,none⟩]},true),({x with time.more := [⟨7,some 0⟩]},false),
   (y,false),({y with prior.withdrawn := [(7,12)]},true),
   ({y with prior.facts := []},true)]

private def checkAll : IO Unit := do
  let mut total := 0
  let mut passed := 0
  let readings := [("pra","praiti"),("ava","avaiti"),("apa","apaiti"),("upa","upaiti")]
  for (x,ok) in casesToCheck do
    for links in [[],[6],[7],[6,7,7]] do
      for pre in Batch.B015.pradi ++ ["a","na","upaḥ",""] do
        let b : Left := ⟨pre,links⟩
        let answer := if ok && links.contains 7 then (readings.lookup pre).toList else []
        unless run x b == answer && (grammar b).outputs x == answer do
          throw <| IO.userError s!"Wrong result for {pre} with {links}"
        for w in answer do
          unless read x links w == some pre do throw <| IO.userError "Failed inverse."
          passed := passed + 1
        total := total + 1
      for w in ["upeti","upāiti","upaeti","prāiti","aiti","ety",""] do
        unless (read x links w).isNone do throw <| IO.userError "Accepted a wrong junction."
  unless total == 1248 && passed == 40 do throw <| IO.userError s!"Counts {total}, {passed}."
  IO.println s!"Checked {total} prefix and context combinations, {passed} successful round trips."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then checkAll
  else
    for pre in Batch.B015.pradi do
      for w in run exampleRequest ⟨pre,[7]⟩ do
        IO.println s!"{pre} + iṇ + tip → {pre} + eti → {w}"
