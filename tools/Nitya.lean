import Panini.Whole.NityaDuration

open Panini Batch Whole Nitya
open Certified.ActiveChoice (Fact)

private def benefits : List (List (Nat × Fact) × List String) := [
  ([], ["pacati"]),
  ([(1,.principal 2 0)], ["pacate"]),
  ([(1,.principal 2 0),(1,.cue 2 0)], ["pacati","pacate"]),
  ([(1,.principal 2 0),(1,.cue 3 0)], ["pacate"]),
  ([(1,.incidental 2 0),(1,.cue 2 0)], ["pacati"]),
  ([(1,.principal 2 0),(2,.cue 2 0)], ["pacate"]),
  ([(1,.principal 2 1),(1,.cue 2 1)], ["pacati"])]

private def endings : List (Option Scale × List String) := [
  (none,[""]), (some ⟨3,2,.pair⟩,["tarām"]), (some ⟨4,2,.separated⟩,["tarām"]),
  (some ⟨3,2,.unmarked⟩,["tamām"]), (some ⟨2,2,.pair⟩,[]), (some ⟨2,3,.unmarked⟩,[])]

private def trials (r : Root) : List (List Episode × Bool) :=
  let a : Episode := ⟨r,0,1,1,true⟩
  let b : Episode := ⟨r,0,3,0,true⟩
  [([a,b],true),([a,{b with start := 2}],false),([a,{b with start := 4}],false),
   ([a,{b with primary := false}],false),([a,{b with actor := 1}],false),
   ([a,{b with root := if r == .cook then .talk else .cook}],false),
   ([a],false),([],false),(episodes r 0 1 [0,0,0],true)]

private def checkAll : IO Unit := do
  let mut total := 0
  let mut valid := 0
  let mut two := 0
  let mut seen := []
  for r in [Root.cook,.talk] do
    let x := exampleFor ⟨r,.parasmai,.bare⟩ 1 1 [1,0]
    for (facts,vs) in benefits do
      let e := {x.story.event with facts}
      let words := if r == .talk then ["jalpati"] else vs
      for (degree,ds) in endings do
        for (es,yes) in trials r do
          for now in List.range 5 do
            let q := {x with story := ⟨e,1,es,now⟩,scale := degree}
            let ws := grammar.outputs q
            let want := if yes && now > 0 && now < 4 then
              words.flatMap fun v => ds.map fun d => v ++ v ++ d
              else []
            unless ws == want do throw <| IO.userError s!"Expected {want}, saw {ws}."
            for (k,w) in run q do
              unless read w == some (code q k.pada) && k.pair.lower == List.replicate 3 .anudatta do
                throw <| IO.userError "Reading or tone mismatch."
              unless seen.contains w do seen := w :: seen
            total := total + 1
            unless ws.isEmpty do valid := valid + 1
            if ws.length == 2 then two := two + 1
    for q in [{x with count := 0},{x with count := 2},{x with contour := []},
              {x with associate := some ⟨.yusmad,0,.understood⟩},{x with bhvadi := []}] do
      unless (run q).isEmpty do throw <| IO.userError "Spurious form."
    let y := exampleFor ⟨r,.parasmai,.more⟩ 0 999 (List.replicate 1000 0)
    unless (run y).length == 1 do throw <| IO.userError "Lost thousand-episode sequence."
  unless total == 3780 && valid == 336 && two == 24 && seen.length == 9 do
    throw <| IO.userError s!"Counts {total} {valid} {two} {seen}."
  for w in ["pacati","pacatipacate","pacatepacati","pacatitarāmpacatitarām","jalpatejalpate"] do
    unless (read w).isNone do throw <| IO.userError s!"Accepted {w}."
  IO.println s!"Nitya checked {total} requests, {valid} admitted, {two} with alternatives, {seen.length} readings."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then checkAll
  else
    for c in codes do
      let x := exampleFor c 0 1 [0,0]
      let v := word c.root c.pada
      IO.println s!"{v} {v}{String.join (tailText c.degree)}  →  {grammar.outputs x}"
