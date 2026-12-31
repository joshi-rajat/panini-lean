import Panini.Whole.LineWitness

open Panini Whole Line

private def soft : Entry := ⟨⟨.p .g,[.p .a,.p .j]⟩,Or.inr rfl⟩
private def hiss : Entry := ⟨⟨.p .s,[.p .u,.p .t]⟩,Or.inl rfl⟩
private def cluster : Entry := ⟨⟨.p .k,[.p .«ṣ»,.p .e,.p .t,.p .r]⟩,Or.inl rfl⟩
private def grid : Nat → List (List Entry)
  | 0 => [[]]
  | i+1 => [sample,soft,hiss,cluster].flatMap fun x => (grid i).map (x :: ·)

private def log (tr : Trace) := tr.map fun (i,t) => (i,display t)

private def checkAll : IO Unit := do
  let mut paths := 0
  let mut rows := 0
  for xs in ((List.range 4).flatMap grid) ++ [[sample,hiss,soft,cluster]] do
    let s := initial xs
    let runs := Integration.Engine.runs system s
    let ws := texts s
    let idx := index s
    let n := xs.length
    let total := 2 ^ contacts xs
    unless runs.length == total * factorial n && ws.length == total &&
        idx.size == total && (idx.get total).isNone && ws.eraseDups == ws do
      throw <| IO.userError "Cardinality mismatch."
    let mut pos := 0
    for w in ws do
      unless idx.get pos == some w && read s w.data &&
          (runs.filter fun r => display r.2 == w).length == factorial n do
        throw <| IO.userError "Reading index or multiplicity failed."
      pos := pos + 1
    for (tr,t) in runs do
      let w := display t
      let o := tr.map Prod.fst
      match replay s o w with
      | none => throw <| IO.userError "Lost a legal replay."
      | some (v,u) =>
        unless log tr == log v && display u == w && ws.contains w && tr.length == n do
          throw <| IO.userError "Trace mismatch."
      paths := paths + 1
    rows := rows + 1
  let bad := [Approach.Stem.mk (.p .a) []]
  unless (certify true bad [0] "aaḥ").isNone do throw <| IO.userError "Vowel accepted."
  let es := List.replicate 100 sample
  let xs := es.map Entry.stem
  let s := initial es
  let order := (List.range es.length).reverse
  let t := index s
  unless t.size == 2^99 && (t.get (2^99)).isNone do throw <| IO.userError "Large index."
  for i in [0,2^98+3,2^99-1] do
    let some w := t.get i | throw <| IO.userError "Unreachable address."
    let some (tr,z) := certify false xs order w | throw <| IO.userError "Missing replay."
    unless tr.map Prod.fst == order && display z == w &&
        (certify true xs (0 :: order) w).isNone &&
        (certify true xs order.tail w).isNone &&
        (certify true xs order (w ++ "x")).isNone do
      throw <| IO.userError "Bad schedule, suffix or trace."
  let quiet := line 99
  let w := String.join (List.replicate 99 "tapas") ++ "tapaḥ"
  let some (tr,u) := replay quiet (List.range 100) w | throw <| IO.userError "Lost quiet prefix."
  unless tr.length == 100 && (tr.take 99).all (fun a => display a.2 == display quiet) &&
      display u == w && w != display quiet do throw <| IO.userError "Spurious early halt."
  unless rows == 86 && paths == 965 do throw <| IO.userError "Unexpected test count."
  IO.println "A second 100-position line required 99 invisible changes before the last spelling changed."
  IO.println s!"Replayed {paths} exhaustive histories over {rows} lines. Tested direct access and replay for 100 positions with 2^99 spellings."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then checkAll
  else
    let es := [soft,sample,hiss]
    let xs := es.map Entry.stem
    let s := initial es
    IO.println s!"{texts s}  ({factorial es.length} histories each)"
    for order in [[0,1,2],[2,0,1]] do
      let some w := (index s).get 1 | throw <| IO.userError "Missing spelling."
      let some (tr,_) := certify true xs order w | throw <| IO.userError "Missing history."
      IO.println s!"{display s}"
      let mut previous := display s
      for (i,v) in log tr do
        IO.println s!"  {i}  {v}{if v == previous then "  (settled without a visible change)" else ""}"
        previous := v
