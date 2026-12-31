import Panini.Whole.RuTests

open Panini Whole Whole.Ru Batch

private def policies : List Policy :=
  [false,true].flatMap fun x => [false,true].flatMap fun y =>
    [false,true].map fun z => ⟨⟨x,y⟩,z⟩

private def evalSite (i : Site) : IO Unit := do
  IO.println s!"{i.body}as + {spell i.right}    {((grammar chosen).outputs i).eraseDups}"

private def contexts : List Recital :=
  [{leftQuarter := some 1,rightQuarter := some 1},
   {leftQuarter := some 1,rightQuarter := some 1,right := "ayam",afterA := some .y},
   {yajus := true,left := "uras"},{yajus := true,left := "āpo"},
   {yajus := true,right := "aṅga"},{yajus := true,tone := .low,afterA := some .dh},
   {yajus := true,tone := .low,right := "avapathāḥ"}]

private def checkAll : IO Unit := do
  let mut n := 0
  let mut different := 0
  let mut opts := 0
  let mut doubles := 0
  let rs := [[]] ++ (Grammar.Phonemes.phones.map fun x => [Grammar.Phonemes.to126 x])
  unless rs.length == 47 && rs.eraseDups == rs do
    throw <| IO.userError "Incorrect input alphabet."
  for right in rs do
    let i : Site := {body := "dev",right}
    let gold := (grammar chosen).outputs i
    if gold.length == 3 then opts := opts + 1
    if gold != (grammar ⟨strict,true⟩).outputs i then different := different + 1
    for p in policies do
      for f in [i,{i with unj := true,context := {leftQuarter := some 0,rightQuarter := some 0}}] do
        let ys := (grammar p).outputs f
        unless (ys.length == 1 || ys.length == 3) &&
            ys.all (fun w => extract right w == f.body) do
          throw <| IO.userError "Missing result or incorrect body."
        if ys.length == 3 then
          unless ys.eraseDups.length == 2 do throw <| IO.userError "Light y was lost."
          doubles := doubles + 1
        if (ys.eraseDups.any gold.contains) && f.context.leftQuarter.isNone then
          unless ys == gold do throw <| IO.userError "Partial overlap."
        n := n + 1
  unless contexts.map blockers == reasons.map (fun g => [g]) do
    throw <| IO.userError "A protection was missed."
  let multi : Recital := {yajus := true,left := "uras",right := "aṅga", leftQuarter := some 11,rightQuarter := some 11,afterA := some .«ṅ»,tone := .low}
  unless blockers multi == [.line,.chest,.limb,.velar] do
    throw <| IO.userError "Lost overlapping protections."
  let mut cells := 0
  let mut issued := 0
  for g in [Grammar.Paradigm.Gender.masc,.neuter] do
    for (c,m) in B063.allCells do
      let k := match m with | .sg => 1 | .du => 2 | .pl => 1000
      for r in [Noun.atra,{sounds := [.p .i]},{}] do
        let i : Construction.Input Unit := ⟨(),"deva",g,k⟩
        let d := Noun.grammar Noun.openRows false chosen r
        let ys := (d.run i).filter (fun x => x.1.trace.1 == (c,m))
        unless (!ys.isEmpty) == Noun.cells.contains (g,c,m) do
          throw <| IO.userError "Unlicensed cell or missing derivation."
        for (_,w) in ys do
          let xs := Noun.bare chosen r w
          unless xs.contains ("deva",g,c,m) && [1,5].contains xs.length do
            throw <| IO.userError "Joined noun did not round trip."
        if !ys.isEmpty then issued := issued + 1
        cells := cells + 1
  unless n == 752 && different == 21 && opts == 12 && cells == 126 && issued == 15 do
    throw <| IO.userError "Regression totals changed."
  IO.println s!"Checked {n} final-as experiments, {doubles} with three treatments. Strict visibility changed {different} of 47 contacts. Checked {cells} noun cells across three contexts."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then checkAll
  else
    for (i,_) in trial do evalSite i
    evalSite {body := "dev",right := [.p .i,.p .t,.p .i]}
    evalSite {body := "ur",right := [.p .a,.p .n,.p .t,.p .a,.p .r], context := {yajus := true,left := "uras"}}
    IO.println "devebhyotra given atra (open spelling model)"
    IO.println s!"  No role supplied    {(Noun.bare chosen Noun.atra "devebhyotra").length} candidates"
    for b in [false,true] do
      let xs := Noun.lookup chosen Noun.atra (Noun.argument b) "devebhyotra"
      IO.println s!"  Source role already expressed = {b}    {xs.map Prod.fst}"
