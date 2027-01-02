import Panini.Whole.FordJoined
import Panini.Whole.FordTests
import Panini.Whole.FordEvidence

open Panini.Whole FordSight FordScene

private def views : List Panini.Batch.B200.Doubling :=
  [.unrestricted,.sakatayana,.sakalya,.teachers]

private def checkCounts : IO Unit := do
  let mut outputs := 0
  let mut mixed := 0
  for i in [Gomati.Item.cow,.tree,.barley] do
    for k in [0,1,2,3,100] do
      let e := FordPlural.recount (FordSight.sample i) k
      let before := FordCounted.run false [river] e
      let after := FordCounted.run true [river] e
      let widest := if k == 0 then 0 else if k == 2 then 3 else 6
      unless before.isEmpty && after.length == widest &&
          after.eraseDups.length == widest &&
          (FordCounted.extras [river,conventional] e).isEmpty do
        throw <| IO.userError s!"Unexpected contrast at count {k}."
      for z in after do
        let some (j,p,n) := FordNumberJoin.read z
          | throw <| IO.userError s!"Could not recover {z}."
        unless j == i && p == "avatār" && decide (n = (if k == 1 then .sg else
              if k == 2 then .du else .pl)) &&
            (FordNumberJoin.read (z ++ "!")).isNone &&
            (FordNumberJoin.read (z.dropRight 1)).isNone do
          throw <| IO.userError s!"Failed number or boundary test for {z}."
        let q : FordTests.Question := ⟨[river],e,z⟩
        let ok := views.any fun d => FordEvidence.check true d q
        let onlyMixed := k > 2 && z == FordConsistent.extra i "avatār"
        unless ok != onlyMixed && (FordEvidence.conflict true [q]).isSome == onlyMixed do
          throw <| IO.userError s!"Unexpected policy behavior for {z}."
        if onlyMixed then mixed := mixed + 1
        outputs := outputs + 1
  let qs := [FordEvidence.first,FordEvidence.last]
  let some (a,b) := FordEvidence.conflict false qs
    | throw <| IO.userError "Missed a two-observation conflict."
  unless outputs == 63 && mixed == 6 && (FordEvidence.choose false [a]).isSome &&
      (FordEvidence.choose false [b]).isSome && (FordEvidence.choose false [a,b]).isNone do
    throw <| IO.userError "The two conflicting observations should each work in isolation."
  IO.println s!"Read {outputs} counted outputs, including {mixed} mixed-policy cases. Recovered a conflicting pair."

private def checkQuestions : IO Unit := do
  let mut codes : List FordTests.Code := []
  let mut checked := 0
  for b in [false,true] do
    unless (FordCatalog.rows b).length == (if b then 39 else 38) &&
        FordCatalog.catalog.length == 28 do
      throw <| IO.userError "Changed inventory of object names."
    for d in views do
      let linked := FordSchools.linked d
      unless (FordLanguage.language linked).eraseDups.length == 36 do
        throw <| IO.userError "Unexpected number of linked spellings."
      for h in [false,true] do
        let m : FordTests.Model := ⟨b,h,d⟩
        let code := FordTests.ask m
        unless code == (b,h,decide (d ≠ .sakalya)) do
          throw <| IO.userError "A controlled question failed to isolate its setting."
        codes := code :: codes
        let expected := FordLanguage.language m.policy
        let mut produced := []
        for i in [Gomati.Item.cow,.tree,.barley] do
          let ws := FordLanguage.license b FordLanguage.witnesses (FordSight.sample i) m.policy
          produced := ws ++ produced
        unless produced.eraseDups.length == expected.length &&
            expected.all produced.contains && produced.all expected.contains do
          throw <| IO.userError "The generated spellings differ from the predicted language."
        checked := checked + 1
  unless checked == 16 && codes.eraseDups.length == 8 &&
      (FordLanguage.language FordLanguage.pooled).eraseDups.length == 54 do
    throw <| IO.userError "Changed coverage of the controlled questions."
  IO.println s!"Checked {checked} settings. Three questions gave {codes.eraseDups.length} distinct answer patterns."

private def trial (i : Gomati.Item) (n : Nat) :=
  let e := FordSight.sample i
  match n with
  | 0 => e
  | 1 => {e with patient.count := 0}
  | 2 => {e with patient.count := 2}
  | 3 => {e with agent.count := 2}
  | 4 => {e with evidence.records := []}
  | 5 => {e with patient.id := e.agent.id}
  | _ => {e with agent.id := e.agent.id + 1}

private def checkAll : IO Unit := do
  let mut tests := 0
  let mut visible := 0
  let mut read := 0
  let mut hidden := 0
  for i in [Gomati.Item.cow,.tree,.barley] do
    for n in [:7] do
      let e := trial i n
      for (xs,changes) in [([river],true),([river,other],true),([river,river],true),
            ([other,river,other],true),([river,conventional],false),
            ([conventional,other,river],false),([conventional],false),([other],false),([],false)] do
        let prior := FordJoined.run false xs e
        let next := FordJoined.run true xs e
        let delta := FordJoined.extras xs e
        unless prior.all next.contains && delta.length == (if n == 0 && changes then 6 else 0) &&
            (n == 0 || next.isEmpty) do
          throw <| IO.userError "Incorrect set of additional spellings."
        if !delta.isEmpty then visible := visible + 1
        if next.length > prior.length && delta.isEmpty then hidden := hidden + 1
        for z in next do
          let some (j,b) := FordContact.read z
            | throw <| IO.userError s!"No analysis for {z}."
          unless i == j && (FordScene.stems true xs).contains (b ++ "a") &&
              (FordContact.read (z ++ "!")).isNone &&
              (FordContact.read (z.dropRight 1)).isNone do
            throw <| IO.userError s!"Incorrect inverse or failed rejection for {z}."
          read := read + 1
        tests := tests + 1
  unless tests == 189 && visible == 12 && hidden == 6 && read == 270 do
    throw <| IO.userError s!"Test counts changed {tests} {visible} {hidden} {read}."
  IO.println s!"Checked {tests} comparisons. {visible} gained six forms, {hidden} gained derivations only. Read {read} outputs and rejected {2 * read} alterations."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then
    checkAll
    checkQuestions
    return ← checkCounts
  let e := FordSight.sample .cow
  IO.println "Constructed example with a non-name river crossing"
  for w in FordSight.run true [river] e do
    IO.println s!"  {w.1} + {w.2.1} + {w.2.2}"
  for z in FordJoined.extras [river] e do IO.println s!"  {z}"
  IO.println "If a conventional name is also available"
  let rivals := [river,conventional]
  for b in [false,true] do
    let xs := FordJoined.run b rivals e
    let reading := if b then "Extended" else "Strict"
    IO.println s!"  {reading} reading gives {xs.length} derivations, {xs.eraseDups.length} spellings."
