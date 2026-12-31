import Panini.Whole.NayaAdaptive

open Panini Batch Whole Naya

private def probes : List Test :=
  [false,true].flatMap fun s =>
    [false,true].flatMap fun o => [false,true].map (Test.mk s o)

private def known : List (Pre × String × String) :=
  [(.aa,"ānaya","ānayasva"),(.upa,"upanaya","upanayasva"),
   (.pra,"praṇaya","praṇayasva"),(.pari,"pariṇaya","pariṇayasva")]

private def checkAll : IO Unit := do
  let mut total := 0
  let mut productive := 0
  let mut ambiguous := 0
  for (b,a,m) in known do
    for r in all do
      let x := sample b r
      let (path,res) := (solve b).exec x
      unless path == tests && res == r do throw <| IO.userError "Lost a reason."
      for u in probes do
        let y := retain x u
        let check := keep r u
        let ws := grammar.outputs y
        let expect := if check.sense || check.object || check.verb then [m]
          else if check.cue then [a,m] else [a]
        unless ws == expect && (inferAll b ws).contains check &&
            ws.all (fun w => (infer w).contains check) do
          throw <| IO.userError s!"Expected {expect}, received {ws}."
        for (t,w) in run y do
          unless read w == some (b,t.choice) && t.reasons == check do
            throw <| IO.userError "Lost the preverb, series or context."
        if ws.length == 2 then ambiguous := ambiguous + 1
        productive := productive + ws.length
        total := total + 1
    let x := sample b ⟨false,false,false,true⟩
    let i := x.speech
    let wrong := {i with associate := some ⟨.yusmad,2,.spoken⟩}
    let speaker := {i with associate := some ⟨.asmad,3,.understood⟩}
    for bad in [{x with links := [7,9]},{x with bhvadi := []},
        {x with speech := {i with force := .other}},{x with speech := {i with metrical := true}},
        {x with speech := {i with actor := ⟨3,2⟩}},{x with speech := wrong},
        {x with speech := speaker},{x with speech := {i with associate := none}}] do
      unless (run bad).isEmpty do throw <| IO.userError "Accepted a bad directive."
    for s in [Certified.Voices.Meaning.honour,.lift,.initiate 3,.ascertain,.payWages,.settleDebt,.expend] do
      unless grammar.outputs {x with senses := [(8,s)]} == [m] &&
          grammar.outputs {x with senses := [(9,s)]} == [a,m] do
        throw <| IO.userError "Sense applied to the wrong occurrence."
    let o : Certified.Voices.Argument := {role := .object,locus := some 3,event := 8}
    for q in [{o with locus := some 2},{o with role := .means},{o with kind := .body},
              {o with kind := .bodilyPart},{o with event := 9}] do
      unless grammar.outputs {x with args := [q],senses := [(8,.initiate 2)]} == [a,m] do
        throw <| IO.userError "Overapplied the special grounds."
    unless grammar.outputs {x with args := [o]} == [m] && (infer a).length == 2 &&
        (infer m).length == 11 && (inferAll b [m]).length == 10 do
      throw <| IO.userError "Lost the internal object or a compatible record."
  for w in ["pranaya","parinaya","āṇaya","upaṇaya","ānayahi","ānayase"] do
    unless (infer w).isEmpty do throw <| IO.userError "Accepted an altered spelling."
  unless total == 384 && productive == 420 && ambiguous == 36 do throw <| IO.userError "Test count mismatch."
  IO.println s!"Naya compared {total} evidence selections, {productive} forms, {ambiguous} with both readings."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then checkAll
  else
    for (b,a,m) in known do
      IO.println s!"{a} fits {(infer a).length} records, {m} fits {(infer m).length}."
      let x := sample b ⟨true,false,false,true⟩
      for t in tests do
        let reason := if t.senses then "sense" else if t.objects then "object" else "benefit"
        IO.println s!"  Keep only {reason} information → {observe x t}"
