import Panini.Whole.KharExamples

open Panini Whole Khar Khar.Edge
open Batch.B126 (Phone Form)

private def orders : List Rank :=
  let ns := List.range 4
  ns.flatMap fun d => ns.flatMap fun c => ns.flatMap fun h =>
    ns.map fun b => fun
      | .dental => d
      | .cluster => c
      | .hiss => h
      | .breath => b

private def checkAll : IO Unit := do
  let phones := Grammar.Phonemes.phones.map Grammar.Phonemes.to126
  let mut contacts := 0
  let mut hard := 0
  let mut differences := 0
  for p in phones do
    for q in none :: phones.map some do
      let i := Edge.site "vṛkṣ" ⟨p,q⟩
      let ys := (Edge.grammar standard).outputs i
      let zs := (Edge.grammar alternate).outputs i
      unless !ys.isEmpty && ys.all zs.contains do
        throw <| IO.userError "An earlier form failed to extend."
      if Ru.zone i.onset == .hard then hard := hard+1
      if ys != zs then
        unless ys.length == 1 && zs.length == 2 &&
            Khar.group p == .hiss && q.any (fun r => Khar.group r == .hiss) do
          throw <| IO.userError "Unexpected 35/36 overlap."
        differences := differences+1
      contacts := contacts+1
  let answers := forty.map (fun s => trials.map (Edge.grammar (Edge.realize s)).outputs)
  unless answers.length == 40 && answers.eraseDups == answers && identifiableClasses.length == 16 do
    throw <| IO.userError "The six tests failed to separate the forty settings."
  for r in orders do
    let g := Khar.grammar r
    let h := Khar.grammar (representative (behavior r))
    for u in panels do
      unless g.outputs (witness u) == h.outputs (witness u) do
        throw <| IO.userError "A rank vector disagrees with its representative."
  unless orders.length == 256 && contacts == 2162 && hard == 611 && differences == 9 do
    throw <| IO.userError s!"Unexpected totals {contacts}, {hard}, {differences}."
  IO.println s!"Checked {contacts} contacts including {hard} hard onsets. Two readings differ in {differences} windows. Compared 256 rankings and separated all 40 combined behaviors."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then checkAll
  else
    let right : List Form :=
      [[.p .k,.p .a,.p .r,.p .o,.p .t,.p .i],[.p .p,.p .a,.p .c,.p .a,.p .t,.p .i],
       [.p .«ś»,.p .e,.p .t,.p .e],[.p .«ṣ»,.p .a,.p .«ṇ»,.p .«ḍ»,.p .e],
       [.p .k,.p .«ṣ»,.p .u,.p .r,.p .a,.p .m]]
    for xs in right do
      IO.println s!"vṛkṣas + {Ru.spell xs}    {say "vṛkṣ" xs}"
