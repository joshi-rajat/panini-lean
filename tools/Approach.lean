import Panini.Whole.ApproachExamples

open Panini Whole Approach Approach.Examples
open Batch.B126 (Phone)

private def checkAll : IO Unit := do
  let ps := Grammar.Phonemes.phones.map Grammar.Phonemes.to126
  let mut total := 0
  let mut accepted := 0
  let mut maximum := 0
  let mut outputs := 0
  for p in ps do
    for q in ps do
      for b in ["pra","apa","ava","upa"] do
        let x := sample ⟨p,[]⟩ ⟨q,[]⟩ b
        let ws := (grammar (total % 2 == 0)).outputs x
        let expected := if p.hal && q.hal then texts x else []
        unless ws == expected && ws.eraseDups == ws do
          throw <| IO.userError s!"Wrong output at {repr p}, {repr q}, {b}"
        if !ws.isEmpty then accepted := accepted + 1
        if ws.length == 8 then maximum := maximum + 1
        outputs := outputs + ws.length
        total := total + 1
  let mut windows := 0
  for p in ps do
    for q in ps do
      let s : Stem := ⟨p,[q]⟩
      if p.hal then
        unless endings s == table s && joins "puruṣ" s [.p .a,.p .s] == joins "puruṣ" s [.p .o] do
          throw <| IO.userError "An ending affected a previous boundary."
        windows := windows + 1
  unless total == 8464 && accepted == 4356 && maximum == 49 && outputs == 8000 &&
      windows == 1518 do
    throw <| IO.userError s!"Counts {total}, {accepted}, {maximum}, {outputs}, {windows}"
  IO.println s!"Checked {total} action inputs. {accepted} admitted, {outputs} outputs, {maximum} cases reaching eight. Replayed {windows} continuation tests."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then checkAll
  else
    IO.println "8.1.4   puruṣa + puruṣa + nidhana + upa + iṇ"
    for w in (grammar true).outputs cited do IO.println w
    IO.println s!"After a prior expression of the object    {(grammar true).outputs prior}"
    IO.println s!"With another controller in the group      {(grammar true).outputs other}"
    IO.println "Separate constructed test with three optional contacts"
    for w in (grammar true).outputs stress do IO.println w
