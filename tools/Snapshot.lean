import Panini.Whole.SnapshotContact
import Panini.Whole.SnapshotRu

open Panini Panini.Whole Snapshot

private def sample : LastContact.Request :=
  ⟨some "ud",true,.stand,.s,.th,[.a,.n,.a,.m]⟩

private def checkAll : IO Unit := do
  let mut absent := 0
  let mut early := 0
  let mut middleCount := 0
  let mut late := 0
  let x := LastContact.input sample
  for o in List.finRange 3983 do
    let c := client o
    let k := inspect c x (edits sample .keep)
    let l := inspect c x (edits sample .lose)
    if o < LastContact.producer then
      unless k == some (0,x) && l == k do throw <| IO.userError "Expected original root."
      early := early+1
    else
      unless k == some (1,changed sample) do throw <| IO.userError "Expected changed onset."
      if o < LastContact.reducer.observer then
        unless l == k do throw <| IO.userError "Expected replacement before loss."
        middleCount := middleCount+1
      else
        unless l == some (2,removed sample) do throw <| IO.userError "Expected loss."
        late := late+1
    let r := inspect c [.s] history
    if o < Ru.producer && o != Ru.between && o != Ru.voiced then
      unless r.isNone do throw <| IO.userError "An inconsistent reading was accepted."
      absent := absent+1
    else
      unless r == some (2,[.u]) do throw <| IO.userError "A consistent reading was lost."
  unless early == 3975 && middleCount == 4 && late == 4 && absent == 3751 &&
      (inspect LastContact.hardener x [lastEdit sample]).isNone &&
      (inspect LastContact.hardener [.s] history.reverse).isNone do
    throw <| IO.userError "Unexpected totals or a broken edit history passed."
  IO.println s!"Snapshot checked three histories at all 3983 possible addresses. Cuts after ud numbered {early}, {middleCount}, {late}. No common cut at {absent} addresses in the ru test."

def main (_ : List String) : IO Unit := checkAll
