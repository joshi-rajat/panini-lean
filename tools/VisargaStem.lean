import Panini.Whole.VisargaStemCase
import Panini.Whole.VisargaStemExamples

open Panini Whole Batch
open Near.Examples (temporal village city)
open VisargaStem.Proximity (pain)

private def checkAll : IO Unit := do
  let mut cells := 0
  let mut paths := 0
  let mut phrases := 0
  -- The middle two are mechanical checks of the writing convention.
  for stem in ["duḥkha","rāḥpaḥka","gaḥphara","rāma"] do
    for g in [Grammar.Paradigm.Gender.masc,.neuter] do
      let e := Nouns.Entry.ordinary stem g
      for (c,n) in B063.allCells do
        let x : Nouns.Request := ⟨e,c,Lexical.representative n⟩
        let ys := VisargaStem.run false x
        unless !ys.isEmpty && ys == VisargaStem.run true x do
          throw <| IO.userError "Missing or unstable history."
        cells := cells + 1
        for (h,w) in ys do
          let rs := VisargaStem.explain w
          unless rs.length ≤ 6 && rs.contains ((e,c,n),h) &&
              rs.all (fun (r,t) => VisargaStem.valid w r t) &&
              !(VisargaStem.valid (w ++ "!") (e,c,n) h) do
            throw <| IO.userError s!"Bad replay at {w}."
          paths := paths + 1
  for k in [1,2,3,700] do
    for i in [temporal,Near.Examples.on,Near.Examples.below] do
      let x := {pain k with particle := i}
      for (p,w) in VisargaStem.Proximity.run true x do
        let rs := VisargaStem.Proximity.parse i {} true w
        unless rs.any (fun (v,e,n) =>
            v == p.mode && e == x.noun && Integration.NumberCase.number? k == some n) &&
            rs.length == (if k == 1 then 2 else 1) &&
            (VisargaStem.Proximity.parse i {} false w).isEmpty do
          throw <| IO.userError s!"Bad phrase reading at {w}."
        phrases := phrases + 1
  unless cells == 168 && paths == 176 && phrases == 20 do
    throw <| IO.userError s!"Unexpected totals {cells}, {paths}, {phrases}."
  IO.println s!"Checked lexical visarga and controls in {cells} cells. Replayed {paths} histories and inverted {phrases} phrases."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then checkAll
  else
    for k in [1,2,3] do
      for (p,w) in VisargaStem.Proximity.run false (pain k) do
        let rs := VisargaStem.Proximity.parse temporal {} true w
        IO.println s!"{w}    {p.mode.text} | {p.noun}    {rs.length} noun readings"
