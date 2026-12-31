import Panini.Whole.RegionPlural
import Panini.Whole.RajanWord

open Panini Panini.Whole RegionOrder RegionClan

private def insertions (a : Route) : List Route → List (List Route)
  | [] => [[a]]
  | b :: rest => (a :: b :: rest) :: (insertions a rest).map (b :: ·)

private def orders : List Route → List (List Route)
  | [] => [[]]
  | a :: rest => (orders rest).flatMap (insertions a)

private def spell (xs : List (Option (List String))) : String :=
  String.intercalate " | " (xs.map fun y => String.intercalate " + " (y.getD ["rejected"]))

def main (args : List String) : IO Unit := do
  let ranks := orders order
  let ask (x : Request) := (ranks.map (observe x)).eraseDups
  if !args.contains "--check-all" then
    for target in [2,5] do
      IO.println s!"Kuru, count = 3, counted index = {target}, head = 2"
      IO.println (spell (ask (kurus 3 target)))
    for n in [1,2,3] do
      IO.println s!"Royal adjective, neuter nominative, count = {n}   {Rajan.sample Rajan.king n}"
    return
  unless ranks.length == 5040 do throw <| IO.userError "Missing order."
  for rank in ranks do
    unless rank.length == 7 && order.all rank.contains do
      throw <| IO.userError "Not a ranking."
  for i in [2,5] do
    let x := kurus 3 i
    unless (ask x).length == (if i == 2 then 1 else 3) &&
        constant x == ((ask x).length == 1) &&
        (grammar.outputs x).head? == observe x order do
      throw <| IO.userError "Ranking and pairwise check differ."
  let mut seen := 0
  for g in [Grammar.Paradigm.Gender.masc,.neuter] do
    for c in [Batch.B063.Case.nom,.acc,.instr,.dat,.abl,.gen,.loc] do
      for n in [1,2,3] do
        let i : Rajan.Input := ⟨Rajan.king,g,c,n⟩
        let actual := Rajan.run i
        let expected := (Grammar.Paradigm.derive? "rājakīya" g c n).getD []
        unless !actual.isEmpty && actual.map Prod.snd == expected do
          throw <| IO.userError "Declension mismatch."
        for (h,w) in actual do
          unless Nominal.check (Rajan.head i "rājakīya") h w do
            throw <| IO.userError "Broken nominal history."
        for f in [{Rajan.king with links := []},{Rajan.king with stem := "rAjak"},
                  {Rajan.king with role := .loc}] do
          unless (Rajan.run {i with source := f}).isEmpty do
            throw <| IO.userError "Invalid source."
        seen := seen + 1
  IO.println s!"Compared {ranks.length} rankings on two Kuru inputs. Replayed {seen} adjective cells and rejected {3*seen} altered sources."
