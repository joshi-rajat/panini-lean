import Panini.Whole.LiquidReplay
open Panini.Whole Liquid

private def sample : Reading := ⟨.cow,"jal",.place,false,true⟩

private def checkAll : IO Unit := do
  let mut tests := 0
  let long := "j" ++ String.join (List.replicate 100 "ampibatyatra")
  for i in [Gomati.Item.cow,.barley,.tree] do
    for b in ["jal","dugdh","jampibatyatr",long] do
      for c in [DrinkGrade.Cue.place,.time] do
        let base : Reading := ⟨i,b,c,false,false⟩
        let x := build base .neuter
        let results := run x
        unless results.length == 4 && results.eraseDups == results &&
            (forms x).all results.contains &&
            (run (build base .masc)) == results do
          throw <| IO.userError "Unexpected endings or gender split."
        for w in results do
          let some r := parse w | throw <| IO.userError "Missing reading."
          unless r.item == i && r.base == b && r.cue == c && render r == w &&
              (parse (w ++ "t")).isNone do
            throw <| IO.userError "Unlicensed reading."
          tests := tests + 1
  let x := build sample .neuter
  for q in [{x with agent := ⟨4,2⟩},{x with patient := ⟨5,0⟩},{x with patient := ⟨4,1⟩},
            {x with owner := {x.owner with records := []}},{x with base := "jal!"},
            {x with base := "āhār"},{x with owner := {x.owner with bearer := 9}},
            {x with time := {x.time with now := 80}}] do
    unless (run q).isEmpty do throw <| IO.userError "Bad input accepted."
  for w in ["", "gomatī", "gomatījalapibatyatra", "gomatījalaṅpibatyatra",
            "gomatījalaṃpibataḥatra","gomatījalaṃpibatyatrā","gomatījalaṃpibatyatra!"] do
    unless (parse w).isNone do throw <| IO.userError s!"Parsed {w}."
  IO.println s!"Liquid replayed {tests} unspaced outputs in both genders, including an object with 100 false boundaries. Rejected {tests + 15} controls."

private def showOne (w : String) : IO Unit := do
  let some r := parse w | return ← IO.println s!"{w} is outside the tested construction."
  let q := if r.cue == .place then "atra" else "adhunā"
  IO.println w
  IO.println s!"  {r.item.expected} · {r.base}am · pibati · {q}"
  IO.println s!"  Candidate stem {r.base}a (masculine or neuter)"

def main (args : List String) : IO Unit := do
  match args.filter (· != "--") with
  | ["--check-all"] => checkAll
  | [] => for w in run (build sample .neuter) do showOne w
  | xs => for w in xs do showOne w
