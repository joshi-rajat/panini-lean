import Panini.Whole.EndingExamples

/-! Morphological analyses. Keep the SLP1 keys visible for comparison
with the internal forms. Pitches are constructed probes. -/
open Panini Panini.Whole.Samasanta Panini.Whole.Samasanta.Examples
open Certified CompoundsFinal
open CompoundSuffixes (Emphasis)

private def showItem : Piece → String
  | .member s => s
  | .suffix .tac => "[ṭac]"
  | .suffix .ac => "[ac]"
  | .suffix .a => "[a]"
  | .suffix s => reprStr s

private def showPath : Path → String
  | .append => "added"
  | .skip => "omitted"
  | .suppress => "blocked"
  | .reinstate => "restored"

private def showCase (i : Input) : IO Unit := do
  IO.println s!"{i.f.left} + {i.f.right}   sensitive = {sensitive i}"
  for b in [false,true] do
    let tag := if b then "optional first" else "mandatory first"
    for ((h,_),r,q) in (grammar (preferClass b) accent).run i do
      let txt := String.intercalate " " (r.items.map showItem)
      let tones := String.join (q.map fun t => match t with
        | .anudatta => "L" | .udatta => "H" | .svarita => "S")
      IO.println s!"  {tag}   5.4.{number h.1} {showPath h.2}   {txt}   {tones}"

private def samples : List Input :=
  [praiseKing "su",praiseKing "ati",praiseKing "parama",make "kim" "rAjan" .contempt,
   noRoad,days,chest,withheld]

private def subset (xs ys : List Output) := xs.all ys.contains

private def grid : List Input := Id.run do
  let mut out := []
  for i in samples ++ [make "eka" "ahan",make "saNKyAta" "ahan",
      make "puRya" "ahan",make "su" "paTin",make "naY" "rAjan",make "ati" "Svan",
      make "prati" "sAman",make "dvi" "aYjali",make "grAma" "takzan",
      make "arDa" "nO",make "dvi" "KArI",make "mahat" "brahman",
      make "go" "go",make "no" "match",make "mahA" "akzi",
      make "brahman" "varcas",make "ava" "tamas",make "anu" "rahas",
      make "pra" "aDvan",make "dvi" "aNguli",make "sarva" "rAtri",make "pUrva" "sakTi",
      {f := {kind := .tat,left := "Svas",right := "vasIyas",sense := .blessingPraise}},
      {f := {kind := .tat,left := "mahA",right := "uras",sense := .foremost}},
      {f := {kind := .tat,left := "mahA",right := "anas",name := true}},
      {f := {kind := .tat,left := "a",right := "Svan",comparison := .rightStandard}}] do
    for use in [Emphasis.praise,.contempt,.other] do
      for k in [Kind.tat,.dvigu,.bahu] do
        for v in [false,true] do
          for n in [false,true] do
            let f := {i.f with
              kind := k,vedic := v,neuter := v,numeral := n
              aggregate := n,brahmin := true,territory := n,residence := n}
            out := {i with f,attitude := use} :: out
  return out

private def checkAll : IO Unit := do
  let mut different := 0
  let mut empty := 0
  for g in grounds do
    unless grid.any (fun i => tat i.f && active i g) do
      throw <| IO.userError s!"Missing test for 5.4.{number g}"
  for i in grid do
    let a := results false i
    let b := results true i
    let changed := !(subset a b && subset b a)
    let bareTest := (b.any (fun x => x.1 == bare i.f)) && !(a.any (fun x => x.1 == bare i.f))
    unless sensitive i == changed && changed == bareTest && a.isEmpty == b.isEmpty do
      throw <| IO.userError s!"Mismatch at {i.f.left} {i.f.right}"
    if changed then different := different + 1
    if a.isEmpty then empty := empty + 1
  unless grid.length == 1224 && different == 244 && empty == 468 do
    throw <| IO.userError "Compound regression counts changed."
  IO.println s!"Checked {grid.length} compound inputs. {different} depend on source order and {empty} have no proposal in scope."

def main (args : List String) : IO Unit := do
  match args.filter (· != "--") with
  | ["--check-all"] => checkAll
  | [l,r] => showCase (make l r)
  | _ =>
    IO.println "Constructed inputs with initial HL. SLP1 members and internal affixes before realization."
    for i in samples do showCase i
