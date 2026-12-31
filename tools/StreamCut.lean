import Panini.Whole.StreamCutIndex
open Panini.Whole StreamCut
open Liquid (Reading render)

private def exampleOne : Reading := ⟨.cow,"jal",.place,false,true⟩
private def exampleTwo : Reading := ⟨.barley,"dugdh",.time,true,false⟩
private def book : Book := ["jal","dugdh"]

private def showOne (t : String) : IO Unit := do
  let s := t.data
  IO.println t
  IO.println s!"  Without a dictionary, {count s} ways to divide the text."
  match solve book s with
  | none => IO.println "  No division using just jala and dugdha."
  | some js =>
    let words := (pieces s 0 js).map String.mk
    IO.println ("  Using jala and dugdha   " ++ String.intercalate " | " words)

private def checkAll : IO Unit := do
  let a := render exampleOne
  let b := render exampleTwo
  let pair := (a ++ b).data
  unless count pair == 2 && solve book pair == some [a.data.length] &&
      solve ["jal"] pair == none && count [] == 0 && count (pair ++ ['x']) == 0 do
    throw <| IO.userError "Failed dictionary or altered text control."
  let xx := (render seed ++ render seed).data
  unless count xx == 2 && (plans xx).all (fun js => (pieces xx 0 js).all (check counter)) do
    throw <| IO.userError "The two-base counterexample lost a division."
  let two := [exampleOne.base,(fuse exampleOne exampleOne).base]
  unless total [] pair == 0 && total book [] == 0 && total book pair == 1 &&
      atIndex book pair 0 == some [a.data.length] && atIndex book pair 1 == none do
    throw <| IO.userError "Empty dictionary, empty input or unique division failed."
  let mut tests := 0
  for n in [1:9] do
    let s := (String.join (List.replicate n a)).data
    let full := plans s
    unless count s == 2 ^ (n-1) && full.length == count s && full.eraseDups == full &&
        (full.filter fun js => (pieces s 0 js).all (check book)) == [cuts s] do
      throw <| IO.userError "Small division counts disagree."
    let allowed := full.filter (fits two s 0)
    unless total two s == allowed.length && total (two ++ two) s == allowed.length do
      throw <| IO.userError "Table and enumeration disagree for the two-entry dictionary."
    for i in [0:allowed.length + 1] do
      unless atIndex two s i == allowed[i]? do
        throw <| IO.userError "Incorrect indexed division."
    for js in full do
      unless (pieces s 0 js).all accepts && (pieces s 0 js).flatten == s do
        throw <| IO.userError "Unlicensed or non-reconstructing pieces."
    tests := tests + full.length
  let t := (String.join (List.replicate 32 a)).data
  unless count t == 2^31 && solve book t == some (cuts t) do
    throw <| IO.userError "Unexpected count on a repeated spelling."
  let n := total two t
  unless n == 3524578 && total book t == 1 && atIndex two t n == none &&
      atIndex two t (n-1) == some (cuts t) do
    throw <| IO.userError "Unexpected number or final division in the table."
  IO.println s!"StreamCut replayed {tests} divisions. On 32 repeated clauses, {count t} unrestricted, {n} with pairs allowed and one with the short dictionary."

def main (args : List String) : IO Unit := do
  match args.filter (· != "--") with
  | ["--check-all"] => checkAll
  | [] =>
    showOne (render exampleOne ++ render exampleTwo)
    showOne (render exampleOne ++ render exampleTwo ++ render exampleOne)
  | xs => for t in xs do showOne t
