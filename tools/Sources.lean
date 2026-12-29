import Panini.Reduction

/-! Inspect numerical pointers in the chosen edition or in a direct-case trace. -/
open Panini ScopeData ReadingList

def parseRef (s : String) : Option Catalog.Ref := do
  let [a,p,n] := s.splitOn "." | none
  let r : Catalog.Ref := ⟨← a.toNat?, ← p.toNat?, ← n.toNat?⟩
  if Catalog.valid r then return r else none

def showList (xs : List Nat) : String :=
  if xs.isEmpty then "—" else
  String.intercalate " " ((printRefs xs).map Integration.Execution.refText)

def showSet (ids : List Nat) : String := showList (ids.mergeSort (· ≤ ·))

def describe (r : Catalog.Ref) : IO UInt32 := do
  let i := Catalog.ordinal r
  let row := table i
  let sourceList := closure [i]
  IO.println s!"{Integration.Execution.refText r} · longest chain {depth i} steps"
  IO.println s!"Carried material   {showList row.carried}"
  IO.println s!"Scope headings     {showList row.scope}"
  IO.println s!"Minimal index      {showSet (Reduction.kept i)}"
  IO.println s!"All {sourceList.length} including the requested rule"
  IO.println (showSet sourceList)
  return 0

def traceSources (s : String) (d : Words.Case) (n : Nat) : IO UInt32 := do
  let direct := Scope.unique ((mentions s d n).map Catalog.ordinal)
  if direct.isEmpty then
    IO.eprintln "No derivation within the guarded neuter short-a direct cases."
    return 1
  let sourceList := needed s d n
  IO.println s!"Direct citations ({direct.length})"
  IO.println (showList direct)
  IO.println s!"With all recorded sources ({sourceList.length})"
  IO.println (showSet sourceList)
  return 0

def help : IO UInt32 := do
  IO.eprintln "Use a valid reference such as 6.4.117 or supply STEM nom|acc COUNT."
  return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | [ref] =>
    let some r := parseRef ref | return ← help
    describe r
  | [s, d, count] =>
    let some k := count.toNat? | return ← help
    match d with
    | "nom" => traceSources s .nom k
    | "acc" => traceSources s .acc k
    | _ => help
  | _ => help
