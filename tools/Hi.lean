import Panini.Whole.HiFour
import Panini.Whole.HiFast

/-! Inspect correlated contours by index, including large series. -/
open Panini Panini.Whole CausalHi CausalHi.Tests
open Batch.B183 (Tone Contour)

private def terms (n : Nat) := reason :: List.replicate (n-1) consequence

private def showPitch (p : Contour) := String.join (p.map fun t =>
  match t with | .anudatta => "L" | .udatta => "H" | .svarita => "S")

private def check : IO Unit := do
  let mut tested := 0
  for n in [2:9] do
    for j in [0:n+1] do
      let xs := sites context (retune j (terms n))
      let m := CausalHi.count hi xs
      let expected := if j == n then 2^n - 1 else 2^j
      let ps := contours hi xs
      unless m == expected && ps.length == m && ps.eraseDups == ps do
        throw <| IO.userError s!"Wrong set at {n} verbs, {j} flexible."
      let t := index hi xs
      unless t.size == m do throw <| IO.userError "Incorrect table size."
      for r in [0:m+1] do
        let v := (t.get r).map (decode xs)
        unless v == ps[r]? do throw <| IO.userError s!"Mismatch at index {r}."
        tested := tested + 1
  let xs := sites context (terms 80)
  let t := index hi xs
  let m := t.size
  unless m == 2^80 - 1 && (t.get (m-1)).isSome &&
      (t.get m).isNone do
    throw <| IO.userError "Could not select the last 80-verb reading or reject the next."
  IO.println s!"Checked {tested} indexed lookups against generated contours and the 80-verb boundary."

private def printResult (n i : Nat) : IO Unit := do
  if n < 2 then
    IO.println "This construction requires both a reason and a consequence."
    return
  let xs := sites context (terms n)
  let t := index hi xs
  let m := t.size
  IO.println s!"{n} verbs, {m} distinct patterns, numbered 0 through {m-1}"
  match (t.get i).map (decode xs) with
  | none => IO.println s!"No reading at {i}."
  | some ps => IO.println s!"{i}   {String.intercalate " " (ps.map showPitch)}"

def main (args : List String) : IO Unit := do
  let args := args.filter (· != "--")
  if args == ["--check-all"] then
    check
    return
  if let [n,i] := args then
    if let (some k,some r) := (n.toNat?,i.toNat?) then
      printResult k r
      return
  IO.println "Constructed Vedic hi series. H = high, L = low. Pitches precede group operations."
  for ps in contours hi sample do
    IO.println s!"  {String.intercalate "  " (ps.map showPitch)}"
  let ms := (List.range 5).map fun j => CausalHi.count hi (sites context (retune j four))
  IO.println s!"Counts with the first 0 to 4 input highs retained in the four-verb probe   {ms}"
  IO.println "Give two numbers to select a series length and zero-based pattern number."
