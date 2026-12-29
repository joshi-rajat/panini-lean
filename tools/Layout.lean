import Panini.Decode
import Panini.Recital
import Panini.Grammar.Visarga

/-! Display the actual intervals, independently recovered from a layout. -/
open Panini Panini.Design Panini.Grammar.Visarga

private def spell (xs : List Sound) := String.intercalate " " (xs.map iast)

private def prefixOf (sound : Sound) : String :=
  iast sound ++ (if sound ∈ decode .a 4 then "" else "a")

private def title (c : Code) : String :=
  let markers := ["", "Ṇ₁", "K", "Ṅ", "C", "Ṭ", "Ṇ₆", "M", "Ñ", "Ṣ", "Ś", "V", "Y", "R", "L"]
  prefixOf c.1 ++ markers[c.2]?.getD "?"

private def letter : Marker → String
  | .V => "V" | .K => "K" | .«Ṅ» => "Ṅ" | .C => "C" | .«Ṭ» => "Ṭ"
  | .«Ṇ» => "Ṇ" | .M => "M" | .«Ñ» => "Ñ" | .«Ṣ» => "Ṣ" | .«Ś» => "Ś"
  | .Y => "Y" | .R => "R" | .L => "L"

open Starts in
private def names : IO Unit := do
  let xs := Tradeoff.thirteenSounds
  IO.println "# Keeping the first sound of each abbreviation\n"
  IO.println "Start at the first occurrence of the initial sound and stop at the position named by the capital letter. Count from one and include both ends. An extra copy of the same sound does not change the set.\n"
  IO.println "The original table uses Ṇ in two places. Subscripts in the first column distinguish them. Giving each letter one position forces at least two changes. [Lean proves](../Panini/Starts.lean) that the only two-edit solution sends **aṆ₁ to aV** and **chaV to chaY**. This is an alternative encoding of 41 sets. It makes no claim about historical usage.\n"
  IO.println "## 45 sound positions and 13 closing letters\n"
  IO.println (spell xs)
  IO.println ""
  IO.println (String.intercalate ", " (letters.map fun t => s!"{letter t} = {boundary t}"))
  IO.println ""
  IO.println "| Original | New | First | Last | Sounds in the interval |"
  IO.println "|---|---|---:|---:|---|"
  for c in inventory do
    let t := name c
    let first := xs.idxOf c.1 + 1
    let out := unpack xs boundary c.1 t
    IO.println s!"| {title c} | {prefixOf c.1}{letter t} | {first} | {boundary t} | {spell out} |"
  IO.println "\n## Where the sequence changes\n"
  IO.println "All 41 sound sets agree. The original sequences below use the full traditional intervals, including the last h of aL and haL. These twelve groups contain both kh and ch. [Lean proves](../Panini/Recital.lean) that none can retain its original sequence with 45 positions, 13 cuts and the prescribed starting sounds. The other 29 sequences agree exactly in this construction.\n"
  IO.println "The four Y groups used to finish with p and now finish with t. The other eight groups gain an extra k and p. A calculation that uses only membership cannot see these differences.\n"
  IO.println "| Original | Original length | New length | Last sound before | Last sound after |"
  IO.println "|---|---:|---:|---|---|"
  for c in Recital.changed xs (boundary ∘ name) do
    let old := decode c.1 c.2
    let out := unpack xs boundary c.1 (name c)
    let last (phones : List Sound) := (phones.getLast?.map iast).getD "—"
    IO.println s!"| {title c} | {old.length} | {out.length} | {last old} | {last out} |"

private def display (d : Layout) : IO Unit := do
  IO.println s!"## {d.cuts.length} cuts and {d.word.length} sound positions\n"
  IO.println (spell d.word)
  IO.println ""
  IO.println ("Cut after positions " ++ String.intercalate ", " (d.cuts.map toString) ++ ".\n")
  IO.println "| Class | First | Last | Sounds in the interval |"
  IO.println "|---|---:|---:|---|"
  for c in inventory do
    let some w := locate d.word d.cuts c
      | throw (IO.userError s!"Failed to recover {title c}")
    IO.println s!"| {title c} | {w.1+1} | {w.2} | {spell (extract d.word w)} |"
  IO.println ""

private def invalid : IO UInt32 := do
  IO.eprintln "Use a cut budget, price SOUND CUT, names, or all."
  return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | ["names"] => names
  | ["all"] =>
    IO.println "# Four optimal layouts\n"
    IO.println "Each table represents the same 41 sound sets. Count from one and include both ends. A sound such as *kh* occupies one position. If the same sound appears twice in an interval, it contributes one member to the set. The subscripts on Ṇ distinguish rows 1 and 6 of the traditional table.\n"
    IO.println "The [interval search](../Panini/Decode.lean) reconstructs every row from the sound list and cuts. The [budget theorem](../Panini/Design.lean) proves optimality.\n"
    for d in [Layout.traditional,.thirteen,.twelve,.eleven] do display d
  | [n] =>
    let some limit := n.toNat? | return ← invalid
    let some d := withCuts limit | do
      IO.eprintln "All 41 sets need at least eleven cuts."
      return 1
    display d
  | ["price", a, b] =>
    let some ps := a.toNat? | return ← invalid
    let some pc := b.toNat? | return ← invalid
    let d := cheapest ps pc
    IO.println s!"Minimum cost {cost d ps pc}\n"
    display d
  | _ => return ← invalid
  return 0
