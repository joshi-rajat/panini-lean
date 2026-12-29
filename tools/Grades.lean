import Panini.GradeNames
import Panini.Grammar.Visarga

/-! Read symbolic half-mātrā samples with the grade-name model. -/
open Panini Panini.Batch Panini.GradeNames

private def readRegister : Char → Option B006.Register
  | 'H' => some .high | 'L' => some .low | _ => none

private def classify (x : Item) : String :=
  if applies false true true .vrddhi x then "vṛddhi (1.1.1)"
  else if applies false true true .guna x then "guṇa (1.1.2)"
  else "neither grade"

private def help : IO UInt32 := do
  IO.eprintln "Use BASE TRACE [nasal] or table. BASE is one of a i u ṛ ḷ e o ai au."
  IO.eprintln "Give one H or L per half-mātrā. For long ā try a HLLL."
  return 2

private def inspect (base pattern : String) (nasal : Bool) : IO UInt32 := do
  let some src := (decode .a 4).find? fun x => Grammar.Visarga.iast x == base
    | return ← help
  let some trace := pattern.toList.mapM readRegister | return ← help
  let some x := hear src trace nasal | do
    IO.eprintln "That duration or pitch pattern is outside the modeled inventory."
    return 1
  let kind := if nasal then "nasal" else "oral"
  IO.println s!"{base} · {pattern} · {kind} · {classify x}"
  return 0

private def display : IO Unit := do
  IO.println "# Duration and vowel grades\n"
  IO.println "The [Lean model](../Panini/GradeNames.lean) tests each reading on 168 pronunciations. Long ā in the first definition stays long in all four experiments. Each accepted vowel length allows three accents and two choices for nasality.\n"
  IO.println "| Duration restriction | Vṛddhi | Guṇa |"
  IO.println "|---|---:|---:|"
  for (left,right,label) in [(true,true,"Both sides"),(false,true,"Following group only"),
      (true,false,"First vowel only"),(false,false,"Neither side")] do
    IO.println s!"| {label} | {(admitted left right .vrddhi).length} | {(admitted left right .guna).length} |"
  IO.println "\n## The ordinary reading\n"
  IO.println "Each H or L stands for one half-mātrā of high or low pitch. The base in column one omits duration. Run `lake env lean --run tools/Grades.lean a HLLL` to try a long vowel. The table gives one oral example per base and duration. A dash means the inventory excludes that duration.\n"
  IO.println "| Base | HL | HLLL | HLLLLL |"
  IO.println "|---|---|---|---|"
  for src in decode .a 4 do
    let sample (q : B006.Quantity) :=
      ((hear src (B006.contour q .svarita) false).map classify).getD "—"
    IO.println s!"| {Grammar.Visarga.iast src} | {sample .hrasva} | {sample .dirgha} | {sample .pluta} |"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["table"] => display; return 0
  | [src,samples] => inspect src samples false
  | [src,samples,"nasal"] => inspect src samples true
  | _ => help
