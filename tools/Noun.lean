import Panini.Whole.Bound

/-!
Inspect all case and number readings of one or more words at pause.
No lexical filter is applied to the ordinary short-a candidate stems.
-/

open Panini Panini.Whole
open Batch.B063 (Case Count)

private def caseName : Case → String
  | .nom => "nominative" | .acc => "accusative" | .instr => "instrumental"
  | .dat => "dative" | .abl => "ablative" | .gen => "genitive" | .loc => "locative"

private def number : Count → String
  | .sg => "singular" | .du => "dual" | .pl => "plural"

private def family : Nouns.Entry → String
  | .ordinary _ .masc => "ordinary masculine candidate"
  | .ordinary _ .neuter => "ordinary neuter candidate"
  | .alternating _ => "listed masculine noun"

private def showWord (w : String) : IO Unit := do
  let rs := Unknown.identify w
  IO.println s!"{w}  ({rs.length})"
  for (e,c,n) in rs do
    IO.println s!"  {e.stem} · {family e} · {caseName c} {number n} · {Batch.B063.sup c n}"

def main (args : List String) : IO Unit := do
  IO.println "This model proposes ordinary stems by spelling. Check those against a dictionary."
  for w in (if args.isEmpty then ["rāmābhyām","devebhyaḥ","rājabhiḥ","pathaḥ"] else args) do
    showWord w
