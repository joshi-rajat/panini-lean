import Panini.Whole.Explain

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

private def winner : Option Conflict.Rule → String
  | none => ""
  | some .replace => " · 7.1.9"
  | some .lengthen => " · 7.3.102"
  | some .raise => " · 7.3.103"

private def details (w : String) : Nouns.History → String
  | .inl (j,_,r,t,_,_) =>
    s!"    slot {j.val + 1}{winner r} · before pause {t.base ++ t.text} → {w}"
  | .inr t =>
    let spell := Derivation.StemAlternation.iast
    let branch := spell t.chosen.data
    let graded := spell t.graded.data
    let joint := spell (t.left ++ t.right)
    s!"    selected {branch} · graded {graded} · before pause {joint} → {w}"

private def showWord (trace : Bool) (w : String) : IO Unit := do
  let rows := Explain.histories w
  IO.println s!"{w}  ({rows.length})"
  for (r,h) in rows do
    unless Explain.valid w r h do throw (IO.userError s!"Invalid record for {w}")
    let (e,c,n) := r
    IO.println s!"  {e.stem} · {family e} · {caseName c} {number n} · {Nouns.citation h}"
    if trace then IO.println (details w h)

def main (args : List String) : IO Unit := do
  IO.println "This model proposes ordinary stems by spelling. Check those against a dictionary."
  let words := args.filter (· != "--trace")
  let defaults := ["rāmābhyām","devebhyaḥ","rājabhiḥ","pathaḥ","rāmāt","phalaiḥ"]
  for w in (if words.isEmpty then defaults else words) do
    showWord (args.contains "--trace") w
