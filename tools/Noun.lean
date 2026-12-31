import Panini.Whole.VisargaStemCase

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

private def showWord (trace : Bool) (w : String) (title : String)
    (rows : List Lexical.Explanation)
    (valid : Unknown.Reading → Nouns.History → Bool) : IO Unit := do
  IO.println s!"{w}{title}  ({rows.length})"
  for (r,h) in rows do
    unless valid r h do throw (IO.userError s!"Invalid record for {w}")
    let (e,c,n) := r
    IO.println s!"  {e.stem} · {family e} · {caseName c} {number n} · {Nouns.citation h}"
    if trace then IO.println (details w h)

def main (args : List String) : IO Unit := do
  IO.println "This model proposes ordinary stems by spelling. Check those against a dictionary."
  let compare := args.contains "--participles"
  let words := args.filter fun a => a != "--trace" && a != "--participles"
  let defaults := if compare then ["rājñaḥ","rājānam","rāmasya","rāmeṇa"]
    else ["rāmābhyām","devebhyaḥ","rājabhiḥ","pathaḥ","rāmāt","phalaiḥ"]
  if compare then
    IO.println "Object of dviṣ with śatṛ. The two contexts differ in the source of the participle."
  for w in (if words.isEmpty then defaults else words) do
    if compare then
      for (title,i) in [(" · direct", Participle.direct),
          (" · replacing laṭ", Participle.substituted)] do
        showWord (args.contains "--trace") w title
          (VisargaStem.historiesIn Participle.test i w) (VisargaStem.validIn Participle.test i w)
    else
      showWord (args.contains "--trace") w "" (VisargaStem.explain w) (VisargaStem.valid w)
