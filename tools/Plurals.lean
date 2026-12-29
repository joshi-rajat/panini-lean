import Panini.PluralTrace

/-! Make a reading copy of the actual intermediate states. -/
open Panini Panini.Conflict Panini.Conflict.Transfer
open Batch.B063 (Case)

def casesInTest : List (String × Case) :=
  [("Instrumental",.instr), ("Dative",.dat), ("Ablative",.abl)]

def suffix : Conflict.Ending → String
  | .bhis => "bhis" | .bhyas => "bhyas" | .ais => "ais"
  | .bhyam => "bhyām" | .su => "su"

def numberOf : Rule → String
  | .replace => "7.1.9" | .lengthen => "7.3.102" | .raise => "7.3.103"

def traceRow (label : String) (c : Case) : IO Unit := do
  let stem := "mantr"
  let some input := Trace.chosen stem 3 c | throw (IO.userError "Missing plural")
  let rulesHere := (Live.liveChoices stem.toList (start input)).map numberOf
  let [winner] := Trace.candidatesAfterChoice stem 3 c true
    | throw (IO.userError "Expected a unique result")
  let some xs := Trace.body stem.toList winner | throw (IO.userError "Unsupported stem")
  let [word] := Trace.generate stem 3 c true | throw (IO.userError "Expected one form at pause")
  let before := stem ++ "a + " ++ suffix input
  let after := stem ++ winner.vowel.text ++ " + " ++ suffix winner.ending
  let cells := [label,before,String.intercalate ", " rulesHere,after,String.mk xs ++ "s","**" ++ word ++ "**"]
  IO.println ("| " ++ String.intercalate " | " cells ++ " |")

def main : IO Unit := do
  IO.println "# What can we tell from the ending of *mantra*?\n"
  IO.println "For three or more, one spelling points to the instrumental. The dative and ablative give the same spelling. The words alone cannot separate those two cases in this model.\n"
  IO.println "| Case | Starting parts | Competing rules | After the winning change | Before final s changes | At pause |"
  IO.println "|---|---|---|---|---|---|"
  for (name,c) in casesInTest do traceRow name c
  IO.println "\n## Why the forms differ\n"
  IO.println "1. [1.4.21](../Panini/Certified/Bases.lean) selects the plural column. [4.1.2](../Panini/Certified/Feminines.lean) supplies the ending for the chosen case. A shared spelling can occupy two different positions in the table."
  IO.println "2. In the [four-ending experiment](../Panini/DeclensionPriority.lean), we first prefer the narrower rule. This is an assumption. At *bhis*, 7.1.9 therefore replaces the ending with *ais*. At *bhyas*, the two stem changes have equal strength. Our reading of 1.4.2 gives priority to the later one, 7.3.103, which changes *a* to *e*."
  IO.println "3. In *mantra + ais*, the two vowels *a* and *ai* become one *ai* under [6.1.88](../Panini/Certified/Sandhi.lean). Both forms end in *s*. The [last two steps](../Panini/Certified/Pause.lean) mark that sound as *ru* under 8.2.66 and produce *ḥ* at a pause under 8.3.15.\n"
  IO.println "## What the proof covers\n"
  IO.println "The table runs the program for a count of three. The [proof](../Panini/PluralTrace.lean) covers every count, all seven case labels and either way of treating the stem and ending as one or two sites. `two_readings` characterizes the inputs producing each spelling. `path_iff` relates the computed outputs to derivations with an explicit intermediate sound.\n"
  IO.println "The caller supplies an ordinary short-a stem with the behaviour of *mantra*, its case and a count. The test covers only these two plural endings and a pause. An empty result leaves other endings, numbers and exceptional stems open. It makes no claim about accent, Vedic options, the choice of case in a sentence or the order of all rules in the book."
