import Panini.Bhavanti

/-! Show the actual runs of the checked system. The score and gate
are arguments, so changing one leaves the other untouched. -/
open Panini Panini.Bhavanti

def display (s : Stage) : String :=
  String.intercalate " + " ((pieces s).map fun x => (Grammar.Phonemes.slpToIAST? x).getD x)

def traceText (s : Stage) (tr : Integration.Engine.Trace Stage Rule) : String :=
  tr.foldl (fun text e =>
    let r := citation e.1
    text ++ s!" → {r.a}.{r.p}.{r.n} → " ++ display e.2) (display s)

def showRuns (g : Gate) (p : Priority) (s : Stage) : IO Unit := do
  for (tr,_) in Integration.Engine.runs (system g p) s do
    IO.println (traceText s tr)

def trial (g : Gate) (s : Stage) : IO Unit := do
  for (label,p) in [("Right",right),("Scope",scope g),("All ties",tied)] do
    IO.println label
    showRuns g p s

def main (args : List String) : IO UInt32 := do
  match args.filter (· != "--") with
  | [] =>
    for (label,g) in [("Allow expansion over several pieces",Gate.span),
                      ("Wait for a single base",Gate.fused)] do
      IO.println label
      trial g .start
  | [gate,policy,initial] =>
    let some g := (match gate with
                   | "span" => some Gate.span
                   | "fused" => some .fused
                   | _ => none) | IO.eprintln "Use span or fused."; return 2
    let some p := (match policy with
                   | "right" => some right
                   | "scope" => some (scope g)
                   | "ties" => some tied
                   | _ => none) | IO.eprintln "Use right, scope or ties."; return 2
    let some s := (match initial with
                   | "jhi" => some Stage.start
                   | "anti" => some .early
                   | _ => none) | IO.eprintln "Use jhi or anti."; return 2
    showRuns g p s
  | _ =>
    IO.eprintln "Give no arguments or specify (span|fused) (right|scope|ties) (jhi|anti)."
    return 2
  return 0
