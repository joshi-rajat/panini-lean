import Panini.Whole.PhraseReplay

/-!
Read one or more joined IAST strings. With --check-all, run the reader
and its separate history checker on the complete three-family inventory.
-/

open Panini Panini.Whole Phrases
open Batch.B063 (Case Count)

private def number : Count → String
  | .sg => "singular" | .du => "dual" | .pl => "plural"

private def caseName : Case → String
  | .nom => "nominative" | .acc => "accusative" | .instr => "instrumental"
  | .dat => "dative" | .abl => "ablative" | .gen => "genitive" | .loc => "locative"

private def noun (h : Frame.Limb) : IO Unit := do
  let (c,n) := h.1.1
  IO.println s!"  {h.1.2.1.stem} · {caseName c} {number n} · {Nominal.recorded c n} → {Frame.spells h}"

private def showTrail (t : Trail) : IO Unit := do
  match t with
  | .simple r a b =>
    if r.voice = .active then IO.println "Cooking · active" else IO.println "Cooking · passive"
    noun a
    noun b
    IO.println s!"  pac · {number (Clause.governs r)} → {Clause.finalVerb r.voice (Clause.governs r)}"
  | .caused r h =>
    let series := if r.p = .parasmai then "parasmaipada" else "ātmanepada"
    IO.println s!"Causative of cooking · {series}"
    noun h.first
    noun h.second
    noun h.third
    IO.println s!"  pac + ṇic · {number r.i} → {Cooking.lastWord r.p r.i}"
  | .place r h =>
    IO.println "Place of eating · past kta"
    noun h.a
    noun h.b
    IO.println s!"  bhuj + kta · neuter nominative {number r.2.2} → {h.text}"

private def inspect (w : String) (verbose : Bool) : IO Bool := do
  if verbose then IO.println w
  match explain false w with
  | [] =>
    if verbose then IO.println "  No reading in these three constructions."
    return false
  | [t] =>
    unless verify false w t do throw (IO.userError s!"History failed for {w}")
    if verbose then showTrail t
    return true
  | _ => throw (IO.userError s!"Duplicate reading for {w}")

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then
    let complete := atlas false
    unless complete.length == 196 do throw (IO.userError "Unexpected inventory size")
    for (t,w) in complete do
      unless verify false w t && analyze w == [t.reading] do
        throw (IO.userError s!"Failed round trip for {w}")
      unless ← inspect w false do throw (IO.userError s!"Missing spelling {w}")
    for w in ["","bālaḥphalānipacyate","devobālenaphalaṃpācayanti",
        "devadattasyaodanasyabhuktam"] do
      if ← inspect w false then throw (IO.userError s!"Unexpected reading for {w}")
    IO.println "Replayed 196 spellings across 99 readings and rejected four controls."
    return
  IO.println "Joined IAST only. Nouns below are shown before word junctions."
  IO.println "The reading gives grammatical number. Exact plural counts and hidden event evidence remain unknown."
  let defaults := ["bālaḥphalaṃpacati","devobālenaphalaṃpācayate",
    "devadattasyaudanasyabhuktam","devobālenaphalaṃpācayanti"]
  for w in (if args.isEmpty then defaults else args) do
    discard <| inspect w true
