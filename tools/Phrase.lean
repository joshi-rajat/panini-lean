import Panini.Whole.Joined

/-!
Read one or more joined IAST strings. With --check-all, run the reader
and its separate history checker on the complete joined inventory.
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

private def story : Pairs.Story → String
  | .son => "caura + putra, ordinary"
  | .insult => "caura + putra, used as an insult"
  | .worship => "deva + pūjaka"
  | .cooking => "odana + pācaka, ordinary"
  | .trade => "odana + pācaka, livelihood"

private def route : Internal.Mode → String
  | .free => "separate words"
  | .kept => "compound retaining the genitive"
  | .bare => "compound dropping the genitive"

private def showPair (a : Pairs.Analysis) (h : Pairs.History) : IO Unit := do
  IO.println s!"{story a.1} · {route a.2.mode}"
  IO.println s!"  dependent {number a.2.n} · head {number a.2.m}"
  if h.pre.isEmpty then IO.println s!"  {Pairs.left a.1} + {Pairs.right a.1} → {h.tail}"
  else IO.println s!"  {h.pre} + {h.tail}"

private def inspect (w : String) (verbose : Bool) : IO Bool := do
  let ts := Joined.explain false w
  if verbose then IO.println w
  if ts.isEmpty then
    if verbose then IO.println "  No reading in this inventory."
    return false
  for t in ts do
    unless Joined.verify false w t do throw (IO.userError s!"History failed for {w}")
    if verbose then
      match t with
      | .inl u => showTrail u
      | .inr (a,h) => showPair a h
  return true

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then
    let complete := atlas false
    let pairs := Pairs.atlas false
    unless complete.length == 196 && pairs.length == 111 && Joined.inventory.length == 250 do
      throw (IO.userError "Unexpected inventory size")
    for (t,w) in complete do
      unless verify false w t && analyze w == [t.reading] do
        throw (IO.userError s!"Failed round trip for {w}")
    for ((a,h),w) in pairs do
      unless Pairs.verify false (Pairs.sample a) a.2 h w && (Pairs.analyze w).contains a do
        throw (IO.userError s!"Failed pair round trip for {w}")
    let mut seen := 0
    for w in Joined.inventory do
      unless ← inspect w false do throw (IO.userError s!"Missing spelling {w}")
      let ts := Joined.explain false w
      seen := seen + ts.length
      let rows := ts.filterMap (fun t => match t with
        | .inl _ => none
        | .inr (a,_) => some a)
      unless rows == Pairs.analyze w do throw (IO.userError s!"Missing pair reading for {w}")
    unless seen == 307 do throw (IO.userError "History count changed")
    for w in ["","bālaḥphalānipacyate","devobālenaphalaṃpācayanti",
        "devadattasyaodanasyabhuktam","caurasyāputraḥ","devapūjakaḫ","caurasyaputram"] do
      if ← inspect w false then throw (IO.userError s!"Unexpected reading for {w}")
    IO.println "Replayed 307 histories across 180 readings and 250 spellings. Rejected seven controls."
    return
  IO.println "Joined IAST. Each reading shows grammatical number, including hidden alternatives."
  let defaults := ["bālaḥphalaṃpacati","devobālenaphalaṃpācayate",
    "devadattasyaudanasyabhuktam","caurasyaputraḥ","devapūjakaḥ","devobālenaphalaṃpācayanti"]
  for w in (if args.isEmpty then defaults else args) do
    discard <| inspect w true
