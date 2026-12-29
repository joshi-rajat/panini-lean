import Panini.Nominal
import Panini.Grammar.Visarga
import Panini.Pac

/-! Console interface to the audited nominal fragments. -/

open Panini Panini.Batch.B063 Panini.Grammar

def caseName : Case → String
  | .nom => "nominative" | .acc => "accusative"
  | .instr => "instrumental" | .dat => "dative"
  | .abl => "ablative" | .gen => "genitive" | .loc => "locative"

def parseCase : String → Option Case
  | "nom" => some .nom | "acc" => some .acc
  | "instr" => some .instr | "dat" => some .dat
  | "abl" => some .abl | "gen" => some .gen | "loc" => some .loc
  | _ => none

def gender : String → Option Paradigm.Gender
  | "neuter" => some .neuter | "masc" => some .masc | _ => none

def voice : String → Option Roles.Voice
  | "active" => some .active | "passive" => some .passive | _ => none

def numberName : Count → String
  | .sg => "singular" | .du => "dual" | .pl => "plural"

def label (cn : Case × Count) : String := caseName cn.1 ++ " · " ++ numberName cn.2

def outside (msg : String) : IO UInt32 := do
  IO.eprintln msg
  return 1

def showWord (stem : String) (c : Case) (count : Nat) : IO UInt32 := do
  let some rows := Nominal.explain? stem c count
    | return ← outside "Need a positive count and an ordinary neuter short-a stem within the dental-n guard."
  IO.println s!"{stem} · {caseName c} · {count}"
  for (ref, result) in rows do
    IO.println s!"  {ref}  {result}"
  return 0

def showAnalyses (word : String) : IO UInt32 := do
  let results := Integration.Direct.reconstruct word
  if results.isEmpty then
    return ← outside "No analysis in the guarded neuter direct-case fragment."
  IO.println "Neuter nominative and accusative only"
  for (stem, d, n) in results do
    IO.println s!"{stem} · {label (Integration.NumberCase.directCase d, Integration.NumberCase.toCount n)}"
  return 0

def showTable (stem : String) (g : Paradigm.Gender) : IO UInt32 := do
  let rows := Nominal.table stem g
  if rows.isEmpty then return ← outside "Unsupported short-a stem."
  for row in rows do
    IO.println s!"{label row.cell} · {String.intercalate " / " row.spellings}"
  return 0

def showReadings (stem : String) (g : Paradigm.Gender) (word : String) : IO UInt32 := do
  let rows := Paradigm.analyze stem g word
  if rows.isEmpty then return ← outside "No reading in this seven-case paradigm."
  for cn in rows do IO.println s!"{stem} · {label cn}"
  return 0

def verbLabel (r : Pac.Reading) : String :=
  let m := match r.mood with
    | .lat => "present"
    | .lot => "imperative"
  let p := match Pac.person r with
    | .prathama => "third"
    | .madhyama => "second"
    | .uttama => "first"
  let n := match r.number with
    | .eka => "singular"
    | .dvi => "dual"
    | .bahu => "plural"
  let who := match r.subject with
    | .patient => "passive"
    | .agent .other _ => "agent · for another"
    | .agent .self _ => "agent · for self"
    | .agent .explicit _ => "agent · explicitly for self"
  s!"{m} · {p} person · {n} · {who}"

def help : IO UInt32 := do
  IO.eprintln "Use lower-case precomposed IAST. Supply the lexical class yourself."
  IO.eprintln "  derive STEM nom|acc|instr|dat|abl|gen|loc COUNT   (neuter, dental n)"
  IO.eprintln "  analyze WORD                                     (neuter direct cases only)"
  IO.eprintln "  paradigm STEM masc|neuter"
  IO.eprintln "  read STEM masc|neuter WORD"
  IO.eprintln "  join LEFT RIGHT                                  (underlying nominal -as)"
  IO.eprintln "  pac [WORD]                                       (table or readings at pause)"
  IO.eprintln "  clause active|passive COOKS FRUITS               (bāla, phala, pac)"
  IO.eprintln "  parse-clause TEXT                                (joined IAST)"
  return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | ["derive", stem, d, k] =>
    match parseCase d, k.toNat? with
    | some c, some n => showWord stem c n
    | _, _ => help
  | ["analyze", word] => showAnalyses word
  | ["paradigm", stem, tag] =>
    let some g := gender tag | return ← help
    showTable stem g
  | ["read", stem, tag, word] =>
    let some g := gender tag | return ← help
    showReadings stem g word
  | ["join", left, right] =>
    let rows := Visarga.pair left right
    if rows.isEmpty then return ← outside "Outside the nominal -as junction model."
    for form in rows do IO.println form
    return 0
  | ["pac"] =>
    for r in Pac.all do
      IO.println s!"{verbLabel r} · {String.intercalate " / " (Pac.forms r)}"
    return 0
  | ["pac", word] =>
    let xs := Pac.analyze word
    if xs.isEmpty then return ← outside "No reading in the pac table at pause."
    for r in xs do IO.println (verbLabel r)
    return 0
  | ["clause", tag, cooks, fruits] =>
    let some v := voice tag | return ← help
    let some a := cooks.toNat? | return ← help
    let some p := fruits.toNat? | return ← help
    let some r := Clause.parse v a p | return ← outside "Both counts must be positive."
    for form in Clause.utter r do IO.println form
    return 0
  | ["parse-clause", sentence] =>
    let found := Clause.analyze sentence
    if found.isEmpty then return ← outside "No reading in the bāla, phala, pac model."
    for r in found do
      let tag := if r.voice = .active then "active" else "passive"
      IO.println s!"{tag} · bāla {numberName r.cooks} · phala {numberName r.fruit}"
    return 0
  | _ => help
