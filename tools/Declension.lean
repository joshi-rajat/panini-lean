import Panini.Whole.DeclReading

/-!
Read unspaced, precomposed IAST. Replay each proposed analysis with
the nominal and adverb derivations. The TSV mode also runs the forward
derivation directly, including its rejected inputs. Only the test grid
restricts the set of headwords. The reader has no dictionary.
-/

open Panini Panini.Whole
open Batch.B063 (Case Count allCells)
open Grammar.Paradigm (Gender)
open DeclParse (Reading)
open DrinkGrade (Cue)

private def caseName : Case → String
  | .nom => "nominative" | .acc => "accusative" | .instr => "instrumental"
  | .dat => "dative" | .abl => "ablative" | .gen => "genitive" | .loc => "locative"

private def number : Count → String
  | .sg => "singular" | .du => "dual" | .pl => "plural"

private def gender : Gender → String
  | .masc => "masculine" | .neuter => "neuter"

private def adverb : Cue → String
  | .place => "atra" | .time => "adhunā"

private def fields (r : Reading) : List String :=
  [r.base ++ "a", gender r.gender, caseName r.cas, number r.num, adverb r.cue]

private def inspectWord (w : String) : IO Unit := do
  let answers := DeclParse.read w
  IO.println s!"{w}  ({answers.length})"
  if answers.isEmpty then IO.println "  No reading in this paradigm."
  for r in answers do
    let words := DeclReading.language r
    unless words.contains w do throw (IO.userError s!"Failed to replay {w}")
    IO.println s!"  {String.intercalate " · " (fields r)}  →  {String.intercalate " / " words}"

/-- Include a blocked trigger, all four trigger letters, transparent
intervening material, the shortest bases, and both sides of ebhy. -/
private def bases : List String :=
  ["dev","phal","rām","rath","kṛp","kṛṣṇ","ṣ","ṝṃ","k","ebhy","devebhy","rāmebhy"]

private def probes : List String :=
  ["śubhetra","putrebhyodhunā","aābhyāmatra",
   "","etra","eatra","otra","phale atra","phaletri","phal?etra","Phaletra",
   "devo'tra","devo’tra","rāmenādhunā","phalāṇiatra","devātatra","devānnatra",
   "devaṃatra","rāmaḥatra","phaleātra","ra\u0304metra"]

private def emit (kind w : String) (r : Reading) (forms : List String) : IO Unit :=
  IO.println (String.intercalate "\t" ([kind,w] ++ fields r ++ [String.intercalate "|" forms]))

private def checkAll : IO Unit := do
  IO.println "kind\tword\theadword\tgender\tcase\tnumber\tadverb\tforms"
  let mut words := probes
  for b in bases do
    for g in [Gender.masc,.neuter] do
      for (c,n) in allCells do
        for q in [Cue.place,.time] do
          let r : Reading := ⟨b,g,c,n,q⟩
          let forms := DeclReading.language r
          emit "forward" "" r forms
          words := forms ++ words
  for b in ["","de?","ra\u0304m"] do
    let r : Reading := ⟨b,.masc,.nom,.sg,.place⟩
    emit "forward" "" r (DeclReading.language r)
  -- Deduplicate queries only. Keep every returned reading and every
  -- spelling so that unexpected duplicates are visible to the checker.
  for w in words.eraseDups do
    let answers := DeclParse.read w
    if answers.isEmpty then IO.println s!"reject\t{w}\t\t\t\t\t\t"
    for r in answers do emit "read" w r (DeclReading.language r)

def main (args : List String) : IO Unit := do
  let args := args.dropWhile (· == "--")
  if args == ["--check-all"] then
    checkAll
    return
  IO.println "Ordinary short-a candidates by spelling, without a dictionary. The arrow shows all replayed forms."
  if args.isEmpty then
    IO.println "The synthetic headword devebhya shares a form with deva."
    inspectWord "devebhyotra"
    IO.println "The locative singular absorbs a after e. The neuter dual keeps a."
    inspectWord "phaletra"
    inspectWord "phaleatra"
    IO.println "Both plural spellings replay from either reading."
    inspectWord "phalānyadhunā"
  else
    for w in args do inspectWord w
