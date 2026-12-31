import Panini.Whole.TinSamples

/-! Diagnostics on supplied analyses, including deliberate overlaps. -/
open Panini Panini.Certified.SentenceAccent Panini.Whole.Tin Panini.Whole.Tin.Tests

private structure Check where
  name : String
  frame : Frame
  sources : List Nat
  decisions : List Bool

private def keep := [true]
private def lower := [false]
private def either := [true,false]

private def casesToCheck : List Check :=
  [⟨"No preceding word",{base with left := []},[],keep⟩,
   ⟨"Ordinary predecessor",base,[],lower⟩,
   ⟨"Following a finite verb",{base with left := [see]},[],keep⟩,
   ⟨"Verse opening",{mixed with opening := .rc},[],keep⟩,
   ⟨"Periphrastic future",{base with head := {cooking with lakara := .lut}},[29],keep⟩,
   ⟨"Direct yat",particle "yat",[30],keep⟩,
   ⟨"Indirect yat",{base with left := [{cue "yat" with link := .mediated}]},[],lower⟩,
   ⟨"Retort",particle "naha" .renewal,[31],keep⟩,
   ⟨"Question",particle "satyam" .question,[32],keep⟩,
   ⟨"Assent",particle "aṅga" .favorable,[33],keep⟩,
   ⟨"Favorable hi",particle "hi" .favorable,[34],keep⟩,
   ⟨"Simple comparison",particle "yathā",[36],keep⟩,
   ⟨"Adjacent praising comparison",praise,[37],lower⟩,
   ⟨"Only a preverb intervenes",{praise with head := enter,left := prefixWord :: praise.left},
     [38],lower⟩,
   ⟨"A noun intervenes",{praise with left := subject :: praise.left},[36],keep⟩,
   ⟨"Praising tu",particle "tu" .praise,[39],keep⟩,
   ⟨"Praising aho",particle "aho" .praise,[40],keep⟩,
   ⟨"Other aho",particle "aho",[41],either⟩,
   ⟨"Haste",particle "purā" .haste,[42],either⟩,
   ⟨"Permission",particle "nanu" .seekPermission,[43],keep⟩,
   ⟨"Overt kim",particle "kim" .actionQuestion,[44],keep⟩,
   ⟨"Omitted kim",{base with omitted := [hidden "kim" .actionQuestion]},[45],either⟩,
   ⟨"Vedic overt kim still audible",{vedic (cue "kim" .actionQuestion) with
       omitted := [hidden "kim" .actionQuestion]},[56],lower⟩,
   ⟨"Initial jātu",particle "jātu",[47],keep⟩,
   ⟨"Initial kim with cit",{base with left :=
      [subject,cue "cit",{cue "kim" with kimSource := .inflectedKim}]},[48],keep⟩,
   ⟨"Contiguous āho",particle "āho",[49],keep⟩,
   ⟨"Separated āho",nonInitial,[50],either⟩,
   ⟨"Motion and future",{motion with head := {see with lakara := .lrt}},[51],keep⟩,
   ⟨"Linked commands",motion,[52],keep⟩,
   ⟨"No shared participant",{motion with head := {see with expressed := [.object 1]}},[],lower⟩,
   ⟨"Prefixed command",withPra,[53],either⟩,
   ⟨"Prefixed exhortation",hanta,[54],either⟩,
   ⟨"Vedic following hi",vedic (cue "hi"),[56],keep⟩,
   ⟨"Vedic following yadi",vedic (cue "yadi"),[56],lower⟩,
   ⟨"Following cit",{base with right := [cue "cit"]},[57],keep⟩,
   ⟨"Following ca",{base with right := [cue "ca"]},[58],keep⟩,
   ⟨"Coordination",{particle "vā" with laterVerbs := [1]},[59],keep⟩,
   ⟨"Transgression",particle "ha" .transgression,[60],keep⟩,
   ⟨"Allocation",particle "aha" .allocation,[61],keep⟩,
   ⟨"Restrictive eva",{particle "eva" .emphasis with omitted := [hidden "ca"]},[62],keep⟩,
   ⟨"Omitted vā",{base with omitted := [hidden "vā"]},[63],either⟩,
   ⟨"Vedic vai",{particle "vai" with vedic := true},[64],either⟩,
   ⟨"Contrast",{base with vedic := true,left := [{cue "eka" .contrast with kind := .sup}]},
     [65],either⟩,
   ⟨"Relative",{base with left := [{subject with yadMember := true}]},[66],keep⟩,
   ⟨"Earlier verb blocks 59",{particle "vā" with earlierVerbs := [1],laterVerbs := [2]},[],lower⟩,
   ⟨"Another link to yat",mixed,[30,54],keep⟩,
   ⟨"A second comparison",farther,[36,37],keep⟩,
   ⟨"Independent protection",both,[30,36,37],keep⟩]

private def describe (bs : List Bool) :=
  String.intercalate " or " (bs.map fun b => if b then "keep" else "lower")

private def check : IO Unit := do
  let mut covered := []
  for x in casesToCheck do
    let (sources,choices,other) := material x.frame
    unless x.sources == sources && x.decisions == choices do
      throw <| IO.userError s!"{x.name} gave {sources} and {choices}"
    let cues := evidence {} x.frame
    unless cues.length == cues.eraseDups.length && !other.isEmpty &&
      choices == resolve {} x.frame allLow && other == alternative {} x.frame allLow do
      throw <| IO.userError s!"Trace check failed for {x.name}."
    covered := sources ++ covered
  unless covered.eraseDups.length == 35 do throw <| IO.userError "Missing a rule."
  IO.println s!"Checked {casesToCheck.length} contexts covering all 35 accent modifiers."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then
    check
    return
  IO.println "Probes on one finite verb before group accent. Rule numbers are within 8.1."
  for x in casesToCheck do
    let (sources,bs,other) := material x.frame
    if args.contains "--all" || bs != other ||
      ["Prefixed exhortation","Adjacent praising comparison","Independent protection"].contains x.name then
      IO.println s!"{x.name} {sources}   by occurrence = {describe bs}, blanket = {describe other}"
