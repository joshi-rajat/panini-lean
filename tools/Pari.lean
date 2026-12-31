import Panini.Whole.PariReadback
import Panini.Whole.PariProduct

open Panini Whole Whole.Pari Whole.Particles Batch Certified.CaseAssignment

private def showReading (z : String) : IO Unit := do
  IO.println z
  for ((d,w),_,e,c,n) in readback (trial 7) sample z do
    let part := if d then "pari pari" else "pari"
    let sense := if c == .abl then "exclusion" else "reference"
    let cas := if c == .abl then "ablative" else "accusative"
    let num := match n with | .sg => "sg" | .du => "du" | .pl => "pl"
    let gender := match e with
      | .ordinary _ .masc => " (masc candidate)"
      | .ordinary _ .neuter => " (neuter candidate)"
      | .alternating _ => ""
    IO.println s!"  {part} | {w}    {sense}    {e.stem}{gender}    {cas} {num}"

private def entries : List Nouns.Entry :=
  [.ordinary "vṛkṣa" .masc,.ordinary "phala" .neuter,.ordinary "parideva" .masc,
   .ordinary "invalid" .masc] ++ Unknown.six.map Nouns.Entry.alternating

private def graphs : List (Graph Edge) :=
  [trial 7,trial 8,pool,⟨0,[]⟩,⟨0,pool.links ++ pool.links⟩,
   ⟨7,[(⟨⟨.pari,.noAddedMeaning⟩,.base⟩,7),(⟨⟨.apa,.exclusion⟩,.base⟩,7)]⟩]

private def checkAll : IO Unit := do
  let mut tests := 0
  let mut forms := 0
  let mut split := 0
  for g in graphs do
    for e in entries do
      for k in [0,1,2,3,1000000] do
        let i : Input := ⟨g,sample,e,k⟩
        let ys := ((grammar false).outputs i).eraseDups
        unless ys == ((grammar true).outputs i).eraseDups do
          throw <| IO.userError "Boundary evaluation changed an output."
        for (d,w) in ys do
          let ps := parse g sample (d,w)
          let rs := readback g sample (joined d w)
          unless ps.length ≤ cap d && ps == ps.eraseDups &&
              ps.any (fun r => r.2.1 == e && Integration.NumberCase.number? k == some r.2.2.2) &&
              ps.all (fun a => rs.contains ((d,w),a)) do
            throw <| IO.userError "Missing analysis or duplicate."
          if rs.any (fun r => r.1.1 != d) then
            unless rs.all (fun r => r.2.2.2.1 == .abl) do
              throw <| IO.userError "A second case survived an ambiguous boundary."
            split := split + 1
          forms := forms + 1
        tests := tests + 1
  for (w,_) in Dependent.clashes do
    unless (parse pool sample (false,w)).length == 10 &&
        (parse pool sample (true,w)).length == 2 do
      throw <| IO.userError "Incorrect case overlap."
  for w in peaks do
    unless (parse pool sample (false,w)).length == 24 do
      throw <| IO.userError "Missing peak."
  unless (parse pool sample (true,"vṛkṣāt")).length == 4 &&
      ["","pari","paripari","parivṛkṣa!","upaśunaḥ"].all
        (fun z => (readback pool sample z).isEmpty) &&
      (parse pool sample (true,"vṛkṣam")).isEmpty && tests == 300 do
    throw <| IO.userError "Incorrect rejection or bound."
  IO.println s!"Checked {tests} inputs, {forms} distinct outputs across inputs, {split} with two cuts."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then checkAll
  else
    IO.println "Joined citation forms. The graph allows exclusion and one reference sense."
    for z in ["parirājñaḥ","pariparirājñaḥ","pariparivṛkṣāt","pariparivṛkṣam"] do
      showReading z
