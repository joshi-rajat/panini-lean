import Panini.Whole.AdhyaReport

open Panini Batch Whole Adhya
open Nitya (Level)

private def prefixes : List (Naya.Pre × String × List String) :=
  [(.aa,"ānaya",["m"]),(.upa,"upanaya",["m"]),
   (.pra,"praṇaya",["ṃ","m"]),(.pari,"pariṇaya",["ṃ","m"])]

private def senses : List (Naya.Record × List String) :=
  [(plain,[""]),(both,["","sva"]),(⟨false,false,true,false⟩,["sva"])]

private def expectedWords (q : Quality) (l : Level) (parts : List String)
    (b : String) (vs : List String) :=
  let (start,u) := if q == .wealthy then ("āḍhya","m") else ("sukumāra","ṃ")
  let ds := if l == Nitya.Level.bare then [""] else ["tara","tama"]
  ds.flatMap fun d => vs.flatMap fun v => parts.map fun z =>
    (start ++ d ++ u) ++ (start ++ d ++ z) ++ (b ++ v)

private def checkAll : IO Unit := do
  let mut runs := 0
  let mut paths := 0
  let mut seen := []
  let mut max := 0
  for q in [Quality.wealthy,.delicate] do
    for (b,cmd,parts) in prefixes do
      for l in levels do
        for (r,series) in senses do
          let src := sample q b l
          let x := {src with command := Naya.sample b r}
          let expect := expectedWords q l parts cmd series
          let histories := run false x
          unless histories == run true x && histories.map Prod.snd == expect &&
              expect.eraseDups == expect do
            throw <| IO.userError s!"Bad word list for {repr q}, {repr b}, {repr l}."
          for (t,w) in histories do
            let some d := read w | throw <| IO.userError s!"Unable to recover {w}."
            unless d.q == q && d.l == t.degree && d.p == t.verb.choice &&
                d.b == b && d.v == t.right && d.write == w do
              throw <| IO.userError "Wrong analysis."
            unless seen.contains w do seen := w :: seen
          runs := runs + 1
          paths := paths + histories.length
          if histories.length == 8 then max := max + 1
          let scene := x.scene
          let prior : Certified.CaseAssignment.Expression := ⟨(x.roles 6).patient,some .ting⟩
          let mixed := {scene with records := [(key x,5),({key x with id := 9},6)]}
          let conflict := {x.lexicon with rootKeys := [q.id]}
          for y in [{x with readings := x.readings.filter fun t => t.1 == 5},
              {x with scene := mixed},{x with scene := {scene with targets := [5,5]}},
              {x with prior := [prior]},{x with lexicon := conflict},{x with tones := []},
              {x with command := {x.command with links := [6]}}] do
            unless (run false y).isEmpty do throw <| IO.userError "Missed a failed input."
  for w in ["āḍhyamāḍhyataramānaya","āḍhyatarāmāḍhyatarāmānaya",
       "āḍhyataraṃāḍhyataramānaya","sukumārataramsukumārataramānaya"] do
    unless (read w).isNone do throw <| IO.userError s!"Unlicensed {w}."
  unless runs == 72 && seen.length == 72 && paths == 240 && max == 8 &&
      (report triangle false).all (·.2.isSome) && (report triangle true).length == 2 &&
      (run false triangle).isEmpty do
    throw <| IO.userError s!"Grid counts {runs}, {seen.length}, {paths}, {max}."
  IO.println s!"Adhya checked {runs} requests, {paths} traces, {max} reaching eight spellings, {seen.length} distinct texts. Rejected {7*runs} controls."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then checkAll
  else
    IO.println s!"Cited expression  {(grammar false).outputs cited}"
    IO.println "Eight possible texts for one input"
    for w in (grammar true).outputs eight do IO.println w
    IO.println "Each degree has a blocking target in the three-person example"
    for (l,i) in report triangle false do
      let title := match l with
        | .bare => "Bare"
        | .more => "Comparative"
        | .most => "Superlative"
      IO.println s!"  {title}  {i.getD 0}"
