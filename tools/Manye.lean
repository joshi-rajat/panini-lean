import Panini.Whole.ManyeRead

/-! Given the two words after ehi, read this singular construction.
Outputs show pitch only for the future. -/

open Panini Panini.Whole Manye
open Batch.B183 (Contour Tone)
open Certified.SentenceAccent (Word Link Sense)

private def cue (key : String) (l : Link) (s : Sense := .other) :=
  prior {key := key,kind := .nipata,link := l,sense := s}

private def scenes : List (String × Tin.Context) :=
  [("ordinary",{}),
   ("direct yat",{prior := [cue "yat" .direct]}),
   ("indirect yat",{prior := [cue "yat" .mediated]}),
   ("optional aho",{prior := [cue "aho" .direct]}),
   ("hidden call",{prior := [prior {key := "deva",kind := .sup,vocative := true}]}),
   ("right-side role",{right := [{key := "hi",kind := .nipata,link := .direct,sense := .favorable}]})]

private def showPitch (p : Contour) := String.join (p.map fun t =>
  match t with | .anudatta => "L" | .udatta => "H" | .svarita => "S")

private def printOne (p : PairWords) : IO Unit := do
  match Manye.read p with
  | none => IO.println "No reading in this singular branch."
  | some j =>
    let name := if j then "teasing" else "serious"
    IO.println s!"ehi {p.think} … {p.future} ({name})"
    for (title,c) in scenes.take 4 do
      let i := {sample j with context := c}
      let main := (grammar.outputs i).map (showPitch ·.2)
      let alt := (without .discourse i).map (showPitch ·.2.2)
      IO.println s!"  {title}   special rule {main}, without special rule {alt}"

private def checkAll : IO Unit := do
  let mut total := 0
  for j in [false,true] do
    for (_,c) in scenes do
      for t in [Tone.udatta,.anudatta,.svarita] do
        for n in [0,1,4] do
          let v := {sample j with
            context := c,pitch := List.replicate (vowelCount j) t,
            gap := List.replicate n subject}
          let xs := grammar.outputs v
          let ys := (without .ending v).map Prod.snd
          unless xs == ys && xs.isEmpty == (n == 0) do
            throw <| IO.userError "Differing predictions or incorrect treatment of empty gap."
          for x in xs do
            unless Manye.read x.1 == some j && x.2.length == v.pitch.length do
              throw <| IO.userError "Failed recovery from spelling."
          total := total + 1
  IO.println s!"Checked {total} paired ending and pitch cases, including empty gaps."

def main (args : List String) : IO Unit := do
  match args.filter (· != "--") with
  | ["--check-all"] => checkAll
  | [m,f] => printOne ⟨f,m⟩
  | _ =>
    IO.println "Pitch probes on the future. H = high, L = low. The participant stays fixed."
    printOne (table true)
    printOne (table false)
