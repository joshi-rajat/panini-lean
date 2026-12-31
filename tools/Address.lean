import Panini.Whole.AddressSamples

/-! Read possible short-a addresses at pause and test the accent shortcut. -/
open Panini Panini.Whole Panini.Whole.Calls

private def count : Batch.B063.Count → Nat
  | .sg => 1
  | .du => 2
  | .pl => 3

private def label : Batch.B063.Count → String
  | .sg => "singular"
  | .du => "dual"
  | .pl => "plural"

private def notes (p : Batch.B183.Contour) :=
  String.mk <| p.map fun t => match t with
    | .udatta => 'H'
    | .anudatta => 'L'
    | .svarita => 'S'

private def display (w : String) : IO Unit := do
  IO.println w
  let parses := Address.decode w
  if parses.isEmpty then IO.println "  No reading as an ordinary masculine short-a address."
  for (c,b,n) in parses do
    let x := exampleOf c b (count n)
    let s : Scene := {noun := x}
    for (u,p) in quick s do
      unless u == w do throw (IO.userError s!"Failed to regenerate {w}")
      IO.println s!"  {b}  {label n}  SLP1 base {c}  {notes p}"

private def contexts : Nat → List (List Prior)
  | 0 => [[]]
  | n+1 =>
    let us := contexts n
    let words := [ordinary,particle,single,plural,{plural with opening := .rc},
      invocation "guravaḥ" .plural 7 [],invocation "vaiyākaraṇāḥ" .plural 1 scholars.attributes]
    [] :: words.flatMap fun w => us.map (w :: ·)

private def check (s : Scene) : IO Unit := do
  let result := quick s
  let trace := generate s
  let slow := trace.map Prod.snd
  unless !result.isEmpty && result.length ≤ 2 && result.all slow.contains &&
      slow.all result.contains && trace.length ≤ s.left.length + 1 do
    throw (IO.userError "Visibility or contour mismatch")
  let seen := trace.map (fun r => r.1.2)
  unless seen.eraseDups.length == seen.length && seen.all (·.length == s.left.length) do
    throw (IO.userError "Repeated or truncated history")

def main (args : List String) : IO Unit := do
  match args.filter (· != "--") with
  | ["--check-all"] =>
    let mut total := 0
    for xs in contexts 3 do
      for b in [true,false] do
        for o in [Certified.SentenceAccent.Opening.internal,.sloka,.rc] do
          check {sample xs b with opening := o}
          total := total + 1
    unless total == 2400 do throw (IO.userError "Unexpected context count")
    let long := sample (List.replicate 200 plural)
    unless (quick long).eraseDups.length == 2 && (generate long).length == 201 do
      throw (IO.userError "Unexpected number of readings in the repeated context")
    IO.println s!"Checked {total} vocative contexts and a 200-word test with 201 histories."
  | ws =>
    IO.println "Assume a call with no preceding words. H and L are high and low pitches."
    IO.println "The reader tests spellings without a lexicon or sound-combination filter."
    for w in (if ws.isEmpty then ["rāma","rāmau","rāmāḥ","rāmaḥ","maitra","bhāva"] else ws) do
      display w
