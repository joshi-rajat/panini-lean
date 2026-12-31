import Panini.Whole.GroupProbes
import Panini.Whole.AccentVerb

/-! Constructed pitch tests. Spellings are after the prefix junction.
The pitches are before that junction. -/
open Panini Panini.Whole VerbalGroup
open Batch.B183 (Tone Contour)
open Directive (Verb)
open VerbalGroup.Tests

private def sample (v : Verb) (c : Tin.Context) : Commands.Plan :=
  {speech := ⟨10,.injunction,⟨1,1⟩,some ⟨.yusmad,1,.understood⟩,false⟩
   verb := v
   initial := match v with
    | .say => []
    | .repeatAfter => [.udatta,.anudatta]
    | .send => [.udatta]
   stem := if v == .send then [.udatta,.anudatta] else [.udatta]
   ending := if v == .send then [] else [.anudatta]
   context := c
   blame := ⟨.act,false⟩}

private def keep := [(true,true)]
private def lower := [(false,true)]
private def bothAccents := keep ++ lower

private structure Scene where
  name : String
  ctx : Tin.Context
  simple : List (Bool × Bool)
  prefixed : List (Bool × Bool)

private def scenes : List Scene :=
  [⟨"initial",{},keep,lower⟩,
   ⟨"noun",{prior := [before Tin.Tests.subject]},lower,lower⟩,
   ⟨"hidden vocative",{prior := [before {Tin.Tests.subject with vocative := true}]},keep,lower⟩,
   ⟨"prior verb",{prior := [before Tin.Tests.cooking]},keep,lower⟩,
   ⟨"relative",{prior := [before {Tin.Tests.subject with yadMember := true}]},keep,keep⟩,
   ⟨"hanta",{prior := [before (Tin.Tests.cue "hanta")]},keep,bothAccents⟩,
   ⟨"motion",{prior := [before Tin.Tests.subject,before Tin.Tests.come]},keep,bothAccents⟩,
   ⟨"other agent",{prior := [before Tin.Tests.subject,
      before {Tin.Tests.come with expressed := [.agent 7]}]},lower,lower⟩,
   ⟨"criticism",{right := [reproach]},[(true,false)],[(false,false)]⟩,
   ⟨"before ca",{prior := [before Tin.Tests.subject],right := [Tin.Tests.cue "ca"]},keep,lower⟩]

private def check : IO Unit := do
  let mut n := 0
  for s in scenes do
    for v in [Verb.say,.repeatAfter,.send] do
      let i := sample v s.ctx
      let expected := if v == .say then s.simple else s.prefixed
      let words := (Commands.say true).outputs i
      for order in [false,true] do
        let paths := Commands.runPlan order i
        unless paths.map (fun x => x.1.2) == expected && paths.map Prod.snd == words &&
            paths.all (fun x => x.2.1 == Directive.target v) do
          throw <| IO.userError s!"{s.name} {repr v} gave {repr (paths.map (fun x => x.1.2))}"
        for j in [{i with ending := .udatta :: i.ending},
                  {i with speech := {i.speech with associate := none}},
                  {i with context := {i.context with vedic := true}}] do
          unless (Commands.runPlan order j).isEmpty do
            throw <| IO.userError "Accepted an out-of-domain command."
        n := n + 1
  unless actual request == [a,b,a,c] && (actual request).eraseDups.length == 3 do
    throw <| IO.userError "Lost a pitch alternative."
  IO.println s!"Checked {n} command runs, {3*n} rejected controls and the three-pattern example."

private def mark (p : Contour) := String.join (p.map fun t =>
  match t with | .anudatta => "L" | .udatta => "H" | .svarita => "S")

private def view (ps : List Contour) := String.intercalate " + " (ps.map mark)

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then
    check
    return
  IO.println "Constructed pitch probes. L = low, H = high. Boundaries are before vowel sandhi."
  IO.println "Four histories of the plural command probe"
  for ((v,g),p) in run good do
    let what := fun (b : Bool) => if b then "keep " else "lower"
    IO.println s!"  Verb {what v}   group {what g}   {view p.all}"
  for s in scenes do
    if args.contains "--all" || ["initial","relative","hanta","criticism"].contains s.name then
      IO.println s.name
      for v in [Verb.say,.repeatAfter,.send] do
        let words := (Commands.say true).outputs (sample v s.ctx)
        let sounds := words.map fun x => view x.2.all
        IO.println s!"  {Directive.target v}   {String.intercalate " or " sounds}"
