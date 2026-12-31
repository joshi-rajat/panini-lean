import Panini.Whole.ParticleSamples

/-! Compare a four-score experiment with the fixed div interpretation. -/

open Panini.Whole Panini.Whole.Stake

private def placed (p : Cases.Test DivSpan.Scene) :=
  [Scene.plain,.prefixed,.text].map fun j => p.language false (DivSpan.exampleAt j) gold 1

private def included (xs ys : List (List String)) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun (x,y) => x.all y.contains

private def compareWords (o g p r : Nat) (quiet : Bool) : IO Unit := do
  let w := scores o g p r
  let expected := placed DivSpan.test
  let got := placed (DivSpan.ranked w)
  unless expected == showWords reference && got == showWords (contest.ranked w) do
    throw (IO.userError "Words changed between the given and inferred preverb tests")
  let sound := decide (o < g ∧ g < r)
  let complete := decide (o ≤ g ∧ (o = g ∨ (g ≤ p ∧ g ≤ r)))
  unless sound == included got expected && complete == included expected got do
    throw (IO.userError s!"Output mismatch for scores {o} {g} {p} {r}")
  unless quiet do
    IO.println s!"2.3.2 → {o}, 2.3.58 → {g}, 2.3.59 → {p}, 2.3.60 → {r}"
    for (context,(a,b)) in ["Ordinary, prati as landmark","Ordinary, prati as preverb",
        "Brāhmaṇa, prati as landmark"].zip
        (got.zip expected) do
      IO.println s!"  {context}   {String.intercalate " / " a}"
      for extra in a.filter (fun u => !b.contains u) do IO.println s!"    extra form   {extra}"
      for absent in b.filter (fun u => !a.contains u) do IO.println s!"    missing form   {absent}"
    if sound && complete then
      IO.println "  Agrees for every input in this four-rule model."

def main (args : List String) : IO Unit := do
  match args.filter (· != "--") with
  | ["--check-all"] =>
    for o in [:4] do
      for g in [:4] do
        for p in [:4] do
          for r in [:4] do
            compareWords o g p r true
    IO.println "Checked given and inferred preverbs in three contexts for 256 priority assignments."
  | [] =>
    IO.println "Higher scores win. Ties keep all top choices. Test noun dhana, singular."
    compareWords 0 1 1 2 false
    compareWords 0 1 0 2 false
    compareWords 0 0 0 0 false
  | [o,g,p,r] =>
    match o.toNat?,g.toNat?,p.toNat?,r.toNat? with
    | some a,some b,some c,some d => compareWords a b c d false
    | _,_,_,_ => throw (IO.userError "Expected four nonnegative integers.")
  | _ => throw (IO.userError "Supply scores for 2.3.2, 2.3.58, 2.3.59 and 2.3.60 in that order.")
