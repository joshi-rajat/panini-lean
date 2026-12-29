import Panini.Experiments

/-! Print the complete experiment using the audited observations. -/
open Panini Panini.Experiments

def value : Finding → String
  | .forms [some w] | .nominal [w] => w
  | .attached (.extended _ .tap) => "ajā"
  | .attached (.plain _) => "aja"
  | .before true => "Yes"
  | .before false => "No"
  | _ => "Unsupported reading"

def row (m : Model) : String :=
  let setting := [if m.side then "Right" else "Scope",
    if m.gate = .span then "Span" else "Fused",
    match m.tap with | .first => "First" | .middle => "Middle" | .last => "Last",
    if m.premature then "Before" else "After"]
  let tests := words ++ [.givenAnti,.expansionOrder,.host]
  let result := if words.map (observe m) == expected then "Yes" else "No"
  "| " ++ String.intercalate " | " (setting ++ tests.map (value ∘ observe m) ++ [result]) ++ " |"

def main : IO Unit := do
  IO.println "# Which assumptions can three forms distinguish?\n"
  IO.println s!"Of {models.length} configurations, **{(models.filter matchesTargets).length}** give *bhavanti*, *ajābhiḥ* and *bhavya* together. See the [assumptions and five tests](../docs/integration.md#what-can-three-forms-tell-us) and the [proof](../Panini/Experiments.lean).\n"
  IO.println "The first four columns are settings. The other columns report what happens. Only the three ordinary outputs count toward the match. Early attachment and premature suffix selection are deliberate experiments.\n"
  IO.println "| Priority | Base | Form ā | Choose suffix relative to root change | Verb | Goats | From as | Given anti | Expanded before fusion | At attachment | Match |"
  IO.println "|---|---|---|---|---|---|---|---|---|---|---|"
  for m in models do IO.println (row m)
  IO.println "\n## Distinct patterns\n"
  IO.println "| Observations | Patterns |"
  IO.println "|---|---:|"
  IO.println s!"| Three ordinary outputs | {(classes words).length} |"
  IO.println s!"| Those outputs plus the verb starting from *anti* | {(classes (.givenAnti :: words)).length} |"
  IO.println s!"| Five diagnostic tests including two internal observations | {(classes five).length} |"
