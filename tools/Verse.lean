import Panini.Whole.VerseExamples
import Panini.Whole.VerseSpelling

open Panini Panini.Whole.Verse Panini.Whole.Verse.Examples

private def display (q : Verse) : IO Unit := do
  let n := syllables (words q.tokens)
  IO.println s!"{String.intercalate " " (words q.tokens)}  ({n} syllables, target {q.target})"
  for ((j,_),o) in search.run q do
    IO.println s!"  position {j+1}    {String.intercalate " " o}    {String.join o}"

private def choices : List Token :=
  [Particle.pra,.sam,.upa,.ud].flatMap fun p => [particle p true,particle p false]

private def checkAll : IO Unit := do
  let mut total := 0
  let mut both := 0
  let mut same := 0
  let mut merged := 0
  let gaps : List (List Token) :=
    [[],[.fixed "pra"],[.fixed "p",.fixed "ra"],[.fixed "ud"],[.fixed "upa"],
     [.fixed "sam"],[.fixed "upaupa"],[.fixed "prau"],[.fixed ""]]
  for a in choices do
    for b in choices do
      for g in gaps do
        for extra in [0,1,2,3] do
          let xs := a :: (g ++ [b])
          let q : Verse := ⟨xs,.rc,syllables (words xs) + extra⟩
          let ys := search.outputs q
          unless positions (search.run q) == indices q && (indices q).eraseDups == indices q &&
              ys.all (fun o => syllables o == q.target) do
            throw <| IO.userError "Inconsistent scansion or positions."
          if ys.length == 2 then
            both := both + 1
            if ys.eraseDups.length == 1 then same := same + 1
            if (ys.map String.join).eraseDups.length == 1 then merged := merged + 1
          total := total + 1
  let big : Verse := ⟨List.replicate 1000 (particle .pra),.rc,1001⟩
  unless indices big == List.range 1000 do throw <| IO.userError "Long-line mismatch."
  unless total == 2304 && both == 450 && same == 8 && merged == 35 do
    throw <| IO.userError "Verse regression counts changed."
  IO.println s!"Checked {total} verse inputs and a 1000-position line. {both} had two sites, {same} coincided before joining units, {merged} after."

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then checkAll
  else
    IO.println "Constructed scans in SLP1. M denotes anusvāra."
    for q in [mixed 8,mixed 9,identicalWords true,identicalWords false] do display q
