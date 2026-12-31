import Panini.Whole.WordContact
import Panini.Whole.TimedIkSides

open Panini Panini.Whole.WordContact Panini.Pragrhya

def printPhrase (ys : Phrase) : String :=
  String.join <| ys.map fun l =>
    match l.value with
    | none => "?"
    | some p => Whole.TimedIk.longName p ++ if l.nasal then "̃" else ""

def main (args : List String) : IO Unit := do
  let particle : Form := .particle [] (.listed .u)
  if !args.contains "--check-all" then
    for (desc,w,n) in [("uñ + iti",Form.un,Next.iti false),
        ("uñ + Vedic iti",Form.un,Next.iti true),
        ("other particle u + iti",particle,Next.iti false)] do
      IO.println s!"{desc} → {String.intercalate ", " ((surfaces w n).map printPhrase)}"
    return
  let vowels : List Initial.Vowel :=
    [.a,.«ā»,.i,.«ī»,.u,.«ū»,.«ṛ»,.«ṝ»,.«ḷ»,.e,.o,.ai,.au]
  let finals : List Phone :=
    [.listed .i,.longI,.listed .u,.longU,.listed .«ṛ»,.longR,.listed .«ḷ»]
  let mut seen := 0
  let mut held := 0
  for x in finals do
    for z in vowels do
      for a in ([{}, {adas := true}, {ending := .nominalDual}, {ending := .verbalDual},
          {locativeSense := true}, {adas := true, ending := .nominalDual, locativeSense := true}]
          : List Analysis) do
        let w := Form.word [.listed .m] x a
        let n := Next.other z [.p .t] false
        let [ys] := surfaces w n | throw <| IO.userError "Expected exactly one output."
        let protectedHere := a != ({} : Analysis) && (x == .longI || x == .longU)
        let unchanged := [oral (.p .m),oral (phone x),oral n.onset,oral (.p .t)]
        unless (ys == unchanged) == protectedHere do
          throw <| IO.userError "Wrong boundary action on a tagged form."
        if protectedHere then held := held + 1
        seen := seen + 1
  for z in vowels do
    let n := Next.other z [] true
    unless surfaces .ang n == [[nasal .aa,oral n.onset]] &&
        surfaces (.particle [] .longA) n == [[oral .aa,oral n.onset]] &&
        run .ang (.other z [] false) == [(.plain,.pending)] do
      throw <| IO.userError "Failure to distinguish Vedic āṅ and plain ā."
  unless seen == 546 && held == 130 && surfaces .un (.iti false) ==
        [oral (.p .v) :: iti,oral (.p .u) :: iti,nasal .uu :: iti] &&
      surfaces .un (.iti true) == [oral (.p .u) :: iti] &&
      surfaces particle (.iti false) == [oral (.p .u) :: iti] do
    throw <| IO.userError "Wrong totals or incorrect uñ options."
  IO.println s!"Checked {seen} word contacts, {held} protected. Checked āṅ before 13 vowels and all three uñ readings."
