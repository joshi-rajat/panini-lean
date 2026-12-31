import Panini.Whole.TimedIkSides
import Panini.Whole.TimedIkCompare

open Panini Panini.Whole.TimedIk
open Initial (Vowel)

def main (args : List String) : IO Unit := do
  let lefts : List Left := [.i,.ii,.u,.uu,.vocalicR,.longR,.vocalicL]
  let vowels : List Vowel := [.a,.«ā»,.i,.«ī»,.u,.«ū»,.«ṛ»,.«ṝ»,.«ḷ»,.e,.o,.ai,.au]
  if !args.contains "--check-all" then
    for x in [Left.vocalicR,.vocalicL] do
      for z in [Vowel.a,.«ṛ»] do
        let some h := replay shortTest x z | throw <| IO.userError "Missing contact."
        let out := String.join (h.emitted.map longName)
        IO.println s!"{writeVowel x.vowel} + {writeVowel z} → {out}"
    return
  let mut seen := 0
  let mut changed := 0
  let mut fused := 0
  for x in lefts do
    for z in vowels do
      let t0 : Timing := ⟨2,9,0⟩
      let t := {t0 with next := t0.onset + ticks t0 x.vowel + (t0.scale+1)}
      let some h := replay t x z | throw <| IO.userError "No edit at close contact."
      let d := display t x z
      unless first x z [.p h.proposal,actual z] do
        throw <| IO.userError "A proposal did not follow the glide table."
      if d != display t (merged x) z then changed := changed + 1
      match h.cause with
      | .glide =>
        unless !later x z [stretch x] && first x z h.emitted &&
            (shared t x z ["p"] ["q"]).isNone do
          throw <| IO.userError "Unexpected joint replacement."
      | .length =>
        let [p] := h.emitted | throw <| IO.userError "Expected a single phone."
        let some q := shared t x z ["p"] ["q"] | throw <| IO.userError "Missing shared views."
        unless later x z h.emitted && requested x z ["p"] ["q"] p q &&
            !requested x z ["p"] ["q"] p {q with spoken := q.left ++ q.right} do
          throw <| IO.userError "Duplicated a shared vowel or lost a view."
        fused := fused + 1
      for other in [t.next-1,t.next+1] do
        unless (run {t with next := other} x z).isNone do
          throw <| IO.userError "A wrong gap passed."
      seen := seen + 1
  unless seen == 91 && fused == 17 && changed == 10 &&
      (lefts.map probe).eraseDups.length == 7 do
    throw <| IO.userError "Unexpected junction counts."
  IO.println s!"Checked {seen} timed vowel pairs, {fused} contractions and {seen*2} wrong gaps. Forgetting the liquid changed {changed} answers."
