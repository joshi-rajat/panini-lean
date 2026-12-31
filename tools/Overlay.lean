import Panini.Whole.OverlayReplay

open Panini Panini.Whole Overlay RetroContact
open Snapshot (Span)

def main (_ : List String) : IO Unit := do
  let mut seen := 0
  for x in [presser,builder,{presser with verb := .cut},{builder with verb := .laugh}] do
    let paths := grammar.run x
    for (z,w) in paths do
      for p in [[],[.m,.a],List.replicate 100 .n] do
        let q : Span := [.i,.t]
        let badTrace := ({z.1 with drop := false},z.2)
        let badStop := (z.1,{z.2.1 with stop := .t},z.2.2)
        let badPair := (z.1,z.2.1,Sound.t,onset x.verb)
        unless verifies x p q z == some w &&
            (verifies x p q badTrace).isNone && (verifies x p q badStop).isNone &&
            (verifies x p q badPair).isNone && (verifies {x with joined := false} p q z).isNone do
          throw <| IO.userError "An intermediate passed with incorrect evidence."
        let initial := start x p q
        let changes := steps x p z.2.1 z.2.2
        unless (expand initial changes.reverse).isNone do
          throw <| IO.userError "A larger window accepted the old consonant."
        for o in [(⟨0,by decide⟩ : Certified.ConsonantChoice.PlaceInText),voice,later x.verb] do
          unless view (checkpoint o) initial changes == some (expected x p q z.2.2 o) do
            throw <| IO.userError "Wrong projection before or after a junction."
        seen := seen + 1
  let remove := patch [] [.s] [] voice
  let step := patch [.a] [.t] [.d] voice
  let stale := {step with offset := 2}
  let insert := patch [.a,.d] [] [.i] voice
  let some (_,word) := expand [.s,.a,.t] [remove,step,insert] | throw <| IO.userError "Missing word."
  unless seen == 18 && word == [.a,.d,.i] &&
      (expand [.s,.a,.t] [remove,stale]).isNone &&
      (expand [.a] [insert]).isNone do
    throw <| IO.userError "An offset escaped the physical check."
  IO.println s!"Overlay checked {seen} junction traces, 54 historical readings, altered paths, reversed changes and length-changing edits."
