import Panini.Whole.DivEdge

open Panini Panini.Whole.DivEdge
open Panini.Batch.B126 (Phone Form)
open Panini.Whole.WordContact (oral Next)
open Panini.Whole.ShortGrant (Conditions)

def main : IO Unit := do
  let vowels : List Initial.Vowel :=
    [.a,.«ā»,.i,.«ī»,.u,.«ū»,.«ṛ»,.«ṝ»,.«ḷ»,.e,.o,.ai,.au]
  let mut seen := 0
  let mut both := 0
  for pre in ([[],[.p .a,.p .s],List.replicate 40 (.p .k)] : List Form) do
    let q : Input := ⟨true,"div",true,pre ++ [.p .d,.p .i,.p .v]⟩
    for z in vowels do
      let n := Next.other z [.p .t] false
      for fixed in [true,false] do
        for markers in [[],[Sound.s]] do
          let c : Conditions := ⟨markers,fixed⟩
          let xs := run q n c
          let before := pre ++ [Phone.p .d,Phone.p .y]
          let contracts := z == .u || z == .«ū»
          let second := z == .«ṛ» || z == .«ḷ» || (!contracts && !fixed && markers.isEmpty)
          let main := if contracts then [Phone.uu] else [Phone.p .v,n.onset]
          let expected := (before ++ main ++ [Phone.p .t]).map oral
          let separated := (before ++ [Phone.p .u,n.onset,Phone.p .t]).map oral
          unless xs == (if second then [expected,separated] else [expected]) do
            throw <| IO.userError "Unexpected nominal continuation."
          for bad in [{q with nominal := false},{q with padaEnd := false},
              {q with lexical := "other"},{q with stem := pre ++ [Phone.p .d,Phone.p .i,Phone.p .u]}] do
            unless (run bad n c).isEmpty do
              throw <| IO.userError "Admitted an invalid source."
          seen := seen + 1
          if second then both := both + 1
  unless seen == 156 && both == 51 do throw <| IO.userError s!"Wrong totals {seen} and {both}."
  IO.println s!"Checked {seen} nominal div contacts. Two readings for {both}. Rejected {4*seen} altered sources."
