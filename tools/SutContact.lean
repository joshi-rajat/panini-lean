import Panini.Whole.SutContact

open Panini Panini.Certified.Hiatus Panini.Whole.SutContact
open Panini.Batch.B126 (Phone)

def main : IO Unit := do
  let mut n := 0
  let mut count := 0
  let mut live := 0
  let mut peak := 0
  for (key,pre) in [("sam",[Phone.p .s,.p .a,.p .m]),("pari",[.p .p,.p .a,.p .r,.p .i]),
      ("upa",[.p .u,.p .p,.p .a]),("apa",[.p .a,.p .p,.p .a]),
      ("prati",[.p .p,.p .r,.p .a,.p .t,.p .i]),("unlisted",[])] do
    for (verb,root) in [(Verb.karoti,[Phone.p .k,.p .a,.p .r,.p .o,.p .t,.p .i]),
        (.kirati,[.p .k,.p .i,.p .r,.p .a,.p .t,.p .e]),(.other,[.p .k])] do
      for gap in [[],[Intervening.augA],[.redup [.p .c,.p .a]],[.other [.p .a]],
          [.augA,.redup [.p .c,.p .a]],[.other []]] do
        for senses in [[],[Sense.ornament,.aggregate,.improve,.modify],
            [.harvesting,.harm,.scratching],[.other]] do
          let q : Frame := {key := some key,pre,gap,verb,root,senses,actor := .bird,aim := .shelter}
          let xs := run q
          let before := pre ++ gap.flatMap Intervening.sounds
          unless xs.length ≤ 3 && (causes q).eraseDups == causes q &&
              (run {q with connected := false}).isEmpty &&
              (run {q with root := [.p .g]}).isEmpty do
            throw <| IO.userError "Unlicensed output or repeated ground."
          for (r,i,w) in xs do
            unless i == before.length && w == before ++ [.p .s] ++ root &&
                !accept q r (i+1) w && !accept q r i (before ++ root) do
              throw <| IO.userError "An invalid insertion was accepted."
          if !xs.isEmpty then live := live + 1
          n := n + 1
          count := count + xs.length
          peak := max peak xs.length
  unless n == 432 && live == 24 && count == 44 && peak == 3 do
    throw <| IO.userError s!"Unexpected counts {n} {live} {count} {peak}."
  IO.println s!"Checked {n} suṭ contexts. {live} admitted with {count} grounds, up to {peak} per insertion."
