import Panini.Whole.ShortGrant

open Panini Panini.Pragrhya Panini.Whole.WordContact Panini.Whole.ShortGrant

def main : IO Unit := do
  let vowels : List Initial.Vowel :=
    [.a,.«ā»,.i,.«ī»,.u,.«ū»,.«ṛ»,.«ṝ»,.«ḷ»,.e,.o,.ai,.au]
  let lefts : List Phone :=
    [.listed .i,.longI,.listed .u,.longU,.listed .«ṛ»,.longR,.listed .«ḷ»]
  let mut count := 0
  let mut overlapCount := 0
  for p in lefts do
    for z in vowels do
      let n := Next.other z [.p .t] false
      for fixed in [true,false] do
        for markers in [[],[Sound.s]] do
          let c : Conditions := ⟨markers,fixed⟩
          let first := p.base
          let last := z.base
          let liquids := [Sound.«ṛ»,.«ḷ»]
          let same := first == last || (liquids.contains first && liquids.contains last)
          let one := !same && !fixed && markers.isEmpty
          let two := z == .«ṛ» || z == .«ḷ»
          for w in [Form.word [] p {},.particle [] p,.word [] p {locativeSense := true}] do
            let blocked := w.isParticle ||
              (w.analysis.locativeSense && (p == .longI || p == .longU))
            let rs := reasons w n c
            let xs := answers w n c
            unless rs.contains .dissimilar == (!blocked && one) &&
                rs.contains .liquid == (!blocked && two) &&
                xs.length == (if rs.isEmpty then 1 else 2) && xs.eraseDups == xs do
              throw <| IO.userError "Wrong optional shortening."
            if rs.length == 2 then overlapCount := overlapCount + 1
            count := count + 1
  unless count == 1092 && overlapCount == 12 &&
      (result .un (.iti false) {}).length == 4 &&
      (answers .un (.iti false) {}).length == 3 do
    throw <| IO.userError s!"Unexpected totals {count}, {overlapCount}."
  IO.println s!"Checked {count} shortening contexts, {overlapCount} with two grounds. Four proposals for uñ give three spellings."
