import Panini.Whole.NamePool

open Panini.Batch.B063 Panini.Whole.NamePool

private def representative : Count → Nat
  | .sg => 1
  | .du => 2
  | .pl => 3

def main : IO Unit := do
  let mut visible := 0
  let mut hidden := 0
  let mut tested := 0
  for (c,n) in allCells do
    let k := representative n
    for g in [Panini.Grammar.Paradigm.Gender.masc,.neuter] do
      for s in ["rāma","phala","avatāra","avastāra","ākhanika"] do
        for w in forms s g c k do
          unless decode g c k w == some s && (decode g c 0 w).isNone &&
              (decode g c k (w ++ "!")).isNone do
            throw <| IO.userError s!"Failed recovery or rejection for {w}."
          tested := tested + 1
    for (xs,other,changes) in [([ford],[],true),([ford,spread],["phala"],true),
        ([ford,ford],[],true),([ford,name],[],false),([ford],["avatāra"],false),
        ([name,spread],[],false),([],[],false)] do
      let old := run false other xs c k
      let new := run true other xs c k
      let extras := (new.filter fun w => !old.contains w).eraseDups
      let expected := if changes then forms "avatāra" .masc c k else []
      unless old.all new.contains && extras == expected && (run true other xs c 0).isEmpty do
        throw <| IO.userError s!"Unexpected change in {repr c} {repr n}."
      if changes then visible := visible + 1 else hidden := hidden + 1
  unless visible == 63 && hidden == 84 && tested == 220 do
    throw <| IO.userError s!"Incomplete cell checks {visible} {hidden} {tested}."
  IO.println s!"Recovered {tested} stems across both genders. Of {visible+hidden} comparisons, {visible} gained spellings and {hidden} stayed unchanged."
