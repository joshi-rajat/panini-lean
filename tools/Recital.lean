import Panini.Whole.RecitalBoundary

open Panini Panini.Whole.Recital Certified.Technical

def main (_ : List String) : IO Unit := do
  let mut n := 0
  for p in inventory do
    let lo := short.idxOf p.1
    let hi := moveCut (rowEnd p.2)
    unless cuts.contains hi do throw <| IO.userError "Unmarked endpoint."
    let candidates := (short.take hi).drop lo
    for x in sounds.dropLast do
      let yes := rangeRun (query p (closing p) x)
      let fromTable := candidates.any fun src => expands src (phone x (timeOf x)) (timeOf src)
      unless yes == fromTable && yes == (decode p.1 p.2).contains x &&
          !rangeRun (query p '?' x) do
        throw <| IO.userError "Class membership disagrees with the full recitation."
      n := n + 1
  unless n == 41 * 42 && rangeRun (query splitQuery 'k' .«ḷ») &&
      !rangeRun (query splitQuery 'k' .«ṛ») do
    throw <| IO.userError "Failed to distinguish the extra query."
  IO.println s!"Compared {n} sound memberships and {n} incorrect markers."
  IO.println s!"Literal positions total {sounds.length} + {ends.length}. Joint positions total {short.length} + {cuts.length}."
  IO.println "Outside the 41, a literal interval from vocalic ḷ to K excludes vocalic ṛ."
