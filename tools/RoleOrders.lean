import Panini.Whole.DeclQuestions

/-! Exercise the generator and indexed reader separately on each constructed event. -/
open Panini Panini.Whole
open DeclPriority (Profile)
open DeclOrders (Grant Rank)
open Certified.CaseAssignment (Role)

private def name : Grant → String
  | .instrument => "I"
  | .locus => "L"
  | .desired => "D"
  | .incidental => "U"

private def label (x : Rank) := String.join (x.val.map name)

private def bits (x : Rank) :=
  String.join ((DeclQuestions.answers x).map (fun b => if b then "1" else "0"))

private def printed (x : Rank) (p : Profile) : IO String := do
  let ws := DeclResolve.prints x (DeclProbe.request p) [0]
  match ws with
  | [] => return "-"
  | [w] => return w
  | _ => throw (IO.userError s!"Multiple outputs at {label x}, cell {DeclPriority.cell p}")

private def observations (x : Rank) (p : Profile) : IO String := do
  let r := DeclQuestions.scene p
  let test := DeclResolve.policy x r.facts
  let mut result := ""
  for role in [Role.agent,.instrument,.locus,.object] do
    let w := DeclProbe.spelling role
    let n := DeclRosterFilter.count test r w
    if (DeclRosterFilter.get test r w n).isSome then
      throw (IO.userError s!"Accepted an index past the end for {w}")
    if n == 1 then
      let some (a,[(i,z)]) := DeclRosterFilter.get test r w 0
        | throw (IO.userError s!"Missing singleton analysis for {w}")
      unless a == DeclProfile.actor p && i == DeclProfile.target && z.role == role do
        throw (IO.userError s!"Incorrect participants or role for {w}")
    result := result ++ toString n
  return result

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then
    for x in DeclOrders.ranks do
      let replies := bits x
      for p in DeclPriority.profiles do
        let w ← printed x p
        let counts ← observations x p
        IO.println s!"{label x}\t{DeclPriority.cell p}\t{replies}\t{w}\t{counts}"
    return
  IO.println "I = instrument, L = location, D = desired object, U = incidental object."
  IO.println "Each row lists the orders (highest first) with the same five replies."
  IO.println "The tests are IL, ID, IU, LD and LU. 1 means the reader accepts the first role's spelling."
  let rows := DeclOrders.ranks.map fun x => (bits x,label x)
  for v in (rows.map Prod.fst).eraseDups do
    let names := (rows.filter (·.1 == v)).map Prod.snd
    IO.println s!"{v}    {String.intercalate "  " names}"
  IO.println "The five generated strings in catalog order"
  for p in DeclOrders.five do
    IO.println s!"  {← printed DeclOrders.catalog p}"
