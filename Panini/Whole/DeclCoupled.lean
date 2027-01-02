import Panini.Whole.DeclJoint

/-!
# Testing the difference between a shared and a per-word assignment

A synthetic event has two potential objects. Each can support the
other as a locus. Under locus priority the two mixed assignments
survive, while the two uniform assignments fail.
-/

namespace Panini.Whole.DeclCoupled
open DeclEquilibria (solve)
open DeclOrders (Rank)
open DeclRoster (Context)
open DeclJoint (read)
open DeclLine (Item)

def high : Rank := ⟨[.locus,.incidental,.desired,.instrument],
  .trans (.swap ..) (.cons _ (.swap ..))⟩

def pair : Context where
  facts := {
    participants := [0,1,2],controls := [(0,1),(0,2)],locations := [(1,2),(2,1)],
    goals := fun a i => if a == 0 && i != 0 then 1 else 0}
  pop := fun _ => 1
  names := fun i => [.ordinary (if i == 1 then "rāma" else "avatāra") .masc]
  adverb := VowelScene.plain .place
  time := DeclIdentity.now
  plan := .free

def texts := (DeclIntent.run (DeclRosterExact.ask pair 0 [1,2]) [0,1]).map Prod.snd

/-- Test the weaker condition of choosing a solution for each word separately. -/
def separately (xs : List Item) := xs.all fun z =>
  (solve high pair.facts 0 2).any fun ys => DeclJoint.fits high pair 0 [z] ys.contains

def candidates := DeclIntent.run (DeclRosterExact.ask pair 0 [1,2]) [0,1]

def forms :=
  ["rāmamavatāramatrapaśyati","rāmamavatāretrapaśyati",
   "rāmevatāramatrapaśyati","rāmevatāretrapaśyati"]

theorem contrast :
    texts = forms ∧ solve high pair.facts 0 2 = [[2],[1]] ∧
    candidates.all (fun t => separately t.1) = true ∧
    candidates.map (fun t => DeclJoint.accepts high 2 pair 0 t.1) = [false,true,true,false] ∧
    (forms.map fun w => (DeclJoint.read high 2 pair w).length) = [0,1,1,0] := by
  decide +kernel

def odd := {pair with facts := DeclCycle.ring false}
def oneActor (r : Context) :=
  (DeclIntent.run (DeclRosterExact.ask r 0 [0]) [0]).map Prod.snd

def alone := "avatārotrapaśyati"

/-- The unranked text names only the actor, so the deciding cycle is
completely hidden. Distinct hidden completions give one visible reading. -/
theorem silent :
    oneActor pair = [alone] ∧ oneActor odd = [alone] ∧
    solve high odd.facts 0 2 = [] ∧
    (DeclJoint.read high 2 pair alone).length = 1 ∧
    DeclJoint.read high 2 odd alone = [] := by
  decide +kernel

end Panini.Whole.DeclCoupled
