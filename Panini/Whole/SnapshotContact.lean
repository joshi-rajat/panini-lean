import Panini.Whole.SnapshotOrder
import Panini.Whole.LastContact

/-!
# Two successive edits on the onset after ud

Project the derivation to the initial root consonant and the remaining
root material. The prefix consonant has its own site. Reconstruct the
preview at 8.4.55, the point at 8.4.61 after its replacement and
the result after the optional loss at 8.4.65.
-/

namespace Panini.Whole.Snapshot
open Visibility LastContact

def middle : Client := {observer := producer}

def changed (q : Request) := Sound.th :: q.second :: q.rest
def removed (q : Request) := q.second :: q.rest
def lastEdit (q : Request) : Edit :=
  ⟨reducer.observer,changed q,removed q,[]⟩

def edits (q : Request) : Action → List Edit
  | .keep => [edit q (changed q)]
  | .lose => [edit q (changed q),lastEdit q]

theorem valid (q : Request) (a : Action) (c : Client) :
    (inspect c (input q) (edits q a)).isSome = true := by
  apply ordered
  · cases a <;> simp [Chain,edits,edit,lastEdit]
  · cases a <;> simp [edits,Plain,edit,lastEdit,producer,reducer,
      Certified.ConsonantChoice.mu,Certified.ConsonantChoice.nLopa]
  · cases a <;> simp [edits,edit,lastEdit,producer,reducer]

theorem mask (q : Request) :
    concealed hardener (lastEdit q) = true ∧
    concealed middle (edit q (changed q)) = false ∧
    concealed middle (lastEdit q) = true ∧
    concealed reducer (lastEdit q) = false := by
  simp [Bool.eq_false_iff,local_iff,Hidden,edit,lastEdit,hardener,reducer,middle,producer,
    Certified.ConsonantChoice.nLopa,Certified.ConsonantChoice.mu,Certified.ConsonantChoice.tripadi]

def finalView (q : Request) : Action → View
  | .keep => (1,changed q)
  | .lose => (2,removed q)

-- connects: Panini.Whole.LastContact | Panini.Whole.SnapshotOrder | three | The earlier observer still sees the original even after both changes. The intermediate observer sees only the first.
theorem three (q : Request) (d : Domain q) (a : Action) :
    inspect hardener (input q) (edits q a) = some (0,input q) ∧
    inspect middle (input q) (edits q a) = some (1,changed q) ∧
    inspect reducer (input q) (edits q a) = some (finalView q a) := by
  have t : substitute q = some (changed q) := (substitute_iff ..).mpr ⟨d,rfl⟩
  obtain ⟨e,l⟩ := two_views q _ t
  obtain ⟨h,m,i,r⟩ := mask q
  have eo : concealed hardener (edit q (changed q)) = true := side _ _ _ e
  have lo : concealed reducer (edit q (changed q)) = false := side _ _ _ l
  have ok (a : Action) : check (input q) (edits q a) = true := by
    rw [chain_iff]
    cases a <;> simp [edits,Chain,edit,lastEdit]
  simp only [inspect,ok,if_true]
  cases a <;> simp only [edits,scan,eo,lo,h,m,i,r,List.all_cons,List.all_nil,
    Bool.and_true,if_true,Bool.false_eq_true,if_false,true_and] <;> first | rfl | exact ⟨rfl,rfl⟩

def report (q : Request) (a : Action) : Option Span := do
  let old ← inspect hardener (input q) (edits q a)
  let edge ← prefixEnd old.2
  let out ← inspect reducer (input q) (edits q a)
  return .u :: edge :: out.2

-- connects: Panini.Whole.SnapshotView | Panini.Whole.LastContact | replay | Reassemble the earlier prefix decision and the final root span and recover exactly the licensed words in both branches.
theorem replay (q : Request) (w : Span) :
    w ∈ grammar.outputs q ↔ Domain q ∧ ∃ a, report q a = some w := by
  rw [language]
  apply and_congr_right
  intro d
  have f (a : Action) : report q a = some (.u :: .t :: (finalView q a).2) := by
    obtain ⟨k,_,l⟩ := three q d a
    have z : prefixEnd (input q) = some .t := by rw [input,d.2.2.1,prefix_s]
    simp [report,k,l,z]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨.keep,f .keep⟩
    · exact ⟨.lose,f .lose⟩
  · rintro ⟨a,h⟩
    have k := Option.some.inj (h.symm.trans (f a))
    cases a
    · exact .inl k
    · exact .inr k

end Panini.Whole.Snapshot
