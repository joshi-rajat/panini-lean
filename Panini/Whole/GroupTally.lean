import Panini.Whole.GroupForm

/-!
# A sharp bound from one letter of the joined string

Every emitted ktvā contributes one t, each ṇamul contributes
none, and the finite word contributes one. A block never emits
more copies than its number of episodes. Equality constrains
every block, even with no access to its two original boundaries.
-/

namespace Panini.Whole.Group
open Bhuj

theorem local_tally (a : Act) (d : Bool) (e : Next) (c : Choice) :
    tally (chunk a d e c) = if c = .gerund then (if d then 2 else 1) else 0 := by
  cases c with
  | gerund => cases a <;> cases d <;> rfl
  | nasal u v => cases a <;> cases e <;> cases u <;> cases v <;> rfl

theorem per_block (b : Block) (e : Next) (c : Choice) :
    let n := tally (String.join (sounded b e c))
    n ≤ (events b).length ∧
      (n = (events b).length ↔ c = .gerund ∧ (part b).extra ≤ 1) := by
  change tally (chunk b.head.act (frequent b) e c) ≤ _ ∧
    (tally (chunk b.head.act (frequent b) e c) = _ ↔ _)
  rw [local_tally]
  cases k : b.tail with
  | nil => simp [part,frequent,events,k]; split <;> simp_all
  | cons f l =>
    simp [part,frequent,events,k]
    split <;> simp_all <;> omega

theorem bound {x : Main} {bs : List Block} {cs : List Choice}
    (h : Authorized x bs cs) :
    tally (render bs cs) ≤ (heard bs).length + 1 ∧
    (tally (render bs cs) = (heard bs).length + 1 ↔
      Short (bs.map part) ∧ cs = List.replicate bs.length .gerund) := by
  induction bs generalizing cs with
  | nil => cases cs <;> simp_all [Authorized,render,heard,Short,show tally "vrajati" = 1 from rfl]
  | cons b bs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      have q := ih h.2.2
      have p := per_block b (next bs) c
      have m : (heard (b :: bs)).length = (events b).length + (heard bs).length := by
        simp [heard]
      have s : Short ((b :: bs).map part) ↔ (part b).extra ≤ 1 ∧ Short (bs.map part) := by
        simp [Short]
      rw [render,plus,m,s,List.length_cons,List.replicate_succ,List.cons.injEq]
      refine ⟨by omega,?_⟩
      constructor
      · intro e
        have j := p.2.mp (by omega)
        have k := q.2.mp (by omega)
        exact ⟨⟨j.2,k.1⟩,j.1,k.2⟩
      · rintro ⟨⟨u,v⟩,z,f⟩
        rw [p.2.mpr ⟨z,u⟩,q.2.mpr ⟨v,f⟩,Nat.add_assoc]

end Panini.Whole.Group
