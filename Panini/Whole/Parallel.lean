import Panini.Whole.Pass

/-!
# Two derivations with a common input

Project one event into two components. Keep every compatible pair of
histories. Both projections are functions of the same original input.
Dependencies between decisions must be resolved before using this
product or by a subsequent checked stage.
-/

namespace Panini.Whole.Pass
variable {I A B T U X Y : Type}

def both (p : Pass A T X) (q : Pass B U Y) (f : I → A) (g : I → B) :
    Pass I (T × U) (X × Y) where
  accepts i := p.accepts (f i) ∧ q.accepts (g i)
  allows i t o := p.allows (f i) t.1 o.1 ∧ q.allows (g i) t.2 o.2
  run i := (p.run (f i)).flatMap fun (t,x) =>
    (q.run (g i)).map fun (u,y) => ((t,u),(x,y))
  checked := by
    rintro i ⟨t,u⟩ ⟨x,y⟩
    simp only [List.mem_flatMap,List.mem_map,Prod.exists,Prod.mk.injEq,p.checked,q.checked]
    constructor
    · rintro ⟨_,_,h,_,_,k,⟨rfl,rfl⟩,rfl,rfl⟩
      exact ⟨h,k⟩
    · rintro ⟨h,k⟩
      exact ⟨t,x,h,u,y,k,⟨rfl,rfl⟩,rfl,rfl⟩
  progress i := by
    rw [p.progress,q.progress]
    constructor
    · rintro ⟨⟨t,x,h⟩,u,y,k⟩
      exact ⟨(t,u),(x,y),h,k⟩
    · rintro ⟨⟨t,u⟩,⟨x,y⟩,h,k⟩
      exact ⟨⟨t,x,h⟩,u,y,k⟩

theorem paired (p : Pass A T X) (q : Pass B U Y) (f : I → A) (g : I → B)
    (i : I) (t : T) (u : U) (x : X) (y : Y) :
    ((t,u),(x,y)) ∈ (p.both q f g).run i ↔ (t,x) ∈ p.run (f i) ∧ (u,y) ∈ q.run (g i) := by
  rw [checked,checked p,checked q]
  rfl

theorem multiplicity (p : Pass A T X) (q : Pass B U Y) (f : I → A) (g : I → B) (i : I) :
    ((p.both q f g).run i).length = (p.run (f i)).length * (q.run (g i)).length := by
  simp only [both]
  induction p.run (f i) with
  | nil => simp
  | cons a l ih =>
    simp [ih,Nat.succ_mul,Nat.add_comm]

end Panini.Whole.Pass
