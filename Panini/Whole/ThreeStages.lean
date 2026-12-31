import Panini.Whole.Schedules

/-!
# Three independent words

Encode a schedule by the order within the first two words and the
interleaving of that pair with the third. The outer order has four
pair steps and two steps of the third word. No sort or quotient of
the recorded rule choices is necessary.
-/

namespace Panini.Whole.Stages
open Integration Interleave

def routes : Nat → Nat → List (List Side)
  | 0,0 => [[]]
  | i+1,0 => (routes i 0).map (Side.left :: ·)
  | 0,j+1 => (routes 0 j).map (Side.right :: ·)
  | i+1,j+1 =>
    (routes i (j+1)).map (Side.left :: ·) ++ (routes (i+1) j).map (Side.right :: ·)

theorem routes_iff (o : List Side) (i j : Nat) : o ∈ routes i j ↔ Fits o i j := by
  induction o generalizing i j with
  | nil =>
    cases i <;> cases j <;> simp [routes]
    all_goals first | exact .nil | intro h; cases h
  | cons c l ih =>
    cases c <;> cases i <;> cases j <;> simp [routes,ih]
    all_goals first
      | intro h; cases h
      | exact ⟨Fits.left,by intro h; cases h; assumption⟩
      | exact ⟨Fits.right,by intro h; cases h; assumption⟩

abbrev Plan := List Side × List Side
def plans : List Plan := six.flatMap fun l => (routes 4 2).map (l,·)

set_option maxRecDepth 4096 in
theorem count : plans.length = 90 ∧ plans.Nodup := by
  simp only [plans,routes]
  decide +kernel

theorem plans_iff (o : Plan) : o ∈ plans ↔ o.1 ∈ six ∧ Fits o.2 4 2 := by
  rcases o with ⟨x,y⟩
  simp [plans,List.mem_flatMap,List.mem_map,routes_iff]

variable {I A M B O : Type}
variable {p : Pass I A M} {q : Pass M B O}
variable (safe : p.Feeds q)

def three (safe : p.Feeds q) := Interleave.system (both safe) (system safe)

def Triple (safe : p.Feeds q) {x y z : I} (hx : p.accepts x) (hy : p.accepts y)
    (hz : p.accepts z) (u v w : Result A M B O) (o : Plan) :=
  ∃ tr, (tr,((finish p q u,finish p q v),finish p q w)) ∈
      Engine.runs (three safe) (start p q x y hx hy,.start z hz) ∧
    order (first tr) = o.1 ∧ order tr = o.2

-- connects: Panini.Whole.Schedules | Panini.Whole.Interleave | triple | The exact three local records survive each of the ninety possible orders and only those orders.
theorem triple {x y z : I} (hx : p.accepts x) (hy : p.accepts y) (hz : p.accepts z)
    (u v w : Result A M B O) (o : Plan) :
    Triple safe hx hy hz u v w o ↔ u ∈ (p.chain q safe).run x ∧
      v ∈ (p.chain q safe).run y ∧ w ∈ (p.chain q safe).run z ∧ o ∈ plans := by
  have i := implements safe
  have c := Interleave.all_orders (Interleave.implements i i) i
    (start p q x y hx hy) (finish p q u,finish p q v)
    (.start z hz) (finish p q w)
  rw [plans_iff]
  constructor
  · rintro ⟨tr,k,a,b⟩
    obtain ⟨l,r,f⟩ := (c _ _ _).mp ⟨tr,k,rfl,rfl,b⟩
    obtain ⟨j,m,g⟩ := (scheduled safe hx hy u v _).mp ⟨_,l,a⟩
    rw [(finished safe hx hy l).1,trace_length safe r] at f
    exact ⟨j,m,(completes safe z hz w).mp ⟨_,r⟩,g,f⟩
  · rintro ⟨j,m,k,g,f⟩
    obtain ⟨l,p',a⟩ := (scheduled safe hx hy u v _).mpr ⟨j,m,g⟩
    obtain ⟨r,q'⟩ := (completes safe z hz w).mpr k
    have t : Fits o.2 l.length r.length := by
      rw [(finished safe hx hy p').1,trace_length safe q']
      exact f
    obtain ⟨tr,h,u',_,b⟩ := (c _ _ _).mpr ⟨p',q',t⟩
    exact ⟨tr,h,by rw [u',a],b⟩

def threeRules (p : Pass I A M) (q : Pass M B O) :=
  Interleave.rules (Interleave.rules (rules p q) (rules p q)) (rules p q)

theorem three_ok : Implements (three safe) (threeRules p q) :=
  Interleave.implements (Interleave.implements (implements safe) (implements safe)) (implements safe)

theorem complete_three {x y z : I} (hx : p.accepts x) (hy : p.accepts y)
    (hz : p.accepts z) {tr t}
    (m : (tr,t) ∈ Engine.runs (three safe) (start p q x y hx hy,.start z hz)) :
    tr.length = 6 ∧ (order (first tr),order tr) ∈ plans ∧
      ∃ u v w, t = ((finish p q u,finish p q v),finish p q w) ∧
        u ∈ (p.chain q safe).run x ∧ v ∈ (p.chain q safe).run y ∧ w ∈ (p.chain q safe).run z := by
  have i := implements safe
  obtain ⟨a,b⟩ := projects ((three_ok safe).exact_runs _ _ _ |>.mp m)
  have l := ((Interleave.implements i i).exact_runs _ _ _).mpr a
  have r := (i.exact_runs _ _ _).mpr b
  obtain ⟨k,f,u,v,e,j,n⟩ := finished safe hx hy l
  have h := length tr
  have g := fits tr
  change (Interleave.second tr,t.2) ∈ Engine.runs (system safe) (.start z hz) at r
  rw [k,trace_length safe r] at g h
  obtain ⟨d,c,y',o,_,p',w,_⟩ := (full safe _ _ _ _).mp r
  exact ⟨h,(plans_iff _).mpr ⟨f,g⟩,u,v,((d,c,y'),o),Prod.ext e w,j,n,p'⟩

theorem extend_three {x y z : I} (hx : p.accepts x) (hy : p.accepts y)
    (hz : p.accepts z) {tr t}
    (m : (threeRules p q).Prefix (start p q x y hx hy,.start z hz) tr t) :
    ∃ rest u, tr.length + rest.length = 6 ∧
      (tr ++ rest,u) ∈ Engine.runs (three safe) (start p q x y hx hy,.start z hz) := by
  obtain ⟨rest,u,_,k⟩ := (three_ok safe).extend m
  exact ⟨rest,u,by simpa using (complete_three safe hx hy hz k).1,k⟩

end Panini.Whole.Stages
