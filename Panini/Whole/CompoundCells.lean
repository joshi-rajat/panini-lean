import Panini.Whole.CompoundDemo

/-!
# The entire paradigm for the two test structures

The reference rows list the endings in IAST independently of the
compound builder. The output test includes the tree and the actual
case-number index read from the checked path.
-/

namespace Panini.Whole.CompoundText.Demo
open Batch Nested Grammar
open B063 (Case Count)

def endings : Case → Count → List String
  | .nom,.sg => ["aḥ"]
  | .acc,.sg => ["am"]
  | .instr,.sg => ["ena"]
  | .dat,.sg => ["āya"]
  | .abl,.sg => ["āt","ād"]
  | .gen,.sg => ["asya"]
  | .loc,.sg => ["e"]
  | .nom,.du | .acc,.du => ["au"]
  | .instr,.du | .dat,.du | .abl,.du => ["ābhyām"]
  | .gen,.du | .loc,.du => ["ayoḥ"]
  | .nom,.pl => ["āḥ"]
  | .acc,.pl => ["ān"]
  | .instr,.pl => ["aiḥ"]
  | .dat,.pl | .abl,.pl => ["ebhyaḥ"]
  | .gen,.pl => ["ānām"]
  | .loc,.pl => ["eṣu"]

def shape (n : Count) (early : Bool) :=
  let a := Tree.leaf ⟨1,"deva",1,7,101,.sg⟩
  let b := Tree.leaf ⟨2,"loka",2,7,102,.sg⟩
  let d := Tree.leaf ⟨3,"gaja",3,7,103,n⟩
  if early then Tree.node (.node a b) d else .node a (.node b d)

abbrev Row := Tree × Paradigm.Cell × String

def table (c : Case) (n : Count) : List Row :=
  [true,false].flatMap fun a =>
    (endings c n).map fun tail => (shape n a,(c,n),"devalokagaj" ++ tail)

def observed (c : Case) (n : Count) :=
  (shared false (sample c n)).map fun z => (z.1.1,z.1.2.1,z.2)

set_option maxHeartbeats 1500000 in
theorem checked_cells (c : Case) (n : Count) : observed c n = table c n := by
  cases c <;> cases n <;> decide +kernel

def cells : List Paradigm.Cell :=
  Cases.allCases.flatMap fun c => [Count.sg,.du,.pl].map fun n => (c,n)

def inventory := cells.flatMap fun p => table p.1 p.2

def answers (w : String) := inventory.filter fun z => z.2.2 == w

theorem listed (c : Case) (n : Count) : (c,n) ∈ cells := by
  have a : n ∈ [Count.sg,.du,.pl] := by cases n <;> decide
  exact List.mem_flatMap.mpr ⟨c,Cases.all _,List.mem_map.mpr ⟨n,a,rfl⟩⟩

theorem count :
    cells.length = 21 ∧ inventory.length = 44 ∧ inventory.Nodup ∧
    (inventory.map (fun z => z.2.2)).eraseDups.length = 17 ∧
    ∀ z ∈ inventory, (answers z.2.2).length ≤ 6 := by
  decide +kernel


theorem answers_iff (t : Tree) (c : Case) (n : Count) (w : String) :
    (t,(c,n),w) ∈ answers w ↔
      ∃ h : Construction.Path, h.1 = (c,n) ∧ check false (sample c n) t h w = true := by
  have bound (p q) : (t,(c,n),w) ∈ table p q → p = c ∧ q = n := by
    simp only [table,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
    rintro ⟨_,_,_,_,_,h,_⟩
    exact h
  have sub : (t,(c,n),w) ∈ answers w ↔ (t,(c,n),w) ∈ table c n := by
    simp only [answers,inventory,List.mem_filter,List.mem_flatMap,beq_self_eq_true,and_true]
    constructor
    · rintro ⟨⟨p,q⟩,_,k⟩
      obtain ⟨rfl,rfl⟩ := bound p q k
      exact k
    · exact fun k => ⟨(c,n),listed c n,k⟩
  rw [sub,← checked_cells]
  simp only [observed,List.mem_map,Prod.mk.injEq,checks]
  constructor
  · rintro ⟨⟨⟨_,h⟩,_⟩,m,rfl,e,rfl⟩
    exact ⟨h,e,m⟩
  · rintro ⟨h,e,m⟩
    exact ⟨((t,h),w),m,rfl,e,rfl⟩

theorem sharp :
    (∀ w, (answers w).length ≤ 6) ∧ (answers "devalokagajābhyām").length = 6 := by
  refine ⟨?_,by decide +kernel⟩
  intro w
  by_cases e : answers w = []
  · simp [e]
  obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil _ e
  obtain ⟨a,q⟩ := List.mem_filter.mp m
  rw [← beq_iff_eq.mp q]
  exact count.2.2.2.2 _ a

end Panini.Whole.CompoundText.Demo
