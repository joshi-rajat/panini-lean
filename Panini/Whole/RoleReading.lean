import Panini.Whole.RoleCase
import Panini.Whole.GenLoc

/-!
# Can the same word express the role and its relation?

Hold the semantic frame fixed. The word on either side may be
analysed with a different noun entry, count and boundary policy.
The only open-class overlap is the dual of a time locus.
-/

namespace Panini.Whole.Related
open Batch Certified.Genitives Nouns
open B063 (Count Case)

def Observed (s : Bool) (x : Frequency) (e : Entry) (k : Nat) (w : String) :=
  w ∈ (grammar test.plan s).outputs ⟨x,e,k⟩

theorem projected (s : Bool) (x : Frequency) (e : Entry) (k : Nat) (w : String) :
    Observed s x e k w ↔ ∃ c, Choice x c ∧ Stake.Form s e k c w := by
  simp only [Observed,Pass.outputs,List.mem_map,← word,Cases.Test.Realizes]
  constructor
  · rintro ⟨⟨⟨⟨c,n⟩,x,h⟩,_⟩,m,rfl⟩
    exact ⟨c,n,x,h,m⟩
  · rintro ⟨c,n,x,h,m⟩
    exact ⟨(((c,n),x,h),w),m,rfl⟩

theorem genitive {x : Frequency} {g : Ground} (v : Fits x g)
    (s : Bool) (e : Entry) (k : Nat) (w : String) :
    Observed s (asRelation x) e k w ↔ Open x ∧ Stake.Form s e k .gen w := by
  simp only [projected,relational]
  exact ⟨fun ⟨_,⟨p,_,rfl⟩,h⟩ => ⟨p,h⟩,fun ⟨p,h⟩ => ⟨.gen,⟨p,⟨g,v⟩,rfl⟩,h⟩⟩

theorem other {x : Frequency} {g : Ground} (v : Fits x g)
    (s : Bool) (e : Entry) (k : Nat) (w : String) :
    Observed s (asRole x) e k w ↔ Open x ∧ Stake.Form s e k (Arguments.row (role g)) w := by
  simp only [projected,ordinary v]
  exact ⟨fun ⟨_,⟨p,rfl⟩,h⟩ => ⟨p,h⟩,fun ⟨p,h⟩ => ⟨_,⟨p,rfl⟩,h⟩⟩

def Ambiguous (g : Ground) (e d : Entry) (i j : Nat) (w : String) :=
  (role g = .object ∧ e = d ∧ i = 1 ∧ 3 ≤ j ∧ (w,e) ∈ Dependent.clashes) ∨
  (g = .repetitions ∧ i = 2 ∧ j = 2 ∧ GenLoc.sameStem e d ∧
    (e,Case.gen,Count.du) ∈ Unknown.identify w)

-- connects: Panini.Whole.RoleCase | Panini.Whole.GenLoc | common | Exact overlap for all eight grounds at arbitrary counts with independently reconstructed stems.
theorem common {x : Frequency} {g : Ground} (v : Fits x g)
    (s t : Bool) (e d : Entry) (i j : Nat) (w : String) :
    Observed s (asRelation x) e i w ∧ Observed t (asRole x) d j w ↔
      Open x ∧ Ambiguous g e d i j w := by
  rw [genitive v,other v]
  have p : ∀ a b z : Prop, ((z ∧ a) ∧ (z ∧ b)) ↔ z ∧ (a ∧ b) :=
    fun _ _ _ => ⟨fun ⟨⟨h,a⟩,_,b⟩ => ⟨h,a,b⟩,fun ⟨h,a,b⟩ => ⟨⟨h,a⟩,h,b⟩⟩
  rw [p]
  refine and_congr_right' ?_
  cases g <;> simp only [Ambiguous,role,Arguments.row,Stake.intersection,GenLoc.shared] <;> simp
  exact fun a b => GenLoc.no_instrument a b

theorem fixed {x : Frequency} {g : Ground} (v : Fits x g)
    (s t : Bool) (e d : Entry) (k : Nat) (w : String) :
    Observed s (asRelation x) e k w ∧ Observed t (asRole x) d k w ↔
      Open x ∧ g = .repetitions ∧ k = 2 ∧ GenLoc.sameStem e d ∧
        (e,Case.gen,Count.du) ∈ Unknown.identify w := by
  rw [common v,Ambiguous]
  have a : ¬(role g = .object ∧ e = d ∧ k = 1 ∧ 3 ≤ k ∧ (w,e) ∈ Dependent.clashes) :=
    by rintro ⟨_,_,rfl,m,_⟩; omega
  simp [a]

end Panini.Whole.Related
