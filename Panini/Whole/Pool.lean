import Panini.Whole.HiddenNumber

/-!
# Exact effect of lost number information

Every possible number of a dependent has to occur in the lexical
resource and pass the spelling test. Compute the number of compatible
readings in one class by multiplying the independent lexical counts.
The case, external use, head number and numberless tree stay fixed.
-/

namespace Panini.Whole.CompoundText
open Nested Batch
open B063 (Case Count)

def tests (b : Bank) (t : Tree) :=
  t.tokens.all fun v => b.entries.contains v && good (word b.lexicon v)

theorem tests_iff (b : Bank) (t : Tree) : tests b t = true ↔ Available b t := by
  simp only [tests,List.all_eq_true,Bool.and_eq_true,List.contains_iff,good_iff]
  exact ⟨fun h => ⟨fun v m => (h v m).1,fun v m => (h v m).2⟩,
    fun h v m => ⟨h.1 v m,h.2 v m⟩⟩

def pool (b : Bank) (keep : Bool) : Tree → List Tree
  | .leaf v => (variants keep (.leaf v)).filter (tests b)
  | .node a c => combine (pool b false a) (pool b keep c)

theorem available_parts (b : Bank) (a c : Tree) :
    Available b (.node a c) ↔ Available b a ∧ Available b c := by
  simp [← tests_iff,tests,Tree.tokens]

theorem pool_iff (b : Bank) (a t : Tree) (keep : Bool) :
    a ∈ pool b keep t ↔ a ∈ variants keep t ∧ Available b a := by
  induction t generalizing a keep with
  | leaf v => simp [pool,tests_iff]
  | node x y l r =>
    cases a with
    | leaf _ => simp [pool,variants,combine,List.mem_flatMap,List.mem_map]
    | node a c =>
      rw [pool,variants,combination,combination,l,r,available_parts]
      exact ⟨fun ⟨⟨i,j⟩,k,m⟩ => ⟨⟨i,k⟩,j,m⟩, fun ⟨⟨i,j⟩,k,m⟩ => ⟨⟨i,k⟩,j,m⟩⟩

theorem pool_unique (b : Bank) (t : Tree) (keep : Bool) : (pool b keep t).Nodup := by
  induction t generalizing keep with
  | leaf v => exact (repeat_free (.leaf v) keep).filter _
  | node _ _ l r => exact no_copies (l _) (r _)

def factor (b : Bank) (v : Token) := (pool b false (.leaf v)).length

theorem factor_le (b : Bank) (v : Token) : factor b v ≤ 3 :=
  List.length_filter_le (tests b) (variants false (.leaf v))

def product (b : Bank) : List Token → Nat
  | [] => 1
  | v :: vs => factor b v * product b vs

theorem split_product (b : Bank) (xs ys : List Token) :
    product b (xs ++ ys) = product b xs * product b ys := by
  induction xs with
  | nil => simp [product]
  | cons v vs h => simp [product,h,Nat.mul_assoc]

theorem free_count (b : Bank) (t : Tree) :
    (pool b false t).length = product b t.tokens := by
  induction t with
  | leaf v => rw [Tree.tokens,product,product,Nat.mul_one]; rfl
  | node a c l r =>
    rw [pool,product_size,l,r,Tree.tokens,split_product]

theorem fixed_count {b : Bank} {t : Tree} (m : Available b t) :
    (pool b true t).length = product b t.front := by
  induction t with
  | leaf v =>
    simp [pool,variants,tests_iff,m,Tree.front,product]
  | node a c _ r =>
    rw [pool,product_size,free_count,r ((available_parts ..).mp m).2,Tree.front,split_product]

theorem maximum (b : Bank) (xs : List Token) :
    product b xs ≤ 3 ^ xs.length := by
  induction xs with
  | nil => simp [product]
  | cons v vs h =>
    rw [product,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul h (factor_le b v)

theorem full_count {b : Bank} {xs : List Token}
    (m : ∀ v ∈ xs, factor b v = 3) : product b xs = 3 ^ xs.length := by
  induction xs with
  | nil => simp [product]
  | cons v vs h =>
    rw [product,m _ List.mem_cons_self,h (fun t i => m t (List.mem_cons_of_mem v i)),
      List.length_cons,Nat.pow_succ,Nat.mul_comm]


def family (r : Resource) (w : String) (t : Tree) (u : Use) (c : Case) (n : Count) :=
  (parse r w).filter fun z =>
    decide (forget z.1 = forget t ∧ z.2 = (u,c,n))

theorem family_iff {r : Resource} {w : String} {t : Tree} {u : Use} {c : Case} {n : Count}
    (p : (t,u,c,n) ∈ parse r w) (z : Reading) :
    z ∈ family r w t u c n ↔ z ∈ (pool r.bank true t).map (fun a => (a,u,c,n)) := by
  obtain ⟨a,y⟩ := z
  rw [family,List.mem_filter,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨m,h,rfl⟩
    have q : a.head.number = t.head.number :=
      ((parse_iff ..).mp m).2.2.2.1.symm.trans ((parse_iff ..).mp p).2.2.2.1
    have e := (variants_iff a t true).mpr ⟨h,fun _ => q⟩
    exact ⟨a,(pool_iff ..).mpr ⟨e,(same_reading p e).mp m⟩,rfl⟩
  · rintro ⟨d,m,j⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj j
    obtain ⟨k,h⟩ := (pool_iff ..).mp m
    exact ⟨(same_reading p k).mpr h,((variants_iff ..).mp k).1,rfl⟩

-- connects: Panini.Whole.HiddenNumber | Panini.Whole.Segment | how_many | The exact size of a fixed structural reading class of the inverse is the product of the lexical number choices at the nonfinal positions.
theorem how_many {r : Resource} {w : String} {t : Tree} {u : Use} {c : Case} {n : Count}
    (p : (t,u,c,n) ∈ parse r w) :
    (family r w t u c n).length = product r.bank t.front := by
  have a := ((parse_iff ..).mp p).1
  rw [← fixed_count (show Available r.bank t from ⟨a.1,a.2.1⟩),
    ← List.length_map (as := pool r.bank true t) (f := fun z => (z,u,c,n))]
  apply Nat.le_antisymm
  · exact Capacity.bound_by_cover ((distinct ..).filter _) _ (fun z => (family_iff p z).mp)
  · have m : ((pool r.bank true t).map fun z => (z,u,c,n)).Nodup :=
      List.pairwise_map.mpr ((pool_unique ..).imp fun ne e => ne (Prod.mk.inj e).1)
    exact Capacity.bound_by_cover m _ (fun z => (family_iff p z).mpr)

theorem exponential {r : Resource} {w : String} {t : Tree} {u : Use} {c : Case} {n : Count}
    (p : (t,u,c,n) ∈ parse r w) (m : ∀ v ∈ t.front, factor r.bank v = 3) :
    (family r w t u c n).length = 3 ^ (t.tokens.length - 1) := by
  rw [how_many p,full_count m,last t]
  simp

end Panini.Whole.CompoundText
