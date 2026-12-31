import Panini.Whole.GenitiveJoin
import Panini.Certified.Quantity
import Panini.Certified.LexicalNumber

/-!
# Member placement, stem status and gender of a genitive tatpuruṣa

Take an ordinary, licensed two-word expansion, with the dependent
numbered 0 and its head numbered 1. The string fields are SLP1.
The nominal citation in 2.2.8 names the genitive member. There are
no special word order or gender overrides in this fragment.
-/

namespace Panini.Whole.MemberOrder
open Batch Certified Coordination
open B028 (Gender)

structure Pair where
  left : String
  right : String
  suffix : Option String

def first (x : Pair) : Member := ⟨0,x.left.toList,some .gen,none⟩
def last (x : Pair) : Member := ⟨1,x.right.toList,some .nom,x.suffix⟩
def members (x : Pair) := [first x,last x]

def cite (i : Nat) : Quantity.MemberUse :=
  ⟨.compound,[(.nom,[0])],i,[(.gen,.nom)],.priorPlacement⟩

def subordinate := [0,1].filter fun i => Quantity.nominated (cite i)

theorem cited (i : Nat) : Quantity.nominated (cite i) = true ↔ i = 0 := by
  simp [Quantity.exactCitation.iff_spec,Quantity.cited,cite]

theorem determined : subordinate = [0] := by
  have n : Quantity.nominated (cite 1) = false :=
    Bool.eq_false_iff.mpr (mt (cited _).mp Nat.one_ne_zero)
  simp [subordinate,List.filter,(cited 0).mpr rfl,n]

def order (x : Pair) (ms : List Member) : Coordination.Ordering :=
  {kind := .tatpurusa,members := members x,proposed := ms,subordinate := subordinate}

-- connects: Panini.Certified.Quantity | Panini.Certified.Coordination | placement | The case used to cite the genitive in 2.2.8 fixes the first occurrence and the complete order even among arbitrary proposed member lists.
theorem placement (x : Pair) (ms : List Member) :
    subordinateFirst (order x ms) = true ↔ ms = members x := by
  rw [exactSubordinate.iff_spec]
  simp only [subordinateSpec,First,Preserves,order,determined,
    ← List.perm_iff_count,List.mem_singleton]
  constructor
  · rintro ⟨⟨_,p⟩,m,rest,rfl,k⟩
    have h : m ∈ members x := p.mem_iff.mpr List.mem_cons_self
    simp [members] at h
    rcases h with rfl|rfl
    · exact congrArg (List.cons (first x)) p.cons_inv.symm.eq_singleton
    · contradiction
  · rintro rfl
    exact ⟨⟨⟨_,_,[],rfl⟩,.refl _⟩,_,_,rfl,rfl⟩

def shape (k : Nat) (p : Plan) : Quantity.Expression :=
  ⟨⟨[],[]⟩,k,.group (if p = .join .tatpurusa [0,1] then some .tatpurusa else none)⟩

theorem whole (k : Nat) (p : Plan) :
    Quantity.extended (shape k p) = true ↔ p = .join .tatpurusa [0,1] := by
  rw [Quantity.exactExtendedStem.iff_spec]
  by_cases h : p = .join .tatpurusa [0,1] <;> simp [Quantity.stem,shape,h]

def agreement (x y z : Gender) : CompoundGender.Query LexicalNumber.Agreement Gender :=
  ⟨⟨.tat,.other,false,[x,y]⟩,z⟩

theorem gender (x y z : Gender) :
    CompoundGender.check LexicalNumber.copyLast (agreement x y z) = true ↔ z = y := by
  rw [LexicalNumber.exactFinal.iff_spec]
  simp [LexicalNumber.Copies,agreement]
  constructor
  · rintro ⟨xs,h⟩
    cases xs <;> simp_all
  · rintro rfl
    exact ⟨[],rfl⟩

end Panini.Whole.MemberOrder
