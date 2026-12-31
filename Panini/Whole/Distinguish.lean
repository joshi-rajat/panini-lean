import Panini.Whole.Ambiguity

/-!
# When two case prescriptions can be distinguished from a word alone

Allow each reading to supply its own entry and cardinality. The reduction
to seven cases requires the licensing condition to be independent of
number and lexical entry. Lexical tests use the more precise inverse.
-/

namespace Panini.Whole.Distinguish
open Batch Grammar Nouns CaseSets Cases
open B063 (Case Count)
variable {I J : Type}

structure Policy (I : Type) where
  rule : Test I
  assigns : I → Case → Prop
  correct : ∀ i n c, rule.allows (canonical i n c) ↔ assigns i c

namespace Policy
variable (p : Policy I)

def Spells (s : Bool) (i : I) (w : String) :=
  ∃ e k, w ∈ (grammar p.rule.plan s).outputs ⟨i,e,k⟩

theorem analysis (s : Bool) (i : I) (e : Entry) (k : Nat) (w : String) (c : Case) (n : Count) :
    (∃ x h, (((c,n),x,h),w) ∈ (grammar p.rule.plan s).run ⟨i,e,k⟩) ↔
      Nominal.Numbered k n ∧ (e,c,n) ∈ Unknown.identify w ∧ p.assigns i c := by
  rw [inverse,read_iff,Unknown.identify_iff,← p.correct i n c]
  rfl

theorem spells (s : Bool) (i : I) (w : String) :
    p.Spells s i w ↔ ∃ c, possible w c ∧ p.assigns i c := by
  constructor
  · rintro ⟨e,k,a⟩
    obtain ⟨⟨⟨⟨c,n⟩,x,h⟩,z⟩,r,rfl⟩ := List.mem_map.mp a
    obtain ⟨_,m,b⟩ := (p.analysis s i e k z c n).mp ⟨x,h,r⟩
    exact ⟨c,⟨e,n,m⟩,b⟩
  · rintro ⟨c,⟨e,n,m⟩,b⟩
    obtain ⟨x,h,a⟩ := (p.analysis s i e (Lexical.representative n) w c n).mpr
      ⟨Lexical.represents n,m,b⟩
    exact ⟨_,_,List.mem_map.mpr ⟨_,a,rfl⟩⟩

-- connects: Panini.Whole.Ambiguity | Panini.Whole.Context | shared | With lexical entry and number unknown on each side, reduce equality of outputs for two number-independent policies to two compatible cases.
theorem shared (q : Policy J) (s t : Bool) (i : I) (j : J) :
    (∃ w, p.Spells s i w ∧ q.Spells t j w) ↔
      ∃ c d, p.assigns i c ∧ q.assigns j d ∧ coexist c d = true := by
  simp only [spells,coexist_iff]
  constructor
  · rintro ⟨w,⟨c,u,a⟩,d,v,b⟩
    exact ⟨c,d,a,b,w,u,v⟩
  · rintro ⟨c,d,a,b,w,u,v⟩
    exact ⟨w,⟨c,u,a⟩,d,v,b⟩

theorem admits (s : Bool) (i : I) (e : Entry) (k : Nat) :
    (grammar p.rule.plan s).run ⟨i,e,k⟩ ≠ [] ↔
      e.Available ∧ 0 < k ∧ ∃ c, p.assigns i c := by
  rw [total,Valid]
  simp only [Cases.Test.plan,p.correct,Alternating.has_number]
  constructor
  · rintro ⟨a,n,c,b,d⟩
    exact ⟨a,⟨n,b⟩,c,d⟩
  · rintro ⟨a,⟨n,b⟩,c,d⟩
    exact ⟨a,n,c,b,d⟩

end Policy

def object : Policy Certified.CaseAssignment.Clause :=
  ⟨Objects.plan,Objects.Allowed,Objects.permission⟩

end Panini.Whole.Distinguish
