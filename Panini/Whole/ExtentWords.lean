import Panini.Whole.ExtentScan

/-!
# Substituting the shorter evidence computation throughout inflection

Equality of boolean case decisions, including malformed citations, gives
equality of entire tests. Thus the optimized implementation preserves
ordered histories, multiplicities and rejected requests as well.
-/

namespace Panini.Whole.Cases.Test
variable {I : Type}

theorem same {p q : Test I} (h : ∀ x, p.accept x = q.accept x) : p = q := by
  have a : p.accept = q.accept := funext h
  have b : p.allows = q.allows := funext fun x => propext (by
    rw [← p.agrees,← q.agrees,h])
  cases p
  cases q
  cases a
  cases b
  rfl

end Panini.Whole.Cases.Test

namespace Panini.Whole.Measure
open Batch Certified.CaseAssignment Cases Nouns
open B063 (Case Count)

theorem same : fast = slow := Test.same equivalent

theorem histories (i : Context Record) (s : Bool) :
    (grammar fast.plan s).run i = (grammar Extent.test.plan s).run ⟨expand i.facts,i.noun,i.count⟩ := by
  rw [same]
  rfl

theorem compare (i : Context Record) (w : String) (s : Bool) :
    w ∈ (grammar fast.plan s).outputs i ↔
      ∃ n, Nominal.Numbered i.count n ∧ Full i.facts ∧
      ((Met i.facts ∧ (.instr,n) ∈ analyze i.noun w) ∨
        (¬Met i.facts ∧ (.acc,n) ∈ analyze i.noun w)) := by
  have rows (c : Case) (n : Count) :
      fast.plan.permits i.facts n c ↔ Full i.facts ∧
        ((Met i.facts ∧ c = .instr) ∨ (¬ Met i.facts ∧ c = .acc)) := by
    change fast.allows (canonical i.facts n c) ↔ _
    rw [← fast.agrees,fast_iff,Licenses]
    simp only [reads_iff]
    rfl
  have m (c : Case) (n : Count) := (inverse fast.plan s i w c n).trans
    (and_congr_right' ((read_iff ..).trans (and_congr_right' (rows c n))))
  constructor
  · intro h
    obtain ⟨⟨⟨⟨c,n⟩,x,t⟩,_⟩,k,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,b,j,g⟩ := (m c n).mp ⟨x,t,k⟩
    exact ⟨n,a,j,g.imp (fun ⟨v,e⟩ => ⟨v,e ▸ b⟩) (fun ⟨v,e⟩ => ⟨v,e ▸ b⟩)⟩
  · rintro ⟨n,a,j,⟨p,q⟩|⟨p,q⟩⟩
    · obtain ⟨x,t,h⟩ := (m .instr n).mpr ⟨a,q,j,.inl ⟨p,rfl⟩⟩
      exact List.mem_map.mpr ⟨_,h,rfl⟩
    · obtain ⟨x,t,h⟩ := (m .acc n).mpr ⟨a,q,j,.inr ⟨p,rfl⟩⟩
      exact List.mem_map.mpr ⟨_,h,rfl⟩

theorem progresses (i : Context Record) (s : Bool) :
    (grammar fast.plan s).run i ≠ [] ↔ i.noun.Available ∧ 0 < i.count ∧ Full i.facts := by
  rw [histories,Extent.admits,expanded]

theorem achievement {i : Context Record} {w : String} {s : Bool}
    (h : w ∈ (grammar fast.plan s).outputs i) :
    Full i.facts ∧ (Extent.result w = some true ↔ Met i.facts) ∧
      (Extent.result w = some false ↔ ¬Met i.facts) := by
  rw [Pass.outputs,histories] at h
  have p := Extent.recover (a := expand i.facts) (e := i.noun) (k := i.count) (s := s) h
  exact ⟨(expanded _).mp p.1,p.2⟩

end Panini.Whole.Measure
