import Panini.Whole.ParticleCase

/-!
# Rank rules separately in each analysis of a dependency

A graph here is a collection of possible analyses of a token. Analyze
one at a time. Resolving priority after merging graphs can suppress a
reading that was available with its own explanation.
-/

namespace Panini.Whole.Cases.Test
open Batch Certified.CaseAssignment
open B063 (Case Count)
variable {I : Type}

/-- Restrict a test to the hypotheses whose nominal is the current target. -/
def each (d : Test I) : Test (Graph I) where
  accept q := linked q.input fun i => d.accept ⟨i,q.number,q.row,q.affix⟩
  allows q := Related q.input fun i => d.allows ⟨i,q.number,q.row,q.affix⟩
  agrees q := by simp [linked,List.mem_map,Related,d.agrees]

theorem some_iff (d : Test I) (g : Graph I) (n : Count) (c : Case) :
    d.each.plan.permits g n c ↔ Related g (fun i => d.plan.permits i n c) := Iff.rfl

theorem independent (d : Test I) {g h : Graph I}
    (p : ∀ i, (i,g.target) ∈ g.links ↔ (i,h.target) ∈ h.links)
    (n : Count) (c : Case) :
    d.each.plan.permits g n c ↔ d.each.plan.permits h n c := by
  simp only [some_iff,Related,p]

end Panini.Whole.Cases.Test

namespace Panini.Whole.Particles
open Batch Certified.CaseAssignment Certified.CaseOptions Cases
open B017 (Frame)
open B063 (Case Count)

def separate := choose.each

def merged :=
  (special.along graph).each.overrides (primary.along graph).each

def Opportunity (g : Graph Edge) (c : Case) :=
  Related g fun x => Active x ∧ c = prediction x.use.meaning x.side

def Exception (g : Graph Edge) :=
  Related g fun x => Active x ∧ prediction x.use.meaning x.side ≠ .acc

theorem alternatives (g : Graph Edge) (n : Count) (c : Case) :
    separate.plan.permits g n c ↔ Opportunity g c := by
  simp only [separate,Test.some_iff,Opportunity,governs]

theorem other (g : Graph Edge) (n : Count) (c : Case) :
    (special.along graph).each.allows (canonical g n c) ↔
      Opportunity g c ∧ c ≠ .acc := by
  change (∃ x, (x,g.target) ∈ g.links ∧ special.allows (canonical (graph x) n c)) ↔ _
  simp only [higher,Opportunity,Related]
  constructor
  · rintro ⟨x,k,h,p⟩
    obtain ⟨j,t⟩ := (orientation x h c).mp p
    exact ⟨⟨x,k,h,j⟩,t⟩
  · rintro ⟨⟨x,k,h,p⟩,t⟩
    exact ⟨x,k,h,(orientation x h c).mpr ⟨p,t⟩⟩

theorem silence (g : Graph Edge) (n : Count) :
    (∀ i, ¬ (special.along graph).each.allows (canonical g n i)) ↔ ¬ Exception g := by
  simp only [other,Exception,Opportunity,Related]
  constructor
  · rintro h ⟨x,k,p,a⟩
    exact h _ ⟨⟨x,k,p,rfl⟩,a⟩
  · rintro h i ⟨⟨x,k,p,rfl⟩,a⟩
    exact h ⟨x,k,p,a⟩

theorem pooling (g : Graph Edge) (n : Count) (c : Case) :
    merged.plan.permits g n c ↔
      Opportunity g c ∧ (c ≠ .acc ∨ ¬ Exception g) := by
  have defaultAt : (primary.along graph).each.allows (canonical g n c) ↔
      Related g Active ∧ c = .acc := by
    change (∃ x, (x,g.target) ∈ g.links ∧ primary.allows (canonical (graph x) n c)) ↔ _
    simp only [basic,Related,← and_assoc,exists_and_right]
  change merged.allows (canonical g n c) ↔ _
  rw [merged,Test.priority,other,silence,defaultAt]
  constructor
  · rintro (⟨m,k⟩|⟨h,⟨x,k,p⟩,rfl⟩)
    · exact ⟨m,.inl k⟩
    · exact ⟨⟨x,k,p,Classical.byContradiction fun a => h ⟨x,k,p,Ne.symm a⟩⟩,.inr h⟩
  · rintro ⟨u,h⟩
    by_cases b : c = .acc
    · obtain ⟨x,k,p,_⟩ := u
      exact .inr ⟨h.resolve_left (fun f => f b),⟨x,k,p⟩,b⟩
    · exact .inl ⟨u,b⟩

end Panini.Whole.Particles
