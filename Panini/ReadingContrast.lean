import Panini.Certified.InstrumentNames

/-!
# What changes if we admit the river example?

The strict formalization of 3.3.120 requires a name. An earlier
resolver for 3.3.118–123 also admits the non-name use *avatāro nadyāḥ*
discussed by the Kāśikā. Compare the actual two programs on their common
question, whether 3.3.120 supplies ghañ. The resolver can supply ghañ
under other rules, so we explicitly restrict that answer to the roots
and preverb of 3.3.120. No word list or finite sample of roots is assumed.

This measures the effect of including that example. It does not decide
the extent of prāyeṇa or count as a second certificate for the sūtra.
See https://avg-sanskrit.org/sutras/3-3-120.html
-/

namespace Panini.ReadingContrast

open Batch.B054
open Certified.InstrumentNames
open Certified.CompoundGender (check)

def strict (x : Frame) : Bool := check ford ⟨x, .ghan⟩

def extended (x : Frame) (transitive : Bool) : Bool :=
  x.site.ava && (resolve x.site x.gender x.naming x.topic transitive).contains .ghan

def RiverException (x : Frame) : Prop :=
  x.site.left = "ava" ∧ x.site.root = "tṝ" ∧ x.site.role = .locus ∧
  x.gender = .masculine ∧ x.naming = false ∧ x.topic = .riverFord

private theorem ordinary (g : Gender) (r : Role) (t : Bool) :
    Affix.ghan ∉ regular g r t := by
  cases g <;> cases r <;> cases t <;> decide

private theorem special (s : Site) (k : Topic) (h : s.ava = true) :
    choose s k = .ghan := by
  obtain ⟨l,r,w⟩ := s
  simp [Site.ava] at h
  obtain ⟨rfl,hr⟩ := h
  rcases hr with rfl | rfl <;> rfl

/-- The resolver on this pair of roots takes neither the water exclusion
nor the list of gha exceptions. Away from this pair, the gate is closed. -/
private theorem inScope_iff (x : Frame) (t : Bool) :
    extended x t = true ↔
      x.site.ava = true ∧ inScope x.site x.gender x.naming x.topic = true := by
  by_cases h : x.site.ava = true
  · cases e : inScope x.site x.gender x.naming x.topic <;>
      simp [extended,resolve,h,e,ordinary,special _ _ h]
  · simp [extended,h]

/-- A complete decomposition for arbitrary frames and either transitivity. -/
theorem additional_iff (x : Frame) (t : Bool) :
    extended x t = true ↔ strict x = true ∨ RiverException x := by
  rw [inScope_iff,strict,exactFord.iff_spec]
  simp only [Ford,IL,Site.ava,inScope,riverUse,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq,RiverException]
  cases x.naming <;> simp
  · constructor
    · rintro ⟨_,⟨g,_⟩,⟨⟨l,r⟩,p⟩,k⟩
      exact ⟨l,r,p,g,k⟩
    · rintro ⟨l,r,p,g,k⟩
      exact ⟨⟨l,.inl r⟩,⟨g,.inr p⟩,⟨⟨l,r⟩,p⟩,k⟩
  · exact and_comm

/-- All disagreement goes in one direction, and only at the river site. -/
-- coverage: 3.3.120 | disagreement_iff | The two models disagree about ghañ exactly for a non-name river crossing with ava + tṝ, masculine gender and a locative role.
theorem disagreement_iff (x : Frame) (t : Bool) :
    strict x ≠ extended x t ↔ RiverException x := by
  have disjoint : RiverException x → strict x = false := by
    intro hr
    simp [strict,ford,hr.2.2.2.2.1,Certified.CompoundGender.check]
  have h := additional_iff x t
  cases hs : strict x <;> cases he : extended x t <;> simp_all

theorem witness (t : Bool) :
    let river := exampleFrame "ava" "tṝ" .locus .riverFord false
    strict river = false ∧ extended river t = true ∧
    strict {river with naming := true} = true ∧
    extended {river with naming := true} t = true ∧
    strict {river with topic := .other} = false ∧
    extended {river with topic := .other} t = false := by
  cases t <;> decide

end Panini.ReadingContrast
