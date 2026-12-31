import Panini.Certified.Comparisons
import Panini.Certified.PronounScope
import Panini.Certified.PrefixMeanings

/-!
# Finite degree and the gha route on quality words

The input gives the comparison frame and the two ranks. A
separate step selects among the general degree rules before
attaching anything to a repeated expression. Ordinary register.
-/

namespace Panini.Whole.Nitya
open Batch Certified
open Comparisons (Frame)
open B112 (Degree)

structure Scale where
  rank : Nat
  standard : Nat
  frame : Frame
  deriving DecidableEq

def Scale.site (s : Scale) (verb : Bool) : Comparisons.Comparison :=
  ⟨if verb then .finite else .quality,s.rank,s.standard,s.frame,.ordinary⟩

def selected (f : Frame) : Degree := if f = .unmarked then .tamap else .tarap

def affix : Degree → Labels.Affix
  | .tarap => .tarap
  | .tamap => .tamap
  | _ => .other

def gha (d : Degree) := PronounScope.tagged .gha (affix d)

def licenses (s : Scale) (verb : Bool) (d : Degree) :=
  let q : Comparisons.Query _ _ := ⟨s.site verb,d⟩
  (Comparisons.test (Comparisons.highest verb) q ||
   Comparisons.test Comparisons.compareWith q) &&
   Comparisons.test Comparisons.ordinaryDegree q

theorem filter (s : Scale) (verb : Bool) (d : Degree) :
    licenses s verb d = true ↔ Comparisons.generalDegree ⟨s.site verb,d⟩ := by
  unfold licenses
  simp only [Bool.and_eq_true,Bool.or_eq_true,Comparisons.exactQualityFilter.iff_spec]
  refine and_iff_right_of_imp ?_
  cases verb
  · rw [Comparisons.exactNominalHighest.iff_spec,Comparisons.exactComparative.iff_spec]
    simp [Comparisons.generalDegree,Comparisons.highestNominal,Comparisons.comparative,
      Comparisons.feasible,Comparisons.nominal,Scale.site]
    intro h g
    exact g.imp (fun u => ⟨h,u⟩) (fun u => ⟨h,u⟩)
  · rw [Comparisons.exactFiniteHighest.iff_spec,Comparisons.exactComparative.iff_spec]
    simp [Comparisons.generalDegree,Comparisons.comparative,Comparisons.feasible,Scale.site]
    intro h g
    exact g.imp (fun u => ⟨h,u⟩) (fun u => ⟨h,u⟩)

theorem pair (d : Degree) : gha d = true ↔ d = .tarap ∨ d = .tamap := by
  rw [gha,PronounScope.exactGha.iff_spec]
  cases d <;> simp [PronounScope.ghaPair,affix]

theorem route (s : Scale) (verb : Bool) (d : Degree) :
    (licenses s verb d && gha d) = true ↔ s.standard < s.rank ∧ d = selected s.frame := by
  rw [Bool.and_eq_true,filter,pair]
  obtain ⟨r,t,g⟩ := s
  cases g <;> cases d <;> cases verb <;>
    simp [Comparisons.generalDegree,Comparisons.feasible,Comparisons.nominal,
      Comparisons.higher,Comparisons.narrower,Scale.site,selected]

end Panini.Whole.Nitya
