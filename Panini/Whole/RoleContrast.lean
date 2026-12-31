import Panini.Whole.Contrast
import Panini.Whole.Designation

/-!
# Distinguishing two roles in a fixed context

Compare observations after expression elsewhere, case, attachment, stem
alternation and pause. The histories keep the original role even when
two such histories have the same final word.
-/

namespace Panini.Whole.Designation
open Batch Contrast
open Certified.CaseAssignment (Role Argument pending exactScope)
open B063 (Case Count)

def row (a : Argument) := if pending a then Arguments.row a.target.role else .nom

theorem row_iff (a : Argument) (c : Case) : CaseFor a c ↔ c = row a := by
  unfold row
  split
  · rename_i h
    simp [CaseFor,(exactScope.iff_spec _).mp h]
  · rename_i h
    simp [CaseFor,mt (exactScope.iff_spec _).mpr h]

variable {I : Type} (d : Designator I)

def Gives (s : Bool) (x : Input I) (r : Role) (w : String) :=
  ∃ y t, ((r,y,t),w) ∈ (derive d s).run x

theorem gives (s : Bool) (x : Input I) (r : Role) (n : Count) (hn : Nominal.Numbered x.count n)
    (w : String) : Gives d s x r w ↔
      d.grants x.facts r ∧ (x.entry,row (arg d x r),n) ∈ Unknown.identify w := by
  constructor
  · rintro ⟨y,⟨⟨c,m⟩,z,h⟩,k⟩
    obtain ⟨u,v,a,b⟩ := (inverse d s x r c m w).mp ⟨y,z,h,k⟩
    obtain rfl := Construction.number_unique a hn
    rw [(row_iff _ _).mp v] at b
    exact ⟨u,b⟩
  · rintro ⟨u,b⟩
    obtain ⟨y,z,h,k⟩ := (inverse d s x r _ _ _).mpr ⟨u,(row_iff _ _).mpr rfl,hn,b⟩
    exact ⟨y,_,k⟩

def Shares (s t : Bool) (x : Input I) (r u : Role) :=
  ∃ w, Gives d s x r w ∧ Gives d t x u w

-- connects: Panini.Whole.Contrast | Panini.Whole.Designation | shares_iff | The criterion checks both grants and the cases at the actual marked slots before looking up the syncretism class.
theorem shares_iff (s t : Bool) (x : Input I) (r u : Role) (n : Count)
    (he : x.entry.Available) (hn : Nominal.Numbered x.count n) :
    Shares d s t x r u ↔ d.grants x.facts r ∧ d.grants x.facts u ∧
      key (kind x.entry) n (row (arg d x r)) = key (kind x.entry) n (row (arg d x u)) := by
  simp only [Shares,gives d _ x _ n hn,← analyze _ _ he]
  constructor
  · rintro ⟨w,⟨a,b⟩,c,f⟩
    exact ⟨a,c,w,b,f⟩
  · rintro ⟨a,c,w,b,f⟩
    exact ⟨w,⟨a,b⟩,c,f⟩

theorem bare (x : Input I) (r : Role) (h : x.marks = []) :
    row (arg d x r) = Arguments.row r := by simp [row,arg,h,pending]

end Panini.Whole.Designation
