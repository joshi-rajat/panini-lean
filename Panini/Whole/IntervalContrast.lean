import Panini.Whole.IntervalWords
import Panini.Whole.Contrast

/-!
# A complete extent versus an interval between role occurrences

Compare two interpretations of one measure noun at a fixed cardinality.
Both observations may have several spellings. The occurrence evidence
for the extent and the endpoint evidence for the interval are supplied
independently, on the same axis.
-/

namespace Panini.Whole.Between
open Batch Designation Nouns
open Certified.CaseAssignment (Role)
open B063 (Case Count)
variable {I J : Type} (d : Designator I) (e : Designator J)

def Middle (s : Bool) (x : Scene I J) (a b : Role) (c : Case) (w : String) :=
  ∃ l n r v z, Realized d e s x a b l (c,n) r v w z

theorem middle (s : Bool) (x : Scene I J) (a b : Role) (c : Case) (w : String) :
    Middle d e s x a b c w ↔ Well x ∧ Pairs d e x a b ∧ (c = .loc ∨ c = .abl) ∧
      ∃ n, Nominal.Numbered x.count n ∧ (x.noun,c,n) ∈ Unknown.identify w := by
  constructor
  · rintro ⟨l,n,r,v,z,h⟩
    obtain ⟨f,p,_,⟨j,m⟩,k,_⟩ := (inverse ..).mp h
    exact ⟨f,p,k,n,j,(Unknown.identify_iff ..).mpr m⟩
  · rintro ⟨f,p,h,n,j,m⟩
    obtain ⟨l,v,k⟩ := side_exists d s x.left a f.1 p.1
    obtain ⟨r,z,u⟩ := side_exists e s x.right b f.2.1 p.2.1
    exact ⟨l,n,r,v,z,(inverse ..).mpr
      ⟨f,p,k,⟨j,(Unknown.identify_iff ..).mp m⟩,h,u⟩⟩

def extent (s : Bool) (x : Scene I J) (t : Measure.Record) (w : String) :=
  x.axis = t.axis ∧ w ∈ (grammar Measure.fast.plan s).outputs ⟨t,x.noun,x.count⟩

theorem extent_iff (s : Bool) (x : Scene I J) (t : Measure.Record) (w : String) :
    extent s x t w ↔ x.axis = t.axis ∧ Measure.Full t ∧
      ∃ n, Nominal.Numbered x.count n ∧
        ((Measure.Met t ∧ (x.noun,Case.instr,n) ∈ Unknown.identify w) ∨
          (¬Measure.Met t ∧ (x.noun,Case.acc,n) ∈ Unknown.identify w)) := by
  simp only [extent,Measure.compare,Unknown.identify_iff]
  exact and_congr_right' ⟨fun ⟨n,p,h,q⟩ => ⟨h,n,p,q⟩,fun ⟨h,n,p,q⟩ => ⟨n,p,h,q⟩⟩

theorem key (f : Contrast.Kind) (n : Count) (c : Case) (h : c = .loc ∨ c = .abl) :
    (Contrast.key f n c = Contrast.key f n .instr ↔ n = .du ∧ c = .abl) ∧
    Contrast.key f n c ≠ Contrast.key f n .acc := by
  rcases h with rfl|rfl <;> cases n <;> cases f
  all_goals first | decide | rename_i g; cases g <;> decide

-- connects: Panini.Whole.ExtentWords | Panini.Whole.Contrast | same_word | At a fixed entry and count the interval has a word in common with complete extent precisely at an attained result and the dual ablative.
theorem same_word (s t : Bool) (x : Scene I J) (y : Measure.Record) (a b : Role) (c : Case) :
    (∃ w, Middle d e s x a b c w ∧ extent t x y w) ↔
      Well x ∧ Pairs d e x a b ∧ x.axis = y.axis ∧ Measure.Full y ∧
        Measure.Met y ∧ x.count = 2 ∧ c = .abl := by
  simp only [middle,extent_iff]
  constructor
  · rintro ⟨w,⟨f,p,h,n,k,m⟩,j,g,r,l,u⟩
    obtain rfl := Construction.number_unique k l
    obtain ⟨ha,hb⟩ := key (Contrast.kind x.noun) n c h
    rcases u with ⟨v,q⟩|⟨_,q⟩
    · obtain ⟨rfl,rfl⟩ := ha.mp ((Contrast.analyze _ _ f.2.2.1 c .instr).mp ⟨w,m,q⟩)
      exact ⟨f,p,j,g,v,k,rfl⟩
    · exact (hb ((Contrast.analyze _ _ f.2.2.1 c .acc).mp ⟨w,m,q⟩)).elim
  · rintro ⟨f,p,j,g,v,k,rfl⟩
    obtain ⟨w,m,q⟩ := (Contrast.analyze _ .du f.2.2.1 .abl .instr).mpr rfl
    exact ⟨w,⟨f,p,.inr rfl,.du,k,m⟩,j,g,.du,k,.inl ⟨v,q⟩⟩

end Panini.Whole.Between
