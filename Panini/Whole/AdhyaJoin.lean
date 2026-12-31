import Panini.Whole.AdhyaCopy
import Panini.Certified.VowelJunctions

/-!
# One vowel shared by the case ending and the stem

The merged vowel belongs to both constituents. It appears once
in speech. A query by ṣatva or tuk at the ordinary visibility
setting can still see the two original vowels.
-/

namespace Panini.Whole.Adhya
open Batch Certified VowelJunctions
open Nitya (Level)

def fusion (b : String) : Fusion :=
  ⟨⟨6,1,107⟩,⟨[b],"a","a",["m"]⟩,"a",true⟩

def merged (b : String) := [b,"a","m"]

def sharing (b : String) : Sharing :=
  ⟨fusion b,.constituent,[b,"a"],["a","m"],merged b⟩

def prior (b : String) := [b,"a","a","m"]

def Checked (b : String) :=
  Wins [Sandhi.basic .a] ∧ Sandhi.Homogeneous (meet [Sandhi.aa]) ∧
  Single ⟨fusion b,merged b⟩ ∧ Shared (sharing b) ∧
  Asiddha ⟨fusion b,.ordinary,.satva,prior b⟩ ∧
  Asiddha ⟨fusion b,.ordinary,.tuk,prior b⟩

theorem certified (b : String) : Checked b := by
  refine ⟨(conflict _).1.mpr rfl,(long _).mpr rfl,
    (exactJoint.iff_spec _).mp ?_,(exactShare.iff_spec _).mp ?_,
    (exactInvisible.iff_spec _).mp ?_,(exactInvisible.iff_spec _).mp ?_⟩
  all_goals simp [mergeBoth,share,inspect,fusion,sharing,merged,prior,appliesToSpan] <;>
    first | rfl | exact ⟨rfl,rfl⟩

theorem surface (q : Quality) (l : Level) :
    (tail q l).base ++ (tail q l).text = String.join (merged (base q l)) ∧
    String.join (merged (base q l)) = form q l ++ "m" := by
  cases q <;> cases l <;> exact ⟨rfl,rfl⟩

def nominalDegree (d : B112.Degree) : PrefixMeanings.Degree :=
  {Nitya.long d .quality with features := []}

theorem contrast (d : B112.Degree) (h : Nitya.gha d = true) :
    PrefixMeanings.longSpec (Nitya.long d .action) ∧
    ¬ PrefixMeanings.longSpec (nominalDegree d) ∧ Nitya.Survives d := by
  refine ⟨(PrefixMeanings.exactLong.iff_spec _).mp
    ((Nitya.issues d).mpr ((Nitya.pair d).mp h)),?_,Nitya.survives h⟩
  rw [← PrefixMeanings.exactLong.iff_spec]
  cases d <;> decide

end Panini.Whole.Adhya
