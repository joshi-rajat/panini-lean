import Panini.Whole.CommandSamples
import Panini.Whole.TimeReader

/-!
# Regenerating a time expression

The witness list has the smallest representative period count and
the exact occurrence count. Its participant, action and clock readings
are example values. They are not reconstructed from the spelling.
-/

namespace Panini.Whole.Repetition
open Batch B115

def sampleLink : Link := ⟨9,7,9,true,true,[]⟩

def clock (n : Nat) := (List.range n).map fun i => Event.mk 1 "study" (2*i)

def sample (s : String) (u : Key) : Phrase :=
  ⟨sampleLink,s,Oblation.exampleCount u.periods,u.times,.frequency,clock u.times.value,3⟩

theorem prepared (s : String) (u : Key) : Ready (sample s u) := by
  constructor
  · rw [← supported_iff]
    rcases u with ⟨r,n,m⟩
    cases m <;> rfl
  · simp [Free,Certified.CaseAssignment.Unexpressed,argument,sample,sampleLink]

-- connects: Panini.Whole.TimeReader | Panini.Whole.CommandSamples | witness | Every positive reading of a time expression has a complete generating event list.
theorem witness (w stem : String) (u : Key) (s broad : Bool) :
    (stem,u) ∈ reader.parse w ↔ w ∈ generate s broad u.relation (sample stem u) := by
  rw [roundtrip,and_iff_right (prepared ..)]
  rcases u with ⟨r,n,v⟩
  constructor
  · exact fun h => ⟨n,Oblation.counted n,h⟩
  · rintro ⟨m,p,h⟩
    obtain rfl := Construction.number_unique (Oblation.counted n) p
    exact h

def twice := sample "māsa" ⟨true,.du,.two⟩

theorem controls :
    generate false false true twice = ["māsayordviḥ"] ∧
    generate true true false twice = ["māsayordviḥ"] ∧
    generate false false true {twice with events := clock 3} = [] ∧
    generate false false true {twice with events := [⟨1,"study",2⟩,⟨2,"study",3⟩]} = [] ∧
    generate false false true {twice with events := [⟨1,"study",2⟩,⟨1,"sing",3⟩]} = [] ∧
    generate false false true {twice with link := {sampleLink with counted := 8}} = [] ∧
    generate false false true {twice with link := {sampleLink with spoken := false}} = [] ∧
    generate false false true {twice with periods := 0} = [] ∧
    generate false false true {twice with scope := .nominalActions} = [] := by
  repeat' first | exact rfl | constructor

def manyTimes (window : Nat) : Request := ⟨.bahu,5,clock 5,.frequency,window⟩

theorem clocks :
    edits (manyTimes 7) = [.append .krtvasuc] ∧
    edits (manyTimes 8) = [.append .krtvasuc,.append .dha] ∧
    edits ⟨.eka,1,clock 1,.frequency,0⟩ = [.sakrtSuc] ∧
    edits ⟨.otherSankhya,2,clock 2,.frequency,0⟩ = [.append .krtvasuc] ∧
    edits ⟨.dvi,2,clock 2,.frequency,0⟩ = [.append .suc] := by
  repeat' first | exact rfl | constructor

end Panini.Whole.Repetition
