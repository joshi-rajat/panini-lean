import Panini.Whole.VerseCount

/-!
# Resolve one proposed metrical site

The accompanying contour belongs to the two original words,
before coalescence. The spelling used for scansion is later.
-/

namespace Panini.Whole.Verse
open Batch Certified Repetition

def source (s : Site) : Echo.Source := ⟨6,slot s,[]⟩

def duplicated (s : Site) := Echo.pair (slot s)

def checked (s : Site) :=
  decide (s.pitch.length = B132.nuclei (key s.particle)) &&
  Echo.valid (source s) (slot s) (duplicated s) &&
  (!s.connected || test s.particle)

def Check (s : Site) (p : Echo.Pair) :=
  WellFormed s ∧ Echo.Copies (source s) (slot s) p ∧
    (s.connected = true → Boundary s.particle)

theorem check (s : Site) :
    checked s = true ↔ WellFormed s := by
  have k : Echo.Copies (source s) (slot s) (duplicated s) :=
    (Echo.presentation ..).mpr ⟨by simp [Echo.scope,source],List.mem_cons_self,rfl⟩
  simp [checked,Echo.accepted,k,(correct _).mpr (ready s.particle),WellFormed]

theorem exact_pair (s : Site) (p : Echo.Pair) :
    Check s p ↔ WellFormed s ∧ p = duplicated s := by
  rw [Check,Echo.presentation]
  constructor
  · exact fun ⟨a,⟨_,_,e⟩,_⟩ => ⟨a,e⟩
  · exact fun ⟨a,e⟩ => ⟨a,⟨by simp [Echo.scope,source],List.mem_cons_self,e⟩,
      fun _ => ready _⟩

def applyAt (x : Line) :=
  checked x.focus && offer metreTest onceDoubled ⟨recite x,(duplicated x.focus).copies⟩

def Admitted (x : Line) := WellFormed x.focus ∧ Fits x

theorem permitted (x : Line) : applyAt x = true ↔ Admitted x := by
  have j : Repeated (duplicated x.focus).copies (slot x.focus) := (repeat_iff ..).mp rfl
  rw [applyAt,Bool.and_eq_true,check,fill,and_iff_left j]
  rfl

def output (x : Line) := x.left ++ expanded x.focus ++ x.right

def Reading (x : Line) (p : Echo.Pair) (o : List String) :=
  Check x.focus p ∧ FillSpec ⟨recite x,p.copies⟩ ∧ o = output x

theorem reading (x : Line) (p : Echo.Pair) (o : List String) :
    Reading x p o ↔ Admitted x ∧ p = duplicated x.focus ∧ o = output x := by
  rw [Reading,exact_pair,← exactFill.iff_spec,fill]
  constructor
  · exact fun ⟨⟨a,v⟩,⟨b,_⟩,e⟩ => ⟨⟨a,b⟩,v,e⟩
  · rintro ⟨⟨a,b⟩,rfl,e⟩
    exact ⟨⟨a,rfl⟩,⟨b,(repeat_iff ..).mp rfl⟩,e⟩

def run (x : Line) := if applyAt x then [(duplicated x.focus,output x)] else []

def singleSite : Pass Line Echo.Pair (List String) where
  accepts := Admitted
  allows := Reading
  run := run
  checked x p o := by
    rw [reading,run]
    by_cases a : Admitted x <;> simp [← permitted] at a ⊢ <;> simp [a]
  progress x := by simp only [reading]; simp

theorem scansion (x : Line) (o : List String) :
    o ∈ singleSite.outputs x ↔ WellFormed x.focus ∧ x.metre = .rc ∧
      o = output x ∧ syllables o = x.target := by
  rw [Pass.realizes]
  simp only [singleSite,reading,Admitted,Fits,after,output]
  constructor
  · rintro ⟨_,⟨e,b,c⟩,_,rfl⟩
    exact ⟨e,b,rfl,c⟩
  · rintro ⟨e,b,rfl,c⟩
    exact ⟨_,⟨e,b,c⟩,rfl,rfl⟩

end Panini.Whole.Verse
