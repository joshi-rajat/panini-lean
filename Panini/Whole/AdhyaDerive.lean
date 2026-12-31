import Panini.Whole.AdhyaWitness

/-!
# The repeated accusative and its governing command

Both boundaries see the already selected form of their right
neighbor. Keep all choices of series and nasal realization.
-/

namespace Panini.Whole.Adhya
open Batch Certified
open Nitya (Level)

structure Trace where
  degree : Level
  copies : Echo.Pair
  verb : Naya.Trace
  command : String
  left : String
  right : String
  deriving DecidableEq

def phrase (q : Quality) (l : Level) (u v w : String) :=
  let b := base q l
  b ++ u ++ (b ++ v) ++ w

def scan (s : String) := (edge s).toList.flatMap endList

def follow (x : Input) (l : Level) (t : Naya.Trace) (w : String) : List Trace :=
  (scan (String.join (merged (base x.quality l)))).flatMap fun u =>
    (scan w).map fun v => ⟨l,echo x l,t,w,u,v⟩

def pathsFor (a : Bool) (x : Input) :=
  (options a x).flatMap fun l =>
    (Naya.run x.command).flatMap fun (t,w) => follow x l t w

def spell (x : Input) (t : Trace) := phrase x.quality t.degree t.left t.right t.command

def run (a : Bool) (x : Input) := (pathsFor a x).map fun t => (t,spell x t)

def Analysis (x : Input) (t : Trace) :=
  Witness x t.degree t.copies ∧ Naya.Evidence x.command t.verb t.command ∧
    Final (openNoun x.quality) t.left ∧ Final (openVerb x.command.pre) t.right

theorem atNoun (q : Quality) (l : Level) :
    scan (String.join (merged (base q l))) = table (openNoun q) := by
  simp [scan,first,(endings (openNoun q) "").1]

theorem atCommand (b : Naya.Pre) (p : B018.Pada) :
    scan (Naya.output b p) = table (openVerb b) := by
  simp [scan,second,(endings (openVerb b) "").1]

theorem traced (a : Bool) (x : Input) (t : Trace) :
    t ∈ pathsFor a x ↔ Analysis x t := by
  obtain ⟨l,e,v,w,u,z⟩ := t
  simp only [pathsFor,follow,List.mem_flatMap,List.mem_map,Prod.exists,Trace.mk.injEq,
    options_iff,Naya.exact,atNoun,Analysis,witness]
  constructor
  · rintro ⟨_,h,_,_,k,_,i,_,j,rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨_,_,_,rfl⟩ := (Naya.evidence ..).mp k
    rw [atCommand] at j
    exact ⟨⟨h,rfl⟩,k,(endings ..).2.mp i,(endings ..).2.mp j⟩
  · rintro ⟨⟨h,rfl⟩,k,i,j⟩
    obtain ⟨_,_,_,rfl⟩ := (Naya.evidence ..).mp k
    refine ⟨_,h,_,_,k,_,(endings ..).2.mpr i,_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rw [atCommand]
    exact (endings ..).2.mpr j

def Derives (x : Input) (t : Trace) (w : String) :=
  Analysis x t ∧ w = phrase x.quality t.degree t.left t.right t.command

-- connects: Panini.Whole.AdhyaWitness | Panini.Whole.NayaGrammar | exact | Realize each shared degree on both object copies and condition both junctions on the selected command and quality.
theorem exact (a : Bool) (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run a x ↔ Derives x t w := by
  simp only [run,List.mem_map,traced,Derives,spell,Prod.mk.injEq]
  exact ⟨by rintro ⟨_,h,rfl,rfl⟩; exact ⟨h,rfl⟩,fun ⟨h,e⟩ => ⟨t,h,rfl,e.symm⟩⟩

end Panini.Whole.Adhya
