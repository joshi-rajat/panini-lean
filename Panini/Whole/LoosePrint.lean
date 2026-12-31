import Panini.Whole.LooseAnswer

/-!
# Reduce surface comparison to parts and choices

The grammar still checks the original rules. This smaller description
will let us replace a doubled ktvā by two separate gerunds, even
though that operation changes the number of blocks.
-/

namespace Panini.Whole.Loose
open Bhuj
open Group (Part part)

def many (p : Part) := decide (p.extra ≠ 0)

def nextPart : List Part → Next
  | [] => .verb
  | p :: _ => onset p.act

def usable : List Part → List Choice → Prop
  | [],[] => True
  | p :: ps,c :: cs => c ∈ menus (many p) ∧ usable ps cs
  | _,_ => False

def write : List Part → List Choice → String
  | [],_ => "vrajati"
  | _ :: _,[] => ""
  | p :: ps,c :: cs => chunk p.act (many p) (nextPart ps) c ++ write ps cs

theorem frequent_iff (b : Block) : many (part b) = frequent b := by
  cases h : b.tail <;> simp [h,many,part,frequent]

theorem predictPart (bs : List Block) :
    nextPart (bs.map part) = next bs := by cases bs <;> rfl

theorem reduce {x : Main} {bs : List Block} (k : Accepts x bs) (cs : List Choice) :
    (Authorized x bs cs ↔ usable (bs.map part) cs) ∧
    render bs cs = write (bs.map part) cs := by
  induction bs generalizing cs with
  | nil =>
    cases cs with
    | nil => exact ⟨iff_of_true k.1 trivial,rfl⟩
    | cons => exact ⟨Iff.rfl,rfl⟩
  | cons b bs ih =>
    cases cs with
    | nil => exact ⟨Iff.rfl,rfl⟩
    | cons c cs =>
      have i := ih ⟨k.1,fun z m => k.2 z (.tail _ m)⟩ cs
      rw [List.map_cons,Authorized,usable,render,write,i.1,i.2,predictPart,frequent_iff]
      exact ⟨and_iff_right (k.2 _ (.head _)),rfl⟩

theorem recognized (w : String) (ps : List Part) (cs : List Choice) :
    Letters w ps cs ↔ usable ps cs ∧ w = write ps cs := by
  have h := reduce (realizing ps).2 cs
  rw [(realizing ps).1] at h
  rw [← timed_iff,reader,Bhuj.exact,normal,h.1,h.2]

end Panini.Whole.Loose
