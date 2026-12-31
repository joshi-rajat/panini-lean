import Panini.Certified.Repetition
import Panini.Whole.Pass

/-!
# Whole-form repetition

Choose the realization before copying. Record the entire pair,
the designation on the second occurrence and its new contour.
Inputs can offer more than one realization. The two copies
cannot select independently from that list.
-/

namespace Panini.Whole.Echo
open Certified Repetition
open Batch.B183 (Contour nighata)

structure Source where
  number : Nat
  first : Form
  variants : List Form := []

structure Pair where
  copies : Result
  occurrences : List Occurrence
  lower : Contour
  deriving DecidableEq

def pair (f : Form) : Pair :=
  ⟨repeatForm f,[⟨f,false⟩,⟨f,true⟩],nighata f.tones⟩

def scope (s : Source) := 2 ≤ s.number ∧ s.number ≤ 15

def valid (s : Source) (f : Form) (p : Pair) :=
  whole ⟨⟨8,1,s.number⟩,s.first,s.variants,p.copies⟩ &&
    mark ⟨.whole,p.copies.copies,p.occurrences⟩ &&
    p.occurrences.head? == some ⟨f,false⟩ &&
    p.occurrences[1]?.any (fun x => secondTone ⟨x,p.lower⟩)

def Copies (s : Source) (f : Form) (p : Pair) :=
  scope s ∧ f ∈ s.first :: s.variants ∧ Repeated p.copies f ∧
    p.occurrences = [⟨f,false⟩,⟨f,true⟩] ∧ LowTrack f.tones p.lower

theorem accepted (s : Source) (f : Form) (p : Pair) :
    valid s f p = true ↔ Copies s f p := by
  simp only [valid,Bool.and_eq_true,exactWhole.iff_spec,exactMark.iff_spec,
    WholeSpec,MarkSpec,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨_,_,a,b⟩,x,v,r⟩,_,y,k,l⟩,e⟩,m⟩
    change p.copies.copies = [y,y] at k
    change p.occurrences = _ at l
    simp [l] at e
    subst y
    have j := (repeat_iff ..).mpr r
    have z : x = f := by simpa [j,repeatForm] using k
    subst x
    have h : secondTone ⟨⟨f,true⟩,p.lower⟩ = true := by simpa [l] using m
    exact ⟨⟨a,Nat.le_of_lt_succ b⟩,v,r,l,((exactSecondTone.iff_spec ..).mp h).2⟩
  · rintro ⟨⟨a,b⟩,v,r,l,h⟩
    have j := (repeat_iff ..).mpr r
    have m := (exactSecondTone.iff_spec ⟨⟨f,true⟩,p.lower⟩).mpr ⟨rfl,h⟩
    refine ⟨⟨⟨⟨⟨trivial,trivial,a,Nat.lt_succ_of_le b⟩,f,v,r⟩,trivial,f,?_,l⟩,?_⟩,?_⟩
    · change p.copies.copies = _
      rw [j]
      rfl
    · simp [l]
    · simpa [l] using m

theorem presentation (s : Source) (f : Form) (p : Pair) :
    Copies s f p ↔ scope s ∧ f ∈ s.first :: s.variants ∧ p = pair f := by
  cases p
  simp [Copies,← repeat_iff,← low_track,pair]

def generate (s : Source) :=
  ((s.first :: s.variants).map (fun f => (f,pair f))).filter fun x => valid s x.1 x.2

theorem membership (s : Source) (f : Form) (p : Pair) :
    (f,p) ∈ generate s ↔ Copies s f p := by
  rw [generate,List.mem_filter,accepted]
  exact and_iff_right_of_imp fun k =>
    List.mem_map.mpr ⟨f,((presentation ..).mp k).2.1,
      Prod.ext rfl ((presentation ..).mp k).2.2.symm⟩

def grammar : Pass Source Form Pair where
  accepts := scope
  allows := Copies
  run := generate
  checked := membership
  progress s :=
    ⟨fun a => ⟨s.first,pair s.first,(presentation ..).mpr ⟨a,List.mem_cons_self,rfl⟩⟩,
     fun ⟨_,_,a,_⟩ => a⟩

end Panini.Whole.Echo
