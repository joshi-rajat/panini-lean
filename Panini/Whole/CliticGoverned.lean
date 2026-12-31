import Panini.Whole.CliticReading
import Panini.Whole.Object

/-!
# From contextual case alternatives to a pronoun in its sentence

The case solver and the choice of context can have independent
sources of ambiguity. Every generated path retains the original
case. The output keeps pitch and spelling before external sandhi.
-/

namespace Panini.Whole.Clitic
open Batch Certified SentenceAccent
open B183 (Contour)
open Personal (Cell)
variable {I : Type}

structure Demand (I : Type) where
  facts : I
  context : Context
  who : B169.Person
  count : Nat
  pitches : Cell → Contour

def request (d : Demand I) (x : Cell) : Input :=
  ⟨⟨d.who,x.row,d.count⟩,d.context,d.pitches x⟩

def admits (t : Cases.Test I) (d : Demand I) (x : Cell) :=
  x.person = d.who ∧ Nominal.Numbered d.count x.number ∧
    t.allows (Cases.canonical d.facts x.number x.row)

def governed (t : Cases.Test I) (d : Demand I) :=
  (Personal.governed t .ordinary d.facts d.who d.count).flatMap fun z =>
    finish (request d z.1.1) z.1

def Consistent (t : Cases.Test I) (d : Demand I) (h : History) (o : Form) :=
  admits t d h.1.1 ∧ Allows (request d h.1.1) h o

-- connects: Panini.Whole.PersonalWords | Panini.Whole.CliticSentence | governed_iff | Preserve the exact case citation and the entire history through the short-form decision.
theorem governed_iff (t : Cases.Test I) (d : Demand I) (h : History) (o : Form) :
    (h,o) ∈ governed t d ↔ Consistent t d h o := by
  rw [governed,List.mem_flatMap]
  constructor
  · rintro ⟨⟨r,w⟩,p,g⟩
    obtain ⟨a,b,c,z,_⟩ := (Personal.governed_iff ..).mp p
    obtain ⟨e,u,j,k⟩ := (finish_iff _ _ _ _ z).mp g
    subst r
    exact ⟨⟨a,b,c⟩,⟨⟨a,rfl,b⟩,u⟩,z,j,k⟩
  · rintro ⟨⟨a,b,c⟩,⟨_,u⟩,z,j,k⟩
    exact ⟨(h.1,_),(Personal.governed_iff ..).mpr ⟨a,b,c,z,rfl⟩,
      (finish_iff _ _ _ _ z).mpr ⟨rfl,u,j,k⟩⟩

def contextual (t : Cases.Test I) : Pass (Demand I) History Form where
  accepts d := ∃ x, admits t d x ∧ Compatible x (d.pitches x)
  allows := Consistent t
  run := governed t
  checked := governed_iff t
  progress d := by
    constructor
    · rintro ⟨x,g,k⟩
      have v : Valid (request d x) x := ⟨⟨g.1,rfl,g.2.1⟩,k⟩
      obtain ⟨b,o,j⟩ := extend _ _ v
      exact ⟨_,o,g,(certified ..).mp j⟩
    · rintro ⟨h,o,g,⟨_,u⟩,_⟩
      exact ⟨_,g,u⟩

def Reaches (t : Cases.Test I) (d : Demand I) (x : Cell) (w : String) :=
  ∃ z b ts, (((x,z),b),w,ts) ∈ governed t d

theorem realization (t : Cases.Test I) (d : Demand I) (x : Cell) (w : String) :
    Reaches t d x w ↔
    admits t d x ∧ Compatible x (d.pitches x) ∧ Read d.context (source x) w := by
  rw [at_cell]
  constructor
  · rintro ⟨z,b,ts,g⟩
    obtain ⟨j,⟨_,u⟩,_,k,e⟩ := (governed_iff ..).mp g
    exact ⟨j,u,b,(active ..).mp ((reading ..).mp k),by cases b <;> exact congrArg Prod.fst e⟩
  · rintro ⟨j,u,b,k,rfl⟩
    exact ⟨Personal.history .ordinary x,b,(candidate x (d.pitches x) b).2,(governed_iff ..).mpr
      ⟨j,⟨⟨j.1,rfl,j.2.1⟩,u⟩,(Personal.replay ..).mpr rfl,
      (reading ..).mpr ((active ..).mpr k),by cases b <;> rfl⟩⟩

end Panini.Whole.Clitic
