import Panini.Whole.Hire
import Panini.Whole.Ambiguity

/-!
# Simultaneous designation versus selecting a case

Compare two explicit projections of the joint designation for div.
The focus always carries both names in the same order. The experiment
asks which case the separate unexpressed relation would receive.
No assertion is made that the grammar must license both projections.
-/

namespace Panini.Whole.Joint
open Batch Designation Certified.Relations
open Certified.CaseAssignment (Role)
open Hire (Scene Best)
open B063 (Count)

inductive Side where
  | means | object
  deriving DecidableEq

def role : Side → Role
  | .means => .instrument
  | .object => .object

def bundle : List B015.Role := [.karana,.karman]

structure Play where
  data : Scene
  root : Lexeme

def view (side : Side) : Designator Play where
  event a := a.data.token
  participant a := a.data.focus
  proposes a r := Hire.means a.data && Hire.dice a.data a.root bundle && r == role side
  grants a r := a.root = .div ∧ Best a.data ∧ r = role side
  correct a r := by
    simp [Hire.means_iff,Hire.simultaneous,bundle,and_comm,and_assoc,and_left_comm]

def setup (a : Play) (e : Nouns.Entry) (k : Nat) : Input Play := ⟨a,[],e,k⟩

def Words (side : Side) (s : Bool) (a : Play) (e : Nouns.Entry) (k : Nat) :=
  (derive (view side) s).outputs (setup a e k)

-- coverage: 1.4.43 | result | Both projections presuppose the full simultaneous designation. Each checks only the corresponding unexpressed relation downstream.
theorem result (side : Side) (s : Bool) (a : Play) (e : Nouns.Entry) (k : Nat) (w : String) :
    w ∈ Words side s a e k ↔
      a.root = .div ∧ Best a.data ∧ ∃ n, Nominal.Numbered k n ∧
      (e,Arguments.row (role side),n) ∈ Unknown.identify w := by
  rw [Words,produces]
  constructor
  · rintro ⟨r,c,n,⟨root,b,rfl⟩,u,p,m⟩
    rw [(row_iff _ _).mp u,bare _ _ _ rfl] at m
    exact ⟨root,b,n,p,m⟩
  · rintro ⟨root,b,n,p,m⟩
    exact ⟨role side,_,n,⟨root,b,rfl⟩,(row_iff _ _).mpr (bare _ _ _ rfl).symm,p,m⟩

theorem succeeds (side : Side) (s : Bool) (a : Play) (e : Nouns.Entry) (k : Nat) :
    (derive (view side) s).run (setup a e k) ≠ [] ↔
      e.Available ∧ 0 < k ∧ a.root = .div ∧ Best a.data := by
  rw [total]
  simp [view,ready,setup,and_assoc]

-- connects: Panini.Certified.Relations | Panini.Whole.Ambiguity | no_intersection | A simultaneous bundle cannot be implemented by intersecting the two ordinary unexpressed surface languages.
theorem no_intersection (s t : Bool) (a : Play) (e : Nouns.Entry) (k : Nat) :
    ¬∃ w, w ∈ Words .means s a e k ∧ w ∈ Words .object t a e k := by
  rintro ⟨w,u,v⟩
  obtain ⟨_,_,_,_,i⟩ := (result _ _ _ _ _ _).mp u
  obtain ⟨_,_,_,_,o⟩ := (result _ _ _ _ _ _).mp v
  exact CaseSets.separates ⟨_,_,o⟩ ⟨_,_,i⟩

def trial : Play := ⟨(Hire.exampleInput 1 0).facts,.div⟩

theorem controls :
    Hire.dice trial.data .div [.karana] = false ∧
    Hire.dice trial.data .div [.karman] = false ∧ Hire.dice trial.data .div bundle = true ∧
    Words .means true trial (.ordinary "akṣa" .masc) 3 = ["akṣaiḥ"] ∧
    Words .object true trial (.ordinary "akṣa" .masc) 3 = ["akṣān"] := by decide +kernel

end Panini.Whole.Joint
