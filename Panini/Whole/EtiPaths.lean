import Panini.Whole.RuFinish
import Panini.Whole.EtiJunction
import Panini.Whole.Pass

/-!
# Complete paths for the prefixed present

The relational account leaves both the stem edit and the joint span
open. The executable procedure emits their values with the word.
Inputs are analyzed uses, including the event time and prior grounds.
-/

namespace Panini.Whole.Eti
open Batch Certified Sandhi

structure History where
  grade : List Char
  span : List Letter
  deriving DecidableEq

def path : History := ⟨graded,[basic .ai]⟩

def Selected (x : Request) (b : Left) :=
  Eligible x ∧ Short b.word ∧ x.prior.occurrence ∈ b.targets

def Permits (x : Request) (b : Left) (r : History) (w : String) :=
  Eligible x ∧
  Particles.upasargaSpec (particle x.prior.occurrence b [.nipata,.upasarga]) ∧
  Particles.combinedSpec (particle x.prior.occurrence b names) ∧
  Person.defaultPlacement place ∧ b.word.toList.getLast? = some 'a' ∧
  Forms b.word r.grade ∧
  Route x.prior.occurrence b true r.span ∧
  w = b.front ++ Ru.spell (r.span.filterMap fun y =>
    match y with | .ordinary u => some u | _ => none) ++ reading.text

theorem split (x : Request) (b : Left) (r : History) (w : String) :
    Permits x b r w ↔ Selected x b ∧ r = path ∧ w = output b := by
  have k := (labels x.prior.occurrence b).symm.trans (qualifies ..)
  constructor
  · rintro ⟨f,l,m,p,s,g,v,rfl⟩
    obtain ⟨u,h⟩ := k.mp ⟨l,m,p,s⟩
    obtain ⟨a,y⟩ := r
    have d : a = ['e'] := (grade ..).mp g
    have e : y = [basic .ai] := (unique _ _ h ..).mp v
    subst a y
    exact ⟨⟨f,u,h⟩,rfl,by rw [String.append_assoc]; rfl⟩
  · rintro ⟨⟨f,u,h⟩,rfl,rfl⟩
    obtain ⟨l,m,p,s⟩ := k.mpr ⟨u,h⟩
    exact ⟨f,l,m,p,s,(form _).2.1,(unique _ _ h ..).mpr rfl,by rw [String.append_assoc]; rfl⟩

def grammar (b : Left) : Pass Request History String where
  accepts x := Selected x b
  allows x := Permits x b
  run x := (run x b).map (path,·)
  checked x r w := by
    simp [split,exact,Licenses,Selected,and_assoc,and_comm,and_left_comm,eq_comm]
  progress x := by simp only [split]; simp

theorem output_list (x : Request) (b : Left) :
    (grammar b).outputs x = run x b := by
  simp [Pass.outputs,grammar,Function.comp_def]

theorem generates (x : Request) (b : Left) (h : Selected x b) :
    run x b = [output b] := by
  have j := (eligible x).mpr h.1
  have k := (qualifies ..).mpr h.2
  rw [run,j,k,if_pos (by rfl),(form _).1]
  change B127.realize b.front (.upasarga .short) .eti "ti" ++ [] = _
  simp [B127.realize,B127.alternatives,B127.Junction.surface,output,String.join,String.append_assoc]

end Panini.Whole.Eti
