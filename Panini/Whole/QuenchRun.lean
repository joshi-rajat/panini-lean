import Panini.Whole.SeriesShort
import Panini.Whole.DrinkGrade

/-!
# The finite verb and a following adverb in one phonological unit

Retain the two noun forms at pause, independently. The last two words
are connected, with the place or time interpretation of DrinkGrade.
The verb alone no longer appears in the data. We derive the joint output
from its actual pre-pause ending and use that same controller for the
two case tests. We do not concatenate the citation forms.
-/

namespace Panini.Whole.Quench
open Batch Grammar
open Sight (Side Sentence Scene)
open DrinkGrade (Cue)
open B063 (Count)

def request (x : Scene) (a : Side) (c : Cue) : DrinkGrade.Input :=
  ⟨Sight.predicate x a,c,true⟩

def cell (n : Count) : Personal.Agreement := ⟨.prathama,Sight.number n⟩

def sound (c : Cue) (n : Count) : List String :=
  (DrinkGrade.spans (DrinkGrade.contact (cell n))).map
    (DrinkGrade.display (DrinkGrade.front (cell n)) (DrinkGrade.tail c))

def Joined (x : Scene) (a : Side) (c : Cue) (v : String) :=
  x.action = .drink ∧ Certified.Tense.Present x.time ∧
    ∃ n, Nominal.Numbered (Sight.who x a).count n ∧ v ∈ sound c n

theorem gate (x : Scene) (a : Side) (c : Cue) :
    DrinkGrade.Gate (request x a c) ↔ x.action = .drink := by
  cases h : x.action <;> simp [DrinkGrade.Gate,request,Sight.predicate,h,Sight.Event.root]

theorem given (x : Scene) (a : Side) (c : Cue) (v : String) :
    v ∈ DrinkGrade.run (request x a c) ↔ Joined x a c v := by
  rw [DrinkGrade.sound_complete,DrinkGrade.Surface,gate,Joined]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨f,⟨p,k⟩,h,z,hz,rfl⟩
    obtain ⟨rfl,b⟩ := h
    refine ⟨f.1,Sight.column k,?_,List.mem_map.mpr ⟨z,?_,?_⟩⟩
    · cases k <;> exact b
    · cases k <;> exact hz
    · cases k <;> rfl
  · rintro ⟨f,n,h,m⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
    refine ⟨⟨f,rfl,rfl⟩,cell n,⟨rfl,?_⟩,z,hz,rfl⟩
    cases n <;> exact h

def run (x : Scene) (a : Side) (c : Cue) : List Sentence :=
  if x.first.id = x.second.id then [] else
    (DrinkGrade.run (request x a c)).flatMap fun v =>
      (Sight.noun x a .first).flatMap fun i =>
        (Sight.noun x a .second).map fun j => (i,j,v)

def Means (x : Scene) (a : Side) (c : Cue) (w : Sentence) :=
  x.first.id ≠ x.second.id ∧ Joined x a c w.2.2 ∧
    Sight.Names x.first (Sight.role a .first) w.1 ∧
    Sight.Names x.second (Sight.role a .second) w.2.1

-- connects: Panini.Whole.DrinkGrade | Panini.Whole.SightRoles | exact | Both noun cases and the entire joined predicate depend on the very same agent.
theorem exact (x : Scene) (a : Side) (c : Cue) (w : Sentence) :
    w ∈ run x a c ↔ Means x a c w := by
  rcases w with ⟨i,j,v⟩
  by_cases h : x.first.id = x.second.id
  · simp [run,h,Means]
  · simp only [run,if_neg h,List.mem_flatMap,List.mem_map,Prod.mk.injEq,Sight.names,given,Means]
    exact ⟨fun ⟨_,b,_,f,_,g,rfl,rfl,rfl⟩ => ⟨h,b,f,g⟩,
      fun ⟨_,b,f,g⟩ => ⟨_,b,_,f,_,g,rfl,rfl,rfl⟩⟩

theorem progress (x : Scene) (a : Side) (c : Cue) :
    (∃ w, w ∈ run x a c) ↔ x.action = .drink ∧ Sight.Domain x := by
  rw [Sight.progress x a]
  simp only [exact,Sight.exact]
  constructor
  · rintro ⟨w,d,⟨e,t,n,b,_⟩,f,g⟩
    exact ⟨e,(w.1,w.2.1,Sight.finite x.action n),d,⟨t,n,b,rfl⟩,f,g⟩
  · rintro ⟨e,w,d,⟨t,n,b,_⟩,f,g⟩
    have k : sound c n ≠ [] := by cases c <;> cases n <;> decide +kernel
    obtain ⟨v,m⟩ := List.exists_mem_of_ne_nil _ k
    exact ⟨(w.1,w.2.1,v),d,⟨e,t,n,b,m⟩,f,g⟩

end Panini.Whole.Quench
