import Panini.Whole.CookInverse
import Panini.Whole.MealInverse

/-!
# Reading an unlabelled joined expression

The input to the inverse is just a string. No voice, number, predicate
or construction is passed to the reader. A single indexing proof covers
the three supported families. The prefix test is proved only for these
fixed vocabularies and orders.
-/

namespace Panini.Whole.Phrases
open Batch Grammar
open B063 (Count)

inductive Reading where
  | simple (r : Clause.Reading)
  | caused (r : Cooking.Reading)
  | place (r : Meal.Reading)
  deriving DecidableEq

def spell : Reading → List String
  | .simple r => Clause.spellings r
  | .caused r => Cooking.reference r
  | .place r => Meal.spell r

def all := Clause.all.map Reading.simple ++ Cooking.all.map Reading.caused ++
  Meal.all.map Reading.place

theorem listed (r : Reading) : r ∈ all := by
  cases r with
  | simple x => exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (Clause.enumerated x)))
  | caused x => exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (Cooking.listed x)))
  | place x => exact List.mem_append_right _ (List.mem_map_of_mem (Meal.listed x))

def simple := Clause.all.flatMap Clause.spellings
def caused := Cooking.all.flatMap Cooking.reference
def place := Meal.all.flatMap Meal.spell

def tag (w : String) : Nat :=
  if ['b','ā'].isPrefixOf w.toList then 0 else if "devad".toList.isPrefixOf w.toList then 2 else 1

set_option maxRecDepth 4096 in
theorem separate :
    (∀ w ∈ simple, tag w = 0) ∧ (∀ w ∈ caused, tag w = 1) ∧ (∀ w ∈ place, tag w = 2) := by
  decide +kernel

theorem split_table : all.flatMap spell = simple ++ caused ++ place := by
  simp [all,List.flatMap_append,List.flatMap_map,Function.comp_def,spell,simple,caused,place]

theorem simple_size : simple.length = 40 ∧ simple.Nodup := by
  have h := Clause.size_and_unique.2
  rw [show Clause.utter = Clause.spellings from funext Clause.utter_exact] at h
  exact h

theorem size : all.length = 99 ∧ (all.flatMap spell).length = 196 ∧
    (all.flatMap spell).Nodup := by
  have a := Clause.size_and_unique.1
  obtain ⟨b,g,h⟩ := Cooking.size_and_unique
  obtain ⟨c,j,k⟩ := Meal.size
  have d := simple_size
  rw [split_table]
  refine ⟨by simp [all,a,b,c],by simp only [List.length_append,d.1,caused,place,g,j],?_⟩
  obtain ⟨u,v,f⟩ := separate
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨d.2,h,?_⟩,k,?_⟩
  · rintro w p _ q rfl
    have t := (u w p).symm.trans (v w q)
    exact (by decide : (0 : Nat) ≠ 1) t
  · rintro w p _ q rfl
    rcases List.mem_append.mp p with l|l
    · have t := (u w l).symm.trans (f w q)
      exact (by decide : (0 : Nat) ≠ 2) t
    · have t := (v w l).symm.trans (f w q)
      exact (by decide : (1 : Nat) ≠ 2) t

def analyze (w : String) := all.filter fun r => (spell r).contains w

-- connects: Panini.Whole.CookInverse | Panini.Whole.MealInverse | inverse | Across all three joined constructions, each supported spelling recovers one reading even when the family is not given.
theorem inverse (w : String) (r : Reading) : analyze w = [r] ↔ w ∈ spell r :=
  UniqueRow.recover all spell size.2.2 w r (listed r)

theorem member (w : String) (r : Reading) : r ∈ analyze w ↔ analyze w = [r] := by
  rw [inverse]
  simp [analyze,listed]

theorem invalid (w : String) : analyze w = [] ↔ ∀ r, w ∉ spell r := by
  constructor
  · intro h r m
    have e := (inverse _ _).mpr m
    rw [h] at e
    contradiction
  · intro h
    apply Classical.byContradiction
    intro k
    obtain ⟨r,m⟩ := List.exists_mem_of_ne_nil _ k
    exact h r ((inverse _ _).mp ((member _ _).mp m))

inductive Input where
  | simple (data : Frame.Counts)
  | caused (data : Cooking.Input)
  | place (data : Meal.Input)

def Fits : Input → Reading → Prop
  | .simple x,.simple r => Frame.ReadingOf x r
  | .caused x,.caused r => Cooking.Reads x r
  | .place x,.place (i,j,k) => Meal.Valid x.event ∧ Meal.Numbers x i j k
  | _,_ => False

def outputs (s : Bool) : Input → List String
  | .simple x => (Frame.joined s).outputs x
  | .caused x => (Cooking.clause s).outputs x
  | .place x => (Meal.grammar s).outputs x

theorem ordinary (s : Bool) (x : Frame.Counts) (w : String) :
    w ∈ (Frame.joined s).outputs x ↔
      ∃ r, Frame.ReadingOf x r ∧ w ∈ Clause.spellings r := by
  rw [Frame.inverse]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  rw [← Frame.recover s,Frame.outputs,Clause.utter_exact]

-- connects: Panini.Whole.Counts | Panini.Whole.MealInverse | unified | The same criterion characterizes the generated strings across raw counts, event evidence and all three interpretations.
theorem unified (s : Bool) (x : Input) (w : String) :
    w ∈ outputs s x ↔ ∃ r, Fits x r ∧ analyze w = [r] := by
  simp only [inverse]
  cases x with
  | simple y =>
    rw [outputs,ordinary]
    constructor
    · rintro ⟨r,a,b⟩
      exact ⟨.simple r,a,b⟩
    · rintro ⟨r,a,b⟩
      cases r with
      | simple t => exact ⟨t,a,b⟩
      | _ => exact False.elim a
  | caused y =>
    rw [outputs,Cooking.produces]
    constructor
    · rintro ⟨r,a,b⟩
      exact ⟨.caused r,a,b⟩
    · rintro ⟨r,a,b⟩
      cases r with
      | caused t => exact ⟨t,a,b⟩
      | _ => exact False.elim a
  | place y =>
    rw [outputs,Meal.recover]
    simp only [Meal.inverse]
    constructor
    · rintro ⟨a,i,j,k,v,b⟩
      exact ⟨.place (i,j,k),⟨a,v⟩,b⟩
    · rintro ⟨r,a,b⟩
      cases r with
      | place t => exact ⟨a.1,t.1,t.2.1,t.2.2,a.2,b⟩
      | _ => exact False.elim a

/-- A small witness compatible with a reading. The inverse makes no
claim to recover the original counts or event evidence. -/
def witness : Reading → Input
  | .simple r => .simple ⟨r.voice,Clause.size r.cooks,Clause.size r.fruit⟩
  | .caused r =>
    .caused ⟨if r.p = .parasmai then Cooking.sample else Cooking.principal,
      Clause.size r.i,Clause.size r.j,Clause.size r.k⟩
  | .place (i,j,k) => .place ⟨Meal.meal,Clause.size i,Clause.size j,Clause.size k⟩

theorem reachable (r : Reading) : Fits (witness r) r := by
  cases r with
  | simple t => exact ⟨rfl,Frame.numbered _,Frame.numbered _⟩
  | place t => exact ⟨(Meal.admissible _).mp Meal.controls.1,
      Frame.numbered _,Frame.numbered _,Frame.numbered _⟩
  | caused t =>
    rcases t with ⟨i,j,k,p⟩
    cases p
    · exact ⟨(Cooking.admitted _).mp Cooking.controls.1,Frame.numbered _,
        Frame.numbered _,Frame.numbered _,
        (Cooking.series_iff Cooking.sample .eka .parasmai).mp (by rw [Cooking.benefit_controls.1]; simp)⟩
    · exact ⟨(Cooking.admitted Cooking.principal).mp rfl,Frame.numbered _,
        Frame.numbered _,Frame.numbered _,
        (Cooking.series_iff Cooking.principal .eka _).mp
          (by rw [Cooking.benefit_controls.2.1]; simp)⟩

theorem realized (s : Bool) (w : String) :
    (∃ x, w ∈ outputs s x) ↔ analyze w ≠ [] := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨_,_,a⟩ := (unified _ _ _).mp h
    rw [a]
    simp
  · intro h
    obtain ⟨r,m⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨witness r,(unified s _ w).mpr ⟨r,reachable _,(member _ _).mp m⟩⟩

end Panini.Whole.Phrases
