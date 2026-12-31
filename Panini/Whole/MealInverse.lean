import Panini.Whole.MealPhrase

/-!
# What the joined phrase reveals about the three counts

The word can distinguish the three grammatical numbers independently.
It cannot tell which participant supported the location attribution,
or recover an exact plural count.
-/

namespace Panini.Whole.Meal
open Batch Grammar Certified
open B063 (Count)
open Clause (counts)

abbrev Reading := Count × Count × Count

def all : List Reading :=
  counts.flatMap fun i => counts.flatMap fun j => counts.map fun k => (i,j,k)

def spell (r : Reading) := reference r.1 r.2.1 r.2.2
def analyze (w : String) := all.filter fun r => (spell r).contains w

theorem listed (r : Reading) : r ∈ all := by
  rcases r with ⟨i,j,k⟩
  have h (n : Count) : n ∈ counts := by cases n <;> decide
  exact List.mem_flatMap.mpr ⟨i,h i,List.mem_flatMap.mpr
    ⟨j,h j,List.mem_map.mpr ⟨k,h k,rfl⟩⟩⟩

theorem size :
    all.length = 27 ∧ (all.flatMap spell).length = 36 ∧ (all.flatMap spell).Nodup := by
  decide +kernel

theorem filter_iff (w : String) (r : Reading) : r ∈ analyze w ↔ w ∈ spell r := by
  simp [analyze,listed]

theorem inverse (w : String) (r : Reading) : analyze w = [r] ↔ w ∈ spell r := by
  exact UniqueRow.recover all spell size.2.2 w r (listed r)

theorem recover (s : Bool) (x : Input) (w : String) :
    w ∈ (grammar s).outputs x ↔ Valid x.event ∧
      ∃ i j k, Numbers x i j k ∧ analyze w = [(i,j,k)] := by
  simp only [inverse,spell,Pass.outputs,grammar,List.mem_map,Prod.exists,exists_eq_right]
  exact generates s x w

-- connects: Panini.Whole.MealPhrase | Panini.Whole.Counts | shared | Recover all three nonzero number classes, with the exact remaining ambiguity over event evidence.
theorem shared (s t : Bool) (x y : Input) :
    (∃ w, w ∈ (grammar s).outputs x ∧ w ∈ (grammar t).outputs y) ↔
      Valid x.event ∧ Valid y.event ∧ Frame.Same x.persons y.persons ∧
        Frame.Same x.dishes y.dishes ∧ Frame.Same x.places y.places := by
  simp only [Frame.same_iff,recover]
  constructor
  · rintro ⟨w,⟨a,i,j,k,⟨u,v,z⟩,g⟩,b,i',j',k',⟨u',v',z'⟩,g'⟩
    obtain ⟨rfl,rfl,rfl⟩ := (show i = i' ∧ j = j' ∧ k = k' from by
      simpa using List.singleton_inj.mp (g.symm.trans g'))
    exact ⟨a,b,⟨_,u,u'⟩,⟨_,v,v'⟩,⟨_,z,z'⟩⟩
  · rintro ⟨a,b,⟨i,p,q⟩,⟨j,r,f⟩,⟨k,u,v⟩⟩
    have h : spell (i,j,k) ≠ [] := by cases j <;> exact List.cons_ne_nil _ _
    obtain ⟨w,m⟩ := List.exists_mem_of_ne_nil _ h
    have z := (inverse w (i,j,k)).mpr m
    exact ⟨w,⟨a,_,_,_,⟨p,r,u⟩,z⟩,b,_,_,_,⟨q,f,v⟩,z⟩

def meal : Event :=
  {id := 31,actor := 1,food := 2,site := 3,
   graph := ⟨[1,2,3],[(1,2),(1,3)],[2],[(2,3)]⟩,
   priority := fun _ x => if x = 2 then 1 else 0,
   links := [(1,.action 31),(2,.action 31),(3,.action 31)],
   time := ⟨40,30,20,⟨35,some 2⟩,[]⟩}

def alternate := {meal with graph := {meal.graph with locations := [(1,3)]}}

theorem controls :
    admits meal = true ∧ admits alternate = true ∧
    admits {meal with graph := {meal.graph with participants := [1,2]}} = false ∧
    admits {meal with graph := {meal.graph with locations := [(3,3)]}} = false ∧
    admits {meal with links := [(1,.action 31),(2,.action 31),(3,.action 32)]} = false ∧
    admits {meal with priority := fun _ x => if x = 3 then 2 else 1} = false ∧
    admits {meal with time := {meal.time with more := [⟨36,some 4⟩]}} = false ∧
    admits {meal with time := {meal.time with first := ⟨35,none⟩}} = false ∧
    (grammar false).outputs ⟨meal,1,1,1⟩ = ["devadattasyaudanasyabhuktam"] ∧
    (grammar true).outputs ⟨alternate,2,6,3⟩ =
      ["devadattayorodanānāṃbhuktāni","devadattayorodanānāmbhuktāni"] ∧
    analyze "devadattenaudanasyabhuktam" = [] ∧
    analyze "devadattasyaodanasyabhuktam" = [] := by
  decide +kernel

end Panini.Whole.Meal
