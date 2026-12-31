import Panini.Whole.PairView
import Panini.Whole.Lexical

/-!
# Reading structural ambiguity with no input labels

Enumerate grammatical readings, retaining the distinction between
a free pair and a compound that kept the genitive. Each reading is counted once per distinct spelling.
-/

namespace Panini.Whole.Pairs
open Batch
open B063 (Count)
open Internal (Mode)

abbrev Analysis := Story × Reading

def stories := [Story.son,.insult,.worship,.cooking,.trade]
def all : List Analysis :=
  stories.flatMap fun z => counts.flatMap fun n => counts.flatMap fun m =>
    (table z).map fun r => (z,⟨n,m,r⟩)

theorem enumerated (z : Story) (d : Reading) :
    (z,d) ∈ all ↔ d.mode ∈ table z := by
  rcases d with ⟨n,m,r⟩
  have h : z ∈ stories := by cases z <;> decide
  have c (k : Count) : k ∈ counts := by cases k <;> decide
  simp only [all,List.mem_flatMap,List.mem_map,Prod.mk.injEq,Reading.mk.injEq]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,p,rfl,rfl,rfl,rfl⟩
    exact p
  · exact fun p => ⟨z,h,n,c _,m,c _,r,p,rfl,rfl,rfl,rfl⟩

def group (k : Key) := all.filter fun a => key a.1 a.2 == k
def analyze (w : String) := (identify w).flatMap group

theorem group_iff (z : Story) (d : Reading) (k : Key) :
    (z,d) ∈ group k ↔ d.mode ∈ table z ∧ key z d = k := by
  simp [group,enumerated]

theorem matches_iff (z : Story) (d : Reading) (w : String) :
    (z,d) ∈ analyze w ↔ d.mode ∈ table z ∧ identify w = [key z d] := by
  rw [identify_iff]
  simp [analyze,group_iff,identify,listed]
  exact and_comm

theorem recover (s : Bool) (x : Input) (d : Reading) (w : String) :
    Gives s x d w ↔ Numbers x d ∧ (x.story,d) ∈ analyze w := by
  rw [reading_iff,matches_iff,Admits,and_assoc]

def sample (a : Analysis) : Input :=
  ⟨a.1,Lexical.representative a.2.n,Lexical.representative a.2.m⟩

theorem example_numbers (a : Analysis) : Numbers (sample a) a.2 :=
  ⟨Lexical.represents _,Lexical.represents _⟩

theorem generates_sample (s : Bool) (a : Analysis) (w : String) :
    a ∈ analyze w ↔ Gives s (sample a) a.2 w := by
  rw [recover,and_iff_right (example_numbers a)]
  rfl

def quantity (k : Key) : Nat :=
  match k.words,k.dependent with
  | .son,none => 6
  | .son,some _ => 3
  | _,none => 3
  | _,some _ => 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem census :
    all.length = 81 ∧ all.Nodup ∧
    (all.flatMap fun a => spell a.1 a.2).length = 111 ∧
    (inventory.flatMap analyze).length = 111 ∧
    ∀ k ∈ keys, (group k).length = quantity k := by
  decide +kernel


theorem multiplicity (w : String) (k : Key) (h : w ∈ surfaces k) :
    (analyze w).Nodup ∧ (analyze w).length = quantity k := by
  have e : analyze w = group k := by
    rw [analyze,(identify_iff _ _).mpr h]
    simp
  rw [e]
  exact ⟨List.Pairwise.filter _ census.2.1,census.2.2.2.2 k (listed _)⟩

theorem range (w : String) :
    w ∈ inventory ↔ ∃ k, identify w = [k] := by
  simp [inventory,List.mem_flatMap,listed,identify_iff]

theorem absent (w : String) : analyze w = [] ↔ w ∉ inventory := by
  constructor
  · intro h a
    obtain ⟨k,p⟩ := (range w).mp a
    have e := (multiplicity _ _ ((identify_iff ..).mp p)).2
    have pos : 0 < quantity k := by unfold quantity; split <;> decide
    simp [h] at e
    omega
  · intro h
    have e : identify w = [] := by
      apply Classical.byContradiction
      intro a
      obtain ⟨k,u⟩ := List.exists_mem_of_ne_nil _ a
      have m : w ∈ surfaces k := List.contains_iff.mp (List.mem_filter.mp u).2
      exact h ((range _).mpr ⟨k,(identify_iff ..).mpr m⟩)
    simp [analyze,e]

theorem inventory_iff (s : Bool) (w : String) :
    w ∈ inventory ↔ ∃ x d, Gives s x d w := by
  constructor
  · intro h
    obtain ⟨a,u⟩ := List.exists_mem_of_ne_nil _ (mt (absent w).mp (fun neg => neg h))
    exact ⟨_,_,(generates_sample s a w).mp u⟩
  · rintro ⟨x,d,u⟩
    exact (range _).mpr ⟨_,((reading_iff ..).mp u).2⟩

theorem bound_readings (w : String) :
    (analyze w).Nodup ∧ (analyze w).length ∈ [0,1,3,6] := by
  by_cases h : w ∈ inventory
  · obtain ⟨k,e⟩ := (range _).mp h
    obtain ⟨a,b⟩ := multiplicity w k ((identify_iff _ _).mp e)
    rw [b,and_iff_right a]
    unfold quantity
    split <;> decide
  · simp [(absent _).mpr h]

theorem contrast :
    analyze "caurasyaputraḥ" =
      [(.son,⟨.sg,.sg,.free⟩),(.insult,⟨.sg,.sg,.free⟩),(.insult,⟨.sg,.sg,.kept⟩)] ∧
    analyze "cauraputraḥ" =
      [(.son,⟨.sg,.sg,.bare⟩),(.son,⟨.du,.sg,.bare⟩),(.son,⟨.pl,.sg,.bare⟩),
       (.insult,⟨.sg,.sg,.bare⟩),(.insult,⟨.du,.sg,.bare⟩),(.insult,⟨.pl,.sg,.bare⟩)] ∧
    analyze "odanasyapācakaḥ" = [(.cooking,⟨.sg,.sg,.free⟩)] ∧
    analyze "devapūjakaḥ" =
      [(.worship,⟨.sg,.sg,.bare⟩),(.worship,⟨.du,.sg,.bare⟩),(.worship,⟨.pl,.sg,.bare⟩)] ∧
    analyze "caurasyāputraḥ" = [] := by
  decide +kernel

end Panini.Whole.Pairs
