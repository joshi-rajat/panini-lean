import Panini.Whole.Continuation

/-!
# Scheduling the examples returned by the reader

Each record contains the exact pre-pause histories. The order changes
only when each dependent is selected and inflected. Neither the shared
governor analysis nor later word junctions may be moved across this
part of the computation.
-/

namespace Panini.Whole.Phrases
open Batch Interleave

abbrev Schedule := List Side ⊕ Stages.Plan

def twoOrders : List Schedule := Stages.six.map Sum.inl
def threeOrders : List Schedule := Stages.plans.map Sum.inr

def permitted : Reading → List Schedule
  | .caused _ => threeOrders
  | _ => twoOrders

def Scheduled (s : Bool) (w : String) : Trail → Schedule → Prop
  | .simple r a b,.inl o => Order.Ordinary s r ⟨a,b,Frame.expected r⟩ w o
  | .caused r h,.inr o => Order.Caused s (sample r) h w o
  | .place r h,.inl o => Order.Location s (scene r) h w o
  | _,_ => False

def Continues (s : Bool) : Trail → Prop
  | .simple r a b => Order.RestoresPair Arguments.simple.plan s (Frame.boys r) (Frame.fruit r) a b
  | .caused r h =>
    let x := sample r
    Order.RestoresThree Arguments.simple.plan s (Cooking.causer x.a x.movers)
      (Cooking.worker x.a x.cooks) (Cooking.foodItem x.a x.foods)
      h.first h.second h.third
  | .place r h =>
    let x := scene r
    Order.RestoresPair Dependent.test.plan s (Meal.person x.event x.persons)
      (Meal.rice x.event x.dishes) h.a h.b

-- connects: Panini.Whole.Continuation | Panini.Whole.PhraseReplay | continues | Any prefix in the noun scheduler can reach the actual records returned by this reader.
theorem continues (s : Bool) (w : String) (t : Trail) (h : t ∈ explain s w) : Continues s t := by
  have k := (explain_iff _ _ _).mp h
  cases t with
  | simple r a b =>
    exact Order.ordinary_prefix s _ _ _ ((simple_check _ _ _ _ _).mp k)
  | caused r v =>
    exact Order.caused_prefix s _ _ _ ((Cooking.replay_iff _ _ _ _).mp k)
  | place r v =>
    exact Order.location_prefix s _ _ _ ((Meal.replay_iff _ _ _ _).mp k)

-- connects: Panini.Whole.Order | Panini.Whole.PhraseReplay | schedule_iff | Recover all and only the possible noun schedules for a particular joined word and history.
theorem schedule_iff (s : Bool) (w : String) (t : Trail) (o : Schedule) :
    Scheduled s w t o ↔ t ∈ explain s w ∧ o ∈ permitted t.reading := by
  rw [explain_iff]
  cases t <;> cases o <;>
    simp [Scheduled,Trail.reading,permitted,twoOrders,threeOrders,Order.ordinary,
      Order.caused,Order.location,← Cooking.certified,← simple_check]
  all_goals simp [verify,Cooking.replay_iff]

def codes (w : String) := if tag w = 1 then threeOrders else twoOrders

theorem codes_eq (r : Reading) (w : String) (h : w ∈ spell r) : codes w = permitted r := by
  cases r with
  | simple a =>
    have t := separate.1 w (List.mem_flatMap.mpr ⟨a,Clause.enumerated a,h⟩)
    simp [codes,t,permitted]
  | caused a =>
    have t := separate.2.1 w (List.mem_flatMap.mpr ⟨a,Cooking.listed a,h⟩)
    simp [codes,t,permitted]
  | place a =>
    have t := separate.2.2 w (List.mem_flatMap.mpr ⟨a,Meal.listed a,h⟩)
    simp [codes,t,permitted]

def expand (w : String) := (codes w).map (w,·)
def inventory := (all.flatMap spell).flatMap expand

theorem inventory_iff (s : Bool) (w : String) (o : Schedule) :
    (w,o) ∈ inventory ↔ ∃ t, Scheduled s w t o := by
  simp only [inventory,List.mem_flatMap,expand,List.mem_map,Prod.mk.injEq,schedule_iff]
  constructor
  · rintro ⟨_,⟨r,_,h⟩,_,k,rfl,rfl⟩
    have u := (unified s (witness r) _).mpr ⟨r,reachable _,(inverse _ _).mpr h⟩
    obtain ⟨t,_,v⟩ := (complete _ _ _).mp u
    rw [codes_eq t.reading _ ((inverse _ _).mp (identifies _ _ _ v))] at k
    exact ⟨t,(explain_iff _ _ _).mpr v,k⟩
  · rintro ⟨t,u,k⟩
    have h := (inverse _ _).mp (identifies _ _ _ ((explain_iff _ _ _).mp u))
    exact ⟨w,⟨_,listed _,h⟩,o,by rwa [codes_eq _ _ h],rfl,rfl⟩

private theorem nd {α β : Type} {f : α → β} (g : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun {x y} m e => m (g x y e)) h)

theorem distinct : inventory.Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro w _
    refine nd (fun _ _ e => (Prod.mk.inj e).2) ?_
    unfold codes
    split
    · exact nd (fun _ _ => Sum.inr.inj) Stages.count.2
    · exact nd (fun _ _ => Sum.inl.inj) Stages.six_distinct.1
  · apply List.Pairwise.imp _ size.2.2
    intro w v ne x a y b e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
    exact ne (Prod.mk.inj e).1

private theorem group_size (l : List String) (n : Nat) (h : ∀ w ∈ l, (codes w).length = n) :
    (l.flatMap expand).length = l.length * n := by
  induction l with
  | nil => simp
  | cons w l ih =>
    rw [List.flatMap_cons,List.length_append,ih (fun x a => h x (by simp [a]))]
    rw [expand,List.length_map,h w List.mem_cons_self,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem schedule_count : inventory.length = 11256 := by
  have a := group_size simple 6 (fun w h => by
    simp [codes,separate.1 _ h,twoOrders,Stages.six_distinct.2])
  have b := group_size caused 90 (fun w h => by
    simp [codes,separate.2.1 _ h,threeOrders,Stages.count.1])
  have c := group_size place 6 (fun w h => by
    simp [codes,separate.2.2 _ h,twoOrders,Stages.six_distinct.2])
  rw [inventory,split_table,List.flatMap_append,List.flatMap_append,List.length_append,
    List.length_append,a,b,c,simple_size.1,caused,place,Cooking.size_and_unique.2.1,Meal.size.2.1]

end Panini.Whole.Phrases
