import Panini.Whole.ThreeStages
import Panini.Whole.PhraseReplay

/-!
# Changing the order in which the nouns are derived

Read the actual case programs and the pre-pause inflector as two
stages. Each noun first selects an affix-bearing cell, then realizes
its prefix history. The shared predicate, sibling evidence and
expression marks have already been fixed. The joined phrase is formed
only after the relevant histories are complete.
-/

namespace Panini.Whole.Order
open Batch Grammar Construction Interleave
variable {I : Type} (p : Construction I) (s : Bool)

/-- The dependent types require a genuinely accepted starting state. -/
def Pair (x y : Input I) (u v : Frame.Limb) (o : List Side) :=
  ∃ hx : p.Valid x, ∃ hy : p.Valid y,
    Stages.Scheduled (p := p.selection) (q := prePause s) (p.safe s) hx hy u v o

def Three (x y z : Input I) (u v w : Frame.Limb) (o : Stages.Plan) :=
  ∃ hx : p.Valid x, ∃ hy : p.Valid y, ∃ hz : p.Valid z,
    Stages.Triple (p := p.selection) (q := prePause s) (p.safe s) hx hy hz u v w o

theorem valid (x : Input I) (u : Frame.Limb) (h : u ∈ (p.before s).run x) :
    p.Valid x := ((p.before s).productive x).mpr (List.ne_nil_of_mem h)

theorem pair (x y : Input I) (u v : Frame.Limb) (o : List Side) :
    Pair p s x y u v o ↔ u ∈ (p.before s).run x ∧ v ∈ (p.before s).run y ∧ o ∈ Stages.six := by
  constructor
  · rintro ⟨_,_,h⟩
    exact (Stages.scheduled _ _ _ _ _ _).mp h
  · rintro ⟨a,b,k⟩
    exact ⟨valid _ _ _ _ a,valid _ _ _ _ b,(Stages.scheduled _ _ _ _ _ _).mpr ⟨a,b,k⟩⟩

theorem three (x y z : Input I) (u v w : Frame.Limb) (o : Stages.Plan) :
    Three p s x y z u v w o ↔ u ∈ (p.before s).run x ∧ v ∈ (p.before s).run y ∧
      w ∈ (p.before s).run z ∧ o ∈ Stages.plans := by
  constructor
  · rintro ⟨_,_,_,h⟩
    exact (Stages.triple _ _ _ _ _ _ _ _).mp h
  · rintro ⟨a,b,c,k⟩
    exact ⟨valid _ _ _ _ a,valid _ _ _ _ b,valid _ _ _ _ c,
      (Stages.triple _ _ _ _ _ _ _ _).mpr ⟨a,b,c,k⟩⟩

def Ordinary (r : Clause.Reading) (h : Frame.Record) (w : String) (o : List Side) :=
  Pair Arguments.simple.plan s (Frame.boys r) (Frame.fruit r) h.agent h.patient o ∧
  h.verb ∈ Frame.verbs r ∧
  w ∈ Frame.join (Frame.spells h.agent) (Frame.spells h.patient)
    (Derivation.VerbalStem.render h.verb)

-- connects: Panini.Whole.Schedules | Panini.Whole.Sentence | ordinary | All six relative orders preserve each concrete simple clause, including passive and optional junctions.
theorem ordinary (r : Clause.Reading) (h : Frame.Record) (w : String) (o : List Side) :
    Ordinary s r h w o ↔ (h,w) ∈ Frame.realize s r ∧ o ∈ Stages.six := by
  obtain ⟨a,b,v⟩ := h
  simp only [Ordinary,pair,Frame.realize,List.mem_flatMap,List.mem_map,Prod.mk.injEq,Frame.Record.mk.injEq]
  constructor
  · rintro ⟨⟨m,k,q⟩,t,u⟩
    exact ⟨⟨_,m,_,k,_,t,w,u,⟨rfl,rfl,rfl⟩,rfl⟩,q⟩
  · rintro ⟨⟨_,m,_,k,_,t,_,u,⟨rfl,rfl,rfl⟩,rfl⟩,q⟩
    exact ⟨⟨m,k,q⟩,t,u⟩

def Caused (x : Cooking.Input) (h : Cooking.History) (w : String) (o : Stages.Plan) :=
  h.reading ∈ Cooking.readings x ∧
  Three Arguments.simple.plan s (Cooking.causer x.a x.movers) (Cooking.worker x.a x.cooks)
    (Cooking.foodItem x.a x.foods) h.first h.second h.third o ∧
  h.finite ∈ Cooking.verb h.reading.p h.reading.i ∧
  w ∈ Cooking.join (Frame.spells h.first) (Frame.spells h.second) (Frame.spells h.third) h.finite

-- connects: Panini.Whole.ThreeStages | Panini.Whole.CookClause | caused | All ninety schedules give exactly the same licensed histories, with event, benefit, verb and word junctions fixed.
theorem caused (x : Cooking.Input) (h : Cooking.History) (w : String) (o : Stages.Plan) :
    Caused s x h w o ↔ Cooking.Evidence s x h w ∧ o ∈ Stages.plans := by
  obtain ⟨r,a,b,c,v⟩ := h
  rw [← Cooking.certified]
  simp only [Caused,three,Cooking.run,Cooking.runFor,List.mem_flatMap,List.mem_map,
    Prod.mk.injEq,Cooking.History.mk.injEq]
  constructor
  · rintro ⟨t,⟨m,k,f,q⟩,j,u⟩
    exact ⟨⟨_,t,_,m,_,k,_,f,_,j,w,u,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,q⟩
  · rintro ⟨⟨_,t,_,m,_,k,_,f,_,j,_,u,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,q⟩
    exact ⟨t,⟨m,k,f,q⟩,j,u⟩

def Location (x : Meal.Input) (h : Meal.Record) (w : String) (o : List Side) :=
  Meal.admits x.event = true ∧
  Pair Dependent.test.plan s (Meal.person x.event x.persons) (Meal.rice x.event x.dishes) h.a h.b o ∧
  (h.h,h.text) ∈ Meal.head s x.places ∧
  w ∈ Meal.join (Frame.spells h.a) (Frame.spells h.b) h.text

-- connects: Panini.Whole.Schedules | Panini.Whole.MealPhrase | location | Both dependents see the same case competition before their independent noun work is scheduled.
theorem location (x : Meal.Input) (h : Meal.Record) (w : String) (o : List Side) :
    Location s x h w o ↔ Meal.replay s x h w = true ∧ o ∈ Stages.six := by
  simp only [Location,pair,Meal.replay,Bool.and_eq_true,
    Meal.prefixOK,Evidence.prefix_iff,Meal.head,List.mem_flatMap,List.any_eq_true,
    Evidence.validates,List.contains_iff]
  constructor
  · rintro ⟨m,⟨a,b,k⟩,p,q⟩
    exact ⟨⟨⟨⟨⟨m,a⟩,b⟩,p⟩,q⟩,k⟩
  · rintro ⟨⟨⟨⟨⟨m,a⟩,b⟩,p⟩,q⟩,k⟩
    exact ⟨m,⟨a,b,k⟩,p,q⟩

end Panini.Whole.Order
