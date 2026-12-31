import Panini.Whole.Order

/-!
# Extending arbitrary prefixes to the very same target records

A reference prefix may have taken a different order from a particular
successful derivation. One-element projected lists force equality of
the full pre-pause records. The assumption is checked separately at
every noun in each supplied successful history. No claim is made about
forcing a choice after the optional word junctions.
-/

namespace Panini.Whole.Order
open Batch Integration Construction
open Frame (Limb spells)

variable {I : Type} (p : Construction I) (s : Bool)

def Fixed (i : Input I) (t : Limb) :=
  t ∈ (p.before s).run i ∧ ∀ u ∈ (p.before s).run i, u = t

theorem fixed {i : Input I} {t : Limb} {w : String}
    (h : t ∈ (p.before s).run i) (e : ((p.before s).run i).map spells = [w]) :
    Fixed p s i t := by
  refine ⟨h,?_⟩
  intro u k
  generalize (p.before s).run i = l at h k e
  cases l with
  | nil => contradiction
  | cons x xs =>
    have y : xs = [] := List.map_eq_nil_iff.mp (List.cons.inj e).2
    rw [y,List.mem_singleton] at h k
    exact k.trans h.symm

abbrev Local (p : Construction I) (s : Bool) := Stages.State p.selection (prePause s)

def final (t : Limb) : Local p s := Stages.finish _ _ t

def pairRules := Interleave.rules (Stages.rules p.selection (prePause s))
  (Stages.rules p.selection (prePause s))

def RestoresPair (x y : Input I) (a b : Limb) :=
  ∃ hx : p.Valid x, ∃ hy : p.Valid y,
    ∀ tr u, (pairRules p s).Prefix (.start x hx,.start y hy) tr u →
      ∃ rest, tr.length + rest.length = 4 ∧
        (tr ++ rest,(final p s a,final p s b)) ∈
          Engine.runs (Stages.both (p := p.selection) (q := prePause s) (p.safe s))
            (.start x hx,.start y hy)

def RestoresThree (x y z : Input I) (a b c : Limb) :=
  ∃ hx : p.Valid x, ∃ hy : p.Valid y, ∃ hz : p.Valid z,
    ∀ tr u, (Stages.threeRules p.selection (prePause s)).Prefix
      ((.start x hx,.start y hy),.start z hz) tr u →
      ∃ rest, tr.length + rest.length = 6 ∧
        (tr ++ rest,((final p s a,final p s b),final p s c)) ∈
          Engine.runs (Stages.three (p := p.selection) (q := prePause s) (p.safe s))
            ((.start x hx,.start y hy),.start z hz)

theorem two_ready {x y : Input I} {a b : Limb} (h : Fixed p s x a) (k : Fixed p s y b) :
    RestoresPair p s x y a b := by
  let hx := valid p s x a h.1
  let hy := valid p s y b k.1
  refine ⟨hx,hy,?_⟩
  intro tr u t
  have safe : p.selection.Feeds (prePause s) := p.safe s
  obtain ⟨r,v,l,m⟩ := Stages.continue_prefix safe hx hy t
  obtain ⟨_,_,a',b',e,j,q⟩ := Stages.finished safe hx hy m
  rw [h.2 a' j,k.2 b' q] at e
  rw [e] at m
  exact ⟨r,l,m⟩

theorem three_ready {x y z : Input I} {a b c : Limb} (h : Fixed p s x a)
    (k : Fixed p s y b) (g : Fixed p s z c) :
    RestoresThree p s x y z a b c := by
  let hx := valid p s x a h.1
  let hy := valid p s y b k.1
  let hz := valid p s z c g.1
  refine ⟨hx,hy,hz,?_⟩
  intro tr u t
  have safe : p.selection.Feeds (prePause s) := p.safe s
  obtain ⟨r,v,l,m⟩ := Stages.extend_three safe hx hy hz t
  obtain ⟨_,_,a',b',c',e,j,q,f⟩ := Stages.complete_three safe hx hy hz m
  rw [h.2 a' j,k.2 b' q,g.2 c' f] at e
  rw [e] at m
  exact ⟨r,l,m⟩

-- connects: Panini.Whole.Schedules | Panini.Whole.Sentence | ordinary_prefix | Every legal partial schedule can reach the same two pre-pause histories as the accepted active or passive clause.
theorem ordinary_prefix (r : Clause.Reading) (h : Frame.Record) (w : String)
    (m : (h,w) ∈ Frame.realize s r) :
    RestoresPair Arguments.simple.plan s (Frame.boys r) (Frame.fruit r) h.agent h.patient := by
  obtain ⟨a,b,_⟩ := (Frame.realize_iff _ _ _ _).mp m
  exact two_ready _ _ (fixed _ _ ((Frame.proper_iff s _ _).mpr a) (Frame.initial _ _))
    (fixed _ _ ((Frame.proper_iff s _ _).mpr b) (Frame.middle _ _))

-- connects: Panini.Whole.ThreeStages | Panini.Whole.CookClause | caused_prefix | Every independent noun prefix finishes in the same three records as a particular complete causative.
theorem caused_prefix (x : Cooking.Input) (h : Cooking.History) (w : String)
    (m : (h,w) ∈ Cooking.run s x) :
    RestoresThree Arguments.simple.plan s (Cooking.causer x.a x.movers)
      (Cooking.worker x.a x.cooks) (Cooking.foodItem x.a x.foods)
      h.first h.second h.third := by
  obtain ⟨⟨v,i,j,k,_⟩,a,b,c,_⟩ := (Cooking.exact_run _ _ _ _).mp m
  obtain ⟨u,f,g⟩ := Cooking.noun_forms s v i j k
  exact three_ready _ _ (fixed _ _ ((Frame.proper_iff s _ _).mpr a) u)
    (fixed _ _ ((Frame.proper_iff s _ _).mpr b) f)
    (fixed _ _ ((Frame.proper_iff s _ _).mpr c) g)

-- connects: Panini.Whole.Schedules | Panini.Whole.MealPhrase | location_prefix | Relative order does not disturb the two dependent genitives or force a different pair of histories.
theorem location_prefix (x : Meal.Input) (h : Meal.Record) (w : String)
    (m : (h,w) ∈ Meal.run s x) :
    RestoresPair Dependent.test.plan s (Meal.person x.event x.persons)
      (Meal.rice x.event x.dishes) h.a h.b := by
  obtain ⟨_,a,b,_⟩ := (Meal.run_iff _ _ _ _).mp m
  have p := Meal.person_only x.event x.persons
  have q := Meal.rice_only x.event x.dishes
  exact two_ready _ _ (fixed _ _ ((Meal.proper_iff s _ p _).mpr a)
    (Meal.suffix s _ p "devadatt" ((Nominal.parse_iff _ _).mp rfl) _ a.2.1))
    (fixed _ _ ((Meal.proper_iff s _ q _).mpr b)
    (Meal.suffix s _ q "odan" ((Nominal.parse_iff _ _).mp rfl) _ b.2.1))

end Panini.Whole.Order
