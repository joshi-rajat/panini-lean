import Panini.Certified.Person

/-!
# Check the spans of all verbal particles around one root

Both sides are stored nearest to the root first. A true bit is an
occurrence classified as verbal for this particular root. All such
particles have both upasarga and gati in the prādi application.
The middle of a placement query is in actual reading order.
-/

namespace Panini.Whole.Stack
open Batch Certified.Person
open B017 (Register)

def names (v : Bool) : List Label :=
  if v then [.nipata,.upasarga,.gati] else []

theorem named_iff (v : Bool) : Named (names v) ↔ v = true := by
  cases v <;> simp [names,Named]

def between (b : Bool) (m : List Bool) :=
  (if b then m.reverse else m).mapIdx fun i v => Intervener.mk i (names v)

def query (reg : Register) (b : Bool) (m : List Bool) : Placement :=
  let mid := between b m
  let start := if b then Unit.particle else Unit.root
  let stop := if b then Unit.root else Unit.particle
  ⟨reg,names true,mid,start :: mid.map Unit.intervening ++ [stop]⟩

def permitted (r : Register) (b : Bool) (m : List Bool) :=
  let q := query r b m
  preposed q || if q.middle.all (fun x => verbal x.names) then nearbyVedic q else vedicOrders q

theorem near (r : Register) (b : Bool) (m : List Bool) :
    Adjacent (query r b m) ↔ ∀ u ∈ m, u = true := by
  have f (l : List Bool) :
      (∀ w ∈ l.mapIdx (fun i v => Intervener.mk i (names v)), Named w.names) ↔
      ∀ u ∈ l, u = true := by
    simp only [List.mem_mapIdx]
    constructor
    · intro h u e
      obtain ⟨k,t,rfl⟩ := List.mem_iff_getElem.mp e
      exact (named_iff _).mp (h _ ⟨k,t,rfl⟩)
    · rintro g w ⟨k,t,rfl⟩
      exact (named_iff _).mpr (g _ (List.getElem_mem t))
  simp only [Adjacent,query,between,f]
  cases b <;> simp

theorem front (r : Register) (b : Bool) (m : List Bool) :
    Before (query r b m) ↔ b = true := by
  cases b <;> simp [Before,query]

theorem back (r : Register) (b : Bool) (m : List Bool) :
    After (query r b m) ↔ b = false := by
  cases b <;> simp [After,query]

theorem permitted_iff (r : Register) (b : Bool) (m : List Bool) :
    permitted r b m = true ↔ r = .vedic ∨ (b = true ∧ ∀ u ∈ m, u = true) := by
  have a : Named (query r b m).names := (named_iff true).mpr rfl
  have n : ((query r b m).middle.all (fun x => verbal x.names)) = true ↔
      Adjacent (query r b m) := by simp [Adjacent,verbal_iff]
  have e : (query r b m).register = r := rfl
  simp only [permitted,Bool.or_eq_true,exactPrepose.iff_spec]
  split <;> rename_i h <;>
    simp only [exactPostpose.iff_spec,exactSeparate.iff_spec,defaultPlacement,bothVedic,
      allVedic,a,front,back,e,near] <;>
    rw [n,near] at h <;> simp at h <;> cases b <;> simp [h,or_comm]


/-- Every particle with a verbal designation is checked against its
entire span to the root. No bound on interveners is imposed. -/
def Spans (r : Register) (b : Bool) (xs : List Bool) :=
  ∀ m t, xs = m ++ true :: t → permitted r b m = true

theorem vedic (b : Bool) (xs : List Bool) : Spans .vedic b xs :=
  fun _ _ _ => (permitted_iff ..).mpr (.inl rfl)

theorem right (xs : List Bool) : Spans .ordinary false xs ↔ true ∉ xs := by
  simp [Spans,permitted_iff,List.mem_iff_append]

theorem first (xs : List Bool) :
    Spans .ordinary true (true :: xs) ↔ Spans .ordinary true xs := by
  simp only [Spans,permitted_iff,reduceCtorEq,false_or,true_and]
  constructor
  · intro h m t e u k
    exact h (true :: m) t (by simp [e]) u (List.mem_cons_of_mem _ k)
  · intro h m t e u k
    cases m with
    | nil => contradiction
    | cons w m =>
      obtain ⟨rfl,z⟩ := List.cons.inj e
      rcases List.mem_cons.mp k with rfl|j
      · rfl
      · exact h m t z u j

theorem break_span (xs : List Bool) :
    Spans .ordinary true (false :: xs) ↔ true ∉ xs := by
  constructor
  · intro h k
    obtain ⟨m,t,rfl⟩ := List.mem_iff_append.mp k
    have a := (permitted_iff ..).mp (h (false :: m) t rfl)
    exact Bool.noConfusion ((a.resolve_left (by decide)).2 false List.mem_cons_self)
  · intro h m t e
    have k : true ∈ false :: xs := e ▸ List.mem_append_right _ List.mem_cons_self
    simp [h] at k

def Ordered : Bool → List Bool → Prop
  | _, [] => True
  | b, v :: vs => (v = true → b = true) ∧ Ordered v vs

theorem no_true (xs : List Bool) : Ordered false xs ↔ true ∉ xs := by
  induction xs with
  | nil => simp [Ordered]
  | cons v vs ih => cases v <;> simp [Ordered,ih]

theorem ordered_iff (b : Bool) (xs : List Bool) :
    Ordered b xs ↔ Spans .ordinary b xs := by
  cases b
  · rw [right,no_true]
  induction xs with
  | nil => simp [Ordered,Spans]
  | cons v vs ih =>
    cases v
    · simp [Ordered,break_span,no_true]
    · simp [Ordered,first,ih]

end Panini.Whole.Stack
