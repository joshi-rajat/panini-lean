import Panini.Whole.Ranked

/-!
# Scheduling two independent derivations

Only one component moves at each step. The other state is retained
verbatim. The ranking argument applies to every possible order and
requires no fairness premise. Any shared choice must already be fixed
in the two inputs.
-/

namespace Panini.Whole.Interleave
open Integration
variable {A B R T : Type}

def moves (g : Engine.System A R) (h : Engine.System B T) (s : A × B) :
    List ((R ⊕ T) × A × B) :=
  ((g.next s.1).map fun m => (.inl m.1,m.2,s.2)) ++
  ((h.next s.2).map fun m => (.inr m.1,s.1,m.2))

theorem left (g : Engine.System A R) (h : Engine.System B T)
    (s t : A × B) (r : R) :
    (Sum.inl r,t) ∈ moves g h s ↔ (r,t.1) ∈ g.next s.1 ∧ s.2 = t.2 := by
  rcases t with ⟨a,b⟩
  simp [moves,List.mem_map,Prod.exists]
  exact ⟨by rintro ⟨_,_,m,rfl,rfl,e⟩; exact ⟨m,e⟩,
    fun x => ⟨r,a,x.1,rfl,rfl,x.2⟩⟩

theorem right (g : Engine.System A R) (h : Engine.System B T)
    (s t : A × B) (r : T) :
    (Sum.inr r,t) ∈ moves g h s ↔ (r,t.2) ∈ h.next s.2 ∧ s.1 = t.1 := by
  rcases t with ⟨a,b⟩
  simp [moves,List.mem_map,Prod.exists]
  exact ⟨by rintro ⟨_,_,m,rfl,e,rfl⟩; exact ⟨m,e⟩,
    fun x => ⟨r,b,x.1,rfl,x.2,rfl⟩⟩

def system (g : Engine.System A R) (h : Engine.System B T) : Engine.System (A × B) (R ⊕ T) where
  next := moves g h
  rank s := g.rank s.1 + h.rank s.2
  decreases s r t m := by
    cases r with
    | inl x =>
      obtain ⟨p,e⟩ := (left g h s t x).mp m
      rw [e]
      exact Nat.add_lt_add_right (g.decreases _ _ _ p) _
    | inr x =>
      obtain ⟨p,e⟩ := (right g h s t x).mp m
      rw [e]
      exact Nat.add_lt_add_left (h.decreases _ _ _ p) _

def rules (a : Rules A R) (b : Rules B T) : Rules (A × B) (R ⊕ T) where
  step s r t := match r with
    | .inl x => a.step s.1 x t.1 ∧ s.2 = t.2
    | .inr y => b.step s.2 y t.2 ∧ s.1 = t.1
  finished t := a.finished t.1 ∧ b.finished t.2

variable {a : Rules A R} {b : Rules B T}
variable {g : Engine.System A R} {h : Engine.System B T}

theorem implements (p : Implements g a) (q : Implements h b) :
    Implements (system g h) (rules a b) := by
  constructor
  · intro s r t
    cases r <;> simp only [system,rules,left,right,p.moves,q.moves]
  · intro s
    simp [system,rules,moves,p.stop,q.stop]

/-- The adjacent moves can be exchanged even if either component has
other legal choices. Neither step reads the other component's state. -/
theorem diamond {s t u : A × B} {r : R} {v : T}
    (l : (rules a b).step s (.inl r) t) (k : (rules a b).step t (.inr v) u) :
    ∃ y, (rules a b).step s (.inr v) y ∧ (rules a b).step y (.inl r) u := by
  refine ⟨(s.1,u.2),⟨?_,rfl⟩,⟨?_,rfl⟩⟩
  · change b.step s.2 v u.2
    rw [l.2]
    exact k.1
  · change a.step s.1 r u.1
    rw [← k.2]
    exact l.1

abbrev Trace (A B R T : Type) := Engine.Trace (A × B) (R ⊕ T)

def first (tr : Trace A B R T) := tr.filterMap fun e => match e.1 with
  | .inl r => some (r,e.2.1)
  | .inr _ => none

def second (tr : Trace A B R T) := tr.filterMap fun e => match e.1 with
  | .inr r => some (r,e.2.2)
  | .inl _ => none

theorem projects {s t : A × B} {tr : Trace A B R T}
    (k : (rules a b).Complete s tr t) :
    a.Complete s.1 (first tr) t.1 ∧ b.Complete s.2 (second tr) t.2 := by
  induction k with
  | done f => exact ⟨.done f.1,.done f.2⟩
  | @cons s r t tr u m _ ih =>
    cases r with
    | inl x =>
      refine ⟨.cons m.1 ih.1,?_⟩
      rw [m.2]
      exact ih.2
    | inr y =>
      refine ⟨?_,.cons m.1 ih.2⟩
      rw [m.2]
      exact ih.1

theorem length (tr : Trace A B R T) :
    tr.length = (first tr).length + (second tr).length := by
  induction tr with
  | nil => rfl
  | cons z tr ih =>
    rcases z with ⟨r,s⟩
    cases r <;> simp [first,second] at ih ⊢ <;> omega

inductive Side where
  | left | right
  deriving DecidableEq, Repr

def order (tr : Trace A B R T) := tr.map fun e => match e.1 with
  | .inl _ => Side.left
  | .inr _ => Side.right

inductive Fits : List Side → Nat → Nat → Prop where
  | nil : Fits [] 0 0
  | left {xs i j} : Fits xs i j → Fits (.left :: xs) (i+1) j
  | right {xs i j} : Fits xs i j → Fits (.right :: xs) i (j+1)

theorem fits (tr : Trace A B R T) :
    Fits (order tr) (first tr).length (second tr).length := by
  induction tr with
  | nil => exact .nil
  | cons z tr ih =>
    rcases z with ⟨r,s⟩
    cases r
    · exact .left ih
    · exact .right ih

def serial (i j : Nat) := List.replicate i Side.left ++ List.replicate j Side.right

theorem serial_fits (i j : Nat) : Fits (serial i j) i j := by
  induction i with
  | zero =>
    induction j with
    | zero => exact .nil
    | succ j ih => exact .right ih
  | succ i ih => exact .left ih

/-- Keep the actual local traces, including every optional choice.
An order prescribes only which side goes next. -/
theorem shuffled {x z : A} {y w : B} {l : Engine.Trace A R} {r : Engine.Trace B T}
    (f : a.Complete x l z) (k : b.Complete y r w)
    (o : List Side) (sz : Fits o l.length r.length) :
    ∃ tr, (rules a b).Complete (x,y) tr (z,w) ∧ first tr = l ∧ second tr = r ∧ order tr = o := by
  induction o generalizing x y l r with
  | nil =>
    cases f with
    | done p =>
      cases k with
      | done q => exact ⟨[],.done ⟨p,q⟩,rfl,rfl,rfl⟩
      | cons => cases sz
    | cons => cases sz
  | cons s o ih =>
    cases s with
    | left =>
      cases f with
      | done => cases sz
      | @cons x u t l z m f =>
        cases sz with
        | left h =>
          obtain ⟨tr,c,d,e,v⟩ := ih f k h
          exact ⟨(.inl u,t,y) :: tr,.cons ⟨m,rfl⟩ c,
            congrArg (List.cons (u,t)) d,e,congrArg (List.cons Side.left) v⟩
    | right =>
      cases k with
      | done => cases sz
      | @cons y u t r w m k =>
        cases sz with
        | right h =>
          obtain ⟨tr,c,d,e,v⟩ := ih f k h
          exact ⟨(.inr u,x,t) :: tr,.cons ⟨m,rfl⟩ c,
            d,congrArg (List.cons (u,t)) e,congrArg (List.cons Side.right) v⟩

-- connects: Panini.Whole.Ranked | Panini.Integration.Engine | all_orders | Identify which concrete local histories and orders can be recovered from the full search of the product.
theorem all_orders (p : Implements g a) (q : Implements h b)
    (x z : A) (y w : B) (l : Engine.Trace A R) (r : Engine.Trace B T) (o : List Side) :
    (∃ tr, (tr,(z,w)) ∈ Engine.runs (system g h) (x,y) ∧
      first tr = l ∧ second tr = r ∧ order tr = o) ↔
    (l,z) ∈ Engine.runs g x ∧ (r,w) ∈ Engine.runs h y ∧ Fits o l.length r.length := by
  simp only [(implements p q).exact_runs,p.exact_runs,q.exact_runs]
  constructor
  · rintro ⟨tr,m,rfl,rfl,rfl⟩
    exact ⟨(projects m).1,(projects m).2,fits tr⟩
  · rintro ⟨u,v,f⟩
    exact shuffled u v o f

theorem outcomes (p : Implements g a) (q : Implements h b) (x z : A) (y w : B) :
    (z,w) ∈ Engine.outcomes (system g h) (x,y) ↔
      z ∈ Engine.outcomes g x ∧ w ∈ Engine.outcomes h y := by
  simp only [Engine.outcomes,List.mem_map]
  constructor
  · rintro ⟨⟨tr,_⟩,m,h⟩
    cases h
    have e := projects (((implements p q).exact_runs _ _ _).mp m)
    exact ⟨⟨_,(p.exact_runs _ _ _).mpr e.1,rfl⟩,⟨_,(q.exact_runs _ _ _).mpr e.2,rfl⟩⟩
  · rintro ⟨⟨⟨l,_⟩,m,rfl⟩,⟨⟨r,_⟩,u,rfl⟩⟩
    obtain ⟨_,v,_⟩ := (all_orders p q _ _ _ _ l r _).mpr ⟨m,u,serial_fits _ _⟩
    exact ⟨_,v,rfl⟩

end Panini.Whole.Interleave
