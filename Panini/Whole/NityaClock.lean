import Panini.Whole.NityaFinite

/-!
# A reading of uninterrupted recurrence

An episode occupies a positive number of consecutive ticks in discourse
time. We specify the time of every episode by its position after a prefix.
The checker instead carries one clock forward. Neither the number of
episodes nor their individual lengths have a fixed bound.
-/

namespace Panini.Whole.Nitya

structure Episode where
  root : Root
  actor : Nat
  start : Nat
  extra : Nat := 0
  primary : Bool := true
  deriving DecidableEq, Repr

def width (e : Episode) := e.extra + 1
def duration (l : List Episode) := (l.map width).sum

theorem advance (e : Episode) (l : List Episode) :
    duration (e :: l) = width e + duration l := by simp [duration]

def Fits (x : Event) (t : Nat) (e : Episode) :=
  e.actor = x.actor ∧ e.root = x.root ∧ e.start = t

def Aligned (x : Event) (t : Nat) (l : List Episode) :=
  ∀ a e b, l = a ++ e :: b → Fits x (t + duration a) e

def scan (x : Event) : Nat → List Episode → Bool
  | _,[] => true
  | t,e :: l => e.start == t && e.actor == x.actor && e.root == x.root &&
      scan x (e.start + width e) l

theorem clock (x : Event) (t : Nat) (l : List Episode) :
    scan x t l = true ↔ Aligned x t l := by
  induction l generalizing t with
  | nil =>
    simp only [scan,true_iff]
    rintro a e b k
    cases a <;> simp at k
  | cons e l ih =>
    simp only [scan,Bool.and_eq_true,beq_iff_eq,ih]
    constructor
    · rintro ⟨⟨⟨h,f⟩,g⟩,m⟩ (_|⟨z,a⟩) u b k
      · cases k
        exact ⟨f,g,by simpa [duration] using h⟩
      · obtain ⟨rfl,eq⟩ := List.cons.inj k
        rw [advance,← Nat.add_assoc]
        exact h ▸ m a u b eq
    · intro h
      obtain ⟨f,g,k⟩ := h [] e l rfl
      simp [duration] at k
      refine ⟨⟨⟨k,f⟩,g⟩,fun a u b eq => ?_⟩
      rw [k,Nat.add_assoc,← advance]
      exact h (e :: a) u b (by simp [eq])

def Covers (e : Episode) (now : Nat) :=
  e.start ≤ now ∧ now < e.start + width e

def Current (l : List Episode) (now : Nat) :=
  ∃ e ∈ l, Covers e now

theorem range (x : Event) (t : Nat) (l : List Episode) (now : Nat)
    (h : Aligned x t l) :
    Current l now ↔ t ≤ now ∧ now < t + duration l := by
  rw [← clock] at h
  induction l generalizing t with
  | nil => simp [Current,duration]
  | cons e l ih =>
    simp only [scan,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨rfl,_⟩,_⟩,m⟩ := h
    rw [advance,← Nat.add_assoc]
    have k := ih _ m
    have split : Current (e :: l) now ↔ Covers e now ∨ Current l now := by
      simp only [Current,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    rw [split,k,Covers]
    omega

theorem unique (x : Event) (t : Nat) (l : List Episode) (now : Nat)
    (h : Aligned x t l) {e f : Episode} (u : e ∈ l) (v : f ∈ l)
    (i : Covers e now) (j : Covers f now) : e = f := by
  rw [← clock] at h
  induction l generalizing t with
  | nil => contradiction
  | cons z l ih =>
    simp only [scan,Bool.and_eq_true] at h
    have k := (range x _ l now ((clock ..).mp h.2)).mp
    simp only [List.mem_cons] at u v
    rcases u with rfl|ue <;> rcases v with rfl|vf
    · rfl
    · exact False.elim (Nat.not_le_of_lt i.2 (k ⟨_,vf,j⟩).1)
    · exact False.elim (Nat.not_le_of_lt j.2 (k ⟨_,ue,i⟩).1)
    · exact ih _ h.2 ue vf

end Panini.Whole.Nitya
