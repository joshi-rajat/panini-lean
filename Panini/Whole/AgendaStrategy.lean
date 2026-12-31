import Panini.Whole.AgendaEdit

/-!
# No dead branch after any permitted decision

The next position may depend on the records just written. A strategy
owes one property. When work remains it must point to an open cell.
-/

namespace Panini.Whole.Agenda
open Bhuj (Main Choice)
open Integration

theorem progress {x : Main} {s t : State} {i : Nat}
    (m : t ∈ edits x s i) (v : Viable x s) : Viable x t := by
  induction s generalizing t i with
  | nil => simp [edits] at m
  | cons a s ih =>
    rcases a with ⟨b,r⟩
    obtain ⟨_|⟨c,cs⟩,h⟩ := v
    · contradiction
    obtain ⟨⟨ys,d,f⟩,q⟩ := h
    cases i with
    | zero =>
      cases r with
      | some => simp [edits] at m
      | none =>
        obtain ⟨e,k,z,o,g,rfl⟩ := (now ..).mp m
        obtain rfl := Option.some.inj (o.symm.trans (predicts ⟨cs,q⟩))
        exact ⟨k::cs,⟨z,g,.inr rfl⟩,q⟩
    | succ i =>
      rw [edits] at m
      obtain ⟨z,u,rfl⟩ := List.mem_map.mp m
      obtain ⟨ds,t⟩ := ih u ⟨cs,q⟩
      rw [(change u).2.1] at d
      exact ⟨c::ds,⟨ys,d,f⟩,t⟩

theorem positive {s : State} {i : Nat} (p : Pending s i) : 0 < rank s := by
  induction s generalizing i with
  | nil => contradiction
  | cons a s ih =>
    rcases a with ⟨b,r⟩
    cases i with
    | zero =>
      have : r = none := p
      simp [rank,this]
      omega
    | succ i => exact Nat.add_pos_right _ (ih p)

structure Strategy where
  pick : State → Nat
  openCell : ∀ s, 0 < rank s → Pending s (pick s)

def first : State → Nat
  | [] => 0
  | (_,none) :: _ => 0
  | (_,some _) :: s => first s + 1

def left : Strategy where
  pick := first
  openCell s := by
    induction s with
    | nil => simp [rank]
    | cons a s ih =>
      rcases a with ⟨b,_|r⟩
      · exact fun _ => rfl
      · simpa [first,Pending,rank] using ih

def step (x : Main) (p : Strategy) (s : State) := edits x s (p.pick s)

def system (x : Main) (p : Strategy) : Engine.System State Nat where
  next s := (step x p s).map (p.pick s,·)
  rank := rank
  decreases s i t m := by
    obtain ⟨_,h,rfl,rfl⟩ := by simpa only [List.mem_map,Prod.mk.injEq] using m
    have q := (change h).2.2
    omega

theorem chosen (x : Main) (p : Strategy) (s t : State) (i : Nat) :
    (i,t) ∈ (system x p).next s ↔ i = p.pick s ∧ t ∈ step x p s := by
  simp only [system,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,m,rfl,rfl⟩
    exact ⟨rfl,m⟩
  · rintro ⟨rfl,m⟩
    exact ⟨_,m,rfl,rfl⟩

theorem stop {x : Main} {s : State} (p : Strategy) (v : Viable x s) :
    (system x p).next s = [] ↔ rank s = 0 := by
  constructor
  · intro h
    apply Nat.eq_zero_of_not_pos
    intro a
    obtain ⟨cs,q⟩ := v
    obtain ⟨t,m,_⟩ := keep (p.openCell s a) q
    exact List.ne_nil_of_mem ((chosen ..).mpr ⟨rfl,m⟩) h
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨i,t⟩ b
    obtain ⟨rfl,m⟩ := (chosen ..).mp b
    exact (Nat.ne_of_gt (positive (change m).1)) h

end Panini.Whole.Agenda
