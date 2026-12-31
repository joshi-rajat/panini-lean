import Panini.Whole.LineSystem

/-!
# Choose an arbitrary schedule and target spelling independently

A schedule names the positions, counting from zero. At every
intermediate state every remaining position is executable. The
following equivalence covers arbitrary orders, including omissions
and repetitions of indices and out-of-range proposals.
-/

namespace Panini.Whole.Line
open Integration

def Realizes (s : State) (o : List Nat) (w : String) :=
  ∃ tr t, (tr,t) ∈ Engine.runs system s ∧ tr.map Prod.fst = o ∧ display t = w

theorem build (o : List Nat) (s : State) (w : String)
    (p : o.Perm (pending s)) (u : w ∈ texts s) : Realizes s o w := by
  induction o generalizing s with
  | nil =>
    have k : pending s = [] := List.Perm.eq_nil p.symm
    rw [finish _ k] at u
    exact ⟨[],s,Engine.mem_runs.mpr (.stop ((stop _).mpr k)),rfl,(List.mem_singleton.mp u).symm⟩
  | cons i o ih =>
    obtain ⟨t,j,m⟩ := keep (p.mem_iff.mp List.mem_cons_self) u
    have v := (p.trans (moves j)).cons_inv
    obtain ⟨tr,f,l,rfl,rfl⟩ := ih t v m
    exact ⟨(i,t) :: tr,f,Engine.mem_runs.mpr (.step ((move ..).mpr j)
      (Engine.mem_runs.mp l)),rfl,rfl⟩

theorem schedules (s : State) (o : List Nat) (w : String) :
    Realizes s o w ↔ o.Perm (pending s) ∧ w ∈ texts s := by
  constructor
  · rintro ⟨_,_,h,rfl,rfl⟩
    exact complete (Engine.mem_runs.mp h)
  · exact fun ⟨p,u⟩ => build _ _ _ p u

theorem all_orders (xs : List Entry) (o : List Nat) (w : String) :
    Realizes (initial xs) o w ↔ o.Perm (List.range xs.length) ∧ w ∈ texts (initial xs) := by
  rw [schedules,numbered]

theorem unique {s t u : State} {tr v : Trace}
    (h : Engine.Legal system s tr t) (k : Engine.Legal system s v u)
    (e : tr.map Prod.fst = v.map Prod.fst) (m : display t = display u) :
    tr = v ∧ t = u := by
  induction h generalizing v u with
  | stop =>
    cases k with
    | stop => exact ⟨rfl,rfl⟩
    | step => contradiction
  | step j l ih =>
    cases k with
    | stop => contradiction
    | step p q =>
      obtain ⟨rfl,b⟩ := List.cons.inj e
      have y := (complete q).2
      rw [← m] at y
      have z := select ((move ..).mp j) ((move ..).mp p) (complete l).2 y
      cases z
      obtain ⟨rfl,rfl⟩ := ih q b m
      exact ⟨rfl,rfl⟩

end Panini.Whole.Line
