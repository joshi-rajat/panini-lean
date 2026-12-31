import Panini.Whole.KharPositive

/-!
# What a single realized edge can tell us

Condition on the observation actually being possible. The question
and the presence of the assimilated s are sufficient to decide which
other rankings can give this same character here.
-/

namespace Panini.Whole.Khar

abbrev Test := Probe × Bool

def record (i : Window) (z : Char) : Test :=
  (question i,z == realize i.right .dental)

def accepts (s : Behavior) (t : Test) :=
  t.1 == .fixed || (report s t.1).contains (if t.2 then .dental else .keep)

def possible (c : Class) (q : Bool) (m : Mark) : Bool :=
  c != .other && match m with
  | .dental => true
  | .keep => q || c != .ordinary
  | .back => !q && c == .back
  | .lip => !q && c == .lip

theorem factor (s : Behavior) (c : Class) (q : Bool) (m : Mark) :
    m ∈ (forecast s c q).2 ↔
      possible c q m = true ∧ accepts s (probe c q,m == .dental) = true := by
  obtain ⟨o,b⟩ := s
  cases c <;> cases q <;> cases m <;> simp [forecast,possible,accepts,report,probe,ordinary]
  all_goals cases b <;> cases o <;> decide

theorem explains {p : Rank} {i : Window} {z : Char}
    (a : z ∈ (grammar p).outputs i) (q : Rank) :
    z ∈ (grammar q).outputs i ↔ accepts (behavior q) (record i z) = true := by
  rw [writes] at a
  obtain ⟨m,h,rfl⟩ := List.mem_map.mp a
  have e : (realize i.right m == realize i.right .dental) = (m == .dental) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,recover]
  rw [identifies,factor,and_iff_right ((factor ..).mp h).1,record,e]
  rfl

def log (xs : Data) := xs.map (fun t => record t.1 t.2)

def Can (s : Behavior) (ts : List Test) :=
  ∀ t ∈ ts, accepts s t = true

theorem explains_all {p xs} (a : Fits p xs) (q : Rank) :
    Fits q xs ↔ Can (behavior q) (log xs) := by
  simp only [Fits,Can,log,List.forall_mem_map,Prod.forall]
  exact forall_congr' fun i => forall_congr' fun z =>
    forall_congr' fun h => explains (a i z h) q

end Panini.Whole.Khar
