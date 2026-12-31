import Panini.Whole.LineRead

/-!
# Recover the exact derivation for a proposed order and text

No call to the exhaustive engine appears in replay. A lookup
examines only the children for the requested position, checks
the target and recurses once on the selected state.
-/

namespace Panini.Whole.Line
open Integration

def replay : State → List Nat → String → Option (Trace × State)
  | s,[],w => if (pending s).isEmpty && display s == w then some ([],s) else none
  | s,i :: o,w => do
    let t ← pick s i w
    let r ← replay t o w
    return ((i,t) :: r.1,r.2)

theorem sound {s t : State} {tr : Trace} {o : List Nat} {w : String}
    (h : replay s o w = some (tr,t)) :
    Engine.Legal system s tr t ∧ tr.map Prod.fst = o ∧ display t = w := by
  induction o generalizing tr s with
  | nil =>
    rw [replay] at h
    split at h
    · rename_i k
      simp only [Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at k
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨.stop ((stop _).mpr k.1),rfl,k.2⟩
    · contradiction
  | cons i o ih =>
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some,pure,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨u,k,⟨l,f⟩,a,rfl,e⟩ := h
    change f = t at e
    subst f
    obtain ⟨m,rfl,rfl⟩ := ih a
    exact ⟨.step ((move ..).mpr ((picked ..).mp k).1) m,rfl,rfl⟩

theorem reconstruct {s t : State} {tr : Trace} (h : Engine.Legal system s tr t) :
    replay s (tr.map Prod.fst) (display t) = some (tr,t) := by
  induction h with
  | stop e => simp [replay,(stop _).mp e]
  | step j p ih =>
    have f := (picked ..).mpr ⟨(move ..).mp j,(complete p).2⟩
    simp [replay,f,ih]

theorem replay_iff (s : State) (o : List Nat) (w : String) (tr : Trace) (t : State) :
    replay s o w = some (tr,t) ↔
    (tr,t) ∈ Engine.runs system s ∧ tr.map Prod.fst = o ∧ display t = w := by
  rw [Engine.mem_runs]
  exact ⟨sound,fun ⟨k,j,h⟩ => by rw [← j,← h]; exact reconstruct k⟩

theorem success (s : State) (o : List Nat) (w : String) :
    (replay s o w).isSome = true ↔ o.Perm (pending s) ∧ read s w.data = true := by
  rw [scan,← schedules]
  simp only [Option.isSome_iff_exists,Prod.exists,replay_iff,Realizes]

end Panini.Whole.Line
