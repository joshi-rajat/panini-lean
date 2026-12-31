import Panini.Whole.Ranked

/-!
# Removing internal state names from a proof of correctness

The surface relation can range over many more configurations than the
internal machine. Prove the one-step property for *any* proposed successor
there. Checking only pairs of states already in the machine could miss
an unrepresented branch.
-/

namespace Panini.Whole
open Integration
variable {S T R : Type}

structure Represents (a : Rules S R) (b : Rules T R) (f : S → T) : Prop where
  next : ∀ s r y, b.step (f s) r y ↔ ∃ t, a.step s r t ∧ f t = y
  final : ∀ s, b.finished (f s) ↔ a.finished s

def convert (f : S → T) (tr : Engine.Trace S R) : Engine.Trace T R :=
  tr.map fun e => (e.1,f e.2)

namespace Represents
variable {a : Rules S R} {b : Rules T R} {f : S → T} (rep : Represents a b f)
include rep

theorem project {s t path} (h : a.Complete s path t) :
    b.Complete (f s) (convert f path) (f t) := by
  induction h with
  | done k => exact .done ((rep.final _).mpr k)
  | cons k _ ih => exact .cons ((rep.next _ _ _).mpr ⟨_,k,rfl⟩) ih

theorem represent_prefix {x y path} (h : b.Prefix x path y) :
    ∀ s, f s = x → ∃ tr t, a.Prefix s tr t ∧ convert f tr = path ∧ f t = y := by
  induction h with
  | nil =>
    rintro s rfl
    exact ⟨[],s,.nil,rfl,rfl⟩
  | @cons x r z path y k _ ih =>
    rintro s rfl
    obtain ⟨u,step,hu⟩ := (rep.next _ _ _).mp k
    obtain ⟨tr,t,hp,htr,ht⟩ := ih u hu
    exact ⟨(r,u)::tr,t,.cons step hp,by simp [convert,hu,← htr],ht⟩

theorem lift {s y path} (h : b.Complete (f s) path y) :
    ∃ tr t, a.Complete s tr t ∧ convert f tr = path ∧ f t = y := by
  obtain ⟨tr,t,hp,htr,rfl⟩ := rep.represent_prefix h.ends.1 s rfl
  have last := (rep.final _).mp h.ends.2
  have finished := hp.append (Rules.Complete.done last)
  rw [List.append_nil] at finished
  exact ⟨tr,t,finished,htr,rfl⟩

variable {g : Engine.System S R} (ok : Implements g a)
include ok

theorem exact (s : S) (path : Engine.Trace T R) (y : T) :
    b.Complete (f s) path y ↔
      ∃ tr t, (tr,t) ∈ Engine.runs g s ∧ convert f tr = path ∧ f t = y := by
  simp only [ok.exact_runs]
  constructor
  · exact rep.lift
  · rintro ⟨tr,t,h,rfl,rfl⟩
    exact rep.project h

theorem extend {s y path} (h : b.Prefix (f s) path y) :
    ∃ tail z, b.Complete y tail z ∧ b.Complete (f s) (path ++ tail) z ∧
      path.length + tail.length ≤ g.rank s := by
  obtain ⟨tr,t,hp,rfl,rfl⟩ := rep.represent_prefix h s rfl
  obtain ⟨u,v,endRun,_⟩ := ok.extend hp
  have d := rep.project endRun
  refine ⟨convert f u,f v,d,h.append d,?_⟩
  have bd := ok.bound (hp.append endRun).ends.1
  simp only [convert,List.length_map]
  rw [List.length_append] at bd
  omega

theorem no_infinite {s} (states : Nat → T) (initial : states 0 = f s) :
    ¬∀ n, ∃ r, b.step (states n) r (states (n+1)) := by
  intro h
  have limit (n : Nat) : ∃ t, f t = states n ∧ g.rank t + n ≤ g.rank s := by
    induction n with
    | zero => exact ⟨s,initial.symm,by simp⟩
    | succ n ih =>
      obtain ⟨t,ht,l⟩ := ih
      obtain ⟨r,hs⟩ := h n
      rw [← ht] at hs
      obtain ⟨u,move,eq⟩ := (rep.next _ _ _).mp hs
      have := ok.terminates move
      exact ⟨u,eq,by omega⟩
  obtain ⟨t,_,l⟩ := limit (g.rank s + 1)
  omega

end Represents
end Panini.Whole
