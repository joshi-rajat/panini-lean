import Panini.Whole.AdhyaPairs

/-!
# Forgetting the contour requires a third target

Permit one common contour to be chosen after the descriptions are
given. A common degree now exists exactly when it exists on every
triple. Lists may include repeated target identifiers.
-/

namespace Panini.Whole.Adhya
open Batch
open Nitya (Level)

def Blind (x : Input) (a : Bool) := ∃ ts, Any {x with tones := ts} a

def Pairs (x : Input) :=
  ∀ i ∈ x.scene.targets, ∀ j ∈ x.scene.targets,
    ∃ l, Supports x i l ∧ Supports x j l

def Triples (x : Input) :=
  ∀ i ∈ x.scene.targets, ∀ j ∈ x.scene.targets, ∀ k ∈ x.scene.targets,
    ∃ l, Supports x i l ∧ Supports x j l ∧ Supports x k l

theorem blind_iff (x : Input) (a : Bool) :
    Blind x a ↔ Background x ∧ ∃ l, Common x l := by
  constructor
  · rintro ⟨ts,h⟩
    obtain ⟨b,l,_,g⟩ := (enabled ..).mp h
    exact ⟨b,l,g⟩
  · rintro ⟨b,l,h⟩
    exact ⟨List.replicate (count x.quality l) .anudatta,(enabled ..).mpr
      ⟨b,l,List.length_replicate,h⟩⟩

theorem three_targets (x : Input) (a : Bool) :
    Blind x a ↔ Background x ∧ Triples x := by
  rw [blind_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨l,h⟩ i u j v k w
    exact ⟨l,h i u,h j v,h k w⟩
  · intro t
    by_cases a : Common x .bare
    · exact ⟨_,a⟩
    by_cases b : Common x .more
    · exact ⟨_,b⟩
    by_cases c : Common x .most
    · exact ⟨_,c⟩
    obtain ⟨i,u,r⟩ := missing _ _ a
    obtain ⟨j,v,s⟩ := missing _ _ b
    obtain ⟨k,w,z⟩ := missing _ _ c
    obtain ⟨l,p,q,d⟩ := t i u j v k w
    cases l
    · exact (r p).elim
    · exact (s q).elim
    · exact (z d).elim

def triangle : Input :=
  let x := sample .wealthy .aa .more
  {x with
   scene := ⟨[1,2,3],[(key x,1),(key x,2),(key x,3)]⟩,
   readings := [(1,Nitya.scale .more),(1,Nitya.scale .most),
                (2,Nitya.scale .bare),(2,Nitya.scale .most),
                (3,Nitya.scale .bare),(3,Nitya.scale .more)]}

def readings (i : Nat) : List Level :=
  if i = 1 then [.more,.most] else if i = 2 then [.bare,.most] else [.bare,.more]

theorem triangle_row (i : Nat) (h : i ∈ triangle.scene.targets) (l : Level) :
    Supports triangle i l ↔ l ∈ readings i := by
  rw [← supports]
  change i ∈ [1,2,3] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> cases l <;> decide

theorem sharp_three (a : Bool) :
    Background triangle ∧ Pairs triangle ∧ ¬Blind triangle a := by
  have h₁ : 1 ∈ triangle.scene.targets := by decide
  have h₂ : 2 ∈ triangle.scene.targets := by decide
  have h₃ : 3 ∈ triangle.scene.targets := by decide
  refine ⟨?_,?_,?_⟩
  · refine ⟨Naya.sample_ok ..,(simple_iff ..).mp rfl,(checked true _ .more).mp rfl,?_⟩
    exact ((Vipsa.accepted triangle.scene (key triangle) (unit triangle)
      (suffix .more) (echo triangle .more)).mp rfl).1
  · intro i u j v
    have k : ∃ l, l ∈ readings i ∧ l ∈ readings j := by
      unfold readings
      split <;> split <;> try split <;> try split
      all_goals first | exact ⟨.more,by decide⟩ | exact ⟨.most,by decide⟩ | exact ⟨.bare,by decide⟩
    obtain ⟨l,p,q⟩ := k
    exact ⟨l,(triangle_row i u l).mpr p,(triangle_row j v l).mpr q⟩
  · intro h
    obtain ⟨l,p,q,d⟩ := ((three_targets ..).mp h).2 1 h₁ 2 h₂ 3 h₃
    rw [triangle_row _ h₁] at p
    rw [triangle_row _ h₂] at q
    rw [triangle_row _ h₃] at d
    cases l <;> simp [readings] at p q d

end Panini.Whole.Adhya
