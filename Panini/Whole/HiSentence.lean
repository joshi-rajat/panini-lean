import Panini.Whole.HiSpan

namespace Panini.Whole.CausalHi
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

/-!
# Entry requirements in terms of the raw series

Check the effective predecessor, the two roles and each finite
member. A word before the marker can add independent protection
but cannot change whether the correlation itself is in scope.
-/

def Next (l : List Term) (t : Term) : Prop :=
  let near := Calls.bare (l.flatMap block ++ t.gap).reverse
  near = [] ∨ ∃ w ws, near = w :: ws ∧ w.kind ≠ .tin

def Member (l : List Term) (t : Term) :=
  t.word.kind = .tin ∧ t.word.vocative = false ∧ t.opening = .internal ∧
  (t.side = .reason ∨ t.side = .consequence) ∧ Next l t

def Series (xs : List Term) :=
  (∃ t ∈ xs, t.side = .reason) ∧ (∃ t ∈ xs, t.side = .consequence) ∧
    ∀ l t r, xs = l ++ t :: r → Member l t

theorem prepared_iff (x : Site) :
    Prepared x ↔ Tin.Valid x.verb ∧ Candidate (Tin.actual x.verb) := by
  simp [← prepared,ready,Tin.proposal,Tin.Valid,and_assoc]

theorem member (c : Context) (l : List Term) (t : Term) (r : List Term) :
    Prepared (build c l t r) ∧
      ((build c l t r).side = .reason ∨ (build c l t r).side = .consequence) ↔ Member l t := by
  rw [prepared_iff]
  simp only [Tin.Valid,Candidate,Tin.actual,Tin.frame,build,Member,Next,bare_append]
  cases Calls.bare (l.flatMap block ++ t.gap).reverse <;>
    simp [Calls.bare,Calls.internal,marker,hi,and_assoc,and_comm,and_left_comm]

theorem roles (c : Context) (xs : List Term) (s : Side) :
    (∃ u ∈ (sites c xs).map keep, u.side = s) ↔ ∃ t ∈ xs, t.side = s := by
  constructor
  · rintro ⟨u,a,h⟩
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp a
    obtain ⟨l,t,r,e,rfl⟩ := (all_sites ..).mp j
    exact ⟨t,by simp [e],h⟩
  · rintro ⟨t,a,h⟩
    obtain ⟨l,r,e⟩ := List.mem_iff_append.mp a
    have k : build c l t r ∈ sites c xs :=
      (all_sites ..).mpr ⟨l,t,r,e,by simp⟩
    exact ⟨_,List.mem_map_of_mem k,h⟩

theorem domain (c : Context) (xs : List Term) :
    Eligible hi (sites c xs) ↔ Series xs := by
  constructor
  · rintro ⟨p,_,_,_,a,b,k,_⟩
    refine ⟨(roles ..).mp a,(roles ..).mp b,?_⟩
    intro l t r e
    have u : build c l t r ∈ sites c xs :=
      (all_sites ..).mpr ⟨l,t,r,e,by simp⟩
    exact (member ..).mp ⟨p _ u,(k _ (List.mem_map_of_mem u)).2.2.1⟩
  · rintro ⟨a,b,h⟩
    have v (x : Site) (u : x ∈ sites c xs) :
        Prepared x ∧ (x.side = .reason ∨ x.side = .consequence) := by
      obtain ⟨l,t,r,e,rfl⟩ := (all_sites ..).mp u
      rw [List.nil_append]
      exact (member ..).mpr (h l t r e)
    have d := (roles c xs .reason).mpr a
    refine ⟨fun x u => (v x u).1,rfl,rfl,rfl,d,(roles ..).mpr b,?_,?_⟩
    · intro u hu
      obtain ⟨x,k,rfl⟩ := List.mem_map.mp hu
      have a := (prepared_iff x).mp (v x k).1
      have j : (Tin.actual x.verb).vedic = true := by
        obtain ⟨_,_,_,_,rfl⟩ := (all_sites ..).mp k
        rfl
      exact ⟨a.2,j,(v x k).2,same_marker c xs x k,.inl rfl⟩
    · obtain ⟨u,k,_⟩ := d
      refine ⟨u,k,?_⟩
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
      rfl

theorem live (c : Context) (xs : List Term) :
    0 < count hi (sites c xs) ↔ Series xs := (nonzero ..).trans (domain ..)

theorem available (c d : Context) (xs : List Term) :
    check hi (sites c xs) = check hi (sites d xs) := by
  apply Bool.eq_iff_iff.mpr
  rw [eligible,eligible,domain,domain]


theorem gap (l : List Term) (u t : Term) (a : u.word.kind = .tin)
    (b : u.word.vocative = false) :
    Next (l ++ [u]) t ↔
      ∃ w ws, Calls.bare t.gap.reverse = w :: ws ∧ w.kind ≠ .tin := by
  unfold Next
  simp only [List.reverse_append,bare_append,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,block,List.reverse_cons,List.reverse_nil]
  cases Calls.bare t.gap.reverse <;> simp [Calls.bare,Calls.internal,a,b]

theorem multiple {xs : List Term} (h : Series xs) : 2 ≤ xs.length := by
  obtain ⟨⟨x,u,a⟩,⟨y,v,b⟩,_⟩ := h
  cases xs with
  | nil => contradiction
  | cons t ts =>
    cases ts
    · obtain rfl := List.mem_singleton.mp u
      obtain rfl := List.mem_singleton.mp v
      rw [a] at b
      contradiction
    · simp

end Panini.Whole.CausalHi
