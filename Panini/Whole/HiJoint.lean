import Panini.Whole.HiGuard
import Panini.Whole.HiMasks

namespace Panini.Whole.CausalHi
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

def Each : List Site → List Contour → Prop
  | [],[] => True
  | x :: xs,p :: ps => permits x p ∧ Each xs ps
  | _,_ => False

def unchanged (xs : List Site) (ps : List Contour) :=
  ∃ t ∈ List.zipWith row xs ps, Keeps t.q

def Joint (w : Word) (xs : List Site) (ps : List Contour) :=
  (∀ x ∈ xs, Prepared x) ∧ Each xs ps ∧
    CorrelatedSpec ⟨w,List.zipWith row xs ps⟩

theorem transport {xs : List Site} {ps : List Contour} (h : Each xs ps)
    (P : Correlate → Prop) (k : ∀ x p, permits x p → (P (row x p) ↔ P (keep x))) :
    (∀ t ∈ List.zipWith row xs ps, P t) ↔ ∀ t ∈ xs.map keep, P t := by
  induction xs generalizing ps with
  | nil => simp
  | cons x xs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      rw [List.zipWith_cons_cons,List.map_cons,List.forall_mem_cons,List.forall_mem_cons,
        k x p h.1,ih h.2]


theorem side {xs : List Site} {ps : List Contour} (h : Each xs ps) (s : Side) :
    (∃ t ∈ List.zipWith row xs ps, t.side = s) ↔ ∃ t ∈ xs.map keep, t.side = s := by
  have u := transport h (fun t => t.side ≠ s) (fun _ _ _ => Iff.rfl)
  simpa [-List.mem_map] using not_congr u

theorem compatible_with (w : Word) (x : Site) (p : Contour) (h : permits x p) :
    Compatible w (row x p) ↔ Compatible w (keep x) := by
  have t : Choice (row x p).q := by
    rcases h with a|a
    · exact .inl a
    · have e := ((lowered ..).mp a).1
      exact .inr (by simp [Low,row,e,nighata])
  have u : Choice (keep x).q := .inl rfl
  unfold Choice at t u
  simp only [Compatible,t,u,and_true]
  rfl

theorem correlate (w : Word) {xs : List Site} {ps : List Contour} (h : Each xs ps) :
    CorrelatedSpec ⟨w,List.zipWith row xs ps⟩ ↔
    CorrelatedSpec ⟨w,xs.map keep⟩ ∧ unchanged xs ps := by
  simp only [CorrelatedSpec,side h,transport h (Compatible w) (compatible_with w),unchanged]
  constructor
  · rintro ⟨a,b,c,d,e,f,g⟩
    obtain ⟨t,k,ds⟩ := d
    have j : Keeps t.q := by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp k
      rfl
    exact ⟨⟨a,b,c,⟨t,k,ds⟩,e,f,t,k,j⟩,g⟩
  · rintro ⟨⟨a,b,c,d,e,f,_⟩,g⟩
    exact ⟨a,b,c,d,e,f,g⟩

theorem reduce (w : Word) (xs : List Site) (ps : List Contour) :
    Joint w xs ps ↔ Eligible w xs ∧ Each xs ps ∧ unchanged xs ps := by
  constructor
  · rintro ⟨a,b,c⟩
    obtain ⟨d,e⟩ := (correlate w b).mp c
    exact ⟨⟨a,d⟩,b,e⟩
  · rintro ⟨⟨a,d⟩,b,e⟩
    exact ⟨a,b,(correlate w b).mpr ⟨d,e⟩⟩

end Panini.Whole.CausalHi
