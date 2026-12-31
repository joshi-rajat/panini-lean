import Panini.Whole.HiJoint

namespace Panini.Whole.CausalHi
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

def bits (xs : List Site) := xs.map free

def decode (xs : List Site) (vs : List Bool) := List.zipWith emit xs vs

def encode (xs : List Site) (ps : List Contour) :=
  List.zipWith (fun x p => p == x.verb.contour) xs ps

theorem decoded {xs : List Site} {vs : List Bool} (h : Fits (bits xs) vs) :
    Each xs (decode xs vs) ∧ encode xs (decode xs vs) = vs ∧
    (unchanged xs (decode xs vs) ↔ true ∈ vs) := by
  induction xs generalizing vs with
  | nil =>
    cases vs with
    | nil => simp [decode,Each,encode,unchanged]
    | cons => contradiction
  | cons x xs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      have a : v = false → free x = true := h.1
      obtain ⟨b,e,k⟩ := ih h.2
      have eq : (emit x v == x.verb.contour) = v :=
        Bool.eq_iff_iff.mpr (beq_iff_eq.trans (decides _ _ a))
      change Each (x :: xs) (emit x v :: decode xs vs) ∧
        (emit x v == x.verb.contour) :: encode xs (decode xs vs) = v :: vs ∧ _
      refine ⟨⟨(outcome ..).mpr ⟨v,a,rfl⟩,b⟩,by rw [eq,e],?_⟩
      have c : Keeps (row x (emit x v)).q ↔ v = true := decides _ _ a
      change unchanged (x :: xs) (emit x v :: decode xs vs) ↔ _
      rw [unchanged,List.zipWith_cons_cons,List.mem_cons]
      constructor
      · rintro ⟨t,h,j⟩
        rcases List.mem_cons.mp h with rfl | l
        · exact .inl (c.mp j).symm
        · exact .inr (k.mp ⟨t,l,j⟩)
      · rintro (l|l)
        · exact ⟨_,List.mem_cons_self,(c.mpr l.symm)⟩
        · obtain ⟨t,h,j⟩ := k.mpr l
          exact ⟨t,List.mem_cons_of_mem _ h,j⟩

theorem encoded {xs : List Site} {ps : List Contour} (h : Each xs ps) :
    Fits (bits xs) (encode xs ps) ∧ decode xs (encode xs ps) = ps := by
  induction xs generalizing ps with
  | nil =>
    cases ps with
    | nil => exact ⟨trivial,rfl⟩
    | cons => contradiction
  | cons x xs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨f,d⟩ := ih h.2
      obtain ⟨b,k,rfl⟩ := (outcome ..).mp h.1
      have e : (emit x b == x.verb.contour) = b :=
        Bool.eq_iff_iff.mpr (beq_iff_eq.trans (decides _ _ k))
      simp only [bits,encode,decode,List.map_cons,List.zipWith_cons_cons,e,Fits,
        List.cons.injEq,true_and] at *
      exact ⟨⟨k,f⟩,d⟩

def contours (w : Word) (xs : List Site) : List (List Contour) :=
  if check w xs then (masks true (bits xs)).map (decode xs) else []

theorem exact (w : Word) (xs : List Site) (ps : List Contour) :
    ps ∈ contours w xs ↔ Joint w xs ps := by
  rw [reduce,contours]
  by_cases h : check w xs = true
  · rw [if_pos h,List.mem_map,and_iff_right ((eligible ..).mp h)]
    constructor
    · rintro ⟨vs,m,rfl⟩
      obtain ⟨a,k⟩ := (allowed ..).mp m
      exact ⟨(decoded a).1,(decoded a).2.2.mpr (k rfl)⟩
    · rintro ⟨a,k⟩
      obtain ⟨f,d⟩ := encoded a
      refine ⟨_,(allowed ..).mpr ⟨f,fun _ => (decoded f).2.2.mp ?_⟩,d⟩
      rw [d]
      exact k
  · simp [h,← eligible]

theorem unique (w : Word) (xs : List Site) : (contours w xs).Nodup := by
  unfold contours
  split
  · rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (distinct true (bits xs))
    intro a b ha hb ne e
    have l := (decoded ((allowed ..).mp ha).1).2.1
    have r := (decoded ((allowed ..).mp hb).1).2.1
    exact ne (l.symm.trans ((congrArg (encode xs) e).trans r))
  · exact List.nodup_nil

end Panini.Whole.CausalHi
