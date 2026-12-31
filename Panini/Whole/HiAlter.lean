import Panini.Whole.HiBounds

namespace Panini.Whole.CausalHi
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

/-!
# Varying intrinsic contours without changing any word or link

Keep the first j input tracks and lower the rest, preserving the
number of vowels on each verb. These are mathematical probes,
without a presumption that every input pitch occurs in recitation.
-/

def modify (j : Nat) (p : Contour) := if j = 0 then nighata p else p

def alter (j : Nat) (t : Term) : Term := {t with pitch := modify j t.pitch}

def retune (j : Nat) : List Term → List Term
  | [] => []
  | t :: ts => alter j t :: retune (j-1) ts

def change (j : Nat) (x : Site) : Site :=
  {x with verb := {x.verb with contour := modify j x.verb.contour}}

def amend (j : Nat) : List Site → List Site
  | [] => []
  | x :: xs => change j x :: amend (j-1) xs

theorem fixed_words (ts : List Term) (j : Nat) :
    (retune j ts).flatMap block = ts.flatMap block ∧
    (retune j ts).length = ts.length ∧
    (retune j ts).map (fun t => t.pitch.length) = ts.map (fun t => t.pitch.length) := by
  induction ts generalizing j with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons t ts ih =>
    have e : block (alter j t) = block t := rfl
    have u : (alter j t).pitch.length = t.pitch.length := by
      cases j <;> simp [alter,modify,nighata]
    simp only [retune,List.flatMap_cons,List.length_cons,List.map_cons,e,u,
      (ih (j-1)).1,(ih (j-1)).2.1,(ih (j-1)).2.2,and_self]

theorem fixed_span (c : Context) (ts : List Term) (j : Nat) :
    sites c (retune j ts) = amend j (sites c ts) := by
  suffices h : ∀ (k : Nat) (a b : List Term) (us : List Term),
      a.flatMap block = b.flatMap block → a.length = b.length →
      scan c a (retune k us) = amend k (scan c b us) from h j [] [] ts rfl rfl
  intro k a b us
  induction us generalizing k a b with
  | nil => intros; rfl
  | cons t us ih =>
    intro e d
    rw [retune,scan,scan,amend,List.cons.injEq]
    have h := fixed_words us (k-1)
    constructor
    · simp only [build,e,d,h.1,h.2.1,alter,change]
    · exact ih _ _ _ (by simp only [List.flatMap_append,e]; rfl) (by simp [d])

theorem prepared_change (x : Site) (j : Nat) :
    Prepared (change j x) ↔ Prepared x := by rw [prepared_iff,prepared_iff]; rfl

theorem same_role (s : Side) (xs : List Site) (j : Nat) :
    (∃ t ∈ (amend j xs).map keep, t.side = s) ↔ ∃ t ∈ xs.map keep, t.side = s := by
  induction xs generalizing j with
  | nil => simp [amend]
  | cons x xs ih =>
    simp only [amend,List.map_cons,List.mem_cons,or_and_right,exists_or,exists_eq_left,ih]
    rfl

theorem every (P : Site → Prop) (h : ∀ j x, P (change j x) ↔ P x)
    (xs : List Site) (j : Nat) :
    (∀ x ∈ amend j xs, P x) ↔ ∀ x ∈ xs, P x := by
  induction xs generalizing j with
  | nil => simp [amend]
  | cons x xs ih => simp only [amend,List.forall_mem_cons,h,ih]

theorem same_test (w : Word) (xs : List Site) (j : Nat) :
    Eligible w (amend j xs) ↔ Eligible w xs := by
  have a (k : Nat) (x : Site) : Compatible w (keep (change k x)) ↔ Compatible w (keep x) := by
    simp only [Compatible,Keeps,keep,row,change,eq_self_iff_true,true_or,and_true]
    rfl
  have d (ys : List Site) :
      (∃ t ∈ ys.map keep, Keeps t.q) ↔ ys ≠ [] := by
    cases ys <;> simp [Keeps,keep,row]
  have l : amend j xs = [] ↔ xs = [] := by cases xs <;> simp [amend]
  simp only [Eligible,CorrelatedSpec,d,same_role,ne_eq,l,List.forall_mem_map]
  rw [every Prepared (fun k x => prepared_change x k),every (fun x => Compatible w (keep x)) a]


theorem retained (ts : List Term) (j : Nat) (h : ts.length ≤ j) :
    retune j ts = ts := by
  induction ts generalizing j with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.length_cons] at h
    have p : j ≠ 0 := by omega
    simp [retune,alter,modify,p,ih (j-1) (by omega)]

theorem muted (x : Site) : free (change 0 x) = false := by
  simp [free,change,modify,nighata]

theorem variable_bits (xs : List Site) (j : Nat) (h : false ∉ bits xs) :
    bits (amend j xs) =
      List.replicate (min j xs.length) true ++ List.replicate (xs.length-j) false := by
  induction xs generalizing j with
  | nil => simp [amend,bits]
  | cons x xs ih =>
    have b : free x = true ∧ false ∉ bits xs := by simpa [bits] using h
    change bits (change j x :: amend (j-1) xs) = _
    change free (change j x) :: bits (amend (j-1) xs) = _
    rw [ih _ b.2]
    cases j
    · simp [muted,List.replicate_succ]
    · rename_i n
      have u : free (change (n+1) x) = true := by simpa [change,modify] using b.1
      simp [u,show min (n+1) (xs.length+1) = min n xs.length + 1 by omega,List.replicate_succ]

end Panini.Whole.CausalHi
