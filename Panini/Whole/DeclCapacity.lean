import Std

/-!
# Counting readings by ternary codes

A reading may have several possible codes. Each code identifies at
most one of the readings being counted. Removing one occurrence of
a code for the first reading therefore leaves all remaining readings
represented. Neither a choice function nor decidable equality on the
readings is needed.
-/

namespace Panini.Whole.DeclCapacity

universe u v

theorem count {α : Type u} {β : Type v} (xs : List α) (pool : List β)
    (R : α → β → Prop) (nd : xs.Nodup)
    (total : ∀ x ∈ xs, ∃ b ∈ pool, R x b)
    (unique : ∀ x ∈ xs, ∀ y ∈ xs, ∀ b, R x b → R y b → x = y) :
    xs.length ≤ pool.length := by
  induction xs generalizing pool with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨b,hb,hx⟩ := total x List.mem_cons_self
    obtain ⟨p,q,rfl⟩ := List.append_of_mem hb
    have remain : ∀ y ∈ xs, ∃ c ∈ p ++ q, R y c := by
      intro y hy
      have h := List.mem_cons_of_mem x hy
      obtain ⟨c,hc,r⟩ := total y h
      refine ⟨c,?_,r⟩
      rw [List.mem_append]
      rcases List.mem_append.mp hc with l | m
      · exact .inl l
      rcases List.mem_cons.mp m with rfl | t
      · exact False.elim (absent ((unique x List.mem_cons_self y h _ hx r).symm ▸ hy))
      · exact .inr t
    have le := ih _ rest remain (fun y hy z hz =>
      unique y (List.mem_cons_of_mem x hy) z (List.mem_cons_of_mem x hz))
    simp only [List.length_cons,List.length_append] at le ⊢
    omega

/-- All suffixes with n unrestricted digits and a final zero or one. -/
def suffixes : Nat → List (List (Fin 3))
  | 0 => [[0],[1]]
  | n + 1 =>
    let ts := suffixes n
    ts.map (0 :: ·) ++ ts.map (1 :: ·) ++ ts.map (2 :: ·)

def codes (n : Nat) : List (List (Fin 3)) := (suffixes n).map (2 :: ·)

theorem size (n : Nat) : (codes n).length = 2 * 3 ^ n := by
  rw [codes,List.length_map]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [suffixes,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

private theorem suffix (a : List (Fin 3)) (d : Fin 3) (h : d ≠ 2) :
    a ++ [d] ∈ suffixes a.length := by
  induction a with
  | nil =>
    have : d = 0 ∨ d = 1 := by omega
    simpa [suffixes] using this
  | cons x a ih =>
    have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [suffixes,ih]

theorem contains (n : Nat) (code : List (Fin 3))
    (shape : code.length = n + 2 ∧ code.head? = some 2 ∧
      ∃ a d, code = a ++ [d] ∧ d ≠ 2) : code ∈ codes n := by
  obtain ⟨len,head,a,d,rfl,hd⟩ := shape
  cases a with
  | nil => simp at head; contradiction
  | cons x a =>
    simp only [List.cons_append,List.head?_cons,Option.some.injEq] at head
    subst x
    simp only [List.length_append,List.length_cons,List.length_nil] at len
    have e : n = a.length := by omega
    subst n
    exact List.mem_map.mpr ⟨_,suffix a d hd,rfl⟩

/-- With a fixed first digit and two possible final digits there are
at most two readings per choice of the n interior digits. -/
theorem bound {α : Type u} (xs : List α) (n : Nat) (R : α → List (Fin 3) → Prop)
    (nd : xs.Nodup) (total : ∀ x ∈ xs, ∃ code, R x code)
    (shape : ∀ x ∈ xs, ∀ code, R x code → code.length = n + 2 ∧
      code.head? = some 2 ∧ ∃ a d, code = a ++ [d] ∧ d ≠ 2)
    (unique : ∀ x ∈ xs, ∀ y ∈ xs, ∀ code, R x code → R y code → x = y) :
    xs.length ≤ 2 * 3 ^ n := by
  rw [← size n]
  refine count xs (codes n) R nd ?_ unique
  intro x hx
  obtain ⟨code,r⟩ := total x hx
  exact ⟨code,contains n code (shape x hx code r),r⟩

end Panini.Whole.DeclCapacity
