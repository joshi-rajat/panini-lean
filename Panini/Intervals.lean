import Std

/-!
# A lower bound for interval representations

Each class may choose its own half-open interval on a list of labels. We even
allow endpoints anywhere, so the obstruction applies when boundaries are
restricted to markers as well. A label belongs to a class if at least one of
its occurrences lies inside the chosen interval.
-/

namespace Panini

variable {α : Type _}

/-- A position in the list carries the specified label. -/
def Occurs (xs : List α) (x : α) (i : Nat) : Prop :=
  xs[i]? = some x

/-- At most one occurrence, possibly none. -/
def Single (xs : List α) (x : α) : Prop :=
  ∀ i j, Occurs xs x i → Occurs xs x j → i = j

/-- The given class is exactly the set of labels in a contiguous slice. -/
def Encodes (xs : List α) (C : α → Prop) : Prop :=
  ∃ lo hi : Nat, ∀ x, C x ↔ ∃ i, lo ≤ i ∧ i < hi ∧ Occurs xs x i

/-- No two distinct labels both occur more than once. -/
def AtMostOneRepeat (xs : List α) : Prop :=
  ∀ a b, ¬ Single xs a → ¬ Single xs b → a = b

/-- With three single-occurrence labels, one lies between the other two.
The interval containing the two outer labels must contain the middle one,
contrary to one of the three exclusion conditions. Other labels are arbitrary. -/
theorem triangle {xs : List α} {x y z : α} {A B C : α → Prop}
    (ea : Encodes xs A) (eb : Encodes xs B) (ec : Encodes xs C)
    (ha : A x ∧ A y ∧ ¬ A z)
    (hb : B y ∧ B z ∧ ¬ B x)
    (hc : C z ∧ C x ∧ ¬ C y) :
    ¬ (Single xs x ∧ Single xs y ∧ Single xs z) := by
  rintro ⟨sx, sy, sz⟩
  obtain ⟨la, ra, a⟩ := ea
  obtain ⟨lb, rb, b⟩ := eb
  obtain ⟨lc, rc, c⟩ := ec
  obtain ⟨i, lai, ira, oi⟩ := (a x).mp ha.1
  obtain ⟨j, laj, jra, oj⟩ := (a y).mp ha.2.1
  obtain ⟨j', lbj, jrb, oj'⟩ := (b y).mp hb.1
  obtain ⟨k, lbk, krb, ok⟩ := (b z).mp hb.2.1
  obtain ⟨k', lck, krc, ok'⟩ := (c z).mp hc.1
  obtain ⟨i', lci, irc, oi'⟩ := (c x).mp hc.2.1
  -- Identify the two positions obtained for each of the three labels.
  have ei := sx i i' oi oi'
  have ej := sy j j' oj oj'
  have ek := sz k k' ok ok'
  have outA : ¬ (la ≤ k ∧ k < ra) :=
    fun h => ha.2.2 ((a z).mpr ⟨k, h.1, h.2, ok⟩)
  have outB : ¬ (lb ≤ i ∧ i < rb) :=
    fun h => hb.2.2 ((b x).mpr ⟨i, h.1, h.2, oi⟩)
  have outC : ¬ (lc ≤ j ∧ j < rc) :=
    fun h => hc.2.2 ((c y).mpr ⟨j, h.1, h.2, oj⟩)
  omega

/-- If three intervals contain a common label and each contains a label
outside both other intervals, the common label must repeat. No restriction
is placed on how often *any* of the other labels may occur. -/
theorem three_branches {xs : List α} {x a b c : α} {A B C : α → Prop}
    (ea : Encodes xs A) (eb : Encodes xs B) (ec : Encodes xs C)
    (ha : A x ∧ A a ∧ ¬ A b ∧ ¬ A c)
    (hb : B x ∧ B b ∧ ¬ B a ∧ ¬ B c)
    (hc : C x ∧ C c ∧ ¬ C a ∧ ¬ C b) : ¬ Single xs x := by
  intro sx
  obtain ⟨la, ra, hA⟩ := ea
  obtain ⟨lb, rb, hB⟩ := eb
  obtain ⟨lc, rc, hC⟩ := ec
  -- With a single occurrence of x, all three intervals overlap there.
  obtain ⟨i, lai, ira, oi⟩ := (hA x).mp ha.1
  obtain ⟨j, lbj, jrb, oj⟩ := (hB x).mp hb.1
  obtain ⟨k, lck, krc, ok⟩ := (hC x).mp hc.1
  have ij := sx i j oi oj
  have ik := sx i k oi ok
  -- Select one occurrence of each exclusive label. No two such positions
  -- can be on the same side of x, since the farther interval would
  -- also contain the nearer position.
  obtain ⟨p, lap, pra, op⟩ := (hA a).mp ha.2.1
  obtain ⟨q, lbq, qrb, oq⟩ := (hB b).mp hb.2.1
  obtain ⟨r, lcr, rrc, or'⟩ := (hC c).mp hc.2.1
  have bOutA : ¬ (la ≤ q ∧ q < ra) :=
    fun h => ha.2.2.1 ((hA b).mpr ⟨q, h.1, h.2, oq⟩)
  have cOutA : ¬ (la ≤ r ∧ r < ra) :=
    fun h => ha.2.2.2 ((hA c).mpr ⟨r, h.1, h.2, or'⟩)
  have aOutB : ¬ (lb ≤ p ∧ p < rb) :=
    fun h => hb.2.2.1 ((hB a).mpr ⟨p, h.1, h.2, op⟩)
  have cOutB : ¬ (lb ≤ r ∧ r < rb) :=
    fun h => hb.2.2.2 ((hB c).mpr ⟨r, h.1, h.2, or'⟩)
  have aOutC : ¬ (lc ≤ p ∧ p < rc) :=
    fun h => hc.2.2.1 ((hC a).mpr ⟨p, h.1, h.2, op⟩)
  have bOutC : ¬ (lc ≤ q ∧ q < rc) :=
    fun h => hc.2.2.2 ((hC b).mpr ⟨q, h.1, h.2, oq⟩)
  omega

/-- A list without duplicates has at most one occurrence of each label. -/
theorem single_of_nodup {xs : List α} (h : xs.Nodup) (x : α) : Single xs x := by
  intro i j hi hj
  obtain ⟨hi', _⟩ := List.getElem?_eq_some_iff.mp hi
  exact List.getElem?_inj hi' h (Eq.trans hi (Eq.symm hj))

theorem nodup_of_single {xs : List α} (h : ∀ x, Single xs x) : xs.Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  have eq' := h xs[i] i j (List.getElem?_eq_getElem hi)
    (by rw [Occurs, List.getElem?_eq_getElem hj, eq])
  exact (Nat.ne_of_lt lt) eq'

/-- Failure of single occurrence yields two ordered positions. -/
theorem exists_repeat {xs : List α} {a : α} (h : ¬ Single xs a) :
    ∃ i j, i < j ∧ Occurs xs a i ∧ Occurs xs a j := by
  apply Classical.byContradiction
  intro none
  apply h
  intro i j hi hj
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim (none ⟨i, j, lt, hi, hj⟩)
  · exact eq
  · exact False.elim (none ⟨j, i, gt, hj, hi⟩)

/-! ## Counting the necessary positions

Erase one occurrence of a repeated label. The resulting list still covers
the inventory. A second distinct repeat would survive this erasure.
-/

/-- Every distinct required label has to occupy at least one position. -/
theorem length_le_of_cover {names xs : List α}
    (hn : names.Nodup) (cover : ∀ x ∈ names, x ∈ xs) :
    names.length ≤ xs.length := by
  classical
  induction names generalizing xs with
  | nil => exact Nat.zero_le _
  | cons a names ih =>
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp hn
    have present := cover a List.mem_cons_self
    have rest : ∀ x ∈ names, x ∈ xs.erase a := by
      intro x hx
      have ne : x ≠ a := fun e => fresh (e ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (cover x (List.mem_cons_of_mem a hx))
    have le := ih unique rest
    have pos := List.length_pos_of_mem present
    rw [List.length_erase_of_mem present] at le
    rw [List.length_cons]
    omega

/-- Erasing the first copy of a repeated label leaves another occurrence. -/
theorem mem_erase_of_repeat [DecidableEq α] {xs : List α} {a : α}
    (h : ¬ Single xs a) : a ∈ xs.erase a := by
  obtain ⟨i, j, lt, hi, hj⟩ := exists_repeat h
  clear h
  induction xs generalizing i j with
  | nil => simp [Occurs] at hi
  | cons b xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      by_cases eq : b = a
      · subst b
        rw [List.erase_cons_head]
        exact List.mem_of_getElem? (i := j) hj
      · cases i with
        | zero => simp [Occurs, eq] at hi
        | succ i =>
          rw [List.erase_cons_tail (by simp [eq])]
          exact List.mem_cons_of_mem b (ih i j (Nat.lt_of_succ_lt_succ lt) hi hj)

private theorem cover_erase_of_repeat [DecidableEq α] {names xs : List α} {a : α}
    (cover : ∀ x ∈ names, x ∈ xs) (h : ¬ Single xs a) :
    ∀ x ∈ names, x ∈ xs.erase a := by
  intro x hx
  by_cases eq : x = a
  · exact eq.symm ▸ mem_erase_of_repeat h
  · exact (List.mem_erase_of_ne eq).mpr (cover x hx)

/-- A repeat consumes a position in addition to the distinct inventory. -/
theorem length_lt_of_repeat {names xs : List α}
    (hn : names.Nodup) (cover : ∀ x ∈ names, x ∈ xs) (dup : ¬ xs.Nodup) :
    names.length < xs.length := by
  classical
  have someRepeat : ¬ ∀ x, Single xs x := fun h => dup (nodup_of_single h)
  obtain ⟨a, ha⟩ := Classical.not_forall.mp someRepeat
  have present : a ∈ xs := List.mem_of_mem_erase (mem_erase_of_repeat ha)
  have le := length_le_of_cover hn (cover_erase_of_repeat cover ha)
  have pos := List.length_pos_of_mem present
  rw [List.length_erase_of_mem present] at le
  omega

/-- A single extra position cannot accommodate two distinct repeated labels. -/
theorem atMostOneRepeat_of_length {names xs : List α}
    (hn : names.Nodup) (cover : ∀ x ∈ names, x ∈ xs)
    (hlen : xs.length ≤ names.length + 1) : AtMostOneRepeat xs := by
  classical
  intro a b ha hb
  apply Classical.byContradiction
  intro ne
  have dup : ¬ (xs.erase a).Nodup := by
    intro unique
    apply unique.not_mem_erase (a := b)
    rw [List.erase_comm, List.mem_erase_of_ne (Ne.symm ne)]
    exact mem_erase_of_repeat hb
  have present : a ∈ xs := List.mem_of_mem_erase (mem_erase_of_repeat ha)
  have lt := length_lt_of_repeat hn (cover_erase_of_repeat cover ha) dup
  rw [List.length_erase_of_mem present] at lt
  omega

end Panini
