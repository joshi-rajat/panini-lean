import Panini.Optimality
import Panini.Budget
import Panini.Cuts

/-!
# Can extra copies of sounds buy enough markers to make a shorter table?

Charge one unit per sound occurrence and one per closing position. The
argument below puts no limit on repetitions. For each label in a chosen
list, either it repeats (costing a sound slot), or it occurs once and we
charge the first marker after its position. To justify that accounting,
we prove that the markers charged to single occurrences are distinct.
-/

namespace Panini
namespace TotalProof

private abbrev Sep (x z : Sound) :=
  ∃ c ∈ inventory, denote c x ∧ ¬ denote c z

-- Eleven labels with mutually incomparable membership profiles. We
-- will augment them with two or three of y, v, ś and ṣ.
private def core : List Sound :=
  [.i, .«ṛ», .e, .ai, .l, .«ṅ», .jh, .gh, .j, .ch, .k]

private def group : List Sound := .v :: .«ś» :: core

private abbrev Independent (r : List Sound) :=
  ∀ x ∈ r, ∀ z ∈ r, x = z ∨ Sep x z

private theorem independent_group : Independent group := by decide +kernel
private theorem independent_y : Independent (.y :: .«ś» :: core) := by decide +kernel
private theorem independent_s : Independent (.v :: .«ṣ» :: core) := by decide +kernel

private theorem almost_independent :
    ∀ x ∈ .y :: group, ∀ z ∈ .y :: group,
      x = z ∨ (x = .y ∧ z = .v) ∨ Sep x z := by decide +kernel

private theorem excludes_h : ∀ x ∈ group, Sep x .h := by decide +kernel
private theorem only_sh : ∀ x ∈ group, denote (.«ś», 14) x → x = .«ś» := by decide

variable {xs : List Sound} {marks : List Nat}

private def Separated (xs r : List Sound) : Prop :=
  ∀ x ∈ r, ∀ z ∈ r, xs.idxOf x < xs.idxOf z → Sep x z

private theorem separated_of_independent {r : List Sound}
    (h : Independent r) : Separated xs r := by
  intro x hx z hz lt
  exact (h x hx z hz).resolve_left (by rintro rfl; omega)

private theorem first_hit (ok : Represents xs marks) (x : Sound) :
    Occurs xs x (xs.idxOf x) := idx_occurs_of_mem (covers_sounds ok.realizes x)

private theorem assigned_injective (ok : Represents xs marks)
    {r : List Sound} (sep : Separated xs r) :
    ∀ x ∈ r, ∀ z ∈ r, Single xs x → Single xs z →
      nextCut marks (xs.idxOf x) = nextCut marks (xs.idxOf z) → x = z := by
  have grow : ∀ x ∈ r, ∀ z ∈ r, Single xs x → Single xs z →
      xs.idxOf x < xs.idxOf z → nextCut marks (xs.idxOf x) < nextCut marks (xs.idxOf z) := by
    intro x hx z hz sx sz lt
    obtain ⟨c, hc, yes, no⟩ := sep x hx z hz lt
    exact cut_lt (ok c hc) yes no sx (first_hit ok x) (first_hit ok z) lt (cut_after ok sz)
  intro x hx z hz sx sz eq
  rcases Nat.lt_trichotomy (xs.idxOf x) (xs.idxOf z) with lt | same | gt
  · exact (Nat.ne_of_lt (grow x hx z hz sx sz lt) eq).elim
  · have hit := first_hit ok x
    rw [same] at hit
    exact Option.some.inj (hit.symm.trans (first_hit ok z))
  · exact (Nat.ne_of_lt (grow z hz x hx sz sx gt) eq.symm).elim

private theorem count (ok : Represents xs marks)
    (extra r : List Sound) (distinct : (extra ++ r).Nodup)
    (repeats : ∀ x ∈ extra, ¬ Single xs x) (sep : Separated xs r)
    (size : extra.length + r.length = 15) : 57 ≤ xs.length + marks.length := by
  have bound := budget (f := fun x => nextCut marks (xs.idxOf x))
    sounds_drop_last_nodup (fun x _ => covers_sounds ok.realizes x)
    distinct repeats (fun _ _ sx => cut_mem ok sx) (assigned_injective ok sep)
  rw [List.length_dropLast, sounds_length] at bound
  omega

private theorem two_repeats (ok : Represents xs marks)
    (x : Sound) (r : List Sound) (dup : ¬ Single xs x)
    (distinct : ([.h, x] ++ r).Nodup) (ind : Independent r) (size : r.length = 13) :
    57 ≤ xs.length + marks.length := by
  apply count ok [.h, x] r distinct _ (separated_of_independent ind) (by simp [size])
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact h_must_repeat ok.realizes
  · exact dup

private theorem backward (ok : Represents xs marks) (ord : xs.idxOf .v ≤ xs.idxOf .y) :
    57 ≤ xs.length + marks.length := by
  refine count ok [.h] (.y :: group) (by decide) ?_ ?_ (by decide)
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact h_must_repeat ok.realizes
  intro x hx z hz earlier
  rcases almost_independent x hx z hz with rfl | ⟨rfl, rfl⟩ | sep
  · omega
  · omega
  · exact sep

/-- Suppose y, v, ś occur only once and y precedes v. The interval
vaL contains v and ś but excludes y, so ś also follows y. Then śaL
puts its h after y. Finally yaR excludes h while including y and ś,
so this occurrence of h must follow ś. -/
private theorem final_h (ok : Represents xs marks)
    (sy : Single xs .y) (sv : Single xs .v) (ss : Single xs .«ś»)
    (ord : xs.idxOf .y < xs.idxOf .v) :
    ∃ i lo hi, hi ∈ marks ∧ Occurs xs .h i ∧ xs.idxOf .«ś» < i ∧
      lo ≤ i ∧ i < hi ∧
      (∀ x, denote (.«ś», 14) x ↔ ∃ j, lo ≤ j ∧ j < hi ∧ Occurs xs x j) := by
  obtain ⟨a, b, _, vaL⟩ := ok (.v, 14) (by decide)
  obtain ⟨u, w, _, yaR⟩ := ok (.y, 13) (by decide)
  obtain ⟨lo, hi, hm, shaL⟩ := ok (.«ś», 14) (by decide)
  obtain ⟨i, li, ir, oi⟩ := (shaL .h).mp (by decide)
  have middle {x : Sound} (sx : Single xs x) {l r : Nat}
      (inside : ∃ k, l ≤ k ∧ k < r ∧ Occurs xs x k) :
      l ≤ xs.idxOf x ∧ xs.idxOf x < r := by
    obtain ⟨j, hj, jh, oj⟩ := inside
    rw [← sx _ _ oj (first_hit ok x)]
    exact ⟨hj, jh⟩
  have := middle sv ((vaL .v).mp (by decide))
  have := middle ss ((vaL .«ś»).mp (by decide))
  have := middle ss ((shaL .«ś»).mp (by decide))
  have := middle sy ((yaR .y).mp (by decide))
  have := middle ss ((yaR .«ś»).mp (by decide))
  have outV : ¬ (a ≤ xs.idxOf .y ∧ xs.idxOf .y < b) := fun t =>
    (by decide : ¬ denote (.v, 14) .y) ((vaL .y).mpr ⟨_, t.1, t.2, first_hit ok .y⟩)
  have outS : ¬ (lo ≤ xs.idxOf .y ∧ xs.idxOf .y < hi) := fun t =>
    (by decide : ¬ denote (.«ś», 14) .y) ((shaL .y).mpr ⟨_, t.1, t.2, first_hit ok .y⟩)
  have outH : ¬ (u ≤ i ∧ i < w) := fun t =>
    (by decide : ¬ denote (.y, 13) .h) ((yaR .h).mpr ⟨_, t.1, t.2, oi⟩)
  exact ⟨i, lo, hi, hm, oi, by omega, li, ir, shaL⟩

private theorem forward (ok : Represents xs marks)
    (sy : Single xs .y) (sv : Single xs .v) (ss : Single xs .«ś»)
    (ord : xs.idxOf .y < xs.idxOf .v) : 57 ≤ xs.length + marks.length := by
  obtain ⟨i, lo, hi, hm, oi, si, li, ir, body⟩ := final_h ok sy sv ss ord
  obtain ⟨mem, after, le⟩ := nextCut_spec hm ir
  -- The marker after that h is separate from every charge to the group.
  have fresh : ∀ x ∈ group, Single xs x →
      nextCut marks (xs.idxOf x) ≠ nextCut marks i := by
    intro x hx sx
    by_cases before : xs.idxOf x < i
    · obtain ⟨c, hc, yes, no⟩ := excludes_h x hx
      exact Nat.ne_of_lt (cut_lt (ok c hc) yes no sx (first_hit ok x) oi before after)
    intro eq
    have bound := cut_after ok sx
    have inside : denote (.«ś», 14) x :=
      (body x).mpr ⟨_, by omega, by omega, first_hit ok x⟩
    have := only_sh x hx inside
    subst x
    omega
  have charged := budget_bonus (extra := [.h]) (roster := group)
    (f := fun x => nextCut marks (xs.idxOf x))
    sounds_drop_last_nodup (fun x _ => covers_sounds ok.realizes x)
    (by decide) (by intro x hx; rw [List.mem_singleton.mp hx]; exact h_must_repeat ok.realizes)
    (fun _ _ sx => cut_mem ok sx)
    (assigned_injective ok (separated_of_independent independent_group)) mem fresh
  exact charged

end TotalProof

open TotalProof

/-- A uniform lower bound, *including* competitors that use arbitrary
numbers of copies of any of the 42 sounds. -/
theorem total_lower_bound {xs : List Sound} {marks : List Nat} (ok : Represents xs marks) :
    57 ≤ xs.length + marks.length := by
  by_cases sy : Single xs .y
  · by_cases sv : Single xs .v
    · by_cases ss : Single xs .«ś»
      · rcases Nat.lt_or_ge (xs.idxOf .y) (xs.idxOf .v) with lt | ge
        · exact forward ok sy sv ss lt
        · exact backward ok ge
      · exact two_repeats ok .«ś» (.v :: .«ṣ» :: core) ss (by decide) independent_s (by decide)
    · exact two_repeats ok .v (.y :: .«ś» :: core) sv (by decide) independent_y (by decide)
  · exact two_repeats ok .y group sy (by decide) independent_group (by decide)

/-- The traditional arrangement attains the minimum total cost. -/
theorem total_optimal :
    Represents sounds ends ∧ sounds.length + ends.length = 57 ∧
    ∀ xs marks, Represents xs marks → sounds.length + ends.length ≤ xs.length + marks.length := by
  refine ⟨traditional_represents, by decide, fun _ _ ok => ?_⟩
  rw [sounds_length, ends_length]
  exact total_lower_bound ok

end Panini
