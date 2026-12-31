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

/-- The marker argument needs no observation of vocalic ḷ. Other
letters retain their usual class memberships. The list of distinct
labels charged to the budget can be any subset actually covered. -/
structure Sample (xs : List Sound) (marks : List Nat) (names : List Sound) : Prop where
  nodup : names.Nodup
  cover : ∀ x ∈ names, x ∈ xs
  windows : ∀ c ∈ inventory, ∃ lo hi, hi ∈ marks ∧ ∀ x : Sound, x ≠ .«ḷ» →
    (denote c x ↔ ∃ i, lo ≤ i ∧ i < hi ∧ Occurs xs x i)

variable {xs names : List Sound} {marks : List Nat}

private def observes (xs : List Sound) (c : Code) (P : Sound → Prop) :=
  Encodes xs P ∧ ∀ x : Sound, x ≠ .«ḷ» → (P x ↔ denote c x)

private theorem observed (ok : Sample xs marks names) (c : Code) (hc : c ∈ inventory) :
    ∃ P, observes xs c P := by
  obtain ⟨lo,hi,_,h⟩ := ok.windows c hc
  exact ⟨fun x => ∃ i, lo ≤ i ∧ i < hi ∧ Occurs xs x i,
    ⟨lo,hi,fun _ => Iff.rfl⟩,fun x e => (h x e).symm⟩

theorem forced_h (ok : Sample xs marks names) : ¬ Single xs .h := by
  obtain ⟨_,a,h₁⟩ := observed ok (.a,5) (by decide)
  obtain ⟨_,b,h₂⟩ := observed ok (.h,10) (by decide)
  obtain ⟨_,c,h₃⟩ := observed ok (.«ś»,14) (by decide)
  apply three_branches (a := .a) (b := .«ñ») (c := .«ś») a b c
  · rw [h₁ .h (by decide),h₁ .a (by decide),h₁ .«ñ» (by decide),h₁ .«ś» (by decide)]
    decide
  · rw [h₂ .h (by decide),h₂ .a (by decide),h₂ .«ñ» (by decide),h₂ .«ś» (by decide)]
    decide
  · rw [h₃ .h (by decide),h₃ .a (by decide),h₃ .«ñ» (by decide),h₃ .«ś» (by decide)]
    decide

private theorem first_hit (ok : Sample xs marks names) (x : Sound) (ne : x ≠ .«ḷ») :
    Occurs xs x (xs.idxOf x) := by
  obtain ⟨_,_,_,h⟩ := ok.windows (.a,14) (by decide)
  obtain ⟨i,_,_,e⟩ := (h x ne).mp (aL_all x)
  exact idx_occurs_of_mem (List.mem_of_getElem? (i := i) e)

private theorem charge (ok : Sample xs marks names) {x : Sound} (ne : x ≠ .«ḷ»)
    (sx : Single xs x) :
    nextCut marks (xs.idxOf x) ∈ marks ∧ xs.idxOf x < nextCut marks (xs.idxOf x) := by
  obtain ⟨_,m,hm,h⟩ := ok.windows (.a,14) (by decide)
  obtain ⟨_,_,lt,e⟩ := (h x ne).mp (aL_all x)
  rw [sx _ _ e (first_hit ok x ne)] at lt
  exact ⟨(nextCut_spec hm lt).1,(nextCut_spec hm lt).2.1⟩

private theorem earlier_cut (ok : Sample xs marks names)
    {x z : Sound} (hx : x ≠ .«ḷ») (hz : z ≠ .«ḷ») (sep : Sep x z)
    (sx : Single xs x) {i : Nat} (oz : Occurs xs z i) (before : xs.idxOf x < i)
    (after : i < nextCut marks i) :
    nextCut marks (xs.idxOf x) < nextCut marks i := by
  obtain ⟨c,hc,yes,no⟩ := sep
  obtain ⟨lo,hi,hm,h⟩ := ok.windows c hc
  obtain ⟨_,l,r,e⟩ := (h x hx).mp yes
  rw [sx _ _ e (first_hit ok x hx)] at l r
  have le : hi ≤ i := Nat.le_of_not_gt fun a =>
    no ((h z hz).mpr ⟨i,by omega,a,oz⟩)
  exact Nat.lt_of_le_of_lt (Nat.le_trans (nextCut_spec hm r).2.2 le) after

private def Separated (xs r : List Sound) : Prop :=
  ∀ x ∈ r, ∀ z ∈ r, xs.idxOf x < xs.idxOf z → Sep x z

private theorem separated_of_independent {r : List Sound}
    (h : Independent r) : Separated xs r := by
  intro x hx z hz lt
  exact (h x hx z hz).resolve_left (by rintro rfl; omega)

private theorem assigned_injective (ok : Sample xs marks names)
    {r : List Sound} (omitL : Sound.«ḷ» ∉ r) (sep : Separated xs r) :
    ∀ x ∈ r, ∀ z ∈ r, Single xs x → Single xs z →
      nextCut marks (xs.idxOf x) = nextCut marks (xs.idxOf z) → x = z := by
  have grow : ∀ x ∈ r, ∀ z ∈ r, Single xs x → Single xs z →
      xs.idxOf x < xs.idxOf z → nextCut marks (xs.idxOf x) < nextCut marks (xs.idxOf z) := by
    intro x hx z hz sx sz lt
    have u : x ≠ .«ḷ» := by rintro rfl; contradiction
    have v : z ≠ .«ḷ» := by rintro rfl; contradiction
    exact earlier_cut ok u v (sep x hx z hz lt) sx (first_hit ok z v) lt (charge ok v sz).2
  intro x hx z hz sx sz eq
  rcases Nat.lt_trichotomy (xs.idxOf x) (xs.idxOf z) with lt | same | gt
  · exact (Nat.ne_of_lt (grow x hx z hz sx sz lt) eq).elim
  · have hit := first_hit ok x (by rintro rfl; contradiction)
    rw [same] at hit
    exact Option.some.inj (hit.symm.trans (first_hit ok z (by rintro rfl; contradiction)))
  · exact (Nat.ne_of_lt (grow z hz x hx sz sx gt) eq.symm).elim

private theorem count (ok : Sample xs marks names)
    (extra r : List Sound) (omitL : Sound.«ḷ» ∉ r) (distinct : (extra ++ r).Nodup)
    (repeats : ∀ x ∈ extra, ¬ Single xs x) (sep : Separated xs r)
    (size : extra.length + r.length = 15) : names.length + 15 ≤ xs.length + marks.length := by
  have bound := budget (f := fun x => nextCut marks (xs.idxOf x))
    ok.nodup ok.cover
    distinct repeats (fun x hx sx => (charge ok (by rintro rfl; contradiction) sx).1)
    (assigned_injective ok omitL sep)
  omega

private theorem two_repeats (ok : Sample xs marks names)
    (x : Sound) (r : List Sound) (dup : ¬ Single xs x)
    (omitL : Sound.«ḷ» ∉ r) (distinct : ([.h, x] ++ r).Nodup) (ind : Independent r) (size : r.length = 13) :
    names.length + 15 ≤ xs.length + marks.length := by
  apply count ok [.h, x] r omitL distinct _ (separated_of_independent ind) (by simp [size])
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact forced_h ok
  · exact dup

private theorem backward (ok : Sample xs marks names) (ord : xs.idxOf .v ≤ xs.idxOf .y) :
    names.length + 15 ≤ xs.length + marks.length := by
  refine count ok [.h] (.y :: group) (by decide) (by decide) ?_ ?_ (by decide)
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact forced_h ok
  intro x hx z hz earlier
  rcases almost_independent x hx z hz with rfl | ⟨rfl, rfl⟩ | sep
  · omega
  · omega
  · exact sep

/-- Suppose y, v, ś occur only once and y precedes v. The interval
vaL contains v and ś but excludes y, so ś also follows y. Then śaL
puts its h after y. Finally yaR excludes h while including y and ś,
so this occurrence of h must follow ś. -/
private theorem final_h (ok : Sample xs marks names)
    (sy : Single xs .y) (sv : Single xs .v) (ss : Single xs .«ś»)
    (ord : xs.idxOf .y < xs.idxOf .v) :
    ∃ i lo hi, hi ∈ marks ∧ Occurs xs .h i ∧ xs.idxOf .«ś» < i ∧
      lo ≤ i ∧ i < hi ∧
      (∀ x : Sound, x ≠ .«ḷ» → (denote (.«ś», 14) x ↔ ∃ j, lo ≤ j ∧ j < hi ∧ Occurs xs x j)) := by
  obtain ⟨a, b, _, vaL⟩ := ok.windows (.v, 14) (by decide)
  obtain ⟨u, w, _, yaR⟩ := ok.windows (.y, 13) (by decide)
  obtain ⟨lo, hi, hm, shaL⟩ := ok.windows (.«ś», 14) (by decide)
  obtain ⟨i, li, ir, oi⟩ := (shaL .h (by decide)).mp (by decide)
  have middle {x : Sound} (ne : x ≠ .«ḷ») (sx : Single xs x) {l r : Nat}
      (inside : ∃ k, l ≤ k ∧ k < r ∧ Occurs xs x k) :
      l ≤ xs.idxOf x ∧ xs.idxOf x < r := by
    obtain ⟨j, hj, jh, oj⟩ := inside
    rw [← sx _ _ oj (first_hit ok x ne)]
    exact ⟨hj, jh⟩
  have := middle (by decide) sv ((vaL .v (by decide)).mp (by decide))
  have := middle (by decide) ss ((vaL .«ś» (by decide)).mp (by decide))
  have := middle (by decide) ss ((shaL .«ś» (by decide)).mp (by decide))
  have := middle (by decide) sy ((yaR .y (by decide)).mp (by decide))
  have := middle (by decide) ss ((yaR .«ś» (by decide)).mp (by decide))
  have outV : ¬ (a ≤ xs.idxOf .y ∧ xs.idxOf .y < b) := fun t =>
    (by decide : ¬ denote (.v, 14) .y) ((vaL .y (by decide)).mpr ⟨_, t.1, t.2, first_hit ok .y (by decide)⟩)
  have outS : ¬ (lo ≤ xs.idxOf .y ∧ xs.idxOf .y < hi) := fun t =>
    (by decide : ¬ denote (.«ś», 14) .y) ((shaL .y (by decide)).mpr ⟨_, t.1, t.2, first_hit ok .y (by decide)⟩)
  have outH : ¬ (u ≤ i ∧ i < w) := fun t =>
    (by decide : ¬ denote (.y, 13) .h) ((yaR .h (by decide)).mpr ⟨_, t.1, t.2, oi⟩)
  exact ⟨i, lo, hi, hm, oi, by omega, li, ir, shaL⟩

private theorem forward (ok : Sample xs marks names)
    (sy : Single xs .y) (sv : Single xs .v) (ss : Single xs .«ś»)
    (ord : xs.idxOf .y < xs.idxOf .v) : names.length + 15 ≤ xs.length + marks.length := by
  obtain ⟨i, lo, hi, hm, oi, si, li, ir, body⟩ := final_h ok sy sv ss ord
  obtain ⟨mem, after, le⟩ := nextCut_spec hm ir
  -- The marker after that h is separate from every charge to the group.
  have fresh : ∀ x ∈ group, Single xs x →
      nextCut marks (xs.idxOf x) ≠ nextCut marks i := by
    intro x hx sx
    have ne : x ≠ .«ḷ» := by rintro rfl; exact (by decide : Sound.«ḷ» ∉ group) hx
    by_cases before : xs.idxOf x < i
    · exact Nat.ne_of_lt (earlier_cut ok ne (by decide) (excludes_h x hx) sx oi before after)
    intro eq
    have bound := (charge ok ne sx).2
    have inside : denote (.«ś», 14) x :=
      (body x ne).mpr ⟨_, by omega, by omega, first_hit ok x ne⟩
    have := only_sh x hx inside
    subst x
    omega
  have charged := budget_bonus (extra := [.h]) (roster := group)
    (f := fun x => nextCut marks (xs.idxOf x))
    ok.nodup ok.cover
    (by decide) (by intro x hx; rw [List.mem_singleton.mp hx]; exact forced_h ok)
    (fun x hx sx => (charge ok (by rintro rfl; exact (by decide : Sound.«ḷ» ∉ group) hx) sx).1)
    (assigned_injective ok (by decide : Sound.«ḷ» ∉ group) (separated_of_independent independent_group)) mem fresh
  exact charged

/-- The same fifteen extra charges are necessary even if vocalic
ḷ is not independently observed by the decoder. -/
theorem projected_lower_bound (ok : Sample xs marks names) :
    names.length + 15 ≤ xs.length + marks.length := by
  by_cases sy : Single xs .y
  · by_cases sv : Single xs .v
    · by_cases ss : Single xs .«ś»
      · rcases Nat.lt_or_ge (xs.idxOf .y) (xs.idxOf .v) with lt | ge
        · exact forward ok sy sv ss lt
        · exact backward ok ge
      · exact two_repeats ok .«ś» (.v :: .«ṣ» :: core) ss (by decide) (by decide) independent_s (by decide)
    · exact two_repeats ok .v (.y :: .«ś» :: core) sv (by decide) (by decide) independent_y (by decide)
  · exact two_repeats ok .y group sy (by decide) (by decide) independent_group (by decide)

end TotalProof

/-- A uniform lower bound, including competitors that use arbitrary
numbers of copies of any of the 42 sounds. -/
theorem total_lower_bound {xs : List Sound} {marks : List Nat} (ok : Represents xs marks) :
    57 ≤ xs.length + marks.length := by
  apply TotalProof.projected_lower_bound (names := sounds.dropLast)
  refine ⟨sounds_drop_last_nodup,fun x _ => covers_sounds ok.realizes x,?_⟩
  intro c hc
  obtain ⟨lo,hi,m,b⟩ := ok c hc
  exact ⟨lo,hi,m,fun x _ => b x⟩

/-- The traditional arrangement attains the minimum total cost. -/
theorem total_optimal :
    Represents sounds ends ∧ sounds.length + ends.length = 57 ∧
    ∀ xs marks, Represents xs marks → sounds.length + ends.length ≤ xs.length + marks.length := by
  refine ⟨traditional_represents, by decide, fun _ _ ok => ?_⟩
  rw [sounds_length, ends_length]
  exact total_lower_bound ok

end Panini
