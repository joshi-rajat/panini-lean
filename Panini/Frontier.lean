import Panini.Tradeoff
import Panini.Total

/-!
# The price of saving a cut

Two lists of thirteen labels have incomparable membership profiles within
each list. Their only shared members are l and jh. In addition we find an
occurrence of h whose next cut cannot be charged to any single label.

If some label belonging to only one list repeats, charge that extra sound
position and apply the counting argument to the other list. When the only
repeats besides h are l or jh, intervals for yaṆ and yaÑ will supply the
missing cuts.
-/

namespace Panini.Frontier

variable {xs : List Sound} {ms : List Nat}

private abbrev Sep (x q : Sound) := ∃ c ∈ inventory, denote c x ∧ ¬ denote c q

private abbrev Independent (r : List Sound) :=
  ∀ x ∈ r, ∀ q ∈ r, x = q ∨ Sep x q

private def leftCore : List Sound := [
  .a, .«ṛ», .e, .ai, .v, .«ṅ», .gh, .j, .ch, .k, .«ś»]

private def rightCore : List Sound := [
  .i, .«ḷ», .o, .au, .y, .m, .dh, .b, .th, .p, .«ṣ»]

private def left := .l :: .jh :: leftCore
private def right := .l :: .jh :: rightCore

private theorem independent_left : Independent left := by decide +kernel
private theorem independent_right : Independent right := by decide +kernel

private theorem hit (ok : Represents xs ms) (x : Sound) :
    Occurs xs x (xs.idxOf x) := idx_occurs_of_mem (covers_sounds ok.realizes x)

private theorem pos_ne (ok : Represents xs ms) {x q : Sound} (ne : x ≠ q) :
    xs.idxOf x ≠ xs.idxOf q := by
  intro eq
  have hx := hit ok x
  rw [eq] at hx
  exact ne (Option.some.inj (hx.symm.trans (hit ok q)))

/-- A chosen witness for the interval representing a class. -/
private structure Window (xs : List Sound) (ms : List Nat) (c : Code) where
  lo : Nat
  hi : Nat
  mem : hi ∈ ms
  spec : ∀ x, denote c x ↔ ∃ i, lo ≤ i ∧ i < hi ∧ Occurs xs x i

private theorem window (ok : Represents xs ms) (c : Code) (hc : c ∈ inventory) :
    Nonempty (Window xs ms c) := by
  obtain ⟨a, b, h, spec⟩ := ok c hc
  exact ⟨⟨a, b, h, spec⟩⟩

variable {c : Code} {x : Sound} {i : Nat}

private theorem Window.inside (w : Window xs ms c) (ok : Represents xs ms)
    (sx : Single xs x) (hx : denote c x) :
    w.lo ≤ xs.idxOf x ∧ xs.idxOf x < w.hi := by
  obtain ⟨j, lj, jr, oj⟩ := (w.spec x).mp hx
  rw [← sx _ _ oj (hit ok x)]
  exact ⟨lj, jr⟩

private theorem Window.outside (w : Window xs ms c)
    (ox : Occurs xs x i) (hx : ¬ denote c x) : ¬ (w.lo ≤ i ∧ i < w.hi) :=
  fun h => hx ((w.spec x).mpr ⟨i, h.1, h.2, ox⟩)

private theorem sep_h (x : Sound) (ne : x ≠ .h) : Sep x .h := by
  have check : ∀ z ∈ sounds, z ≠ .h → Sep z .h := by decide +kernel
  exact check x (mem_sounds x) ne

/-- There is an h after the entire yaR interval. The marker following it
cannot be used as the first marker following a single label. -/
private structure Bonus (xs : List Sound) (ms : List Nat) (sib : Sound) where
  pos : Nat
  occ : Occurs xs .h pos
  later : xs.idxOf sib < pos
  mem : nextCut ms pos ∈ ms
  after : pos < nextCut ms pos
  fresh : ∀ x, Single xs x → nextCut ms (xs.idxOf x) ≠ nextCut ms pos

private theorem bonus_of_late (ok : Represents xs ms) {sib : Sound}
    (u : Window xs ms (.y, 13)) (w : Window xs ms c)
    (sub : ∀ z ∈ sounds, z ≠ .h → denote c z → denote (.y, 13) z)
    (sIn : xs.idxOf sib < u.hi) (late : u.hi ≤ i)
    (oi : Occurs xs .h i) (li : w.lo ≤ i) (ir : i < w.hi) :
    Nonempty (Bonus xs ms sib) := by
  obtain ⟨mem, after, le⟩ := nextCut_spec w.mem ir
  refine ⟨⟨i, oi, by omega, mem, after, ?_⟩⟩
  intro z sz
  have ne : z ≠ .h := by
    rintro rfl
    exact h_must_repeat ok.realizes sz
  by_cases early : xs.idxOf z < i
  · obtain ⟨p, hp, yes, no⟩ := sep_h z ne
    exact Nat.ne_of_lt (cut_lt (ok p hp) yes no sz (hit ok z) oi early after)
  intro eq
  have := cut_after ok sz
  have hz : denote c z := (w.spec z).mpr ⟨_, by omega, by omega, hit ok z⟩
  have := u.inside ok sz (sub z (mem_sounds z) ne hz)
  omega

/-- If a single consonant in haŚ precedes the sibilant, use the h in
śaL. In the reverse order, use the h in haŚ. Each interval excludes the
other anchor, and yaR excludes h. -/
private theorem bonus (ok : Represents xs ms) {sib anchor : Sound}
    (ss : Single xs sib) (st : Single xs anchor)
    (hs : denote (.y, 13) sib ∧ denote (.«ś», 14) sib ∧ ¬ denote (.h, 10) sib)
    (ht : denote (.y, 13) anchor ∧ denote (.h, 10) anchor ∧ ¬ denote (.«ś», 14) anchor) :
    Nonempty (Bonus xs ms sib) := by
  obtain ⟨u⟩ := window ok (.y, 13) (by decide)
  have us := u.inside ok ss hs.1
  have ut := u.inside ok st ht.1
  rcases Nat.le_total (xs.idxOf anchor) (xs.idxOf sib) with ord | ord
  · obtain ⟨w⟩ := window ok (.«ś», 14) (by decide)
    obtain ⟨j, lj, jr, oj⟩ := (w.spec .h).mp (by decide)
    have := w.inside ok ss hs.2.1
    have := w.outside (hit ok anchor) ht.2.2
    have := u.outside oj (by decide)
    exact bonus_of_late ok u w (by decide +kernel) us.2 (by omega) oj lj jr
  · obtain ⟨w⟩ := window ok (.h, 10) (by decide)
    obtain ⟨j, lj, jr, oj⟩ := (w.spec .h).mp (by decide)
    have := w.inside ok st ht.2.1
    have := w.outside (hit ok sib) hs.2.2
    have := u.outside oj (by decide)
    exact bonus_of_late ok u w (by decide +kernel) us.2 (by omega) oj lj jr

/-- Single labels can share their next cut only if nothing separates the
earlier one from the later one. -/
private def Ordered (xs : List Sound) (r : List Sound) : Prop :=
  ∀ x ∈ r, ∀ z ∈ r, xs.idxOf x < xs.idxOf z → Sep x z

private theorem ordered {r : List Sound} (h : Independent r) : Ordered xs r := by
  intro x hx z hz lt
  exact (h x hx z hz).resolve_left (by rintro rfl; omega)

private theorem injective (ok : Represents xs ms) {r : List Sound} (sep : Ordered xs r) :
    ∀ x ∈ r, ∀ z ∈ r, Single xs x → Single xs z →
      nextCut ms (xs.idxOf x) = nextCut ms (xs.idxOf z) → x = z := by
  have lt : ∀ x ∈ r, ∀ z ∈ r, Single xs x → Single xs z → xs.idxOf x < xs.idxOf z →
      nextCut ms (xs.idxOf x) < nextCut ms (xs.idxOf z) := by
    intro x hx z hz sx sz before
    obtain ⟨p, hp, yes, no⟩ := sep x hx z hz before
    exact cut_lt (ok p hp) yes no sx (hit ok x) (hit ok z) before (cut_after ok sz)
  intro x hx z hz sx sz eq
  apply Classical.byContradiction
  intro ne
  rcases Nat.lt_or_gt_of_ne (pos_ne ok ne) with h | h
  · exact Nat.ne_of_lt (lt x hx z hz sx sz h) eq
  · exact Nat.ne_of_lt (lt z hz x hx sz sx h) eq.symm

/-- If no single anchor is available, the three repeated anchors already
cost enough positions. The remaining twelve labels are independent. -/
private theorem three_repeated (ok : Represents xs ms) (ds r : List Sound)
    (hn : (ds ++ r).Nodup) (dup : ∀ x ∈ ds, ¬ Single xs x)
    (ind : Independent r) (size : ds.length + r.length = 16) :
    58 ≤ xs.length + ms.length := by
  have le := budget (f := fun x => nextCut ms (xs.idxOf x)) sounds_drop_last_nodup
    (fun x _ => covers_sounds ok.realizes x) hn dup (fun _ _ sx => cut_mem ok sx)
    (injective ok (ordered ind))
  rw [List.length_dropLast, sounds_length] at le
  omega

private theorem bonus_or_bound (ok : Represents xs ms) :
    (∃ sib, Nonempty (Bonus xs ms sib)) ∨ 58 ≤ xs.length + ms.length := by
  by_cases hs : ∃ sib ∈ [.«ś», .«ṣ», .s], Single xs sib
  · by_cases ht : ∃ anchor ∈ [.y, .v, .r], Single xs anchor
    · obtain ⟨sib, sm, ss⟩ := hs
      obtain ⟨anchor, tm, st⟩ := ht
      have sc : ∀ z ∈ [.«ś», .«ṣ», .s], denote (.y, 13) z ∧
          denote (.«ś», 14) z ∧ ¬ denote (.h, 10) z := by decide
      have tc : ∀ z ∈ [.y, .v, .r], denote (.y, 13) z ∧
          denote (.h, 10) z ∧ ¬ denote (.«ś», 14) z := by decide
      exact .inl ⟨sib, bonus ok ss st (sc _ sm) (tc _ tm)⟩
    · refine .inr (three_repeated ok [.h, .y, .v, .r] (left.erase .v) (by decide)
        ?_ (by decide +kernel) (by decide))
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h_must_repeat ok.realizes
      · exact fun sx => ht ⟨x, hx, sx⟩
  · refine .inr (three_repeated ok [.h, .«ś», .«ṣ», .s] (left.erase .«ś») (by decide)
      ?_ (by decide +kernel) (by decide))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h_must_repeat ok.realizes
    · exact fun sx => hs ⟨x, hx, sx⟩

private theorem outsider (ok : Represents xs ms) {x : Sound} (dup : ¬ Single xs x)
    (r : List Sound) (hn : ([.h, x] ++ r).Nodup) (ind : Independent r) (size : r.length = 13) :
    58 ≤ xs.length + ms.length := by
  rcases bonus_or_bound ok with ⟨_, ⟨b⟩⟩ | done
  · have le := budget_bonus (f := fun x => nextCut ms (xs.idxOf x)) sounds_drop_last_nodup
      (fun x _ => covers_sounds ok.realizes x) hn
      (by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact h_must_repeat ok.realizes
        · rw [List.mem_singleton.mp hz]
          exact dup)
      (fun _ _ sx => cut_mem ok sx) (injective ok (ordered ind)) b.mem (fun z _ => b.fresh z)
    rw [List.length_dropLast, sounds_length, size] at le
    exact le
  · exact done

/-- Charge a distinct cut to each single label and reserve the cut after h. -/
private theorem count (ok : Represents xs ms) {sib : Sound} (b : Bonus xs ms sib)
    {r : List Sound} (hn : r.Nodup) (singles : ∀ x ∈ r, Single xs x) (ord : Ordered xs r) :
    let charged := nextCut ms b.pos :: r.map (fun x => nextCut ms (xs.idxOf x))
    charged.Nodup ∧ ∀ m ∈ charged, m ∈ ms := by
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp h
      exact b.fresh x (singles x hx) eq
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun {x z} hx hz ne eq =>
        ne (injective ok ord x hx z hz (singles x hx) (singles z hz) eq)) hn
  · intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact b.mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact cut_mem ok (singles x hx)

private theorem count_le (ok : Represents xs ms) {sib : Sound} (b : Bonus xs ms sib)
    {r : List Sound} (hn : r.Nodup) (singles : ∀ x ∈ r, Single xs x) (ord : Ordered xs r) :
    r.length + 1 ≤ ms.length := by
  obtain ⟨nd, cover⟩ := count ok b hn singles ord
  have le := length_le_of_cover nd cover
  rwa [List.length_cons, List.length_map] at le

private theorem forward_order (ok : Represents xs ms)
    (sa : Single xs .a) (sy : Single xs .y) (sv : Single xs .v) (ss : Single xs .«ś»)
    (yv : xs.idxOf .y < xs.idxOf .v) :
    xs.idxOf .a < xs.idxOf .y ∧ xs.idxOf .y < xs.idxOf .«ś» := by
  obtain ⟨vaL⟩ := window ok (.v, 14) (by decide)
  obtain ⟨yaR⟩ := window ok (.y, 13) (by decide)
  obtain ⟨aT⟩ := window ok (.a, 5) (by decide)
  have := vaL.inside ok sv (by decide)
  have := vaL.inside ok ss (by decide)
  have := vaL.outside (hit ok .y) (by decide)
  have := yaR.inside ok sy (by decide)
  have := yaR.inside ok ss (by decide)
  have := yaR.outside (hit ok .a) (by decide)
  have := aT.inside ok sy (by decide)
  have := aT.inside ok sa (by decide)
  have := aT.outside (hit ok .«ś») (by decide)
  omega

/-- In the forward orientation take a copy of z from interval d.
The interval c includes a and all roster members of d but excludes z.
Hence each of those members occurs before the chosen z. For the other
members d itself gives the required separation. -/
private theorem special_forward (ok : Represents xs ms) (b : Bonus xs ms .«ś»)
    (sa : Single xs .a) (sy : Single xs .y)
    (ay : xs.idxOf .a < xs.idxOf .y) (ys : xs.idxOf .y < xs.idxOf .«ś»)
    (r : List Sound) (singles : ∀ x ∈ r, Single xs x)
    (z : Sound) (d c : Code)
    (cert : r.Nodup ∧ Independent r ∧ (∀ x ∈ r, Sep x z) ∧
      d ∈ inventory ∧ denote d z ∧ denote d .y ∧ ¬ denote d .a ∧
      ¬ denote d .«ś» ∧ c ∈ inventory ∧ denote c .a ∧
      ¬ denote c z ∧ (∀ x ∈ r, denote d x → denote c x)) :
    r.length + 2 ≤ ms.length := by
  obtain ⟨nd, ind, sep, hd, dz, dy, da, ds, hc, ca, cz, sub⟩ := cert
  obtain ⟨u⟩ := window ok d hd
  obtain ⟨w⟩ := window ok c hc
  obtain ⟨i, li, ir, oi⟩ := (u.spec z).mp dz
  have inY := u.inside ok sy dy
  have outA := u.outside (hit ok .a) da
  have outS := u.outside (hit ok .«ś») ds
  have inA := w.inside ok sa ca
  have outZ := w.outside oi cz
  have before : w.hi ≤ i := by omega
  obtain ⟨mem, after, le⟩ := nextCut_spec u.mem ir
  have different : nextCut ms i ≠ nextCut ms b.pos := by
    have := b.later
    have := b.after
    omega
  have fresh : ∀ x ∈ r, nextCut ms (xs.idxOf x) ≠ nextCut ms i := by
    intro x hx
    have sx := singles x hx
    by_cases early : xs.idxOf x < i
    · obtain ⟨p, hp, yes, no⟩ := sep x hx
      exact Nat.ne_of_lt (cut_lt (ok p hp) yes no sx (hit ok x) oi early after)
    intro eq
    have := cut_after ok sx
    have dx : denote d x := (u.spec x).mpr ⟨_, by omega, by omega, hit ok x⟩
    have := w.inside ok sx (sub x hx dx)
    omega
  obtain ⟨unique, cover⟩ := count ok b nd singles (ordered ind)
  have more := (List.nodup_cons (a := nextCut ms i)).mpr (And.intro
    (by
      intro h
      rcases List.mem_cons.mp h with eq | h
      · exact different eq
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp h
      exact fresh x hx eq) unique)
  have le := length_le_of_cover more (xs := ms) (by
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact mem
    · exact cover m hm)
  rwa [List.length_cons, List.length_cons, List.length_map] at le

/-- If v precedes y, then y itself supplies the missing charge. -/
private theorem special (ok : Represents xs ms) (b : Bonus xs ms .«ś»)
    (sa : Single xs .a) (sy : Single xs .y) (sv : Single xs .v) (ss : Single xs .«ś»)
    (r : List Sound) (singles : ∀ x ∈ r, Single xs x)
    (z : Sound) (d c : Code)
    (cert : r.Nodup ∧ Independent r ∧ (∀ x ∈ r, Sep x z) ∧
      d ∈ inventory ∧ denote d z ∧ denote d .y ∧ ¬ denote d .a ∧
      ¬ denote d .«ś» ∧ c ∈ inventory ∧ denote c .a ∧
      ¬ denote c z ∧ (∀ x ∈ r, denote d x → denote c x))
    (back : (.y :: r).Nodup ∧ ∀ x ∈ .y :: r, ∀ q ∈ .y :: r,
      x = q ∨ (x = .y ∧ q = .v) ∨ Sep x q) :
    r.length + 2 ≤ ms.length := by
  rcases Nat.lt_or_ge (xs.idxOf .y) (xs.idxOf .v) with ord | ord
  · obtain ⟨ay, ys⟩ := forward_order ok sa sy sv ss ord
    exact special_forward ok b sa sy ay ys r singles z d c cert
  · apply count_le ok b back.1
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact sy
      · exact singles x hx
    · intro x hx q hq lt
      rcases back.2 x hx q hq with rfl | ⟨rfl, rfl⟩ | sep
      · omega
      · omega
      · exact sep

private theorem shared_only (ok : Represents xs ms)
    (single : ∀ x ∈ leftCore, Single xs x) (sy : Single xs .y) :
    14 ≤ ms.length ∨ 58 ≤ xs.length + ms.length := by
  have sa := single .a (by decide)
  have sv := single .v (by decide)
  have ss := single .«ś» (by decide)
  obtain ⟨b⟩ := bonus ok ss sy (by decide) (by decide)
  by_cases sl : Single xs .l
  · have extra : ∀ x ∈ .l :: leftCore, Single xs x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact sl
      · exact single x hx
    exact .inl (special ok b sa sy sv ss _ extra .jh (.y, 8) (.a, 7)
      (by exact ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩) (by decide +kernel))
  by_cases sj : Single xs .jh
  · have extra : ∀ x ∈ .jh :: leftCore, Single xs x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact sj
      · exact single x hx
    exact .inl (special ok b sa sy sv ss _ extra .l (.y, 6) (.a, 5)
      (by exact ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩) (by decide +kernel))
  have cuts : 13 ≤ ms.length := special ok b sa sy sv ss _ single .l (.y, 6) (.a, 5)
    (by exact ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩) (by decide +kernel)
  have len := length_le_of_repeats (ds := [.h, .l, .jh]) sounds_drop_last_nodup
    (fun x _ => covers_sounds ok.realizes x) (by decide) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact h_must_repeat ok.realizes
      · exact sl
      · exact sj)
  have min : 45 ≤ xs.length := len
  exact .inr (by omega)

/-- Saving even one cut relative to the traditional inventory increases
the total cost by at least one. -/
theorem tradeoff (ok : Represents xs ms) :
    14 ≤ ms.length ∨ 58 ≤ xs.length + ms.length := by
  by_cases allLeft : ∀ x ∈ leftCore, Single xs x
  · by_cases sy : Single xs .y
    · exact shared_only ok allLeft sy
    · exact .inr (outsider ok sy left (by decide) independent_left rfl)
  · obtain ⟨z, fail⟩ := Classical.not_forall.mp allLeft
    have hz : z ∈ leftCore := Classical.byContradiction (fun no => fail (fun h => (no h).elim))
    have dup : ¬ Single xs z := fun single => fail (fun _ => single)
    have disjoint : ∀ x ∈ leftCore, ([.h, x] ++ right).Nodup := by decide
    exact .inr (outsider ok dup right (disjoint z hz) independent_right rfl)

/-- This rules out all alternative cost-57 splits. -/
theorem total_eq_iff (ok : Represents xs ms) :
    xs.length + ms.length = 57 ↔ xs.length = 43 ∧ ms.length = 14 := by
  have := minimum_length ok.realizes
  have := tradeoff ok
  omega

/-- Every list with at most thirteen cuts needs at least 45 sounds. -/
theorem thirteen_lower_bound (ok : Represents xs ms) (h : ms.length ≤ 13) :
    45 ≤ xs.length := by
  have := tradeoff ok
  omega

theorem twelve_lower_bound (ok : Represents xs ms) (h : ms.length ≤ 12) :
    46 ≤ xs.length := by
  have := tradeoff ok
  omega

theorem eleven_lower_bound (ok : Represents xs ms) (h : ms.length ≤ 11) :
    47 ≤ xs.length := by
  have := tradeoff ok
  omega

open Panini.Tradeoff

/-- The thirteen-cut witness is optimal even against competitors using
fewer than thirteen cuts. -/
theorem thirteen_minimum :
    Represents thirteenSounds thirteenEnds ∧ thirteenEnds.length = 13 ∧
    thirteenSounds.length = 45 ∧
    ∀ xs ms, Represents xs ms → ms.length ≤ 13 → 45 ≤ xs.length :=
  ⟨thirteen_represents, thirteen_sizes.1, thirteen_sizes.2.2, fun _ _ => thirteen_lower_bound⟩

end Panini.Frontier
