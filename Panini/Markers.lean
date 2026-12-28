import Panini.Inventory
import Panini.Intervals

/-!
# How many closing markers are necessary?

The list of sounds may be in any order. Only h may occur more than once.
All the endpoints below are *positions*. Several classes can use the same
endpoint. We do not require a particular spelling for any marker.

We use an order certificate derived from the classes in `inventory`.
An outsider to an interval is on the same side of all of its members.
This propagates one choice (the order of a and l) to many forced comparisons.
An interval containing x but excluding a later y needs a marker between them.
Hence chains of separated positions give lower bounds on the number of marks.

Compare W. Petersen, *Zur Minimalität von Pāṇinis Śivasūtras*, §6.1.
-/

namespace Panini

/-- A half-open interval whose right boundary is among the available markers. -/
def Marked {α : Type _} (xs : List α) (marks : List Nat) (C : α → Prop) : Prop :=
  ∃ lo hi : Nat, hi ∈ marks ∧ ∀ x, C x ↔ ∃ i, lo ≤ i ∧ i < hi ∧ Occurs xs x i

theorem idx_occurs_of_mem {xs : List Sound} {x : Sound} (hx : x ∈ xs) :
    Occurs xs x (xs.idxOf x) := by
  unfold Occurs
  induction xs with
  | nil => contradiction
  | cons w ys ih =>
    by_cases eq : w = x
    · subst w
      simp
    · have mem : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm eq)
      simpa [List.idxOf_cons, cond_eq_if, eq] using ih mem

namespace EndpointProof

-- We pick one representative of each label. That of h is chosen inside
-- the interval for śaL. Other classes containing h may use a different copy.
private abbrev Inside (c : Code) (x : Sound) :=
  (x ≠ .h ∨ c = (.«ś», 14)) ∧ denote c x

private structure Layout (p : Sound → Nat) (marks : List Nat) : Prop where
  apart : ∀ x w, x ≠ w → p x ≠ p w
  witness : ∀ c ∈ inventory, ∃ lo hi : Nat, hi ∈ marks ∧
    (∀ x, Inside c x → lo ≤ p x ∧ p x < hi) ∧
    (∀ w, ¬ denote c w → ¬ (lo ≤ p w ∧ p w < hi))

private theorem layout_exists {xs : List Sound} {marks : List Nat}
    (uniq : ∀ x, x ≠ .h → Single xs x) (covers : ∀ x, x ∈ xs)
    (used : ∀ c ∈ inventory, Marked xs marks (denote c)) :
    ∃ p, Layout p marks ∧ p .a = xs.idxOf .a ∧ p .l = xs.idxOf .l ∧
      ∀ x, Occurs xs x (p x) := by
  obtain ⟨l, r, hr, slice⟩ := used (.«ś», 14) (by decide)
  obtain ⟨i, li, ir, occ⟩ := (slice .h).mp (by decide)
  let p (x : Sound) := if x = .h then i else xs.idxOf x
  have hit (x : Sound) : Occurs xs x (p x) := by
    unfold p
    split
    · subst x; exact occ
    · exact idx_occurs_of_mem (covers x)
  refine ⟨p, ⟨?_, ?_⟩, rfl, rfl, hit⟩
  · intro x w ne eq
    have hx := hit x
    rw [eq] at hx
    exact ne (Option.some.inj (hx.symm.trans (hit w)))
  intro c hc
  have aux : ∃ lo hi : Nat, hi ∈ marks ∧
      (∀ x, denote c x ↔ ∃ j, lo ≤ j ∧ j < hi ∧ Occurs xs x j) ∧
      (c = (.«ś», 14) → lo ≤ i ∧ i < hi) := by
    by_cases eq : c = (.«ś», 14)
    · subst c
      exact ⟨l, r, hr, slice, fun _ => ⟨li, ir⟩⟩
    obtain ⟨lo, hi, hm, w⟩ := used c hc
    exact ⟨lo, hi, hm, w, fun e => False.elim (eq e)⟩
  obtain ⟨lo, hi, hm, w, special⟩ := aux
  refine ⟨lo, hi, hm, ?_, fun z hy h => hy ((w z).mpr ⟨_, h.1, h.2, hit z⟩)⟩
  rintro x ⟨hx, mem⟩
  by_cases h : x = .h
  · subst x
    exact special (hx.resolve_left (fun n => n rfl))
  obtain ⟨j, lj, jr, oj⟩ := (w x).mp mem
  rw [uniq x h _ _ (hit x) oj]
  exact ⟨lj, jr⟩

variable {p : Sound → Nat} {marks : List Nat} {rev : Bool}

/-- Read an order in either direction. -/
private def Prior (p : Sound → Nat) (rev : Bool) (x w : Sound) : Prop :=
  if rev then p w < p x else p x < p w

-- A position outside a given interval is to the same side of every member.
private theorem Layout.left (d : Layout p marks) (c : Code) (z : Sound)
    {x w : Sound} (ord : Prior p rev x w)
    (cert : c ∈ inventory ∧ Inside c x ∧ Inside c z ∧ ¬ denote c w) :
    Prior p rev z w := by
  obtain ⟨hc, hx, hz, hy⟩ := cert
  obtain ⟨lo, hi, _, ins, out⟩ := d.witness c hc
  have := ins x hx
  have := ins z hz
  have := out w hy
  cases rev <;> simp [Prior] at ord ⊢ <;> omega

private theorem Layout.right (d : Layout p marks) (c : Code) (z : Sound)
    {x w : Sound} (ord : Prior p rev x w)
    (cert : c ∈ inventory ∧ Inside c w ∧ Inside c z ∧ ¬ denote c x) :
    Prior p rev x z := by
  obtain ⟨hc, hy, hz, hx⟩ := cert
  obtain ⟨lo, hi, _, ins, out⟩ := d.witness c hc
  have := ins w hy
  have := ins z hz
  have := out x hx
  cases rev <;> simp [Prior] at ord ⊢ <;> omega

/-- These comparisons hold in one orientation or its reverse. The relative
order of e and ai is deliberately unspecified. -/
private structure Chain (p : Sound → Nat) (rev : Bool) : Prop where
  a_i   : Prior p rev .a .i
  i_r   : Prior p rev .i .«ṛ»
  r_e   : Prior p rev .«ṛ» .e
  r_ai  : Prior p rev .«ṛ» .ai
  e_y   : Prior p rev .e .y
  ai_y  : Prior p rev .ai .y
  y_v   : Prior p rev .y .v
  y_l   : Prior p rev .y .l
  v_l   : Prior p rev .v .l
  l_n   : Prior p rev .l .«ñ»
  n_ng  : Prior p rev .«ñ» .«ṅ»
  ng_jh : Prior p rev .«ṅ» .jh
  n_jh  : Prior p rev .«ñ» .jh
  jh_gh : Prior p rev .jh .gh
  gh_j  : Prior p rev .gh .j
  j_kh  : Prior p rev .j .kh
  kh_ch : Prior p rev .kh .ch
  ch_k  : Prior p rev .ch .k
  k_s   : Prior p rev .k .«ś»
  s_h   : Prior p rev .«ś» .h
  y_s   : Prior p rev .y .«ś»

set_option maxHeartbeats 2000000 in
private theorem chain (d : Layout p marks) (al : Prior p rev .a .l) : Chain p rev := by
  -- The sound l is outside aC and aṬ, and a is outside iṆ and yaÑ.
  have el := d.left (.a, 4) .e al (by decide)
  have ail := d.left (.a, 4) .ai al (by decide)
  have yl := d.left (.a, 5) .y al (by decide)
  have vl := d.left (.a, 5) .v al (by decide)
  have ar := d.right (.i, 6) .«ṛ» al (by decide)
  have ae := d.right (.i, 6) .e al (by decide)
  have aai := d.right (.i, 6) .ai al (by decide)
  have an' := d.right (.y, 8) .«ñ» al (by decide)
  have ajh := d.right (.y, 8) .jh al (by decide)
  have akh := d.right (.y, 12) .kh al (by decide)
  have ygh := d.right (.r, 14) .gh yl (by decide)
  have yj := d.right (.r, 14) .j yl (by decide)
  have ys := d.right (.r, 14) .«ś» yl (by decide)
  have njh := d.left (.a, 7) .«ñ» ajh (by decide)
  have jhj := d.left (.y, 8) .jh yj (by decide)
  have khs := d.left (.y, 12) .kh ys (by decide)
  have chs := d.left (.y, 12) .ch ys (by decide)
  have khc := d.right (.c, 13) .c khs (by decide)
  -- Only here is the specific occurrence of h inside śaL needed.
  have yh := d.right (.«ś», 14) .h ys (by decide)
  exact ⟨d.right (.i, 6) .i al (by decide),
         d.left (.a, 1) .i ar (by decide),
         d.left (.a, 2) .«ṛ» ae (by decide),
         d.left (.a, 2) .«ṛ» aai (by decide),
         d.right (.y, 8) .y el (by decide),
         d.right (.y, 8) .y ail (by decide),
         d.right (.v, 14) .v yl (by decide), yl, vl,
         d.left (.a, 6) .l an' (by decide),
         d.right (.m, 12) .«ṅ» njh (by decide),
         d.left (.a, 7) .«ṅ» ajh (by decide), njh,
         d.left (.y, 8) .jh ygh (by decide),
         d.left (.jh, 9) .gh jhj (by decide),
         d.left (.a, 10) .j akh (by decide),
         d.right (.ch, 11) .ch khc (by decide),
         d.right (.c, 13) .k chs (by decide),
         d.left (.y, 12) .k ys (by decide),
         d.left (.y, 13) .«ś» yh (by decide), ys⟩

/-- Number of markers at or before a given position. -/
private def rank (marks : List Nat) (n : Nat) : Nat :=
  marks.countP (fun m => decide (m ≤ n))

private theorem rank_lt {i j m : Nat} (mem : m ∈ marks) (im : i < m) (mj : m ≤ j) :
    rank marks i < rank marks j := by
  have mono (xs : List Nat) : rank xs i ≤ rank xs j := by
    unfold rank
    apply List.countP_mono_left
    intro a _ ha
    simp at ha ⊢
    omega
  obtain ⟨xs, ys, rfl⟩ := List.mem_iff_append.mp mem
  have mx := mono xs
  have my := mono ys
  unfold rank at *
  simp only [List.countP_append, List.countP_cons, decide_eq_true_eq, mj,
    Nat.not_le_of_lt im, if_true, if_false]
  omega

/-- A class reaching x but omitting a later z must close after x and at
or before z. This forces the count of encountered markers to increase. -/
private theorem Layout.step (d : Layout p marks) (x z : Sound) (c : Code)
    (lt : p x < p z) (cert : c ∈ inventory ∧ Inside c x ∧ ¬ denote c z) :
    rank marks (p x) < rank marks (p z) := by
  obtain ⟨hc, hx, hz⟩ := cert
  obtain ⟨lo, hi, hm, ins, out⟩ := d.witness c hc
  have := ins x hx
  have := out z hz
  exact rank_lt hm (by omega) (by omega)

private theorem Layout.last (d : Layout p marks) (x : Sound) (c : Code)
    (cert : c ∈ inventory ∧ Inside c x) : rank marks (p x) < marks.length := by
  obtain ⟨lo, hi, hm, ins, _⟩ := d.witness c cert.1
  have after := (ins x cert.2).2
  unfold rank
  refine Nat.lt_of_le_of_ne List.countP_le_length ?_
  intro eq
  have bad := List.countP_eq_length.mp eq hi hm
  simp only [decide_eq_true_eq] at bad
  omega

-- In the forward orientation, three separate boundaries fall in (ṛ,y].
private theorem forward_vowels (d : Layout p marks) (t : Chain p false) :
    rank marks (p .«ṛ») + 3 ≤ rank marks (p .y) := by
  rcases Nat.lt_or_gt_of_ne (d.apart .e .ai (by decide)) with h | h
  · have := d.step .«ṛ» .e (.a, 2) t.r_e (by decide)
    have := d.step .e .ai (.e, 3) h (by decide)
    have := d.step .ai .y (.a, 4) t.ai_y (by decide)
    omega
  · have := d.step .«ṛ» .ai (.a, 2) t.r_ai (by decide)
    have := d.step .ai .e (.ai, 4) h (by decide)
    have := d.step .e .y (.a, 4) t.e_y (by decide)
    omega

-- When ś precedes y, the yaR and haŚ intervals must both end between y
-- and the first vowel. Although both contain y, they cannot share a cut.
-- Indeed, haŚ must contain an h which yaR excludes and omit ś which yaR
-- contains. This need not be the representative h chosen in layout_exists.
private def ExtraGap (p : Sound → Nat) (marks : List Nat) : Prop :=
  ∀ z, p .y < p z → ¬ denote (.h, 10) z → rank marks (p .y) + 2 ≤ rank marks (p z)

private theorem extra_gap {xs : List Sound} (uniq : ∀ x, x ≠ .h → Single xs x)
    (used : ∀ c ∈ inventory, Marked xs marks (denote c))
    (hit : ∀ x, Occurs xs x (p x)) (ord : p .«ś» < p .y) : ExtraGap p marks := by
  intro z yz hz
  obtain ⟨a, b, mb, yaR⟩ := used (.y, 13) (by decide)
  obtain ⟨u, v, mv, haS⟩ := used (.h, 10) (by decide)
  obtain ⟨i, ai, ib, oi⟩ := (yaR .«ś»).mp (by decide)
  obtain ⟨j, aj, jb, oj⟩ := (yaR .y).mp (by decide)
  obtain ⟨k, uk, kv, ok⟩ := (haS .y).mp (by decide)
  obtain ⟨m, um, mv', om⟩ := (haS .h).mp (by decide)
  have ei := uniq .«ś» (by decide) _ _ (hit _) oi
  have ej := uniq .y (by decide) _ _ (hit _) oj
  have ek := uniq .y (by decide) _ _ (hit _) ok
  have outShi : ¬ (u ≤ i ∧ i < v) := fun h =>
    (by decide : ¬ denote (.h, 10) .«ś») ((haS _).mpr ⟨_, h.1, h.2, oi⟩)
  have outH : ¬ (a ≤ m ∧ m < b) := fun h =>
    (by decide : ¬ denote (.y, 13) .h) ((yaR _).mpr ⟨_, h.1, h.2, om⟩)
  have outZ : ¬ (u ≤ p z ∧ p z < v) := fun h => hz ((haS z).mpr ⟨_, h.1, h.2, hit z⟩)
  have r₁ : rank marks (p .y) < rank marks m := rank_lt mb (by omega) (by omega)
  have r₂ : rank marks m < rank marks (p z) := rank_lt mv (by omega) (by omega)
  omega

-- In the reverse orientation, four separate boundaries fall in (y,ṛ].
private theorem reverse_vowels (d : Layout p marks) (t : Chain p true)
    (extra : ExtraGap p marks) :
    rank marks (p .y) + 4 ≤ rank marks (p .«ṛ») := by
  rcases Nat.lt_or_gt_of_ne (d.apart .e .ai (by decide)) with h | h
  · have := extra .e t.e_y (by decide)
    have := d.step .e .ai (.e, 3) h (by decide)
    have := d.step .ai .«ṛ» (.ai, 4) t.r_ai (by decide)
    omega
  · have := extra .ai t.ai_y (by decide)
    have := d.step .ai .e (.ai, 4) h (by decide)
    have := d.step .e .«ṛ» (.e, 3) t.r_e (by decide)
    omega

/-- a, ṛ, {e, ai}, y, l, ñ, jh, gh, j, ch, k, ś, h -/
private theorem forward_count (d : Layout p marks) (ord : p .a < p .l) :
    14 ≤ marks.length := by
  have t := chain (rev := false) d ord
  have := d.step .a .«ṛ» (.a, 1) (Nat.lt_trans t.a_i t.i_r) (by decide)
  have := forward_vowels d t
  have := d.step .y .l (.a, 5) t.y_l (by decide)
  have := d.step .l .«ñ» (.y, 6) t.l_n (by decide)
  have := d.step .«ñ» .jh (.a, 7) t.n_jh (by decide)
  have := d.step .jh .gh (.y, 8) t.jh_gh (by decide)
  have := d.step .gh .j (.jh, 9) t.gh_j (by decide)
  have := d.step .j .ch (.j, 10) (Nat.lt_trans t.j_kh t.kh_ch) (by decide)
  have := d.step .ch .k (.ch, 11) t.ch_k (by decide)
  have := d.step .k .«ś» (.kh, 12) t.k_s (by decide)
  have := d.step .«ś» .h (.«ś», 13) t.s_h (by decide)
  have := d.last .h (.«ś», 14) (by decide)
  omega

/-- ś, k, ch, kh, j, gh, jh, ṅ, ñ, v, y, h, {e, ai}, ṛ, i, a -/
private theorem reverse_count {xs : List Sound} (d : Layout p marks) (ord : p .l < p .a)
    (uniq : ∀ x, x ≠ .h → Single xs x) (used : ∀ c ∈ inventory, Marked xs marks (denote c))
    (hit : ∀ x, Occurs xs x (p x)) : 17 ≤ marks.length := by
  have t := chain (rev := true) d ord
  have := d.step .«ś» .k (.«ś», 13) t.k_s (by decide)
  have := d.step .k .ch (.c, 13) t.ch_k (by decide)
  have := d.step .ch .kh (.ch, 11) t.kh_ch (by decide)
  have := d.step .kh .j (.kh, 12) t.j_kh (by decide)
  have := d.step .j .gh (.j, 10) t.gh_j (by decide)
  have := d.step .gh .jh (.bh, 9) t.jh_gh (by decide)
  have := d.step .jh .«ṅ» (.jh, 9) t.ng_jh (by decide)
  have := d.step .«ṅ» .«ñ» (.m, 12) t.n_ng (by decide)
  have := d.step .«ñ» .v (.r, 14) (Nat.lt_trans t.l_n t.v_l) (by decide)
  have := d.step .v .y (.v, 14) t.y_v (by decide)
  have := reverse_vowels d t (extra_gap uniq used hit t.y_s)
  have := d.step .«ṛ» .i (.u, 2) t.i_r (by decide)
  have := d.step .i .a (.i, 2) t.a_i (by decide)
  have := d.last .a (.a, 1) (by decide)
  omega

end EndpointProof

open EndpointProof

/-- Any order covering the sounds with no repeats except possibly h needs
at least fourteen closing positions, even with arbitrary marker identities. -/
theorem markers_lower_bound {xs : List Sound} {marks : List Nat}
    (uniq : ∀ x, x ≠ .h → Single xs x) (covers : ∀ x, x ∈ xs)
    (used : ∀ c ∈ inventory, Marked xs marks (denote c)) : 14 ≤ marks.length := by
  obtain ⟨p, d, _, _, hit⟩ := layout_exists uniq covers used
  rcases Nat.lt_or_gt_of_ne (d.apart .a .l (by decide)) with h | h
  · exact forward_count d h
  · exact Nat.le_trans (by decide : 14 ≤ 17) (reverse_count d h uniq used hit)

/-- Reversing the relative order of a and l incurs at least three extra marks. -/
theorem reverse_markers_lower_bound {xs : List Sound} {marks : List Nat}
    (uniq : ∀ x, x ≠ .h → Single xs x) (covers : ∀ x, x ∈ xs)
    (used : ∀ c ∈ inventory, Marked xs marks (denote c))
    (back : xs.idxOf .l < xs.idxOf .a) : 17 ≤ marks.length := by
  obtain ⟨p, d, ha, hl, hit⟩ := layout_exists uniq covers used
  exact reverse_count d (by rw [ha, hl]; exact back) uniq used hit

/-!
## A witness showing that seventeen suffices

Start with the reverse of the traditional list. In it move j to the start
of the unaspirated voiced stops and m to the start of the nasals.
The following interval certificate is in inventory order. Each pair is
a zero-based start and an exclusive endpoint, so [38,43) is aK.
-/

def reverseSounds : List Sound := [
  .h, .s, .«ṣ», .«ś», .p, .k, .t, .«ṭ», .c, .th, .«ṭh», .ch, .ph, .kh,
  .j, .d, .«ḍ», .g, .b, .dh, .«ḍh», .gh, .bh, .jh,
  .m, .n, .«ṇ», .«ṅ», .«ñ», .l, .r, .v, .y, .h,
  .au, .ai, .o, .e, .«ḷ», .«ṛ», .u, .i, .a
]

def reverseEnds : List Nat :=
  [4, 9, 12, 14, 19, 23, 24, 28, 31, 32, 33, 34, 36, 38, 41, 42, 43]

private def reverseCuts : List (Nat × Nat) := [
  (38,43), (34,43), (30,43), (40,43), (29,43), (24,43), (0,43), (14,43),
  (38,42), (34,42), (29,42), (38,41), (36,38), (34,38), (34,36),
  (4,14), (1,14), (25,28), (1,9), (6,12), (14,19),
  (4,24), (1,24), (0,24), (14,24), (19,24),
  (15,19), (19,23), (4,28), (22,33), (29,33), (24,33), (4,33), (1,33),
  (0,31), (0,32), (14,32), (1,4), (0,4), (0,34), (14,34)
]

private def reverseCert := inventory.zip reverseCuts

private theorem reverse_coverage : reverseCert.map Prod.fst = inventory := by decide

set_option maxHeartbeats 2000000 in
private theorem reverse_check :
    ∀ rec' ∈ reverseCert, rec'.2.2 ∈ reverseEnds ∧
      ∀ x ∈ sounds, (denote rec'.1 x ↔ x ∈ (reverseSounds.take rec'.2.2).drop rec'.2.1) := by
  decide +kernel

theorem reverse_realizes :
    ∀ c ∈ inventory, Marked reverseSounds reverseEnds (denote c) := by
  intro c hc
  rw [← reverse_coverage] at hc
  obtain ⟨⟨code, lo, hi⟩, ok, rfl⟩ := List.mem_map.mp hc
  have checked := reverse_check _ ok
  refine ⟨lo, hi, checked.1, fun x => (checked.2 x (mem_sounds x)).trans ?_⟩
  exact mem_slice_iff (xs := reverseSounds) (x := x) (lo := lo) (hi := hi)

theorem reverse_sizes :
    reverseSounds.length = 43 ∧ reverseEnds.length = 17 ∧
    reverseEnds.Nodup ∧ reverseSounds.idxOf .l < reverseSounds.idxOf .a := by decide

end Panini
