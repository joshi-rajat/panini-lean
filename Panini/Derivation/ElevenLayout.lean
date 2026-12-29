import Panini.Width
import Panini.Total

/-!
# Packing all target classes into eleven cuts

The target sets are precisely those of `Panini.Inventory`. Starts are free,
cuts may repeat or be unsorted, and no assumption is made about the order of
the sounds. At the minimum number of cuts each cut has to serve one member
of any fixed antichain of size eleven. We exploit not just this saturation
but also the positions of occurrences inside crossing intervals.
-/
namespace Panini.Derivation.ElevenLayout

set_option linter.constructorNameAsVariable false

variable {xs : List Sound} {ms : List Nat} {p q : Code} {x : Sound}

private def anchors : List Code := [
  (.a, 1), (.u, 2), (.e, 3), (.ai, 4), (.ch, 11), (.«ṅ», 7),
  (.c, 13), (.b, 10), (.bh, 9), (.y, 6), (.«ś», 14)
]

private theorem targets : ∀ c ∈ anchors, c ∈ inventory := by decide
private theorem apart : anchors.Pairwise Incomparable := by decide +kernel

private structure Span (xs : List Sound) (ms : List Nat) (p : Code) where
  lo : Nat
  hi : Nat
  mem : hi ∈ ms
  spec : ∀ x, denote p x ↔ ∃ i, lo ≤ i ∧ i < hi ∧ Occurs xs x i

private noncomputable def interval (ok : Represents xs ms) (c : Code) (hc : c ∈ inventory) :
    Span xs ms c :=
  Classical.choice (by
    obtain ⟨l, r, hm, hs⟩ := ok c hc
    exact ⟨⟨l, r, hm, hs⟩⟩)

/-- Removing any unused cut would leave room for only ten members. -/
private theorem saturated (ok : Represents xs ms) (bound : ms.length ≤ 11)
    {r : Nat} (mem : r ∈ ms) :
    ∃ c, ∃ h : c ∈ anchors, (interval ok c (targets c h)).hi = r := by
  apply Classical.byContradiction
  intro none
  have avail : ∀ c ∈ anchors, Marked xs (ms.erase r) (denote c) := by
    intro c hc
    let a := interval ok c (targets c hc)
    have ne : a.hi ≠ r := fun h => none ⟨c, hc, h⟩
    exact ⟨a.lo, a.hi, (List.mem_erase_of_ne ne).mpr a.mem, a.spec⟩
  have le : 11 ≤ (ms.erase r).length := markers_of_antichain apart avail
  rw [List.length_erase_of_mem mem] at le
  omega

private theorem hit (ok : Represents xs ms) (x : Sound) :
    Occurs xs x (xs.idxOf x) := idx_occurs_of_mem (covers_sounds ok.realizes x)

private theorem Span.inside (a : Span xs ms p) (ok : Represents xs ms)
    (sx : Single xs x) (hx : denote p x) :
    a.lo ≤ xs.idxOf x ∧ xs.idxOf x < a.hi := by
  obtain ⟨j, lj, jr, oj⟩ := (a.spec x).mp hx
  rw [← sx _ _ oj (hit ok x)]
  exact ⟨lj, jr⟩

private theorem Span.outside (a : Span xs ms p) {i : Nat}
    (ox : Occurs xs x i) (hx : ¬denote p x) : ¬ (a.lo ≤ i ∧ i < a.hi) :=
  fun h => hx ((a.spec x).mpr ⟨i, h.1, h.2, ox⟩)

private theorem Span.separate (a : Span xs ms p) (b : Span xs ms q)
    (diff : Incomparable p q) : a.hi ≠ b.hi := by
  intro eq
  obtain ⟨⟨u, ua, ub⟩, ⟨v, vb, va⟩⟩ := diff
  obtain ⟨i, li, ir, oi⟩ := (a.spec u).mp ua
  obtain ⟨j, lj, jr, oj⟩ := (b.spec v).mp vb
  have := a.outside oj va
  have := b.outside oi ub
  omega

private abbrev Miss (p q : Code) := ∃ y ∈ decode p.1 p.2, ¬denote q y

/-- If an intervening interval excludes the sound at i, it starts after
i. It cannot contain a label absent from a longer interval covering i. -/
private theorem Span.block (a : Span xs ms p) (b : Span xs ms q)
    {i : Nat} (ox : Occurs xs x i) (no : ¬denote p x) (miss : Miss p q)
    (right : i < a.hi) (left : b.lo ≤ i) : b.hi < a.hi := by
  obtain ⟨y, ya, yb⟩ := miss
  obtain ⟨j, lj, jr, oj⟩ := (a.spec y).mp ya
  have := a.outside ox no
  have := b.outside oj yb
  omega


/-- At the earlier of the ends of two intervals covering a singleton,
the chosen anchor must either contain that singleton or be included in
both intervals. -/
private theorem shared (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (a : Span xs ms p) (b : Span xs ms q) (sx : Single xs x)
    (xa : denote p x) (xb : denote q x) :
    ∃ c, ∃ h : c ∈ anchors, (interval ok c (targets c h)).hi = min a.hi b.hi ∧
      ¬(¬denote c x ∧ (Miss c p ∨ Miss c q)) := by
  have m : min a.hi b.hi ∈ ms := by
    rcases Nat.le_total a.hi b.hi with le | le
    · rw [Nat.min_eq_left le]
      exact a.mem
    · rw [Nat.min_eq_right le]
      exact b.mem
  obtain ⟨c, hc, eq⟩ := saturated ok bound m
  refine ⟨c, hc, eq, ?_⟩
  let w := interval ok c (targets c hc)
  change w.hi = _ at eq
  have ia := a.inside ok sx xa
  have ib := b.inside ok sx xb
  have after : xs.idxOf x < w.hi := by omega
  rintro ⟨no, miss | miss⟩
  · have := w.block a (hit ok x) no miss after ia.1
    omega
  · have := w.block b (hit ok x) no miss after ib.1
    omega

/-- The jh in yaÑ and the jh in jhaṢ need distinct occurrences. -/
theorem jh_repeats (ok : Represents xs ms) (bound : ms.length ≤ 11) :
    ¬Single xs .jh := by
  intro sx
  obtain ⟨c, hc, _, clean⟩ := shared ok bound
    (interval ok (.y, 8) (by decide)) (interval ok (.jh, 9) (by decide))
    sx (by decide) (by decide)
  have check : ∀ d ∈ anchors, ¬denote d .jh ∧
      (Miss d (.y, 8) ∨ Miss d (.jh, 9)) := by decide +kernel
  exact clean (check c hc)

/-- No anchor can close the intersection of aṬ and vaŚ on a lone v or
r. The only candidate, yaṆ, is incomparable with both. -/
theorem vr_repeat (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (hx : x ∈ [.v, .r]) : ¬Single xs x := by
  intro sx
  let a := interval ok (.a, 5) (by decide)
  let b := interval ok (.v, 10) (by decide)
  have both : ∀ z ∈ [.v, .r], denote (.a, 5) z ∧ denote (.v, 10) z := by decide
  obtain ⟨c, hc, eq, clean⟩ := shared ok bound a b sx (both x hx).1 (both x hx).2
  have check : ∀ z ∈ [.v, .r], ∀ d ∈ anchors, d = (.y, 6) ∨
      (¬denote d z ∧ (Miss d (.a, 5) ∨ Miss d (.v, 10))) := by decide +kernel
  have cy := (check x hx c hc).resolve_right clean
  subst c
  let w := interval ok (.y, 6) (by decide)
  change w.hi = _ at eq
  have := w.separate a (by decide +kernel)
  have := w.separate b (by decide +kernel)
  omega

/-- If y occurs only once, yaṆ must close before aṬ. Similarly a single
l forces yaṆ to close before vaŚ. The respective exclusions of l and y
would then force both orders of the two sounds. -/
theorem yl_repeat (ok : Represents xs ms) (bound : ms.length ≤ 11) :
    ¬Single xs .y ∨ ¬Single xs .l := by
  by_cases sy : Single xs .y
  · right
    intro sl
    let a := interval ok (.a, 5) (by decide)
    let b := interval ok (.v, 10) (by decide)
    let w := interval ok (.y, 6) (by decide)
    have earlier {d : Code} (t : Span xs ms d) {z : Sound} (sz : Single xs z)
        (yes : denote d z) (yw : denote (.y, 6) z) (inc : Incomparable (.y, 6) d) :
        w.hi < t.hi := by
      obtain ⟨c, hc, eq, clean⟩ := shared ok bound w t sz yw yes
      have check : ∀ k ∈ anchors, k = (.y, 6) ∨
          (∀ u ∈ decode .y 6, ¬denote k u ∧ Miss k (.y, 6)) := by decide +kernel
      have cy : c = (.y, 6) := by
        rcases check c hc with eq | out
        · exact eq
        · exact (clean ⟨(out z yw).1, .inl (out z yw).2⟩).elim
      subst c
      change w.hi = _ at eq
      have := w.separate t inc
      omega
    have := earlier a sy (by decide) (by decide) (by decide +kernel)
    have := earlier b sl (by decide) (by decide) (by decide +kernel)
    have := w.inside ok sy (by decide)
    have := w.inside ok sl (by decide)
    have := a.inside ok sy (by decide)
    have := b.inside ok sl (by decide)
    have := a.outside (hit ok .l) (by decide)
    have := b.outside (hit ok .y) (by decide)
    omega
  · exact .inl sy


/-- chaV must end with khaY. If caR shares a singleton from k,p with
khaY and one from c,ṭ,t with chaV, its start precedes chaV's start.
The kh of khaY must then be before caR. This forces the s of caR to
be beyond khaY, so that caR would also contain the ch of chaV. -/
private theorem crossing (ok : Represents xs ms) (bound : ms.length ≤ 11)
    {z : Sound} (hx : x ∈ [.k, .p]) (hz : z ∈ [.c, .«ṭ», .t])
    (sx : Single xs x) (sz : Single xs z) : False := by
  let a := interval ok (.kh, 12) (by decide)
  let b := interval ok (.ch, 11) (by decide)
  let d := interval ok (.c, 13) (by decide)
  have eq : b.hi = a.hi := by
    obtain ⟨c, hc, eq⟩ := saturated ok bound a.mem
    have check : ∀ k ∈ anchors, k = (.ch, 11) ∨ Incomparable k (.kh, 12) := by
      decide +kernel
    rcases check c hc with e | diff
    · subst c
      exact eq
    · exact ((interval ok c (targets c hc)).separate a diff eq).elim
  have xc : ∀ u ∈ [.k, .p], denote (.kh, 12) u ∧ ¬denote (.ch, 11) u ∧
      denote (.c, 13) u := by decide
  have zc : ∀ u ∈ [.c, .«ṭ», .t], denote (.ch, 11) u ∧ denote (.c, 13) u := by decide
  have := a.inside ok sx (xc x hx).1
  have := b.outside (hit ok x) (xc x hx).2.1
  have := d.inside ok sx (xc x hx).2.2
  have := b.inside ok sz (zc z hz).1
  have := d.inside ok sz (zc z hz).2
  obtain ⟨i, il, ir, oi⟩ := (a.spec .kh).mp (by decide)
  have := b.outside oi (by decide)
  have := d.outside oi (by decide)
  have left : a.lo < d.lo := by omega
  obtain ⟨j, jl, jr, oj⟩ := (d.spec .s).mp (by decide)
  have := a.outside oj (by decide)
  have right : a.hi < d.hi := by omega
  obtain ⟨k, kl, kr, ok'⟩ := (b.spec .ch).mp (by decide)
  have := d.outside ok' (by decide)
  omega

theorem stops_repeat (ok : Represents xs ms) (bound : ms.length ≤ 11) :
    (∀ z ∈ [.k, .p], ¬Single xs z) ∨ (∀ z ∈ [.c, .«ṭ», .t], ¬Single xs z) := by
  by_cases pair : ∀ z ∈ [.k, .p], ¬Single xs z
  · exact .inl pair
  right
  obtain ⟨x, fail⟩ := Classical.not_forall.mp pair
  have hx : x ∈ [.k, .p] := Classical.byContradiction (fun no => fail (fun h => (no h).elim))
  exact fun z hz sz => fail (fun _ sx => crossing ok bound hx hz sx sz)

private theorem count (ok : Represents xs ms) (bound : ms.length ≤ 11)
    {z : Sound} {ds : List Sound} (hz : z ∈ [.y, .l]) (sz : ¬Single xs z)
    (hd : ds ∈ [[.k, .p], [.c, .«ṭ», .t]]) (dup : ∀ t ∈ ds, ¬Single xs t) :
    47 + ds.length ≤ xs.length := by
  have nd : ∀ t ∈ [.y, .l], ∀ d ∈ [[.k, .p], [.c, .«ṭ», .t]],
      ([.h, .jh, .v, .r, t] ++ d : List Sound).Nodup := by decide
  have rep : ∀ t ∈ [.h, .jh, .v, .r, z] ++ ds, ¬Single xs t := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact h_must_repeat ok.realizes
      · exact jh_repeats ok bound
      · exact vr_repeat ok bound (by decide)
      · exact vr_repeat ok bound (by decide)
      · exact sz
    · exact dup t ht
  have le := length_le_of_repeats sounds_drop_last_nodup
    (fun x _ => covers_sounds ok.realizes x) (nd z hz ds hd) rep
  rw [List.length_append] at le
  change 42 + (5 + ds.length) ≤ xs.length at le
  omega

/-- Even when all starts and cuts are freely reassigned, at least seven
sound positions beyond the 42 distinct sounds are required at eleven cuts. -/
theorem eleven_lower_bound (ok : Represents xs ms) (bound : ms.length ≤ 11) :
    49 ≤ xs.length := by
  have either : ∃ z ∈ [.y, .l], ¬Single xs z := by
    rcases yl_repeat ok bound with y | l
    · exact ⟨.y, by decide, y⟩
    · exact ⟨.l, by decide, l⟩
  obtain ⟨z, hz, sz⟩ := either
  rcases stops_repeat ok bound with kp | ctt
  · exact count ok bound (ds := [.k, .p]) hz sz (by decide) kp
  · have le : 50 ≤ xs.length :=
      count ok bound (ds := [.c, .«ṭ», .t]) hz sz (by decide) ctt
    omega



/-! ## Which cuts are still available?

Use the order of two singletons to refine the preceding bound. In one
direction the three stops c, ṭ, t all repeat. In the other the vowels
cannot all be single, and yaÑ requires either a second bh or two
repetitions among the semivowels. -/

private abbrev nasal : Code := (.«ṅ», 7)
private abbrev voiced : Code := (.b, 10)
private abbrev glide : Code := (.y, 6)
private abbrev vow : Code := (.a, 4)
private abbrev vowelAnchors : List Code := [(.a, 1), (.u, 2), (.e, 3), (.ai, 4)]

private theorem options (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (w : Span xs ms p) (choices : List Code)
    (check : ∀ d ∈ anchors, d ∈ choices ∨ Incomparable d p) :
    ∃ d ∈ choices, ∃ h : d ∈ inventory, (interval ok d h).hi = w.hi := by
  obtain ⟨d, hd, eq⟩ := saturated ok bound w.mem
  rcases check d hd with yes | diff
  · exact ⟨d, yes, targets d hd, eq⟩
  · exact ((interval ok d (targets d hd)).separate w diff eq).elim

private theorem yaN_options (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (w : Span xs ms (.y, 8)) :
    (interval ok nasal (by decide)).hi = w.hi ∨
      (interval ok glide (by decide)).hi = w.hi := by
  obtain ⟨d, hd, h, eq⟩ := options ok bound w [nasal, glide] (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact .inl eq
  · exact .inr eq

private abbrev Plain (xs : List Sound) := ∀ x ∈ decode .a 4, Single xs x

/-- A single i has to be earlier than uK, which closes with iK.
If a came after i, aṆ₁ would also contain ṛ. -/
private theorem a_first (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (all : Plain xs) : xs.idxOf .a < xs.idxOf .i := by
  let a := interval ok (.a, 1) (by decide)
  let b := interval ok (.i, 2) (by decide)
  let c := interval ok (.u, 2) (by decide)
  have endEq : c.hi = b.hi := by
    obtain ⟨d, hd, h, eq⟩ := options ok bound b [(.u, 2)] (by decide +kernel)
    have := List.mem_singleton.mp hd
    subst d
    exact eq
  have := a.inside ok (all .a (by decide)) (by decide)
  have := a.inside ok (all .i (by decide)) (by decide)
  have := b.inside ok (all .i (by decide)) (by decide)
  have := c.outside (hit ok .i) (by decide)
  have := b.outside (hit ok .a) (by decide)
  obtain ⟨k, kl, kr, rk⟩ := (c.spec .«ṛ»).mp (by decide)
  have := a.outside rk (by decide)
  omega

/-- A y in iṆ has to be after a. Any closing vowel interval of aṬ
or iṆ following this y would place a second vowel beyond y, in conflict
with the exclusion of y from aC. -/
private theorem vowel_end (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (all : Plain xs) (t : Span xs ms (.i, 6))
    {i : Nat} (oi : Occurs xs .y i) (ti : t.lo ≤ i) (d : Code)
    (hd : d ∈ vowelAnchors) (h : d ∈ inventory) :
    (interval ok d h).hi ≤ i := by
  have := a_first ok bound all
  have := t.inside ok (all .i (by decide)) (by decide)
  have := t.outside (hit ok .a) (by decide)
  let a := interval ok vow (by decide)
  let b := interval ok d h
  have fact : ∀ u ∈ vowelAnchors, ¬denote u .y ∧
      ∃ x ∈ decode .a 4, denote u x := by decide +kernel
  obtain ⟨no, x, hx, yes⟩ := fact d hd
  have := a.inside ok (all .a (by decide)) (by decide)
  have := a.inside ok (all x hx) hx
  have := a.outside oi (by decide)
  have := b.inside ok (all x hx) yes
  have := b.outside oi no
  change b.hi ≤ i
  omega

private theorem plain_i6 (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (all : Plain xs) (t : Span xs ms (.i, 6)) :
    (interval ok glide (by decide)).hi = t.hi := by
  obtain ⟨d, hd, h, eq⟩ := options ok bound t (glide :: vowelAnchors) (by decide +kernel)
  rcases List.mem_cons.mp hd with rfl | hd
  · exact eq
  obtain ⟨i, il, ir, oi⟩ := (t.spec .y).mp (by decide)
  have := vowel_end ok bound all t oi il d hd h
  omega

theorem y_repeats_of_single_vowels (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (all : ∀ x ∈ decode .a 4, Single xs x) : ¬Single xs .y := by
  intro sy
  let t := interval ok (.i, 6) (by decide)
  let a := interval ok (.a, 5) (by decide)
  obtain ⟨d, hd, h, eq⟩ := options ok bound a vowelAnchors (by decide +kernel)
  have := vowel_end ok bound all t (hit ok .y) (t.inside ok sy (by decide)).1 d hd h
  have := a.inside ok sy (by decide)
  omega


private theorem nasalFacts : ∀ n ∈ decode .«ṅ» 7,
    denote (.a, 7) n ∧ denote (.h, 10) n ∧ denote (.y, 8) n ∧
    denote (.v, 10) n ∧ ¬denote (.jh, 10) n ∧ ¬denote (.i, 6) n ∧
    ¬denote glide n ∧ ¬denote voiced n ∧ ¬denote (.bh, 9) n ∧
    ¬denote (.jh, 12) n := by decide +kernel

private theorem voicedFacts : ∀ j ∈ decode .b 10,
    denote (.h, 10) j ∧ denote (.jh, 10) j ∧ denote (.v, 10) j ∧
    denote (.jh, 12) j ∧ ¬denote (.y, 8) j := by decide +kernel

variable {n j : Sound}

/-- In the forward order, the aM interval and yaÑ would both have to
end at ṅaM. Every vowel cut, including the one needed by iṆ if available,
is too early. -/
theorem forward_vowel_repeat (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (hn : n ∈ decode .«ṅ» 7) (hj : j ∈ decode .b 10)
    (sn : Single xs n) (sj : Single xs j) (order : xs.idxOf n < xs.idxOf j) :
    ∃ x ∈ decode .a 4, ¬Single xs x := by
  apply Classical.byContradiction
  intro none
  have all : Plain xs := fun x hx => Classical.byContradiction (fun no => none ⟨x, hx, no⟩)
  let a := interval ok (.a, 7) (by decide)
  let t := interval ok (.i, 6) (by decide)
  let y := interval ok (.y, 8) (by decide)
  let z := interval ok (.h, 10) (by decide)
  let g := interval ok glide (by decide)
  let w := interval ok nasal (by decide)
  obtain ⟨na, nz, ny, _, _, nt, _⟩ := nasalFacts n hn
  have an := a.inside ok sn na
  have zn := z.inside ok sn nz
  have zj := z.inside ok sj (voicedFacts j hj).1
  have before : ∀ x ∈ decode .a 4, xs.idxOf x < xs.idxOf n := by
    intro x hx
    have check : ∀ u ∈ decode .a 4, ∀ b ∈ decode .b 10,
        denote (.a, 7) u ∧ ¬denote (.a, 7) b ∧ ¬denote (.h, 10) u := by decide +kernel
    obtain ⟨xa, ja, xz⟩ := check x hx j hj
    have := a.inside ok (all x hx) xa
    have := a.outside (hit ok j) ja
    have := z.outside (hit ok x) xz
    omega
  have early : g.hi ≤ xs.idxOf n := by
    have eq : g.hi = t.hi := plain_i6 ok bound all t
    have := t.inside ok (all .i (by decide)) (by decide)
    have := t.outside (hit ok n) nt
    have := before .i (by decide)
    omega
  have wh : w.hi = y.hi := by
    rcases yaN_options ok bound y with eq | eq
    · exact eq
    · change g.hi = _ at eq
      have := y.inside ok sn ny
      omega
  obtain ⟨d, hd, h, eq⟩ :=
    options ok bound a (nasal :: glide :: vowelAnchors) (by decide +kernel)
  rcases List.mem_cons.mp hd with rfl | hd
  · change w.hi = _ at eq
    exact y.separate a (by decide +kernel) (wh.symm.trans eq)
  rcases List.mem_cons.mp hd with rfl | hd
  · change g.hi = _ at eq
    omega
  have check : ∀ u ∈ vowelAnchors, ∀ m ∈ decode .«ṅ» 7,
      ¬denote u m ∧ ∃ x ∈ decode .a 4, denote u x := by decide +kernel
  obtain ⟨no, x, hx, yes⟩ := check d hd n hn
  let v := interval ok d h
  change v.hi = _ at eq
  have := v.inside ok (all x hx) yes
  have := v.outside (hit ok n) no
  have := before x hx
  omega

/-- A lone bh has to come after the nasal, so yaÑ must close with
yaṆ. A single y or l would have to occur both before and after bh. -/
theorem forward_glides (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (hn : n ∈ decode .«ṅ» 7) (hj : j ∈ decode .b 10)
    (sn : Single xs n) (sj : Single xs j) (order : xs.idxOf n < xs.idxOf j)
    (sbh : Single xs .bh) : ∀ x ∈ [.y, .l], ¬Single xs x := by
  let a := interval ok (.a, 7) (by decide)
  let b := interval ok (.jh, 10) (by decide)
  let y := interval ok (.y, 8) (by decide)
  let g := interval ok glide (by decide)
  let w := interval ok nasal (by decide)
  obtain ⟨na, _, _, _, nb, _⟩ := nasalFacts n hn
  have := b.inside ok sj (voicedFacts j hj).2.1
  have := b.inside ok sbh (by decide)
  have := b.outside (hit ok n) nb
  have := w.inside ok sn hn
  have := w.outside (hit ok .bh) (by decide)
  have := y.inside ok sbh (by decide)
  have eq : g.hi = y.hi := by
    rcases yaN_options ok bound y with eq | eq
    · change w.hi = _ at eq
      omega
    · exact eq
  have := a.inside ok sn na
  have := a.outside (hit ok .bh) (by decide)
  have := g.outside (hit ok .bh) (by decide)
  have check : ∀ z ∈ [.y, .l], denote (.a, 7) z ∧ denote glide z := by decide
  intro x hx sx
  have := a.inside ok sx (check x hx).1
  have := g.inside ok sx (check x hx).2
  omega


/-- In reverse order vaŚ must close with ṅaM if bh is single. This
leaves only yaṆ for yaÑ, where a lone l cannot fit. -/
theorem reverse_glide (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (hn : n ∈ decode .«ṅ» 7) (hj : j ∈ decode .b 10)
    (sn : Single xs n) (sj : Single xs j) (order : xs.idxOf j < xs.idxOf n)
    (sbh : Single xs .bh) : ¬Single xs .l := by
  intro sl
  let b := interval ok (.jh, 10) (by decide)
  let y := interval ok (.y, 8) (by decide)
  let g := interval ok glide (by decide)
  let w := interval ok nasal (by decide)
  let v := interval ok (.v, 10) (by decide)
  obtain ⟨_, _, ny, nv, nb, _, ng, nj, nh, _⟩ := nasalFacts n hn
  have vn := v.inside ok sn nv
  have eq : w.hi = v.hi := by
    obtain ⟨d, hd, h, eq⟩ :=
      options ok bound v [nasal, voiced, (.bh, 9)] (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    let z := interval ok d h
    have late : z.lo ≤ xs.idxOf n → ¬denote d n → False := by
      intro l no
      exact z.outside (hit ok n) no ⟨l, by change z.hi = _ at eq; omega⟩
    rcases hd with rfl | rfl | rfl
    · exact eq
    · apply False.elim
      exact late (Nat.le_trans (z.inside ok sj hj).1 (Nat.le_of_lt order)) nj
    · have := b.inside ok sj (voicedFacts j hj).2.1
      have := b.inside ok sbh (by decide)
      have := b.outside (hit ok n) nb
      have := z.inside ok sbh (by decide)
      exact (late (by omega) nh).elim
  have gy : g.hi = y.hi := by
    rcases yaN_options ok bound y with ev | ev
    · exact (y.separate v (by decide +kernel) (ev.symm.trans eq)).elim
    · exact ev
  have := y.inside ok sn ny
  have := w.inside ok sn hn
  have := v.inside ok sl (by decide)
  have := g.inside ok sl (by decide)
  have := g.outside (hit ok n) ng
  have := w.outside (hit ok .l) (by decide)
  omega

/-- A sibilant and a stop shared by chaV and caR cannot both be
single in the reverse order. The sibilant would precede the stop, so
the kh that lies between them would have to belong to caR. -/
theorem reverse_stop (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (hn : n ∈ decode .«ṅ» 7) (hj : j ∈ decode .b 10)
    (sn : Single xs n) (sj : Single xs j) (order : xs.idxOf j < xs.idxOf n)
    {s : Sound} (hs : s ∈ [.«ś», .«ṣ», .s]) (ss : Single xs s)
    (hx : x ∈ [.c, .«ṭ», .t]) : ¬Single xs x := by
  intro sx
  let b := interval ok (.jh, 12) (by decide)
  let y := interval ok (.jh, 13) (by decide)
  let g := interval ok (.h, 10) (by decide)
  let k := interval ok (.kh, 12) (by decide)
  let c := interval ok (.ch, 11) (by decide)
  let d := interval ok (.c, 13) (by decide)
  have eq : c.hi = k.hi := by
    obtain ⟨q, hq, h, eq⟩ := options ok bound k [(.ch, 11)] (by decide +kernel)
    have := List.mem_singleton.mp hq
    subst q
    exact eq
  have f1 : ∀ z ∈ [.«ś», .«ṣ», .s], denote (.jh, 13) z ∧
      ¬denote (.h, 10) z ∧ ¬denote (.jh, 12) z ∧ ¬denote (.kh, 12) z ∧
      denote (.c, 13) z := by decide +kernel
  have f2 : ∀ z ∈ [.c, .«ṭ», .t], denote (.jh, 12) z ∧
      denote (.ch, 11) z ∧ denote (.c, 13) z := by decide
  have f3 : ∀ z ∈ decode .b 10, denote (.jh, 13) z := by decide
  have f4 : ∀ z ∈ decode .«ṅ» 7, ¬denote (.jh, 13) z := by decide
  obtain ⟨sy, sg, sb, sk, sd⟩ := f1 s hs
  obtain ⟨xb, xc, xd⟩ := f2 x hx
  have prior : xs.idxOf s < xs.idxOf x := by
    have := y.inside ok sj (f3 j hj)
    have := y.inside ok ss sy
    have := y.outside (hit ok n) (f4 n hn)
    have := g.inside ok sn (nasalFacts n hn).2.1
    have := g.inside ok sj (voicedFacts j hj).1
    have := g.outside (hit ok s) sg
    have := b.inside ok sj (voicedFacts j hj).2.2.2.1
    have := b.inside ok sx xb
    have := b.outside (hit ok s) sb
    omega
  have := c.inside ok sx xc
  have := d.inside ok sx xd
  have := d.inside ok ss sd
  have := k.outside (hit ok s) sk
  obtain ⟨i, il, ir, oi⟩ := (k.spec .kh).mp (by decide)
  have := c.outside oi (by decide)
  have := d.outside oi (by decide)
  omega


private abbrev Twice (xs : List Sound) (ds : List Sound) :=
  ∀ z ∈ ds, ¬Single xs z

private theorem joined {l r : List Sound} (left : Twice xs l) (right : Twice xs r) :
    Twice xs (l ++ r) := by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact left z h
  · exact right z h

private theorem twins {u v : Sound} (a : ¬Single xs u) (b : ¬Single xs v) :
    Twice xs [u, v] := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact a
  · exact b

private theorem alone {u : Sound} (a : ¬Single xs u) : Twice xs [u] := by
  intro z hz
  exact (List.mem_singleton.mp hz).symm ▸ a

private theorem absent {ds : List Sound} (none : ¬∃ z ∈ ds, Single xs z) :
    Twice xs ds := fun z hz sz => none ⟨z, hz, sz⟩

private theorem nine (ok : Represents xs ms) (bound : ms.length ≤ 11)
    {ds : List Sound} (dup : Twice xs ds)
    (nd : (([.h, .jh, .v, .r] : List Sound) ++ ds).Nodup) (len : 5 ≤ ds.length) : 51 ≤ xs.length := by
  have rep : Twice xs [.h, .jh, .v, .r] := joined
    (twins (h_must_repeat ok.realizes) (jh_repeats ok bound)) (fun _ => vr_repeat ok bound)
  have le := length_le_of_repeats sounds_drop_last_nodup
    (fun x _ => covers_sounds ok.realizes x) nd (joined rep dup)
  rw [List.length_append] at le
  change 42 + (4 + ds.length) ≤ xs.length at le
  omega

private theorem choosePair (ok : Represents xs ms) (bound : ms.length ≤ 11) :
    ∃ ds ∈ [[.k, .p], [.c, .t]], Twice xs ds := by
  rcases stops_repeat ok bound with kp | ctt
  · exact ⟨[.k, .p], by decide, kp⟩
  · exact ⟨[.c, .t], by decide, twins (ctt .c (by decide)) (ctt .t (by decide))⟩

private theorem reps (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (short : xs.length ≤ 50) :
    (∃ n ∈ decode .«ṅ» 7, Single xs n) ∧ (∃ j ∈ decode .b 10, Single xs j) := by
  obtain ⟨ds, hd, dup⟩ := choosePair ok bound
  have check : ∀ ds ∈ [[.k, .p], [.c, .t]], ∀ us ∈ [decode .«ṅ» 7, decode .b 10],
      (([.h, .jh, .v, .r] : List Sound) ++ (ds ++ us)).Nodup ∧ 5 ≤ (ds ++ us).length := by decide
  have one : ∀ us ∈ [decode .«ṅ» 7, decode .b 10], ∃ x ∈ us, Single xs x := by
    intro us hu
    apply Classical.byContradiction
    intro none
    obtain ⟨nd, len⟩ := check ds hd us hu
    have := nine ok bound (joined dup (absent none)) nd len
    omega
  exact ⟨one _ (by decide), one _ (by decide)⟩

private theorem forward (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (hn : n ∈ decode .«ṅ» 7) (hj : j ∈ decode .b 10)
    (sn : Single xs n) (sj : Single xs j) (order : xs.idxOf n < xs.idxOf j) :
    51 ≤ xs.length := by
  obtain ⟨ds, hd, dup⟩ := choosePair ok bound
  obtain ⟨x, hx, sx⟩ := forward_vowel_repeat ok bound hn hj sn sj order
  have pair : ∃ us ∈ [[.y, .l], [.y, .bh], [.l, .bh]], Twice xs us := by
    by_cases bh : Single xs .bh
    · exact ⟨[.y, .l], by decide, forward_glides ok bound hn hj sn sj order bh⟩
    rcases yl_repeat ok bound with y | l
    · exact ⟨[.y, .bh], by decide, twins y bh⟩
    · exact ⟨[.l, .bh], by decide, twins l bh⟩
  obtain ⟨us, hu, twice⟩ := pair
  have check : ∀ ds ∈ [[.k, .p], [.c, .t]], ∀ x ∈ decode .a 4,
      ∀ us ∈ [[.y, .l], [.y, .bh], [.l, .bh]],
      (([.h, .jh, .v, .r] : List Sound) ++ (ds ++ (us ++ [x]))).Nodup ∧
      5 ≤ (ds ++ (us ++ [x])).length := by decide +kernel
  obtain ⟨nd, len⟩ := check ds hd x hx us hu
  exact nine ok bound (joined dup (joined twice (alone sx))) nd len

private theorem reverse (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (hn : n ∈ decode .«ṅ» 7) (hj : j ∈ decode .b 10)
    (sn : Single xs n) (sj : Single xs j) (order : xs.idxOf j < xs.idxOf n) :
    51 ≤ xs.length := by
  have trio : ∃ ds ∈ [[.c, .«ṭ», .t], [.«ś», .«ṣ», .s]], Twice xs ds := by
    by_cases h : ∃ s ∈ [.«ś», .«ṣ», .s], Single xs s
    · obtain ⟨s, hs, ss⟩ := h
      exact ⟨[.c, .«ṭ», .t], by decide, fun _ =>
        reverse_stop ok bound hn hj sn sj order hs ss⟩
    exact ⟨[.«ś», .«ṣ», .s], by decide, absent h⟩
  have first : ∃ x ∈ .y :: decode .a 4, ¬Single xs x := by
    apply Classical.byContradiction
    intro none
    have all : ∀ x ∈ .y :: decode .a 4, Single xs x :=
      fun x hx => Classical.byContradiction (fun no => none ⟨x, hx, no⟩)
    exact y_repeats_of_single_vowels ok bound (fun x hx => all x (by simp [hx]))
      (all .y (by decide))
  have second : ∃ x ∈ [.l, .bh], ¬Single xs x := by
    by_cases bh : Single xs .bh
    · exact ⟨.l, by decide, reverse_glide ok bound hn hj sn sj order bh⟩
    exact ⟨.bh, by decide, bh⟩
  obtain ⟨ds, hd, dup⟩ := trio
  obtain ⟨x, hx, sx⟩ := first
  obtain ⟨z, hz, sz⟩ := second
  have check : ∀ ds ∈ [[.c, .«ṭ», .t], [.«ś», .«ṣ», .s]], ∀ x ∈ .y :: decode .a 4,
      ∀ z ∈ [.l, .bh], (([.h, .jh, .v, .r] : List Sound) ++ (ds ++ [x, z])).Nodup ∧
      5 ≤ (ds ++ [x, z]).length := by decide +kernel
  obtain ⟨nd, len⟩ := check ds hd x hx z hz
  exact nine ok bound (joined dup (twins sx sz)) nd len

/-- Nine different sounds must repeat when at most eleven cuts serve
the entire inventory. Equal, unordered and unused cuts are allowed. -/
theorem eleven_at_least_51 (ok : Represents xs ms) (bound : ms.length ≤ 11) :
    51 ≤ xs.length := by
  by_cases short : xs.length ≤ 50
  · obtain ⟨⟨n, hn, sn⟩, ⟨j, hj, sj⟩⟩ := reps ok bound short
    rcases Nat.lt_trichotomy (xs.idxOf n) (xs.idxOf j) with lt | eq | gt
    · exact forward ok bound hn hj sn sj lt
    · have on := hit ok n
      rw [eq] at on
      have same := Option.some.inj (on.symm.trans (hit ok j))
      subst j
      exact ((nasalFacts n hn).2.2.2.2.2.2.2.1 hj).elim
    · exact reverse ok bound hn hj sn sj gt
  · omega



/-! ## Three copies when no vowel repeats

The cut needed by iṆ is yaṆ's. Both yaM and yaÑ must therefore
use ṅaM's cut. Distinguish the copies of y, v and r in aṬ, iṆ and yaM
by the positions of vowels, ṅ and bh. -/

private theorem three_positions {a b c : Nat} (ha : Occurs xs x a)
    (hb : Occurs xs x b) (hc : Occurs xs x c) (ab : a < b) (bc : b < c) :
    3 ≤ xs.count x := by
  induction xs generalizing a b c with
  | nil => simp [Occurs] at ha
  | cons z rest ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases c with
      | zero => omega
      | succ c =>
        cases a with
        | zero =>
          have eq : z = x := Option.some.inj ha
          subst z
          have two : ¬Single rest x := fun one =>
            (Nat.ne_of_lt (Nat.lt_of_succ_lt_succ bc)) (one b c hb hc)
          have h := List.count_pos_iff.mpr (mem_erase_of_repeat two)
          rw [List.count_erase_self] at h
          rw [List.count_cons_self]
          omega
        | succ a =>
          exact Nat.le_trans (ih (a := a) (b := b) (c := c) ha hb hc
            (Nat.lt_of_succ_lt_succ ab) (Nat.lt_of_succ_lt_succ bc))
            List.count_le_count_cons

private abbrev semivowels : List Sound := [.y, .v, .r]

private theorem vowels_between (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (all : Plain xs) (a : Span xs ms (.a, 5)) (t : Span xs ms (.i, 6))
    {k l : Nat} (hx : x ∈ semivowels)
    (ox : Occurs xs x k) (ak : k < a.hi) (px : Occurs xs x l) (tl : t.lo ≤ l) :
    k < xs.idxOf .a ∧ xs.idxOf .a < xs.idxOf .i ∧ xs.idxOf .i < l := by
  have ai := a_first ok bound all
  have := t.inside ok (all .i (by decide)) (by decide)
  have := t.outside (hit ok .a) (by decide)
  let v := interval ok vow (by decide)
  have := v.inside ok (all .a (by decide)) (by decide)
  have := v.inside ok (all .i (by decide)) (by decide)
  have notV : ∀ z ∈ semivowels, ¬denote vow z := by decide
  have := v.outside ox (notV x hx)
  have := v.outside px (notV x hx)
  obtain ⟨d, hd, h, eq⟩ := options ok bound a vowelAnchors (by decide +kernel)
  have check : ∀ d ∈ vowelAnchors, ∀ u ∈ semivowels,
      ¬denote d u ∧ ∃ z ∈ decode .a 4, denote d z := by decide +kernel
  obtain ⟨no, z, hz, yes⟩ := check d hd x hx
  let p := interval ok d h
  change p.hi = _ at eq
  have := v.inside ok (all z hz) hz
  have := p.inside ok (all z hz) yes
  have := p.outside ox no
  omega

/-- With all vowels single, each of y, v and r occurs at least three times,
even with no conditions on the multiplicities of the other consonants. -/
theorem plain_triples (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (all : ∀ x ∈ decode .a 4, Single xs x) : ∀ x ∈ [.y, .v, .r], 3 ≤ xs.count x := by
  let a := interval ok (.a, 5) (by decide)
  let t := interval ok (.i, 6) (by decide)
  let u := interval ok (.y, 7) (by decide)
  let w := interval ok (.y, 8) (by decide)
  let g := interval ok glide (by decide)
  let n := interval ok nasal (by decide)
  have gt : g.hi = t.hi := plain_i6 ok bound all t
  have nw : n.hi = w.hi := by
    rcases yaN_options ok bound w with eq | eq
    · exact eq
    · exact (w.separate t (by decide +kernel) (eq.symm.trans gt)).elim
  have nu : n.hi = u.hi := by
    obtain ⟨d, hd, h, eq⟩ := options ok bound u [glide, nasal] (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact (u.separate t (by decide +kernel) (eq.symm.trans gt)).elim
    · exact eq
  intro x hx
  have check : ∀ z ∈ semivowels, denote (.a, 5) z ∧ denote (.i, 6) z ∧
      denote (.y, 7) z ∧ ¬denote nasal z := by decide
  obtain ⟨xa, xt, xu, xn⟩ := check x hx
  obtain ⟨k, kl, kr, okx⟩ := (a.spec x).mp xa
  obtain ⟨l, ll, lr, olx⟩ := (t.spec x).mp xt
  obtain ⟨m, ml, mr, omx⟩ := (u.spec x).mp xu
  obtain ⟨ka, ai, il⟩ := vowels_between ok bound all a t hx okx kr olx ll
  have neK : m ≠ k := by
    intro eq
    obtain ⟨j, jl, jr, oj⟩ := (n.spec .«ṅ»).mp (by decide)
    have := a.inside ok (all .a (by decide)) (by decide)
    have := a.outside oj (by decide)
    have := n.outside omx xn
    have := u.outside (hit ok .a) (by decide)
    omega
  have neL : m ≠ l := by
    intro eq
    obtain ⟨j, jl, jr, oj⟩ := (w.spec .bh).mp (by decide)
    have := t.inside ok (all .i (by decide)) (by decide)
    have := t.outside oj (by decide)
    have := u.outside oj (by decide)
    have := w.outside (hit ok .i) (by decide)
    omega
  by_cases before : m < k
  · exact three_positions omx okx olx before (by omega)
  by_cases after : l < m
  · exact three_positions okx olx omx (by omega) after
  exact three_positions okx omx olx (by omega) (by omega)



/-! ## The three occurrences of h

No h can simultaneously realize the h in aṬ and haŚ. If a single
voiceless stop separates a sibilant from both a voiced stop and a vowel,
śaL must furnish a third h on the other side of that stop. -/

private theorem two_h (ok : Represents xs ms) (bound : ms.length ≤ 11)
    (a : Span xs ms (.a, 5)) (b : Span xs ms (.h, 10)) {i : Nat}
    (oi : Occurs xs .h i) (ai : a.lo ≤ i) (ia : i < a.hi)
    (bi : b.lo ≤ i) (ib : i < b.hi) : False := by
  have h : min a.hi b.hi ∈ ms := by
    rcases Nat.le_total a.hi b.hi with le | le
    · rw [Nat.min_eq_left le]
      exact a.mem
    · rw [Nat.min_eq_right le]
      exact b.mem
  obtain ⟨d, hd, eq⟩ := saturated ok bound h
  let w := interval ok d (targets d hd)
  change w.hi = _ at eq
  have check : ∀ u ∈ anchors, (Incomparable u (.a, 5) ∧ Incomparable u (.h, 10)) ∨
      (¬denote u .h ∧ (Miss u (.a, 5) ∨ Miss u (.h, 10))) := by decide +kernel
  rcases check d hd with ⟨xa, xb⟩ | ⟨no, miss | miss⟩
  · have := w.separate a xa
    have := w.separate b xb
    omega
  · have := w.block a oi no miss (by omega) ai
    omega
  · have := w.block b oi no miss (by omega) bi
    omega

/-- No singleton from yaM is required. Either order of the four other
witnesses suffices, provided the voiceless stop separates the sibilant
from both the voiced stop and the vowel. -/
theorem three_h (ok : Represents xs ms) (bound : ms.length ≤ 11)
    {s k d v : Sound} (hs : s ∈ decode .«ś» 13) (hk : k ∈ decode .kh 12)
    (hd : d ∈ decode .jh 10) (hv : v ∈ decode .a 4)
    (ss : Single xs s) (_sk : Single xs k) (sd : Single xs d) (sv : Single xs v)
    (order : (xs.idxOf s < xs.idxOf k ∧ xs.idxOf k < xs.idxOf d ∧ xs.idxOf k < xs.idxOf v) ∨
      (xs.idxOf k < xs.idxOf s ∧ xs.idxOf d < xs.idxOf k ∧ xs.idxOf v < xs.idxOf k)) :
    3 ≤ xs.count .h := by
  let a := interval ok (.a, 5) (by decide)
  let b := interval ok (.h, 10) (by decide)
  let c := interval ok (.«ś», 14) (by decide)
  have sx : ∀ u ∈ decode .«ś» 13, denote (.«ś», 14) u := by decide
  have dx : ∀ u ∈ decode .jh 10, denote (.h, 10) u := by decide
  have vx : ∀ u ∈ decode .a 4, denote (.a, 5) u := by decide
  have kx : ∀ u ∈ decode .kh 12, ¬denote (.a, 5) u ∧ ¬denote (.h, 10) u ∧
      ¬denote (.«ś», 14) u := by decide
  obtain ⟨ka, kb, kc⟩ := kx k hk
  obtain ⟨i, il, ir, oi⟩ := (a.spec .h).mp (by decide)
  obtain ⟨j, jl, jr, oj⟩ := (b.spec .h).mp (by decide)
  obtain ⟨l, ll, lr, ol⟩ := (c.spec .h).mp (by decide)
  have ne : i ≠ j := by
    intro eq
    subst j
    exact two_h ok bound a b oi il ir jl jr
  have := a.inside ok sv (vx v hv)
  have := b.inside ok sd (dx d hd)
  have := c.inside ok ss (sx s hs)
  have := a.outside (hit ok k) ka
  have := b.outside (hit ok k) kb
  have := c.outside (hit ok k) kc
  rcases order with rev | fwd
  · by_cases ij : i < j
    · exact three_positions ol oi oj (by omega) ij
    · exact three_positions ol oj oi (by omega) (by omega)
  · by_cases ij : i < j
    · exact three_positions oi oj ol ij (by omega)
    · exact three_positions oj oi ol (by omega) (by omega)



/-- If bh were single, the anchor closing yaÑ would put a non-stop
after it in yaÑ. The sibilant in jhaR must therefore be earlier than bh
and, by jhaY, earlier than any singleton voiceless stop. -/
theorem forward_bh (ok : Represents xs ms) (bound : ms.length ≤ 11)
    {s k : Sound} (hs : s ∈ decode .«ś» 13) (hk : k ∈ decode .kh 12)
    (ss : Single xs s) (sk : Single xs k) (lt : xs.idxOf k < xs.idxOf s) :
    ¬Single xs .bh := by
  intro sb
  let a := interval ok (.y, 8) (by decide)
  let b := interval ok (.jh, 13) (by decide)
  let c := interval ok (.jh, 12) (by decide)
  obtain ⟨d, hd, h, eq⟩ := options ok bound a [glide, nasal] (by decide +kernel)
  have ends : ∀ u ∈ [glide, nasal], ¬denote u .bh ∧ Miss u (.jh, 13) := by decide
  have sf : ∀ z ∈ decode .«ś» 13, ¬denote (.y, 8) z ∧
      denote (.jh, 13) z ∧ ¬denote (.jh, 12) z := by decide
  have kf : ∀ z ∈ decode .kh 12, denote (.jh, 12) z := by decide
  let w := interval ok d h
  change w.hi = _ at eq
  have ia := a.inside ok sb (by decide)
  have ib := b.inside ok sb (by decide)
  have := w.block b (hit ok .bh) (ends d hd).1 (ends d hd).2 (by omega) ib.1
  have := a.outside (hit ok s) (sf s hs).1
  have := b.inside ok ss (sf s hs).2.1
  have := c.outside (hit ok s) (sf s hs).2.2
  have := c.inside ok sk (kf k hk)
  have := c.inside ok sb (by decide)
  omega



/-- A reverse pair of singletons already forces all three shared stops
to repeat. This version needs no representatives from yaM or jhaŚ. -/
theorem reverse_ctt (ok : Represents xs ms) (bound : ms.length ≤ 11)
    {s k : Sound} (hs : s ∈ decode .«ś» 13) (hk : k ∈ decode .kh 12)
    (ss : Single xs s) (sk : Single xs k) (lt : xs.idxOf s < xs.idxOf k) :
    ∀ x ∈ [.c, .«ṭ», .t], ¬Single xs x := by
  let a := interval ok (.kh, 12) (by decide)
  let b := interval ok (.ch, 11) (by decide)
  let d := interval ok (.c, 13) (by decide)
  have eq : b.hi = a.hi := by
    obtain ⟨q, hq, _, eq⟩ := options ok bound a [(.ch, 11)] (by decide +kernel)
    have := List.mem_singleton.mp hq
    subst q
    exact eq
  have sf : ∀ u ∈ decode .«ś» 13, ¬denote (.kh, 12) u ∧ denote (.c, 13) u := by decide
  have xf : ∀ u ∈ [.c, .«ṭ», .t], denote (.ch, 11) u ∧ denote (.c, 13) u := by decide
  intro x hx sx
  have := a.inside ok sk hk
  have := a.outside (hit ok s) (sf s hs).1
  have := d.inside ok ss (sf s hs).2
  have := d.inside ok sx (xf x hx).2
  have := b.inside ok sx (xf x hx).1
  obtain ⟨i, il, ir, oi⟩ := (a.spec .kh).mp (by decide)
  have := b.outside oi (by decide)
  have := d.outside oi (by decide)
  omega

end Panini.Derivation.ElevenLayout
