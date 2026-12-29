import Panini.Derivation.TwelveLayout
import Panini.Frontier
import Panini.Width

/-!
# Twelve cuts in reverse orientation

Reserve six mutually incompatible endpoints. Four are purely vocalic,
one is for the three sibilants and the last is the right end of haŚ.
In reverse order haŚ must reach an occurrence of h strictly to the
right of yaR. This leaves at most six cuts to follow single consonants
of yaY. Two local ordering arguments let us charge comparable labels to
different cuts as well. Finally trade the four vocalic reservations for
five single-vowel charges in a larger test list.
-/

namespace Panini.Derivation.TwelveLower

set_option linter.constructorNameAsVariable false

variable {xs : List Sound} {ms : List Nat} {x z : Sound} {c : Code}

private abbrev pos (xs : List Sound) (x : Sound) := xs.idxOf x
private noncomputable def bill (xs : List Sound) (ms : List Nat) (x : Sound) :=
  nextCut ms (pos xs x)

private theorem hit (ok : Represents xs ms) (x : Sound) : Occurs xs x (pos xs x) :=
  idx_occurs_of_mem (covers_sounds ok.realizes x)

private structure Window (xs : List Sound) (ms : List Nat) (c : Code) where
  lo : Nat
  hi : Nat
  mem : hi ∈ ms
  spec : ∀ x, denote c x ↔ ∃ i, lo ≤ i ∧ i < hi ∧ Occurs xs x i

private theorem window (ok : Represents xs ms) (c : Code) (hc : c ∈ inventory) :
    Nonempty (Window xs ms c) := by
  obtain ⟨l,r,mem,h⟩ := ok c hc
  exact ⟨⟨l,r,mem,h⟩⟩

private theorem Window.inside (w : Window xs ms c) (ok : Represents xs ms)
    (sx : Single xs x) (hx : denote c x) : w.lo ≤ pos xs x ∧ pos xs x < w.hi := by
  obtain ⟨i,l,r,oi⟩ := (w.spec x).mp hx
  rw [← sx _ _ oi (hit ok x)]
  exact ⟨l,r⟩

private theorem Window.outside (w : Window xs ms c) (ok : Represents xs ms)
    (hx : ¬ denote c x) : ¬(w.lo ≤ pos xs x ∧ pos xs x < w.hi) :=
  fun h => hx ((w.spec x).mpr ⟨_, h.1, h.2, hit ok x⟩)

/-- Propagate an order through an interval containing both inside labels. -/
private theorem before (ok : Represents xs ms) {a b d : Sound}
    (sb : Single xs b) (sd : Single xs d) (lt : pos xs a < pos xs b)
    (c : Code) (hc : c ∈ inventory) (ha : ¬ denote c a) (hb : denote c b)
    (hd : denote c d) : pos xs a < pos xs d := by
  obtain ⟨w⟩ := window ok c hc
  have := w.inside ok sb hb
  have := w.inside ok sd hd
  have := w.outside ok ha
  omega

private theorem after (ok : Represents xs ms) {a b d : Sound}
    (sb : Single xs b) (sd : Single xs d) (lt : pos xs b < pos xs a)
    (c : Code) (hc : c ∈ inventory) (ha : ¬ denote c a) (hb : denote c b)
    (hd : denote c d) : pos xs d < pos xs a := by
  obtain ⟨w⟩ := window ok c hc
  have := w.inside ok sb hb
  have := w.inside ok sd hd
  have := w.outside ok ha
  omega

private structure Reverse (xs : List Sound) (ms : List Nat) where
  ok : Represents xs ms
  m : Sound
  j : Sound
  k : Sound
  sm : Single xs m
  sj : Single xs j
  sk : Single xs k
  mj : pos xs j < pos xs m
  jk : pos xs k < pos xs j
  hm : denote (.a,7) m ∧ denote (.h,10) m ∧ denote (.y,13) m
  hj : ¬denote (.a,7) j ∧ denote (.v,10) j ∧ denote (.r,14) j ∧ denote (.m,12) j ∧
    ¬denote (.«ś»,13) j ∧ ¬denote (.kh,13) j ∧ denote (.jh,12) j ∧ denote (.y,12) j
  hk : ¬denote (.h,10) k ∧ denote (.y,13) k ∧ denote (.kh,13) k

/-- The h paid for by haŚ is on the late side of yaR. Neither its
location nor the location of the hi cut needs a uniqueness assumption. -/
private theorem late_h (r : Reverse xs ms) (w : Window xs ms (.h,10))
    (sx : Single xs x) (hx : denote (.y,13) x) :
    bill xs ms x < w.hi := by
  obtain ⟨u⟩ := window r.ok (.y,13) (by decide)
  obtain ⟨i,li,ir,oi⟩ := (w.spec .h).mp (by decide)
  have := w.inside r.ok r.sm r.hm.2.1
  have := w.outside r.ok r.hk.1
  have := u.inside r.ok r.sk r.hk.2.1
  have := r.mj
  have := r.jk
  have no : ¬(u.lo ≤ i ∧ i < u.hi) := fun h =>
    (by decide : ¬denote (.y,13) .h) ((u.spec .h).mpr ⟨i,h.1,h.2,oi⟩)
  have cut : bill xs ms x ≤ u.hi := (nextCut_spec u.mem (u.inside r.ok sx hx).2).2.2
  omega

/-- If another whole class can protect a single label, an endpoint
for a disjoint class cannot be its next cut. Endpoints past the end
of the list are permitted. -/
private theorem separate_end (ok : Represents xs ms) (w : Window xs ms c)
    (sx : Single xs x) (d : Code) (hd : d ∈ inventory) (hx : denote d x)
    (inh : ∃ y ∈ sounds, denote c y)
    (dis : ∀ y ∈ sounds, denote c y → ¬denote d y) : bill xs ms x ≠ w.hi := by
  obtain ⟨u⟩ := window ok d hd
  obtain ⟨y, _, hy⟩ := inh
  obtain ⟨i,li,ir,oi⟩ := (w.spec y).mp hy
  obtain ⟨l,r⟩ := u.inside ok sx hx
  have cut : bill xs ms x ≤ u.hi := (nextCut_spec u.mem r).2.2
  have af : pos xs x < bill xs ms x := cut_after ok sx
  intro eq
  by_cases ord : pos xs x ≤ i
  · exact dis y (mem_sounds y) hy ((u.spec y).mpr ⟨i, by omega, by omega, oi⟩)
  exact dis x (mem_sounds x) ((w.spec x).mpr ⟨_, by omega, by omega, hit ok x⟩) hx

private abbrev Sep (x z : Sound) := ∃ c ∈ inventory, denote c x ∧ ¬denote c z

private def Ordered (xs : List Sound) (ls : List Sound) : Prop :=
  ∀ x ∈ ls, ∀ z ∈ ls, Single xs x → Single xs z → pos xs x < pos xs z → Sep x z

private theorem injective (ok : Represents xs ms) {ls : List Sound} (ord : Ordered xs ls) :
    ∀ x ∈ ls, ∀ z ∈ ls, Single xs x → Single xs z → bill xs ms x = bill xs ms z → x = z := by
  have lt : ∀ x ∈ ls, ∀ z ∈ ls, Single xs x → Single xs z → pos xs x < pos xs z →
      bill xs ms x < bill xs ms z := by
    intro x hx z hz sx sz h
    obtain ⟨c,hc,inc,exc⟩ := ord x hx z hz sx sz h
    exact cut_lt (ok c hc) inc exc sx (hit ok x) (hit ok z) h (cut_after ok sz)
  intro x hx z hz sx sz eq
  have px : pos xs x = pos xs z := by
    apply Classical.byContradiction; intro h
    rcases Nat.lt_or_gt_of_ne h with p | p
    · exact Nat.ne_of_lt (lt x hx z hz sx sz p) eq
    · exact Nat.ne_of_lt (lt z hz x hx sz sx p) eq.symm
  have ox := hit ok x
  rw [px] at ox
  exact Option.some.inj (ox.symm.trans (hit ok z))


private theorem split_length (p : Nat → Bool) (marks : List Nat) :
    (marks.filter p).length + (marks.filter (fun n => !(p n))).length = marks.length := by
  induction marks with
  | nil => rfl
  | cons n ns ih => cases h : p n <;> simp [List.filter, h] <;> omega

private def Free (xs : List Sound) (ms : List Nat) (ls : List Sound) (cs : List Code) : Prop :=
  ∀ c ∈ cs, ∃ w : Window xs ms c, ∀ x ∈ ls, Single xs x → bill xs ms x ≠ w.hi

private theorem reserve (ok : Represents xs ms) {ls : List Sound} {cs : List Code}
    (free : Free xs ms ls cs) (apart : cs.Pairwise Incomparable) :
    ∃ small : List Nat, small.length + cs.length ≤ ms.length ∧
      ∀ x ∈ ls, Single xs x → bill xs ms x ∈ small := by
  classical
  let p := fun i => decide (∃ x ∈ ls, Single xs x ∧ bill xs ms x = i)
  refine ⟨ms.filter p, ?_, ?_⟩
  · have h : cs.length ≤ (ms.filter (fun n => !(p n))).length := by
      apply markers_of_antichain apart
      intro c hc
      obtain ⟨w, hw⟩ := free c hc
      refine ⟨w.lo, w.hi, List.mem_filter.mpr ⟨w.mem, ?_⟩, w.spec⟩
      simp only [p, Bool.not_eq_true', decide_eq_false_iff_not]
      rintro ⟨x, hx, sx, eq⟩
      exact hw x hx sx eq
    have := split_length p ms
    omega
  · intro x hx sx
    exact List.mem_filter.mpr ⟨cut_mem ok sx, decide_eq_true ⟨x,hx,sx,rfl⟩⟩

private theorem price (ok : Represents xs ms) {ls extra : List Sound} {cs : List Code}
    (free : Free xs ms ls cs) (apart : cs.Pairwise Incomparable)
    (ord : Ordered xs ls) (nd : (extra ++ ls).Nodup)
    (dups : ∀ x ∈ extra, ¬Single xs x) :
    42 + extra.length + ls.length + cs.length ≤ xs.length + ms.length := by
  obtain ⟨small, cost, paid⟩ := reserve ok free apart
  have le := budget sounds_drop_last_nodup (fun x _ => covers_sounds ok.realizes x)
    nd dups paid (injective ok ord)
  rw [List.length_dropLast, sounds_length] at le
  omega

private theorem direct (ok : Represents xs ms) {ls : List Sound} {cs : List Code}
    (free : Free xs ms ls cs) (apart : cs.Pairwise Incomparable)
    (ord : Ordered xs ls) (nd : ls.Nodup)
    (singles : ∀ x ∈ ls, Single xs x) : ls.length + cs.length ≤ ms.length := by
  obtain ⟨small, cost, paid⟩ := reserve ok free apart
  have h : (ls.map (bill xs ms)).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun {x z} hx hz ne eq =>
      ne (injective ok ord x hx z hz (singles x hx) (singles z hz) eq)) nd
  have le := length_le_of_cover h (xs := small) (by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact paid x hx (singles x hx))
  rw [List.length_map] at le
  omega

private def six : List Code := [(.a,1),(.i,2),(.e,3),(.ai,4),(.«ś»,13),(.h,10)]
private def two : List Code := [(.«ś»,13),(.h,10)]

private theorem six_apart : six.Pairwise Incomparable := by decide +kernel
private theorem two_apart : two.Pairwise Incomparable := by decide +kernel

private theorem free_six (r : Reverse xs ms) {ls : List Sound}
    (h : ∀ x ∈ ls, denote (.y,12) x) : Free xs ms ls six := by
  intro c hc
  have mem : ∀ q ∈ six, q ∈ inventory := by decide
  obtain ⟨w⟩ := window r.ok c (mem c hc)
  refine ⟨w, fun x hx sx => ?_⟩
  by_cases e : c = (.h,10)
  · subst c
    have inc : ∀ z ∈ decode .y 12, denote (.y,13) z := by decide +kernel
    exact Nat.ne_of_lt (late_h r w sx (inc x (h x hx)))
  have test : ∀ q ∈ six, q ≠ (.h,10) → (∃ y ∈ sounds, denote q y) ∧
      ∀ y ∈ sounds, denote q y → ¬denote (.y,12) y := by decide +kernel
  exact separate_end r.ok w sx (.y,12) (by decide) (h x hx)
    (test c hc e).1 (test c hc e).2

private theorem free_two (r : Reverse xs ms) {ls : List Sound}
    (h : ∀ x ∈ ls, denote (.y,12) x ∨ denote (.a,4) x) : Free xs ms ls two := by
  intro c hc
  have sub : ∀ q ∈ two, q ∈ six := by decide
  obtain ⟨w, hw⟩ := free_six r (ls := decode .y 12) (fun _ h => h) c (sub c hc)
  refine ⟨w, fun x hx sx => ?_⟩
  rcases h x hx with hy | hv
  · exact hw x hy sx
  have test : ∀ q ∈ two, (∃ y ∈ sounds, denote q y) ∧
      ∀ y ∈ sounds, denote q y → ¬denote (.a,4) y := by decide +kernel
  exact separate_end r.ok w sx (.a,4) (by decide) hv (test c hc).1 (test c hc).2

/-! ## Forced orientations within the blocks -/

/-- The interval aM puts x after j. An interval extending back to j
and excluding x therefore puts z strictly before x. -/
private abbrev Middle (x z : Sound) :=
  denote (.a,7) x ∧ ((¬denote (.v,10) x ∧ denote (.v,10) z) ∨
    (¬denote (.r,14) x ∧ denote (.r,14) z) ∨ (¬denote (.m,12) x ∧ denote (.m,12) z))

private theorem middle_order (r : Reverse xs ms) (sx : Single xs x) (sz : Single xs z)
    (h : Middle x z) : pos xs z < pos xs x := by
  have jx := before r.ok r.sm sx r.mj (.a,7) (by decide) r.hj.1 r.hm.1 h.1
  rcases h.2 with a | b | d
  · exact after r.ok r.sj sz jx (.v,10) (by decide) a.1 r.hj.2.1 a.2
  · exact after r.ok r.sj sz jx (.r,14) (by decide) b.1 r.hj.2.2.1 b.2
  · exact after r.ok r.sj sz jx (.m,12) (by decide) d.1 r.hj.2.2.2.1 d.2

private abbrev Tail (x z : Sound) :=
  denote (.jh,12) x ∧ ¬denote (.c,13) x ∧ (denote (.c,13) z ∨
    (¬denote (.ch,11) x ∧ denote (.ch,11) z))

private abbrev Has (xs : List Sound) (ls : List Sound) :=
  ∃ x ∈ ls, Single xs x

private def sibilants : List Sound := [.«ś»,.«ṣ»,.s]
private def dentals : List Sound := [.c,.«ṭ»,.t]

/-- caR puts the c-group before kh in this orientation. chaV then
also puts ch before kh, even though no class separates kh from ch. -/
private theorem tail_order (r : Reverse xs ms)
    (s : Has xs sibilants) (t : Has xs dentals)
    (sx : Single xs x) (sz : Single xs z) (h : Tail x z) : pos xs z < pos xs x := by
  obtain ⟨u,hu,su⟩ := s
  obtain ⟨v,hv,sv⟩ := t
  have sf : ∀ a ∈ sibilants, denote (.kh,13) a ∧ ¬denote (.jh,12) a ∧ denote (.c,13) a :=
    by decide
  have tf : ∀ a ∈ dentals, denote (.c,13) a ∧ denote (.ch,11) a := by decide
  obtain ⟨uk,uj,uc⟩ := sf u hu
  obtain ⟨vc,vd⟩ := tf v hv
  have jK : ¬denote (.kh,13) r.j := r.hj.2.2.2.2.2.1
  have jJ : denote (.jh,12) r.j := r.hj.2.2.2.2.2.2.1
  have uj' := after r.ok r.sk su r.jk (.kh,13) (by decide) jK r.hk.2.2 uk
  have ux := before r.ok r.sj sx uj' (.jh,12) (by decide) uj jJ h.1
  rcases h.2.2 with cz | ⟨nx,cz⟩
  · exact after r.ok su sz ux (.c,13) (by decide) h.2.1 uc cz
  have vx := after r.ok su sv ux (.c,13) (by decide) h.2.1 uc vc
  exact after r.ok sv sz vx (.ch,11) (by decide) nx vd cz

private theorem vowel_order (r : Reverse xs ms) (h : Has xs [.r,.l])
    (sa : Single xs .a) (si : Single xs .i) : pos xs .i < pos xs .a := by
  obtain ⟨p,hp,sp⟩ := h
  have inc : ∀ z ∈ [Sound.r,.l], denote (.y,12) z ∧ denote (.i,6) z := by decide
  have ja := before r.ok r.sm sa r.mj (.a,7) (by decide) r.hj.1 r.hm.1 (by decide)
  have jY : denote (.y,12) r.j := r.hj.2.2.2.2.2.2.2
  have pa := after r.ok r.sj sp ja (.y,12) (by decide) (by decide) jY (inc p hp).1
  exact after r.ok sp si pa (.i,6) (by decide) (by decide) (inc p hp).2 (by decide)

/-- A finite inventory certificate checks only membership and separation.
An order-only pair requires the corresponding geometric argument above. -/
private instance (x z : Sound) : Decidable (Middle x z) := by unfold Middle; infer_instance
private instance (x z : Sound) : Decidable (Tail x z) := by unfold Tail; infer_instance

private abbrev Cert (tail vowel : Bool) (ls : List Sound) :=
  ∀ x ∈ ls, ∀ z ∈ ls, x = z ∨ Middle x z ∨ (tail = true ∧ Tail x z) ∨
    (vowel = true ∧ x = .a ∧ z = .i) ∨ Sep x z

private theorem ordered (r : Reverse xs ms) {ls : List Sound} {tail vowel : Bool}
    (h : Cert tail vowel ls)
    (tt : tail = true → Has xs sibilants ∧ Has xs dentals)
    (vv : vowel = true → Has xs [.r,.l]) : Ordered xs ls := by
  intro x hx z hz sx sz xz
  rcases h x hx z hz with rfl | mid | ⟨tr, late⟩ | ⟨vr,rfl,rfl⟩ | sep
  · omega
  · exact False.elim (Nat.lt_asymm xz (middle_order r sx sz mid))
  · exact False.elim (Nat.lt_asymm xz (tail_order r (tt tr).1 (tt tr).2 sx sz late))
  · exact False.elim (Nat.lt_asymm xz (vowel_order r (vv vr) sx sz))
  · exact sep

private def quick : List Sound := [.y,.v,.jh,.r,.m,.gh,.j,.ch,.k]
private def alt : List Sound := [.y,.v,.jh,.«ñ»,.m,.gh,.j,.kh,.ch,.c]
private def extended : List Sound := [.a,.i,.«ṛ»,.e,.ai,.y,.v,.jh,.r,.m,.gh,.j,.kh,.ch,.c]
private def other : List Sound := [.l,.«ṅ»,.dh,.b,.ph,.th,.t]

private theorem quick_cert : Cert false false quick := by decide +kernel
private theorem alt_cert : Cert true false alt := by decide +kernel
private theorem extended_cert : Cert true true extended := by decide +kernel
private theorem other_cert : Cert true false other := by decide +kernel


/-- In the nine-label test, absence of a single sound in three specified
outsiders would exhaust the sound budget before the marker test is met. -/
private theorem three (r : Reverse xs ms) (small : xs.length + ms.length ≤ 60)
    (ls : List Sound) (nd : ((.h :: ls) ++ quick).Nodup) (size : ls.length = 3) :
    Has xs ls := by
  apply Classical.byContradiction
  intro none
  have cost := price r.ok (free_six r (ls := quick) (by decide +kernel)) six_apart
    (ordered r quick_cert (by simp) (by simp)) nd (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h_must_repeat r.ok.realizes
      · exact fun sx => none ⟨x,hx,sx⟩)
  rw [List.length_cons, size] at cost
  change 61 ≤ xs.length + ms.length at cost
  omega

private theorem reverse_small (r : Reverse xs ms) (small : xs.length + ms.length ≤ 60)
    (few : ms.length ≤ 12) : False := by
  have anchors : Has xs sibilants ∧ Has xs dentals :=
    ⟨three r small _ (by decide) rfl, three r small _ (by decide) rfl⟩
  have rl : Has xs [.r,.l] := by
    apply Classical.byContradiction
    intro none
    have nd : ([Sound.h,.r,.l] ++ alt).Nodup := by decide
    have cost := price r.ok (free_six r (ls := alt) (by decide +kernel)) six_apart
      (ordered r alt_cert (fun _ => anchors) (by simp)) nd (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h_must_repeat r.ok.realizes
        · exact fun sx => none ⟨x,hx,sx⟩)
    change 61 ≤ xs.length + ms.length at cost
    omega
  have outside : ∀ x ∈ other, Single xs x := by
    have nd : ∀ x ∈ other, ([.h,x] ++ extended).Nodup := by decide
    intro x hx
    apply Classical.byContradiction
    intro dup
    have cost := price r.ok (free_two r (ls := extended) (by decide +kernel)) two_apart
      (ordered r extended_cert (fun _ => anchors) (fun _ => rl)) (nd x hx) (by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact h_must_repeat r.ok.realizes
        · rw [List.mem_singleton.mp ht]
          exact dup)
    change 61 ≤ xs.length + ms.length at cost
    omega
  have cost := direct r.ok (free_six r (ls := other) (by decide +kernel)) six_apart
    (ordered r other_cert (fun _ => anchors) (by simp)) (by decide) outside
  change 13 ≤ ms.length at cost
  omega

private theorem build (ok : Represents xs ms) {m j k : Sound}
    (hm : m ∈ decode .y 7) (hj : j ∈ decode .jh 10) (hk : k ∈ decode .kh 12)
    (sm : Single xs m) (sj : Single xs j) (sk : Single xs k)
    (mj : xs.idxOf m > xs.idxOf j) (jk : xs.idxOf j > xs.idxOf k) :
    Nonempty (Reverse xs ms) := by
  have left : ∀ x ∈ decode .y 7, denote (.a,7) x ∧ denote (.h,10) x ∧ denote (.y,13) x :=
    by decide +kernel
  have mid : ∀ x ∈ decode .jh 10, ¬denote (.a,7) x ∧ denote (.v,10) x ∧ denote (.r,14) x ∧
      denote (.m,12) x ∧ ¬denote (.«ś»,13) x ∧ ¬denote (.kh,13) x ∧
      denote (.jh,12) x ∧ denote (.y,12) x := by decide +kernel
  have right : ∀ x ∈ decode .kh 12, ¬denote (.h,10) x ∧ denote (.y,13) x ∧ denote (.kh,13) x :=
    by decide +kernel
  exact ⟨⟨ok,m,j,k,sm,sj,sk,mj,jk,left m hm,mid j hj,right k hk⟩⟩

/-- Reverse order of three consonant anchors already suffices. -/
theorem reverse_cost (ok : Represents xs ms) (few : ms.length ≤ 12)
    {m j k : Sound}
    (hm : m ∈ decode .y 7) (hj : j ∈ decode .jh 10) (hk : k ∈ decode .kh 12)
    (sm : Single xs m) (sj : Single xs j) (sk : Single xs k)
    (mj : xs.idxOf m > xs.idxOf j) (jk : xs.idxOf j > xs.idxOf k) :
    61 ≤ xs.length + ms.length := by
  obtain ⟨r⟩ := build ok hm hj hk sm sj sk mj jk
  exact Nat.lt_of_not_ge fun h => reverse_small r h few

/-- With at most twelve cuts and at most 48 sounds, a reverse ordering
of the four anchor groups is impossible. -/
theorem reverse (ok : Represents xs ms) (short : xs.length ≤ 48) (few : ms.length ≤ 12)
    {v m j k : Sound} (_hv : v ∈ decode .a 4) (hm : m ∈ decode .y 7)
    (hj : j ∈ decode .jh 10) (hk : k ∈ decode .kh 12)
    (_sv : Single xs v) (sm : Single xs m) (sj : Single xs j) (sk : Single xs k)
    (_vm : xs.idxOf v > xs.idxOf m) (mj : xs.idxOf m > xs.idxOf j)
    (jk : xs.idxOf j > xs.idxOf k) : False := by
  have := reverse_cost ok few hm hj hk sm sj sk mj jk
  omega

/-! ## Saturation at eleven cuts

Choose one window per inventory class. The eleven mutually incompatible
classes of widthWitness use every available cut, even when more than one
window could represent a particular class. Any further right endpoint
must be shared with one of these chosen windows.
-/

private noncomputable def win (ok : Represents xs ms) (p : Code) (h : p ∈ inventory) :
    Window xs ms p := Classical.choice (window ok p h)

private noncomputable def finish (ok : Represents xs ms) (p : Code) : Nat :=
  if h : p ∈ inventory then (win ok p h).hi else 0

private theorem finish_eq (ok : Represents xs ms) (p : Code) (h : p ∈ inventory) :
    finish ok p = (win ok p h).hi := dif_pos h

private theorem different (ok : Represents xs ms) {p q : Code}
    (hp : p ∈ inventory) (hq : q ∈ inventory) (h : Incomparable p q) :
    finish ok p ≠ finish ok q := by
  rw [finish_eq ok p hp, finish_eq ok q hq]
  let u := win ok p hp
  let w := win ok q hq
  change u.hi ≠ w.hi
  intro eq
  obtain ⟨⟨a,pa,qa⟩,⟨b,qb,pb⟩⟩ := h
  obtain ⟨i,li,ir,oi⟩ := (u.spec a).mp pa
  obtain ⟨j,lj,jr,oj⟩ := (w.spec b).mp qb
  rcases Nat.le_total u.lo w.lo with l | l
  · exact pb ((u.spec b).mpr ⟨j,by omega,by omega,oj⟩)
  · exact qa ((w.spec a).mpr ⟨i,by omega,by omega,oi⟩)

private theorem full (ok : Represents xs ms) (few : ms.length ≤ 11) {n : Nat} (hn : n ∈ ms) :
    ∃ p ∈ widthWitness, n = finish ok p := by
  apply Classical.byContradiction
  intro no
  have le : widthWitness.length ≤ (ms.erase n).length := by
    apply markers_of_antichain widthWitness_apart
    intro p hp
    have hm := widthWitness_mem p hp
    let w := win ok p hm
    have ne : w.hi ≠ n := fun eq => no ⟨p,hp,eq.symm.trans (finish_eq ok p hm).symm⟩
    exact ⟨w.lo,w.hi,(List.mem_erase_of_ne ne).mpr w.mem,w.spec⟩
  rw [List.length_erase_of_mem hn] at le
  change 11 ≤ ms.length - 1 at le
  omega

private theorem only (ok : Represents xs ms) (few : ms.length ≤ 11) (p : Code)
    (hp : p ∈ inventory) (allowed : List Code)
    (h : ∀ q ∈ widthWitness, q ∈ allowed ∨ Incomparable p q) :
    ∃ q ∈ allowed, finish ok p = finish ok q := by
  have mem : finish ok p ∈ ms := (finish_eq ok p hp).symm ▸ (win ok p hp).mem
  obtain ⟨q,hq,eq⟩ := full ok few mem
  exact ⟨q,(h q hq).resolve_right (fun a => different ok hp (widthWitness_mem q hq) a eq),eq⟩

/-- A singleton charged to a class excluding it must be strictly before
the entire window. Consequently every class containing that singleton
would have to contain the whole window as well. -/
private theorem bill_block (ok : Represents xs ms) (sx : Single xs x)
    (q : Code) (hq : q ∈ inventory) (hx : ¬denote q x)
    (h : ∃ p ∈ inventory, denote p x ∧ ∃ z ∈ decode q.1 q.2, ¬denote p z) :
    bill xs ms x ≠ finish ok q := by
  obtain ⟨p,hp,px,z,qz,pz⟩ := h
  obtain ⟨u⟩ := window ok p hp
  let w := win ok q hq
  rw [finish_eq ok q hq]
  change bill xs ms x ≠ w.hi
  intro eq
  obtain ⟨i,li,ir,oi⟩ := (w.spec z).mp qz
  have := w.outside ok hx
  obtain ⟨l,r⟩ := u.inside ok sx px
  have cut : bill xs ms x ≤ u.hi := (nextCut_spec u.mem r).2.2
  have af : pos xs x < bill xs ms x := cut_after ok sx
  exact pz ((u.spec z).mpr ⟨i, by omega, by omega, oi⟩)

private abbrev OnlyBill (x : Sound) (p : Code) :=
  ∀ q ∈ widthWitness, q = p ∨
    (¬denote q x ∧ ∃ d ∈ inventory, denote d x ∧ ∃ z ∈ decode q.1 q.2, ¬denote d z)

private theorem forced_bill (ok : Represents xs ms) (few : ms.length ≤ 11)
    (sx : Single xs x) {p : Code} (cert : OnlyBill x p) : bill xs ms x = finish ok p := by
  obtain ⟨q,hq,eq⟩ := full ok few (n := bill xs ms x) (cut_mem ok sx)
  have h : q = p := (cert q hq).resolve_right (fun b =>
    bill_block ok sx q (widthWitness_mem q hq) b.1 b.2 eq)
  exact h ▸ eq

private abbrev One (xs : List Sound) (ls : List Sound) := ∃ x ∈ ls, ¬Single xs x
private abbrev Many (xs : List Sound) (ls : List Sound) := ∀ x ∈ ls, ¬Single xs x

private theorem pair_loss (r : Reverse xs ms) (few : ms.length ≤ 11) (x z : Sound) (p : Code)
    (cx : OnlyBill x p) (cz : OnlyBill z p) (order : Cert false false [x,z]) (ne : x ≠ z) :
    One xs [x,z] := by
  by_cases sx : Single xs x
  · by_cases sz : Single xs z
    · have ord := ordered r order (by simp) (by simp)
      exact False.elim (ne (injective r.ok ord x (by simp) z (by simp) sx sz
        ((forced_bill r.ok few sx cx).trans (forced_bill r.ok few sz cz).symm)))
    exact ⟨z,by simp,sz⟩
  exact ⟨x,by simp,sx⟩

private theorem pair_losses (r : Reverse xs ms) (few : ms.length ≤ 11) :
    One xs [.y,.r] ∧ One xs [.v,.l] ∧ One xs [.«ñ»,.m] ∧ One xs [.jh,.gh] := by
  exact ⟨pair_loss r few .y .r (.y,6) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide),
    pair_loss r few .v .l (.y,6) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide),
    pair_loss r few .«ñ» .m (.«ṅ»,7) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide),
    pair_loss r few .jh .gh (.jh,9) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide)⟩


/-- A larger window sharing a cut with a smaller one must place
every exclusive label before the start of the smaller. -/
private theorem exclusive (ok : Represents xs ms) {p q : Code}
    (hp : p ∈ inventory) (hq : q ∈ inventory) (e : finish ok p = finish ok q)
    (px : denote p x) (qx : ¬denote q x) (qz : denote q z) (sz : Single xs z)
    {u : Sound} (nu : ¬denote p u) (uz : pos xs u < pos xs z)
    (c : Code) (hc : c ∈ inventory) (su : Single xs u)
    (cu : denote c u) (cz : denote c z) (nx : ¬denote c x) : False := by
  let w := win ok p hp
  let t := win ok q hq
  rw [finish_eq ok p hp, finish_eq ok q hq] at e
  change w.hi = t.hi at e
  obtain ⟨i,l,r,oi⟩ := (w.spec x).mp px
  have := t.inside ok sz qz
  have := w.outside ok nu
  have : ¬(t.lo ≤ i ∧ i < t.hi) := fun h =>
    qx ((t.spec x).mpr ⟨i,h.1,h.2,oi⟩)
  obtain ⟨d⟩ := window ok c hc
  have := d.inside ok su cu
  have := d.inside ok sz cz
  exact nx ((d.spec x).mpr ⟨i,by omega,by omega,oi⟩)

/-- chaV has to share the cut of khaY. The intervening kh
is incompatible with the caR interval if both sides are single. -/
private theorem tail_loss (r : Reverse xs ms) (few : ms.length ≤ 11) :
    Many xs sibilants ∨ Many xs dentals := by
  by_cases h : Has xs sibilants
  · obtain ⟨u,hu,su⟩ := h
    right
    intro x hx sx
    have sf : ∀ a ∈ sibilants, denote (.kh,13) a ∧ ¬denote (.jh,12) a ∧
        denote (.c,13) a ∧ ¬denote (.kh,12) a := by decide
    have tf : ∀ a ∈ dentals, denote (.c,13) a ∧ denote (.ch,11) a ∧
        denote (.jh,12) a := by decide
    obtain ⟨uk,uj,uc,un⟩ := sf u hu
    obtain ⟨xc,xd,xj⟩ := tf x hx
    have jK : ¬denote (.kh,13) r.j := r.hj.2.2.2.2.2.1
    have jJ : denote (.jh,12) r.j := r.hj.2.2.2.2.2.2.1
    have uj' := after r.ok r.sk su r.jk (.kh,13) (by decide) jK r.hk.2.2 uk
    have ux := before r.ok r.sj sx uj' (.jh,12) (by decide) uj jJ xj
    obtain ⟨p,hp,e⟩ := only r.ok few (.ch,11) (by decide) [(.kh,12)] (by decide +kernel)
    rw [List.mem_singleton.mp hp] at e
    exact exclusive (x := .kh) r.ok (by decide) (by decide) e.symm
      (by decide) (by decide) xd sx un ux (.c,13) (by decide) su uc xc (by decide)
  exact .inl fun x hx sx => h ⟨x,hx,sx⟩

private theorem swept (r : Reverse xs ms) {p : Code} (hp : p ∈ inventory)
    (eq : finish r.ok (.h,10) = finish r.ok p)
    (sub : ∀ a ∈ decode p.1 p.2, denote (.y,13) a) (no : ¬denote p .h) :
    Many xs (decode p.1 p.2) := by
  let w := win r.ok (.h,10) (by decide)
  let t := win r.ok p hp
  rw [finish_eq r.ok (.h,10) (by decide), finish_eq r.ok p hp] at eq
  change w.hi = t.hi at eq
  obtain ⟨u⟩ := window r.ok (.y,13) (by decide)
  obtain ⟨i,li,ir,oi⟩ := (w.spec .h).mp (by decide)
  have := w.inside r.ok r.sm r.hm.2.1
  have := w.outside r.ok r.hk.1
  have := u.inside r.ok r.sk r.hk.2.1
  have := r.mj
  have := r.jk
  have no' : ¬(u.lo ≤ i ∧ i < u.hi) := fun h =>
    (by decide : ¬denote (.y,13) .h) ((u.spec .h).mpr ⟨i,h.1,h.2,oi⟩)
  intro x hx sx
  have := u.inside r.ok sx (sub x hx)
  have := t.inside r.ok sx hx
  exact no ((t.spec .h).mpr ⟨i,by omega,by omega,oi⟩)

/-- If haŚ ends with yaṆ, then yaM has to end either there
or with ṅaM. In the latter case y intervenes in maY. -/
private theorem nasal_loss (r : Reverse xs ms) (few : ms.length ≤ 11)
    (eq : finish r.ok (.h,10) = finish r.ok (.y,6)) :
    Many xs (decode .«ṅ» 7) := by
  obtain ⟨q,hq,e⟩ := only r.ok few (.y,7) (by decide)
    [(.y,6),(.«ṅ»,7)] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  intro x hx sx
  rcases hq with rfl | rfl
  · have sub : ∀ a ∈ decode .«ṅ» 7, denote (.y,7) a := by decide
    exact swept r (by decide) (eq.trans e.symm) (by decide) (by decide) x (sub x hx) sx
  have data : ∀ a ∈ decode .«ṅ» 7, denote (.a,7) a ∧ denote (.m,12) a := by decide
  have incl : ∀ a ∈ decode .y 7, denote (.a,7) a := by decide
  have jx := before r.ok r.sm sx r.mj (.a,7) (by decide) r.hj.1 r.hm.1 (data x hx).1
  exact exclusive (x := .y) r.ok (by decide) (by decide) e (by decide) (by decide)
    hx sx (fun hy => r.hj.1 (incl r.j hy)) jx (.m,12) (by decide) r.sj
    r.hj.2.2.2.1 (data x hx).2 (by decide)

private theorem middle_loss (r : Reverse xs ms) (few : ms.length ≤ 11) :
    Many xs (decode .«ṅ» 7) ∨ Many xs (decode .jh 9) ∨ Many xs (decode .j 10) := by
  obtain ⟨p,hp,e⟩ := only r.ok few (.h,10) (by decide)
    [(.y,6),(.«ṅ»,7),(.jh,9),(.j,10)] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact .inl (nasal_loss r few e)
  · exact .inl (swept r (by decide) e (by decide) (by decide))
  · exact .inr (.inl (swept r (by decide) e (by decide) (by decide)))
  · exact .inr (.inr (swept r (by decide) e (by decide) (by decide)))


private def nine : List Code :=
  [(.e,3),(.ai,4),(.kh,12),(.«ṅ»,7),(.c,13),(.j,10),(.jh,9),(.y,6),(.«ś»,14)]

private def vowels : List Sound := [.a,.i,.«ṛ»]

private theorem vowel_loss (r : Reverse xs ms) (few : ms.length ≤ 11)
    (rl : Has xs [.r,.l]) : One xs vowels := by
  apply Classical.byContradiction
  intro h
  have free : Free xs ms vowels nine := by
    have test : ∀ q ∈ nine, q ∈ inventory ∧ (∃ y ∈ sounds, denote q y) ∧
        ∀ y ∈ sounds, denote q y → ¬denote (.a,2) y := by decide +kernel
    have inc : ∀ x ∈ vowels, denote (.a,2) x := by decide
    intro c hc
    obtain ⟨w⟩ := window r.ok c (test c hc).1
    exact ⟨w, fun x hx sx => separate_end r.ok w sx (.a,2) (by decide) (inc x hx)
      (test c hc).2.1 (test c hc).2.2⟩
  have cert : Cert false true vowels := by decide +kernel
  have bound := direct r.ok free (by decide +kernel)
    (ordered r cert (by simp) (fun _ => rl)) (by decide)
    (fun x hx => Classical.byContradiction fun hx' => h ⟨x,hx,hx'⟩)
  change 12 ≤ ms.length at bound
  omega

private theorem cons_many {l : List Sound} (h : ¬Single xs x) (m : Many xs l) :
    Many xs (x :: l) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact h
  · exact m a ha

private theorem join_many {l t : List Sound} (h : Many xs l) (k : Many xs t) :
    Many xs (l ++ t) := fun x hx => (List.mem_append.mp hx).elim (h x) (k x)

private def early : List Sound := [.a,.i,.«ṛ»,.y,.v,.r,.l]

private theorem early_loss (r : Reverse xs ms) (few : ms.length ≤ 11) :
    ∃ t : List Sound, t ⊆ early ∧ t.Nodup ∧ t.length = 3 ∧ Many xs t := by
  have nil : Many xs [] := by simp [Many]
  by_cases rl : Has xs [.r,.l]
  · obtain ⟨a,ha,da⟩ := vowel_loss r few rl
    obtain ⟨⟨b,hb,db⟩,⟨c,hc,dc⟩,_⟩ := pair_losses r few
    have cert : ∀ a ∈ vowels, ∀ b ∈ [Sound.y,.r], ∀ c ∈ [Sound.v,.l],
        (∀ x ∈ [a,b,c], x ∈ early) ∧ [a,b,c].Nodup := by decide
    have h := cert a ha b hb c hc
    exact ⟨[a,b,c],fun {x} hx => h.1 x hx,h.2,rfl,
      cons_many da (cons_many db (cons_many dc nil))⟩
  obtain ⟨x,hx,dx⟩ := pair_loss r few .y .v (.y,6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  have cert : ∀ x ∈ [Sound.y,.v], (∀ z ∈ [x,.r,.l], z ∈ early) ∧ [x,.r,.l].Nodup :=
    by decide
  exact ⟨[x,.r,.l],fun {z} hz => (cert x hx).1 z hz,(cert x hx).2,rfl,
    cons_many dx (fun z hz sz => rl ⟨z,hz,sz⟩)⟩

private theorem endings_loss (r : Reverse xs ms) (few : ms.length ≤ 11) :
    ∃ u ∈ [sibilants,dentals], u.length = 3 ∧ Many xs u := by
  rcases tail_loss r few with h|h
  · exact ⟨sibilants,by simp,rfl,h⟩
  · exact ⟨dentals,by simp,rfl,h⟩

private theorem cost_of_lists (r : Reverse xs ms) {t d : List Sound}
    (te : t ⊆ early) (nt : t.Nodup) (mt : Many xs t)
    (nd : d.Nodup) (md : Many xs d) (dis : ∀ x ∈ d, x ∉ early) :
    42 + (d.length + t.length) ≤ xs.length := by
  have nodup : (d ++ t).Nodup := List.pairwise_append.mpr ⟨nd,nt,by
    intro x hx y hy eq
    exact dis x hx (eq ▸ te hy)⟩
  have cost := length_le_of_repeats sounds_drop_last_nodup
    (fun x _ => covers_sounds r.ok.realizes x) nodup (join_many md mt)
  rw [List.length_dropLast, sounds_length, List.length_append] at cost
  exact cost


private theorem reverse_eleven_count (r : Reverse xs ms) (few : ms.length ≤ 11) :
    54 ≤ xs.length := by
  obtain ⟨t,te,nt,lt,mt⟩ := early_loss r few
  obtain ⟨u,hu,lu,mu⟩ := endings_loss r few
  obtain ⟨_,_,⟨b,hb,db⟩,⟨a,ha,da⟩⟩ := pair_losses r few
  have dh := h_must_repeat r.ok.realizes
  rcases middle_loss r few with nasals | stops
  · have cert : ∀ a ∈ [Sound.jh,.gh], ∀ b ∈ [Sound.«ñ»,.m], ∀ u ∈ [sibilants,dentals],
        (.h :: a :: b :: (u ++ decode .«ṅ» 7)).Nodup ∧
        ∀ z ∈ (.h :: a :: b :: (u ++ decode .«ṅ» 7)), z ∉ early := by decide +kernel
    have test := cert a ha b hb u hu
    have cost := cost_of_lists r te nt mt test.1
      (cons_many dh (cons_many da (cons_many db (join_many mu nasals)))) test.2
    rw [List.length_cons, List.length_cons, List.length_cons, List.length_append, lu,lt] at cost
    exact cost
  have h : ∃ p ∈ [decode .jh 9,decode .j 10], p.length = 5 ∧ Many xs p := by
    rcases stops with h|h
    · exact ⟨_,List.mem_cons_self,rfl,h⟩
    · exact ⟨decode .j 10,by simp,rfl,h⟩
  obtain ⟨p,hp,lp,mp⟩ := h
  have cert : ∀ b ∈ [Sound.«ñ»,.m], ∀ u ∈ [sibilants,dentals], ∀ p ∈ [decode .jh 9,decode .j 10],
      (.h :: b :: (u ++ p)).Nodup ∧ ∀ z ∈ (.h :: b :: (u ++ p)), z ∉ early := by decide +kernel
  have test := cert b hb u hu p hp
  have cost := cost_of_lists r te nt mt test.1
    (cons_many dh (cons_many db (join_many mu mp))) test.2
  rw [List.length_cons, List.length_cons, List.length_append, lu,lp,lt] at cost
  omega

/-- Eleven cuts enforce at least twelve extra sounds in reverse order.
Only the three consonantal anchors are needed. -/
theorem reverse_eleven (ok : Represents xs ms) (short : xs.length ≤ 53) (few : ms.length ≤ 11)
    {v m j k : Sound} (_hv : v ∈ decode .a 4) (hm : m ∈ decode .y 7)
    (hj : j ∈ decode .jh 10) (hk : k ∈ decode .kh 12)
    (_sv : Single xs v) (sm : Single xs m) (sj : Single xs j) (sk : Single xs k)
    (_vm : xs.idxOf v > xs.idxOf m) (mj : xs.idxOf m > xs.idxOf j)
    (jk : xs.idxOf j > xs.idxOf k) : False := by
  obtain ⟨r⟩ := build ok hm hj hk sm sj sk mj jk
  exact Nat.not_le_of_lt (Nat.lt_of_le_of_lt short (by decide)) (reverse_eleven_count r few)


/-! ## Counting a third copy

For the final estimate, assume the four glide repetitions and the
third h separately. In the two cases where haŚ closes with a stop block,
we either obtain five repeated plain stops disjoint from the usual
aspirate loss, or three copies of jh. In the other cases a whole
stop block is needed in addition to the three nasal repetitions.
-/

private theorem mid_info (r : Reverse xs ms)
    (dg : Many xs [.y,.v,.r,.l]) :
    denote (.v,10) r.m ∧ ¬denote (.jh,10) r.m ∧ denote (.y,8) r.m ∧
      denote (.jh,10) r.j := by
  have m : ∀ x ∈ decode .a 7, denote (.y,13) x → x ∉ [Sound.y,.v,.r,.l] →
      denote (.v,10) x ∧ ¬denote (.jh,10) x ∧ denote (.y,8) x := by decide +kernel
  have j : ∀ x ∈ decode .v 10, ¬denote (.a,7) x → denote (.jh,10) x := by decide +kernel
  have h := m r.m r.hm.1 r.hm.2.2 (fun hm => dg r.m hm r.sm)
  exact ⟨h.1,h.2.1,h.2.2,j r.j r.hj.2.1 r.hj.1⟩

/-- If vaŚ closes with one stop block, a single sound in that
block would have to precede m by jhaŚ but follow m by vaŚ. -/
private theorem blocked (r : Reverse xs ms) (dg : Many xs [.y,.v,.r,.l])
    {p : Code} (hp : p ∈ inventory)
    (eq : finish r.ok (.v,10) = finish r.ok p)
    (sub : ∀ a ∈ decode p.1 p.2, denote (.jh,10) a) :
    Many xs (decode p.1 p.2) := by
  obtain ⟨vm,mj,_,jj⟩ := mid_info r dg
  let w := win r.ok (.v,10) (by decide)
  let t := win r.ok p hp
  rw [finish_eq r.ok (.v,10) (by decide), finish_eq r.ok p hp] at eq
  change w.hi = t.hi at eq
  intro x hx sx
  have := after r.ok r.sj sx r.mj (.jh,10) (by decide) mj jj (sub x hx)
  have := w.inside r.ok r.sm vm
  have := t.inside r.ok sx hx
  have := t.outside r.ok (x := r.m) (fun hm => mj (sub r.m hm))
  omega

private theorem va_loss (r : Reverse xs ms) (few : ms.length ≤ 11)
    (dg : Many xs [.y,.v,.r,.l])
    (eq : finish r.ok (.h,10) = finish r.ok (.y,6) ∨
      finish r.ok (.h,10) = finish r.ok (.«ṅ»,7)) :
    Many xs (decode .j 10) ∨ Many xs (decode .jh 9) := by
  obtain ⟨p,hp,e⟩ := only r.ok few (.v,10) (by decide)
    [(.«ṅ»,7),(.j,10),(.jh,9)] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · obtain ⟨vm,_,ym,_⟩ := mid_info r dg
    rcases eq with ey|en
    · obtain ⟨q,hq,ed⟩ := only r.ok few (.y,8) (by decide)
        [(.«ṅ»,7),(.y,6)] (by decide +kernel)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl
      · exact False.elim (different r.ok (p := (.v,10)) (q := (.y,8))
          (by decide) (by decide) (by decide +kernel) (e.trans ed.symm))
      exact False.elim (swept r (by decide) (ey.trans ed.symm) (by decide)
        (by decide) r.m ym r.sm)
    exact False.elim (swept r (by decide) (en.trans e.symm) (by decide +kernel)
      (by decide) r.m vm r.sm)
  · exact .inl (blocked r dg (by decide) e (by decide))
  · exact .inr (blocked r dg (by decide) e (by decide))


/-- Sharing haŚ with jhaṢ forces three jh's. The one used
by jhaŚ precedes the single stop j. The yaÑ copy lies after j
but before the late h, and jhaṢ is entirely past that h. -/
private theorem triple_jh (r : Reverse xs ms) (few : ms.length ≤ 11)
    (dg : Many xs [.y,.v,.r,.l])
    (eq : finish r.ok (.h,10) = finish r.ok (.jh,9)) :
    3 ≤ xs.count .jh := by
  obtain ⟨_,_,ym,jj⟩ := mid_info r dg
  have none := swept r (by decide) eq (by decide) (by decide)
  have stop : ∀ x ∈ decode .jh 10, ¬denote (.jh,9) x →
      denote (.j,10) x ∧ ¬denote (.y,8) x := by decide
  obtain ⟨j,ny⟩ := stop r.j jj (fun h => none r.j h r.sj)
  obtain ⟨p,hp,e⟩ := only r.ok few (.jh,10) (by decide)
    [(.j,10),(.jh,9)] (by decide +kernel)
  have e' : finish r.ok (.jh,10) = finish r.ok (.j,10) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact e
    exact False.elim (swept r (by decide) (eq.trans e.symm) (by decide)
      (by decide) r.j jj r.sj)
  let a := win r.ok (.jh,10) (by decide)
  let b := win r.ok (.j,10) (by decide)
  let c := win r.ok (.y,8) (by decide)
  let d := win r.ok (.h,10) (by decide)
  let f := win r.ok (.jh,9) (by decide)
  rw [finish_eq r.ok (.h,10) (by decide), finish_eq r.ok (.jh,9) (by decide)] at eq
  change d.hi = f.hi at eq
  rw [finish_eq r.ok (.jh,10) (by decide), finish_eq r.ok (.j,10) (by decide)] at e'
  change a.hi = b.hi at e'
  obtain ⟨i,il,ir,oi⟩ := (a.spec .jh).mp (by decide)
  obtain ⟨k,kl,kr,ok⟩ := (c.spec .jh).mp (by decide)
  obtain ⟨l,ll,lr,ol⟩ := (f.spec .jh).mp (by decide)
  obtain ⟨h,hl,hr,oh⟩ := (d.spec .h).mp (by decide)
  have := b.inside r.ok r.sj j
  have := c.inside r.ok r.sm ym
  have := c.outside r.ok ny
  have := r.mj
  have : ¬(b.lo ≤ i ∧ i < b.hi) := fun h =>
    (by decide : ¬denote (.j,10) .jh) ((b.spec .jh).mpr ⟨i,h.1,h.2,oi⟩)
  have ik : i < k := by omega
  have := d.inside r.ok r.sm r.hm.2.1
  have := d.outside r.ok r.hk.1
  have := r.jk
  obtain ⟨u⟩ := window r.ok (.y,13) (by decide)
  have := u.inside r.ok r.sk r.hk.2.1
  have := u.inside r.ok r.sm r.hm.2.2
  have : ¬(u.lo ≤ h ∧ h < u.hi) := fun t =>
    (by decide : ¬denote (.y,13) .h) ((u.spec .h).mpr ⟨h,t.1,t.2,oh⟩)
  have : ¬(c.lo ≤ h ∧ h < c.hi) := fun t =>
    (by decide : ¬denote (.y,8) .h) ((c.spec .h).mpr ⟨h,t.1,t.2,oh⟩)
  have : ¬(f.lo ≤ h ∧ h < f.hi) := fun t =>
    (by decide : ¬denote (.jh,9) .h) ((f.spec .h).mpr ⟨h,t.1,t.2,oh⟩)
  exact TwelveLayout.count_three oi ok ol ik (by omega)

private theorem stop_loss (r : Reverse xs ms) (few : ms.length ≤ 11)
    (dg : Many xs [.y,.v,.r,.l]) :
    Many xs (decode .j 10) ∨
    (Many xs (decode .jh 9) ∧ (¬Single xs .«ṅ» ∨ 3 ≤ xs.count .jh)) := by
  have other (eq : finish r.ok (.h,10) = finish r.ok (.y,6) ∨
      finish r.ok (.h,10) = finish r.ok (.«ṅ»,7)) (na : Many xs (decode .«ṅ» 7)) :
      Many xs (decode .j 10) ∨
      (Many xs (decode .jh 9) ∧ (¬Single xs .«ṅ» ∨ 3 ≤ xs.count .jh)) := by
    rcases va_loss r few dg eq with h|h
    · exact .inl h
    · exact .inr ⟨h,.inl (na _ (by decide))⟩
  obtain ⟨p,hp,e⟩ := only r.ok few (.h,10) (by decide)
    [(.y,6),(.«ṅ»,7),(.jh,9),(.j,10)] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact other (.inl e) (nasal_loss r few e)
  · exact other (.inr e) (swept r (by decide) e (by decide) (by decide))
  · exact .inr ⟨swept r (by decide) e (by decide) (by decide),.inr (triple_jh r few dg e)⟩
  · exact .inl (swept r (by decide) e (by decide) (by decide))


private theorem full_cost (r : Reverse xs ms) (few : ms.length ≤ 11)
    (dg : Many xs [.y,.v,.r,.l]) (th : 3 ≤ xs.count .h) :
    58 ≤ xs.length := by
  obtain ⟨u,hu,lu,mu⟩ := endings_loss r few
  obtain ⟨_,_,⟨b,hb,db⟩,⟨a,ha,da⟩⟩ := pair_losses r few
  have dh := h_must_repeat r.ok.realizes
  have mh : TwelveLayout.Third xs [.h] := by
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact th
  have tick (p : List Sound) (lp : p.length = 5) (mp : Many xs p) (x : Sound)
      (dx : ¬Single xs x) (nd : (.h :: x :: b :: (u ++ (p ++ [Sound.y,.v,.r,.l]))).Nodup) :
      58 ≤ xs.length := by
    have cost := TwelveLayout.multibudget r.ok.realizes nd (by decide : [Sound.h].Nodup)
      (cons_many dh (cons_many dx (cons_many db (join_many mu (join_many mp dg))))) mh
    rw [List.length_cons, List.length_cons, List.length_cons, List.length_append,
      List.length_append, lu,lp] at cost
    exact cost
  rcases stop_loss r few dg with h | ⟨h,hn|ht⟩
  · have test : ∀ a ∈ [Sound.jh,.gh], ∀ b ∈ [Sound.«ñ»,.m], ∀ u ∈ [sibilants,dentals],
        (.h :: a :: b :: (u ++ (decode .j 10 ++ [Sound.y,.v,.r,.l]))).Nodup := by decide +kernel
    exact tick _ rfl h a da (test a ha b hb u hu)
  · have test : ∀ b ∈ [Sound.«ñ»,.m], ∀ u ∈ [sibilants,dentals],
        (.h :: .«ṅ» :: b :: (u ++ (decode .jh 9 ++ [Sound.y,.v,.r,.l]))).Nodup :=
      by decide +kernel
    exact tick _ rfl h _ hn (test b hb u hu)
  have test : ∀ b ∈ [Sound.«ñ»,.m], ∀ u ∈ [sibilants,dentals],
      (.h :: b :: (u ++ (decode .jh 9 ++ [Sound.y,.v,.r,.l]))).Nodup := by decide +kernel
  have cost := TwelveLayout.multibudget r.ok.realizes (test b hb u hu)
    (by decide : [Sound.h,.jh].Nodup)
    (cons_many dh (cons_many db (join_many mu (join_many h dg)))) (by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · exact th
      · exact ht)
  rw [List.length_cons,List.length_cons,List.length_append,lu] at cost
  exact cost

/-- With the three consonant anchors in reverse order, four glide
repetitions and a third h suffice to rule out 57 sounds at eleven cuts. -/
theorem reverse_eleven_full (ok : Represents xs ms) (short : xs.length ≤ 57) (few : ms.length ≤ 11)
    {v m j k : Sound} (_hv : v ∈ decode .a 4) (hm : m ∈ decode .y 7)
    (hj : j ∈ decode .jh 10) (hk : k ∈ decode .kh 12)
    (_sv : Single xs v) (sm : Single xs m) (sj : Single xs j) (sk : Single xs k)
    (_vm : xs.idxOf v > xs.idxOf m) (mj : xs.idxOf m > xs.idxOf j)
    (jk : xs.idxOf j > xs.idxOf k)
    (dg : ∀ y ∈ [Sound.y,.v,.r,.l], ¬Single xs y) (th : 3 ≤ xs.count .h) : False := by
  obtain ⟨r⟩ := build ok hm hj hk sm sj sk mj jk
  exact Nat.not_le_of_lt (Nat.lt_of_le_of_lt short (by decide)) (full_cost r few dg th)

end Panini.Derivation.TwelveLower
