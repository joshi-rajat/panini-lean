import Panini.Width
import Panini.Budget

/-!
# Twelve cuts in the forward orientation

Start with the eleven incomparable classes in `widthWitness`. Add aṬ,
yaÑ and chaV. These three are mutually incomparable, so at least two
must share a cut with an old class. A shared endpoint puts each label
exclusive to the larger class strictly before the smaller interval.

Here the four single-occurrence witnesses, one each from aC, yaM, jhaŚ
and khaY, occur in this order. No ordering of the remaining sounds is
assumed. In particular we do not assume the given spelling of any class,
any restriction on repeated labels, or that all cuts are used.
-/

namespace Panini.Derivation.TwelveLayout

variable {xs : List Sound} {ms : List Nat}

private structure Layout (xs : List Sound) (ms : List Nat) where
  lo : Code → Nat
  hi : Code → Nat
  info : ∀ c ∈ inventory, hi c ∈ ms ∧
    ∀ x, denote c x ↔ ∃ i, lo c ≤ i ∧ i < hi c ∧ Occurs xs x i

private theorem select (ok : Represents xs ms) : Nonempty (Layout xs ms) := by
  have h : ∀ c : Code, ∃ z : Nat × Nat, c ∈ inventory → z.2 ∈ ms ∧
      ∀ x, denote c x ↔ ∃ i, z.1 ≤ i ∧ i < z.2 ∧ Occurs xs x i := by
    intro c
    by_cases hc : c ∈ inventory
    · obtain ⟨l, r, h⟩ := ok c hc
      exact ⟨(l,r), fun _ => h⟩
    · exact ⟨(0,0), fun h => (hc h).elim⟩
  exact ⟨⟨fun c => (h c).choose.1, fun c => (h c).choose.2,
    fun c hc => (h c).choose_spec hc⟩⟩

variable (w : Layout xs ms) {p q : Code} {x : Sound} {i : Nat}

private theorem Layout.hit (hp : p ∈ inventory) (hx : denote p x) :
    ∃ i, w.lo p ≤ i ∧ i < w.hi p ∧ Occurs xs x i :=
  ((w.info p hp).2 x).mp hx

private theorem Layout.out (hp : p ∈ inventory) (hx : ¬ denote p x)
    (ox : Occurs xs x i) : ¬ (w.lo p ≤ i ∧ i < w.hi p) :=
  fun h => hx (((w.info p hp).2 x).mpr ⟨i, h.1, h.2, ox⟩)

private theorem Layout.distinct (hp : p ∈ inventory) (hq : q ∈ inventory)
    (inc : Incomparable p q) : w.hi p ≠ w.hi q := by
  obtain ⟨⟨x, hx, nx⟩, ⟨z, hy, ny⟩⟩ := inc
  obtain ⟨i, li, ri, oi⟩ := w.hit hp hx
  obtain ⟨j, lj, rj, oj⟩ := w.hit hq hy
  have := w.out hq nx oi
  have := w.out hp ny oj
  omega

private abbrev A : Code := (.a, 5)
private abbrev Y : Code := (.y, 8)
private abbrev C : Code := (.ch, 11)
private abbrev av : List Code := [(.a, 1), (.i, 2), (.e, 3), (.ai, 4)]
private abbrev yn : List Code := [(.«ṅ», 7), (.y, 6)]
private abbrev ck : List Code := [(.kh, 12)]

private abbrev Shares (p : Code) (l : List Code) := ∃ q ∈ l, w.hi p = w.hi q

private abbrev Options (p : Code) (l : List Code) :=
  p ∈ inventory ∧ ∀ q ∈ widthWitness, q ∈ l ∨ Incomparable p q

private theorem extra {l : List Code} (o : Options p l) (ns : ¬ Shares w p l) :
    w.hi p ∉ widthWitness.map w.hi := by
  intro h
  obtain ⟨q, hq, eq⟩ := List.mem_map.mp h
  rcases o.2 q hq with h | h
  · exact ns ⟨q, h, eq.symm⟩
  · exact w.distinct o.1 (widthWitness_mem q hq) h eq.symm

private theorem one_share {l r : List Code} (few : ms.length ≤ 12)
    (a : Options p l) (b : Options q r) (apart : Incomparable p q) :
    Shares w p l ∨ Shares w q r := by
  apply Classical.byContradiction
  intro none
  have nd : (widthWitness.map w.hi).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact widthWitness_apart.imp_of_mem (fun hx hy inc =>
      w.distinct (widthWitness_mem _ hx) (widthWitness_mem _ hy) inc)
  have all : (w.hi p :: w.hi q :: widthWitness.map w.hi).Nodup := by
    rw [List.nodup_cons, List.mem_cons, not_or, List.nodup_cons]
    exact ⟨⟨w.distinct a.1 b.1 apart, extra w a (fun h => none (.inl h))⟩,
      extra w b (fun h => none (.inr h)), nd⟩
  have count := length_le_of_cover (xs := ms) all (by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · exact (w.info _ a.1).1
    rcases List.mem_cons.mp h with rfl | h
    · exact (w.info _ b.1).1
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
    exact (w.info _ (widthWitness_mem z hz)).1)
  simp only [List.length_cons, List.length_map] at count
  change 13 ≤ ms.length at count
  omega

private theorem two_shares (few : ms.length ≤ 12) :
    (Shares w A av ∧ Shares w Y yn) ∨ (Shares w A av ∧ Shares w C ck) ∨
    (Shares w Y yn ∧ Shares w C ck) := by
  have a : Options A av := by decide +kernel
  have b : Options Y yn := by decide +kernel
  have c : Options C ck := by decide +kernel
  rcases one_share w few a b (by decide) with h | h
  · rcases one_share w few b c (by decide) with k | k
    · exact .inl ⟨h,k⟩
    · exact .inr (.inl ⟨h,k⟩)
  · rcases one_share w few a c (by decide) with k | k
    · exact .inl ⟨k,h⟩
    · exact .inr (.inr ⟨h,k⟩)

private abbrev H : Code := (.h, 10)
private abbrev M : Code := (.a, 7)
private abbrev J : Code := (.jh, 12)
private abbrev K : Code := (.kh, 12)
private abbrev R : Code := (.kh, 13)
private abbrev T : Code := (.c, 13)
private abbrev S : Code := (.«ś», 14)

private theorem Layout.inside (hp : p ∈ inventory) (sx : Single xs x)
    (hx : denote p x) : w.lo p ≤ xs.idxOf x ∧ xs.idxOf x < w.hi p := by
  obtain ⟨i, li, ri, oi⟩ := w.hit hp hx
  have ox := idx_occurs_of_mem (List.mem_of_getElem? (i := i) oi)
  rw [← sx _ _ oi ox]
  exact ⟨li,ri⟩

/-- Only these relative positions are needed in the endpoint arguments. -/
private structure Forward where
  voiced : Nat
  voiceless : Nat
  ah : w.hi A ≤ w.hi H
  my : w.lo M ≤ w.lo Y
  yj : w.hi Y ≤ w.hi J
  hk : w.hi H ≤ voiceless
  jl : w.lo J ≤ voiced
  jr : voiceless < w.hi J
  jk : voiced < w.lo K
  jR : voiced < w.lo R
  tj : ¬ (w.lo T ≤ voiced ∧ voiced < w.hi T)
  sk : ¬ (w.lo S ≤ voiceless ∧ voiceless < w.hi S)

private theorem anchors (ok : Represents xs ms)
    {vow mid vd vl : Sound} (hv : vow ∈ decode .a 4) (hm : mid ∈ decode .y 7)
    (hj : vd ∈ decode .jh 10) (hk : vl ∈ decode .kh 12)
    (sv : Single xs vow) (sm : Single xs mid) (sj : Single xs vd) (sk : Single xs vl)
    (vm : xs.idxOf vow < xs.idxOf mid) (mj : xs.idxOf mid < xs.idxOf vd)
    (jk : xs.idxOf vd < xs.idxOf vl) : Nonempty (Forward w) := by
  have vh : ∀ z ∈ decode .a 4, denote A z ∧ denote M z ∧ ¬ denote Y z := by decide
  have mh : ∀ z ∈ decode .y 7, denote Y z := by decide
  have jh : ∀ z ∈ decode .jh 10, denote H z ∧ denote J z ∧ ¬ denote A z ∧
      ¬ denote K z ∧ ¬ denote R z ∧ ¬ denote T z := by decide
  have kh : ∀ z ∈ decode .kh 12, denote J z ∧ denote K z ∧ denote R z ∧
      ¬ denote H z ∧ ¬ denote Y z ∧ ¬ denote S z := by decide
  obtain ⟨va, va7, vy⟩ := vh _ hv
  obtain ⟨jh', jj, ja, jk', jr, jt⟩ := jh _ hj
  obtain ⟨kj, kk, kr, kh', ky, ks⟩ := kh _ hk
  have ov := idx_occurs_of_mem (covers_sounds ok.realizes vow)
  have oj := idx_occurs_of_mem (covers_sounds ok.realizes vd)
  have ok' := idx_occurs_of_mem (covers_sounds ok.realizes vl)
  have inH := w.inside (by decide : H ∈ inventory) sj jh'
  have inY := w.inside (by decide : Y ∈ inventory) sm (mh _ hm)
  have inK := w.inside (by decide : K ∈ inventory) sk kk
  have inR := w.inside (by decide : R ∈ inventory) sk kr
  have inJ := w.inside (by decide : J ∈ inventory) sk kj
  refine ⟨⟨xs.idxOf vd, xs.idxOf vl, ?_, ?_, ?_, ?_, (w.inside (by decide) sj jj).1,
    inJ.2, ?_, ?_, w.out (by decide) jt oj, w.out (by decide) ks ok'⟩⟩
  · have := w.inside (by decide) sv va
    have := w.out (by decide) ja oj
    omega
  · have := w.inside (by decide) sv va7
    have := w.out (by decide) vy ov
    omega
  · have := w.out (by decide) ky ok'
    omega
  · have := w.out (by decide) kh' ok'
    omega
  · have := w.out (by decide) jk' oj
    omega
  · have := w.out (by decide) jr oj
    omega

abbrev Many (xs : List Sound) (ls : List Sound) :=
  ∀ z ∈ ls, ¬ Single xs z

private abbrev hyvr : List Sound := [.h, .y, .v, .r]
private abbrev jb : List Sound := [.jh, .bh]
private abbrev ctt : List Sound := [.ch, .«ṭh», .th]
private abbrev sib : List Sound := [.«ś», .«ṣ», .s]

variable {w} (f : Forward w)
include f

/-- Each of h, y, v, r in aṬ precedes a vowel of the smaller class.
The haŚ interval must start beyond that vowel. -/
private theorem a_copies (a : Shares w A av) (hx : x ∈ hyvr) :
    ∃ i j, Occurs xs x i ∧ Occurs xs x j ∧ i < j ∧ j < w.hi H := by
  obtain ⟨p, hp, eq⟩ := a
  have facts : ∀ c ∈ av, c ∈ inventory ∧ (∃ z ∈ decode c.1 c.2, ¬ denote H z) ∧
      ∀ z ∈ hyvr, denote A z ∧ denote H z ∧ ¬ denote c z := by decide
  obtain ⟨pi, ⟨z, hz, nz⟩, all⟩ := facts p hp
  obtain ⟨xa, xh, np⟩ := all x hx
  obtain ⟨i, _, ri, oi⟩ := w.hit (by decide) xa
  obtain ⟨u, lu, ru, ou⟩ := w.hit pi hz
  obtain ⟨j, lj, rj, oj⟩ := w.hit (by decide) xh
  have := w.out pi np oi
  have := w.out (by decide) nz ou
  have := f.ah
  exact ⟨i,j,oi,oj,by omega,rj⟩

private theorem a_many (a : Shares w A av) : Many xs hyvr := by
  intro z hz one
  obtain ⟨i,j,oi,oj,ij,_⟩ := a_copies f a hz
  exact (Nat.ne_of_lt ij) (one _ _ oi oj)

/-- Sharing the cut of yaÑ puts its two voiced stops beyond aM but
before the entire smaller interval. -/
private theorem y_gap (hp : p ∈ yn) (eq : w.hi Y = w.hi p) (hx : x ∈ jb) :
    ∃ i, Occurs xs x i ∧ w.hi M ≤ i ∧ i < w.lo p := by
  have facts : ∀ c ∈ yn, c ∈ inventory ∧
      ∀ z ∈ jb, denote Y z ∧ ¬ denote M z ∧ ¬ denote c z := by decide
  obtain ⟨pi, all⟩ := facts _ hp
  obtain ⟨xy, nm, np⟩ := all _ hx
  obtain ⟨i, li, ri, oi⟩ := w.hit (by decide) xy
  have := w.out pi np oi
  have := w.out (by decide) nm oi
  have := f.my
  exact ⟨i,oi,by omega,by omega⟩

/-- Thus the smaller class needs second copies of all its labels.
Those copies also separate the stops in yaÑ from their copies in jhaY. -/
private theorem y_many (hp : p ∈ yn) (eq : w.hi Y = w.hi p) :
    Many xs (decode p.1 p.2) ∧ Many xs jb := by
  have facts : ∀ c ∈ yn, c ∈ inventory ∧
      (∃ z ∈ decode c.1 c.2, ¬ denote J z) ∧
      ∀ z ∈ decode c.1 c.2, denote M z := by decide
  obtain ⟨pi, ⟨z, hz, nj⟩, all⟩ := facts p hp
  constructor
  · intro snd hu one
    obtain ⟨i, _, im, ip⟩ := y_gap f hp eq (by decide : .jh ∈ jb)
    obtain ⟨s, ls, _, os⟩ := w.hit pi hu
    obtain ⟨pos, _, rt, ot⟩ := w.hit (by decide) (all _ hu)
    have := one _ _ os ot
    omega
  · intro snd hu one
    have voiced : ∀ z₀ ∈ jb, denote J z₀ := by decide
    obtain ⟨i, oi, _, ip⟩ := y_gap f hp eq hu
    obtain ⟨s, ls, rs, os⟩ := w.hit pi hz
    obtain ⟨pos, lt, _, ot⟩ := w.hit (by decide) (voiced _ hu)
    have := one _ _ oi ot
    have := w.out (by decide) nj os
    have := f.yj
    omega

/-- If chaV and khaY close together, either the entire aspirated triple
repeats or both k and p do. A single aspirate lies between the early
k/p of khaY and the sibilant reached by caR. -/
private theorem c_many (c : Shares w C ck) : Many xs ctt ∨ Many xs [.k, .p] := by
  obtain ⟨p, hp, eq⟩ := c
  have he : p = K := List.mem_singleton.mp hp
  subst p
  by_cases many : Many xs ctt
  · exact .inl many
  right
  apply Classical.byContradiction
  intro notBoth
  apply many
  intro asp ht st
  have stops : ∀ z₀ ∈ ctt, denote C z₀ ∧ denote J z₀ ∧ ¬ denote T z₀ := by decide
  obtain ⟨tc, tj, nt⟩ := stops asp ht
  have t1 := w.inside (by decide) st tc
  have t2 := w.inside (by decide) st tj
  obtain ⟨aidx, _, _, oa⟩ := w.hit (by decide) tc
  have t3 := w.out (by decide) nt (idx_occurs_of_mem (List.mem_of_getElem? (i := aidx) oa))
  apply notBoth
  intro z hz one
  have facts : ∀ z₀ ∈ [.k, .p], denote K z₀ ∧ denote T z₀ ∧ ¬ denote C z₀ := by decide
  obtain ⟨zk, zt, nc⟩ := facts z hz
  obtain ⟨i, li, ri, oi⟩ := w.hit (by decide) zk
  obtain ⟨z₀, lu, ru, ou⟩ := w.hit (by decide) zt
  obtain ⟨s, ls, rs, os⟩ := w.hit (by decide : T ∈ inventory) (by decide : denote T .s)
  have := w.out (by decide) nc oi
  have := one _ _ oi ou
  have := w.out (by decide : J ∈ inventory) (by decide : ¬ denote J .s) os
  have := f.jk
  have := f.tj
  have := f.jl
  omega

/-- A single sibilant forces the h of śaL past the voiceless stop,
so it is distinct even from the second h forced by the aṬ merger. -/
private theorem late_h (ns : ¬ Many xs sib) :
    ∃ i, Occurs xs .h i ∧ w.hi H ≤ i := by
  obtain ⟨i, li, _, oi⟩ := w.hit (by decide : S ∈ inventory) (by decide : denote S .h)
  refine ⟨i,oi,?_⟩
  apply Classical.byContradiction
  intro bad
  apply ns
  intro z hz one
  have facts : ∀ sbl ∈ sib, denote R sbl ∧ denote S sbl ∧ ¬ denote J sbl := by decide
  obtain ⟨zr, zs, nj⟩ := facts _ hz
  obtain ⟨u, lu, _, ou⟩ := w.hit (by decide) zr
  obtain ⟨sbl, _, rt, ot⟩ := w.hit (by decide) zs
  have := one _ _ ou ot
  have := w.out (by decide) nj ou
  have := f.jR
  have := f.jl
  have := f.jr
  have := f.hk
  have := f.sk
  omega

omit f

private theorem Many.join {l r : List Sound} (h : Many xs l) (g : Many xs r) :
    Many xs (l ++ r) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (h z) (g z)

private theorem seven {l : List Sound} (ok : Realizes xs) (short : xs.length ≤ 48)
    (many : Many xs l) (distinct : l.Nodup) (size : 7 ≤ l.length) : False := by
  have h := length_le_of_repeats sounds_drop_last_nodup
    (fun z _ => covers_sounds ok z) distinct many
  rw [List.length_dropLast, sounds_length] at h
  omega

/-- For counting only, relabel a spare h as a. This preserves coverage,
leaves two copies of h and produces seven distinct repeated labels.
No interval property of the relabelled list is needed. -/
private theorem triple (ok : Realizes xs) (short : xs.length ≤ 48)
    (others : Many xs [.y,.v,.r,.k,.p]) {i j k : Nat}
    (oi : Occurs xs .h i) (oj : Occurs xs .h j) (ok' : Occurs xs .h k)
    (ij : i < j) (jk : j < k) : False := by
  let zs := xs.set i .a
  have keep : ∀ {z t}, i ≠ t → Occurs xs z t → Occurs zs z t := by
    intro z t ne ot
    exact (List.getElem?_set_ne ne).trans ot
  have apart : ∀ {z t}, z ≠ .h → Occurs xs z t → i ≠ t := by
    intro z t ne ot eq
    subst t
    exact ne (Option.some.inj (ot.symm.trans oi))
  have cover : ∀ z : Sound, z ∈ zs := by
    intro z
    by_cases eq : z = .h
    · subst z
      exact List.mem_of_getElem? (i := j) (keep (Nat.ne_of_lt ij) oj)
    have oz := idx_occurs_of_mem (covers_sounds ok z)
    exact List.mem_of_getElem? (i := xs.idxOf z) (keep (apart eq oz) oz)
  have repeats : Many zs [.a,.h,.y,.v,.r,.k,.p] := by
    intro z hz one
    rcases List.mem_cons.mp hz with rfl | hz
    · have oa := idx_occurs_of_mem (covers_sounds ok .a)
      have ne := apart (by decide) oa
      exact ne (one _ _ (List.getElem?_set_self (List.getElem?_eq_some_iff.mp oi).1)
        (keep ne oa))
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Nat.ne_of_lt jk (one _ _ (keep (Nat.ne_of_lt ij) oj)
        (keep (Nat.ne_of_lt (Nat.lt_trans ij jk)) ok'))
    have ne : z ≠ .h := (by decide : ∀ snd ∈ [.y,.v,.r,.k,.p], snd ≠ .h) z hz
    exact others z hz (fun _ _ ou ot =>
      one _ _ (keep (apart ne ou) ou) (keep (apart ne ot) ot))
  have bound := length_le_of_repeats sounds_drop_last_nodup
    (fun z _ => cover z) (by decide : ([.a,.h,.y,.v,.r,.k,.p] : List Sound).Nodup) repeats
  change 42 + 7 ≤ (xs.set i .a).length at bound
  rw [List.length_set] at bound
  omega

include f

private theorem ac (ok : Realizes xs) (short : xs.length ≤ 48)
    (a : Shares w A av) (c : Shares w C ck) : False := by
  have am := a_many f a
  rcases c_many f c with ct | kp
  · exact seven ok short (am.join ct) (by decide) (by decide)
  by_cases many : Many xs sib
  · exact seven ok short (am.join many) (by decide) (by decide)
  obtain ⟨i,j,oi,oj,ij,jh⟩ := a_copies f a (by decide : .h ∈ hyvr)
  obtain ⟨k,ok',hk⟩ := late_h f many
  have others : Many xs [.y,.v,.r,.k,.p] :=
    fun z hz => (am.join kp) z (List.mem_cons_of_mem Sound.h hz)
  exact triple ok short others oi oj ok' ij (Nat.lt_of_lt_of_le jh hk)

private theorem with_y (ok : Realizes xs) (short : xs.length ≤ 48)
    (b : Shares w Y yn) (other : Shares w A av ∨ Shares w C ck) : False := by
  have h : Many xs [.h] := by
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact h_must_repeat ok
  obtain ⟨p, hp, eq⟩ := b
  obtain ⟨m, j⟩ := y_many f hp eq
  rcases List.mem_cons.mp hp with rfl | hp
  · rcases other with a | c
    · exact seven ok short (m.join (a_many f a)) (by decide) (by decide)
    rcases c_many f c with ct | kp
    · exact seven ok short ((m.join j).join ct) (by decide) (by decide)
    · exact seven ok short ((m.join j).join kp) (by decide) (by decide)
  · have ep := List.mem_singleton.mp hp
    subst p
    exact seven ok short ((m.join j).join h) (by decide) (by decide)

omit f

/-- If the single-occurrence witnesses are in the forward order, at most
twelve cuts require at least 49 sound positions. -/
-- connects: Panini.Width | Panini.Budget | forward | Two forced endpoint mergers pay for seven additional sound positions in the forward orientation.
theorem forward (ok : Represents xs ms) (short : xs.length ≤ 48) (few : ms.length ≤ 12)
    {vow mid vd vl : Sound} (hv : vow ∈ decode .a 4) (hm : mid ∈ decode .y 7)
    (hj : vd ∈ decode .jh 10) (hk : vl ∈ decode .kh 12)
    (sv : Single xs vow) (sm : Single xs mid) (sj : Single xs vd) (sk : Single xs vl)
    (vm : xs.idxOf vow < xs.idxOf mid) (mj : xs.idxOf mid < xs.idxOf vd)
    (jk : xs.idxOf vd < xs.idxOf vl) : False := by
  obtain ⟨layout⟩ := select ok
  obtain ⟨order⟩ := anchors layout ok hv hm hj hk sv sm sj sk vm mj jk
  rcases two_shares layout few with ⟨a,b⟩ | ⟨a,c⟩ | ⟨b,c⟩
  · exact with_y order ok.realizes short b (.inl a)
  · exact ac order ok.realizes short a c
  · exact with_y order ok.realizes short b (.inr c)

/-! ## Eleven cuts

Now every additional interval must share a cut with one of the eleven
incomparable classes. Each of the two remaining choices of marker for
yaṆ contradicts a single central label.
-/

private theorem must_share {l : List Code} (few : ms.length ≤ 11)
    (o : Options p l) : Shares w p l := by
  apply Classical.byContradiction
  intro no
  have nd : (w.hi p :: widthWitness.map w.hi).Nodup := by
    refine List.nodup_cons.mpr ⟨extra w o no, ?_⟩
    rw [List.Nodup, List.pairwise_map]
    exact widthWitness_apart.imp_of_mem (fun hx hy inc =>
      w.distinct (widthWitness_mem _ hx) (widthWitness_mem _ hy) inc)
  have count := length_le_of_cover (xs := ms) nd (by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · exact (w.info _ o.1).1
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
    exact (w.info _ (widthWitness_mem z hz)).1)
  simp only [List.length_cons, List.length_map] at count
  change 12 ≤ ms.length at count
  omega

private abbrev G : Code := (.y, 7)
private abbrev L : Code := (.y, 6)
private structure Center (w : Layout xs ms) where
  mid : Nat
  hl : w.lo H ≤ mid
  mr : mid < w.hi M
  gl : w.lo G ≤ mid
  gr : mid < w.hi G

/-! ## The cut of yaṆ

The single central label resolves the choice of merger. If yaM closed
with yaṆ, the nasal positions in yaM would all precede a y, while their
copies in vaŚ must follow that y. But all four semivowels also have to
repeat. This would leave no single label in yaM.
-/

private abbrev B : Code := (.a, 6)
private abbrev V : Code := (.v, 10)
private abbrev N : Code := (.«ṅ», 7)
private abbrev semis : List Sound := [.y,.v,.r,.l]

private structure Corridor (w : Layout xs ms) extends Center w where
  vowel : Nat
  voiced : Nat
  vm : vowel < mid
  mj : mid < voiced
  vb : w.lo B ≤ vowel ∧ vowel < w.hi B
  vg : ¬ (w.lo G ≤ vowel ∧ vowel < w.hi G)
  vy : ¬ (w.lo Y ≤ vowel ∧ vowel < w.hi Y)
  my : w.lo Y ≤ mid ∧ mid < w.hi Y
  jg : ¬ (w.lo G ≤ voiced ∧ voiced < w.hi G)
  jv : w.lo V ≤ voiced ∧ voiced < w.hi V
  jb : ¬ (w.lo B ≤ voiced ∧ voiced < w.hi B)
  jh : w.lo H ≤ voiced ∧ voiced < w.hi H

private theorem corridor (ok : Represents xs ms)
    {vow mid vd : Sound} (hv : vow ∈ decode .a 4) (hm : mid ∈ decode .y 7)
    (hj : vd ∈ decode .jh 10)
    (sv : Single xs vow) (sm : Single xs mid) (sj : Single xs vd)
    (vm : xs.idxOf vow < xs.idxOf mid) (mj : xs.idxOf mid < xs.idxOf vd) :
    Nonempty (Corridor w) := by
  have vcheck : ∀ z ∈ decode .a 4, denote B z ∧ ¬ denote G z ∧ ¬ denote Y z := by decide
  have mcheck : ∀ z ∈ decode .y 7, denote H z ∧ denote M z ∧ denote Y z := by decide
  have jcheck : ∀ z ∈ decode .jh 10, ¬ denote G z ∧ denote V z ∧
      ¬ denote B z ∧ denote H z := by decide
  obtain ⟨vb,vg,vy⟩ := vcheck _ hv
  obtain ⟨mh,mm,my⟩ := mcheck _ hm
  obtain ⟨jg,jv,jb',jh⟩ := jcheck _ hj
  have ov := idx_occurs_of_mem (covers_sounds ok.realizes vow)
  have oj := idx_occurs_of_mem (covers_sounds ok.realizes vd)
  have g := w.inside (by decide : G ∈ inventory) sm hm
  let ctr : Center w := ⟨xs.idxOf mid, (w.inside (by decide) sm mh).1,
    (w.inside (by decide) sm mm).2, g.1, g.2⟩
  exact ⟨⟨ctr, xs.idxOf vow, xs.idxOf vd, vm, mj, w.inside (by decide) sv vb,
    w.out (by decide) vg ov, w.out (by decide) vy ov, w.inside (by decide) sm my,
    w.out (by decide) jg oj, w.inside (by decide) sj jv, w.out (by decide) jb' oj,
    w.inside (by decide) sj jh⟩⟩

variable (d : Corridor w)
include d f

private theorem g_ne_y : w.hi G ≠ w.hi Y := by
    obtain ⟨i,li,ri,oi⟩ := w.hit (by decide : Y ∈ inventory) (by decide : denote Y .jh)
    have := w.out (by decide : G ∈ inventory) (by decide : ¬ denote G .jh) oi
    have := w.out (by decide : M ∈ inventory) (by decide : ¬ denote M .jh) oi
    have := d.mr
    have := d.gl
    have := f.my
    omega

/-- The two possible mergers cannot both use ṅaM, so one must use yaṆ.
The n it places before yaṆ separates the aṆ₆ interval from that cut. -/
private theorem b_share (few : ms.length ≤ 11) : Shares w B av := by
  have gy := g_ne_y f d
  have either : w.hi G = w.hi L ∨ w.hi Y = w.hi L := by
    obtain ⟨p,hp,ep⟩ := must_share (w := w) few (by decide +kernel : Options G yn)
    obtain ⟨q,hq,eq⟩ := must_share (w := w) few (by decide +kernel : Options Y yn)
    have dp : p = N ∨ p = L := by simpa [yn,N,L] using hp
    have dq : q = N ∨ q = L := by simpa [yn,N,L] using hq
    rcases dp with rfl | rfl <;> rcases dq with rfl | rfl <;> omega
  have npos : ∃ i, Occurs xs .n i ∧ d.vowel < i ∧ i < w.hi L := by
    rcases either with e | e
    · obtain ⟨i,li,ri,oi⟩ := w.hit (by decide : G ∈ inventory) (by decide : denote G .n)
      have := d.vg
      have := d.gr
      have := d.vm
      exact ⟨i,oi,by omega,by omega⟩
    · obtain ⟨i,li,ri,oi⟩ := w.hit (by decide : Y ∈ inventory) (by decide : denote Y .n)
      have := d.vy
      have := d.my
      have := d.vm
      exact ⟨i,oi,by omega,by omega⟩
  obtain ⟨i,oi,vi,il⟩ := npos
  obtain ⟨p,hp,ep⟩ := must_share (w := w) few (by decide +kernel : Options B (L :: av))
  rcases List.mem_cons.mp hp with rfl | hp
  · have := d.vb
    have := w.out (by decide : B ∈ inventory) (by decide : ¬ denote B .n) oi
    omega
  · exact ⟨p,hp,ep⟩

omit f

/-- Two occurrences of each semivowel, both before the end of yaM. -/
private theorem b_pair (b : Shares w B av) (hx : x ∈ semis) :
    ∃ i j, Occurs xs x i ∧ Occurs xs x j ∧ i < j ∧ j < w.hi G := by
  obtain ⟨p, hp, eq⟩ := b
  have facts : ∀ c ∈ av, c ∈ inventory ∧
      (∃ snd ∈ decode c.1 c.2, ¬ denote H snd ∧ ¬ denote G snd) ∧
      ∀ snd ∈ semis, denote B snd ∧ denote G snd ∧ ¬ denote c snd := by decide
  obtain ⟨pi, ⟨z,hz,nh,ng⟩, all⟩ := facts _ hp
  obtain ⟨xb,xg,np⟩ := all _ hx
  obtain ⟨i,_,ri,oi⟩ := w.hit (by decide) xb
  obtain ⟨j,lj,rj,oj⟩ := w.hit (by decide) xg
  obtain ⟨s,ls,rs,os⟩ := w.hit pi hz
  have := w.out pi np oi
  have := w.out (by decide) nh os
  have := w.out (by decide) ng os
  have := d.jb
  have := d.vb
  have := d.vm
  have := d.mj
  have := d.hl
  have := d.jh
  have := d.gr
  exact ⟨i,j,oi,oj,by omega,rj⟩

private theorem no_gl (b : Shares w B av) {mid : Sound}
    (hm : mid ∈ decode .y 7) (sm : Single xs mid) : w.hi G ≠ w.hi L := by
  intro eq
  have split : ∀ z ∈ decode .y 7, z ∈ semis ∨ (denote V z ∧ ¬ denote L z) := by decide
  rcases split _ hm with h | ⟨mv,ml⟩
  · obtain ⟨i,j,oi,oj,ij,_⟩ := b_pair d b h
    exact Nat.ne_of_lt ij (sm _ _ oi oj)
  obtain ⟨i,_,ri,oi⟩ := w.hit (by decide : G ∈ inventory) hm
  obtain ⟨j,lj,_,oj⟩ := w.hit (by decide) mv
  obtain ⟨k,lk,rk,ok⟩ := w.hit (by decide : L ∈ inventory) (by decide : denote L .y)
  have := w.out (by decide) ml oi
  have := w.out (by decide : V ∈ inventory) (by decide : ¬ denote V .y) ok
  have := d.jv
  have := d.jg
  have := d.gl
  have := d.mj
  have := sm _ _ oi oj
  omega

include f

private theorem y_closes_l (few : ms.length ≤ 11) (b : Shares w B av)
    {mid : Sound} (hm : mid ∈ decode .y 7) (sm : Single xs mid) : w.hi Y = w.hi L := by
  obtain ⟨p,hp,ep⟩ := must_share (w := w) few (by decide +kernel : Options G yn)
  obtain ⟨q,hq,eq⟩ := must_share (w := w) few (by decide +kernel : Options Y yn)
  have dp : p = N ∨ p = L := by simpa [yn,N,L] using hp
  have dq : q = N ∨ q = L := by simpa [yn,N,L] using hq
  have := no_gl d b hm sm
  have := g_ne_y f d
  rcases dp with rfl | rfl <;> rcases dq with rfl | rfl <;> omega

omit d f

/-! ## The final obstruction at eleven cuts

The copies of y and the voiced stop cannot be placed independently.
Once yaÑ closes with yaṆ its jh and bh repeat, so the single voiced
witness is external to yaÑ. The final y in yaṆ now separates the
central single witness from the voiced one, contradicting vaŚ.
-/

-- connects: Panini.Width | Panini.Minimum | forward_eleven_impossible | No eleven-cut layout can have four single witnesses in forward order, regardless of the total length.
theorem forward_eleven_impossible (ok : Represents xs ms) (few : ms.length ≤ 11)
    {vow mid vd vl : Sound} (hv : vow ∈ decode .a 4) (hm : mid ∈ decode .y 7)
    (hj : vd ∈ decode .jh 10) (hk : vl ∈ decode .kh 12)
    (sv : Single xs vow) (sm : Single xs mid) (sj : Single xs vd) (sk : Single xs vl)
    (vm : xs.idxOf vow < xs.idxOf mid) (mj : xs.idxOf mid < xs.idxOf vd)
    (jk : xs.idxOf vd < xs.idxOf vl) : False := by
  obtain ⟨layout⟩ := select ok
  obtain ⟨order⟩ := anchors layout ok hv hm hj hk sv sm sj sk vm mj jk
  obtain ⟨path⟩ := corridor (w := layout) ok hv hm hj sv sm sj vm mj
  have b := b_share order path few
  have eq := y_closes_l order path few b hm sm
  obtain ⟨sem, voiced⟩ := y_many order (by decide : L ∈ yn) eq
  have central : ∀ z ∈ decode .y 7, denote L z ∨
      (denote V z ∧ denote Y z ∧ ¬ denote L z) := by decide
  have stop : ∀ z ∈ decode .jh 10, z ∈ jb ∨ (denote V z ∧ ¬ denote Y z) := by decide
  obtain ⟨mv,my,ml⟩ := (central _ hm).resolve_left (fun h => sem mid h sm)
  obtain ⟨jv,jy⟩ := (stop _ hj).resolve_left (fun h => voiced vd h sj)
  have iV := layout.inside (by decide) sm mv
  have iY := layout.inside (by decide) sm my
  have jV := layout.inside (by decide) sj jv
  have := layout.out (by decide) ml (idx_occurs_of_mem (covers_sounds ok.realizes mid))
  have := layout.out (by decide) jy (idx_occurs_of_mem (covers_sounds ok.realizes vd))
  obtain ⟨i,li,ri,oi⟩ := layout.hit (by decide : L ∈ inventory) (by decide : denote L .y)
  have := layout.out (by decide : V ∈ inventory) (by decide : ¬ denote V .y) oi
  omega

/-- A numerical consequence of the impossibility of this orientation. -/
theorem forward_eleven_bound (ok : Represents xs ms) (few : ms.length ≤ 11)
    {vow mid vd vl : Sound} (hv : vow ∈ decode .a 4) (hm : mid ∈ decode .y 7)
    (hj : vd ∈ decode .jh 10) (hk : vl ∈ decode .kh 12)
    (sv : Single xs vow) (sm : Single xs mid) (sj : Single xs vd) (sk : Single xs vl)
    (vm : xs.idxOf vow < xs.idxOf mid) (mj : xs.idxOf mid < xs.idxOf vd)
    (jk : xs.idxOf vd < xs.idxOf vl) : 54 ≤ xs.length := by
  exact (forward_eleven_impossible ok few hv hm hj hk sv sm sj sk vm mj jk).elim

/-! ## Counting third occurrences

In the eleven-cut case some mergers charge the same label. To add their
costs we must locate three positions for that label. The two lists in
`multibudget` charge a second and a third copy, respectively.
-/

private theorem count_cover (ls : List Sound)
    (paid : ∀ z, ls.count z < xs.count z) : 42 + ls.length ≤ xs.length := by
  induction ls generalizing xs with
  | nil =>
    have h := length_le_of_cover sounds_drop_last_nodup
      (xs := xs) (fun z _ => List.count_pos_iff.mp (by simpa using paid z))
    rw [List.length_dropLast, sounds_length] at h
    exact h
  | cons z rest ih =>
    have pos := paid z
    rw [List.count_cons_self] at pos
    have hz : z ∈ xs := List.count_pos_iff.mp (by omega)
    have h := ih (xs := xs.erase z) (by
      intro other
      by_cases eq : other = z
      · subst other
        rw [List.count_erase_self]
        omega
      · rw [List.count_erase_of_ne eq]
        simpa only [List.count_cons_of_ne (Ne.symm eq)] using paid other)
    rw [List.length_erase_of_mem hz] at h
    rw [List.length_cons]
    omega

theorem count_two (dup : ¬ Single xs x) : 2 ≤ xs.count x := by
  have h := List.count_pos_iff.mpr (mem_erase_of_repeat dup)
  rw [List.count_erase_self] at h
  omega

theorem count_three {i j k : Nat} (a : Occurs xs x i)
    (b : Occurs xs x j) (c : Occurs xs x k) (ij : i < j) (jk : j < k) :
    3 ≤ xs.count x := by
  induction xs generalizing i j k with
  | nil => simp [Occurs] at a
  | cons z rest ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases k with
      | zero => omega
      | succ k =>
        cases i with
        | zero =>
          have eq : z = x := Option.some.inj a
          subst z
          have h := count_two (xs := rest) (x := x) (fun one =>
            (Nat.ne_of_lt (Nat.lt_of_succ_lt_succ jk)) (one j k b c))
          rw [List.count_cons_self]
          omega
        | succ i =>
          exact Nat.le_trans (ih (i := i) (j := j) (k := k) a b c
            (Nat.lt_of_succ_lt_succ ij) (Nat.lt_of_succ_lt_succ jk))
            List.count_le_count_cons

abbrev Third (xs : List Sound) (ls : List Sound) :=
  ∀ z ∈ ls, 3 ≤ xs.count z

theorem multibudget {ds ts : List Sound}
    (ok : Realizes xs) (dd : ds.Nodup) (dt : ts.Nodup)
    (many : Many xs ds) (three : Third xs ts) :
    42 + (ds.length + ts.length) ≤ xs.length := by
  rw [← List.length_append]
  apply count_cover
  intro z
  rw [List.count_append]
  have small : ∀ {l : List Sound}, l.Nodup → l.count z ≤ 1 := by
    intro l nod
    have h := List.count_eq_zero.mpr (nod.not_mem_erase (a := z))
    rw [List.count_erase_self] at h
    omega
  have := small dd
  have := small dt
  by_cases ht : z ∈ ts
  · have := three _ ht
    omega
  rw [List.count_eq_zero.mpr ht, Nat.add_zero]
  by_cases hd : z ∈ ds
  · have := count_two (many _ hd)
    omega
  rw [List.count_eq_zero.mpr hd]
  exact List.count_pos_iff.mpr (covers_sounds ok z)

end Panini.Derivation.TwelveLayout
