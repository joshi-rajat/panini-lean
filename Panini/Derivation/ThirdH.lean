import Panini.Width
import Panini.Derivation.TwelveLayout

/-!
# A third h at eleven cuts

The eleven incomparable classes of `widthWitness` use every available
cut. If aṬ and haŚ used the same h, the earlier of their closing cuts
would have to carry a class wholly inside their intersection, or a class
containing h. The inventory rules out both possibilities.

The h of śaL also has to be separate when single-occurrence witnesses
are available among vowels, voiced stops and sibilants.
The argument works in either orientation, and does not require any
single-occurrence semivowel or nasal.
-/

namespace Panini.Derivation.ThirdH

variable {xs : List Sound} {ms : List Nat} {p : Code} {x : Sound}

private abbrev A : Code := (.a, 5)
private abbrev H : Code := (.h, 10)
private abbrev S : Code := (.«ś», 14)

private structure Window (xs : List Sound) (ms : List Nat) (p : Code) where
  lo : Nat
  hi : Nat
  cut : hi ∈ ms
  spec : ∀ x, denote p x ↔ ∃ i, lo ≤ i ∧ i < hi ∧ Occurs xs x i

private theorem window (ok : Represents xs ms) (p : Code) (hp : p ∈ inventory) :
    Nonempty (Window xs ms p) := by
  obtain ⟨a,b,m,s⟩ := ok p hp
  exact ⟨⟨a,b,m,s⟩⟩

private theorem Window.inside (w : Window xs ms p) (ok : Represents xs ms)
    (one : Single xs x) (hx : denote p x) : w.lo ≤ xs.idxOf x ∧ xs.idxOf x < w.hi := by
  obtain ⟨i,li,ri,oi⟩ := (w.spec x).mp hx
  rw [← one _ _ oi (idx_occurs_of_mem (covers_sounds ok.realizes x))]
  exact ⟨li,ri⟩

private theorem Window.outside (w : Window xs ms p) (ok : Represents xs ms)
    (nx : ¬ denote p x) : ¬ (w.lo ≤ xs.idxOf x ∧ xs.idxOf x < w.hi) :=
  fun h => nx ((w.spec x).mpr ⟨_,h.1,h.2,idx_occurs_of_mem (covers_sounds ok.realizes x)⟩)

private theorem Window.distinct {q : Code} (u : Window xs ms p) (v : Window xs ms q)
    (inc : Incomparable p q) : u.hi ≠ v.hi := by
  obtain ⟨⟨z, zu, zv⟩, ⟨other, ov, ou⟩⟩ := inc
  obtain ⟨i,li,ri,oi⟩ := (u.spec z).mp zu
  obtain ⟨j,lj,rj,oj⟩ := (v.spec other).mp ov
  intro eq
  rcases Nat.le_total u.lo v.lo with h | h
  · exact ou ((u.spec other).mpr ⟨j,by omega,by omega,oj⟩)
  · exact zv ((v.spec z).mpr ⟨i,by omega,by omega,oi⟩)

/-- An arbitrarily chosen used cut must close at least one of the eleven
incomparable classes, since removing it would leave ten cuts. -/
private theorem saturated (ok : Represents xs ms) (few : ms.length ≤ 11)
    {r : Nat} (hr : r ∈ ms) :
    ∃ q ∈ widthWitness, ∃ w : Window xs ms q, w.hi = r := by
  apply Classical.byContradiction
  intro fail
  have le : widthWitness.length ≤ (ms.erase r).length := by
    apply markers_of_antichain widthWitness_apart
    intro q hq
    obtain ⟨w⟩ := window ok q (widthWitness_mem _ hq)
    have ne : w.hi ≠ r := fun eq => fail ⟨q,hq,w,eq⟩
    exact ⟨w.lo,w.hi,(List.mem_erase_of_ne ne).mpr w.cut,w.spec⟩
  rw [List.length_erase_of_mem hr] at le
  change 11 ≤ ms.length - 1 at le
  omega

private theorem separate (ok : Represents xs ms) (few : ms.length ≤ 11)
    (a : Window xs ms A) (b : Window xs ms H)
    {i : Nat} (oi : Occurs xs .h i) (ia : a.lo ≤ i ∧ i < a.hi)
    (ib : b.lo ≤ i ∧ i < b.hi) : False := by
  have mem : min a.hi b.hi ∈ ms := by
    rcases Nat.le_total a.hi b.hi with h | h
    · rw [Nat.min_eq_left h]
      exact a.cut
    · rw [Nat.min_eq_right h]
      exact b.cut
  obtain ⟨q,hq,w,eq⟩ := saturated ok few mem
  have check : ∀ c ∈ widthWitness,
      (Incomparable c A ∧ Incomparable c H) ∨
      (¬ denote c .h ∧ ∃ z ∈ decode c.1 c.2, ¬ (denote A z ∧ denote H z)) := by
    decide +kernel
  rcases check q hq with ⟨na,nb⟩ | ⟨nh,z,hz,nz⟩
  · have := w.distinct a na
    have := w.distinct b nb
    omega
  · have wl : i < w.lo := by
      apply Nat.lt_of_not_ge
      intro le
      exact nh ((w.spec _).mpr ⟨i,le,by omega,oi⟩)
    obtain ⟨j,lj,rj,oj⟩ := (w.spec _).mp hz
    exact nz ⟨(a.spec _).mpr ⟨j,by omega,by omega,oj⟩,
      (b.spec _).mpr ⟨j,by omega,by omega,oj⟩⟩

private abbrev P : Code := (.a, 10)
private abbrev Y : Code := (.y, 13)

/-- The third h does not need a single voiceless stop. In yaR, the
sibilant and voiced stop are on the same side of every h. In aŚ, the
voiced stop and vowel are on the same side of the sibilant. If the h of
śaL were shared with aṬ these constraints would put the voiced stop in
śaL. Sharing it with haŚ would instead put an h in yaR. -/
-- connects: Panini.Width | Panini.Derivation.TwelveLayout | third_h_no_k | Eleven closing classes separate the first two h positions. Singles among vowels, voiced stops and sibilants separate the third.
theorem third_h_no_k (ok : Represents xs ms) (few : ms.length ≤ 11)
    {vow vd sib : Sound} (hv : vow ∈ decode .a 4) (hj : vd ∈ decode .jh 10)
    (hs : sib ∈ decode .«ś» 13)
    (sv : Single xs vow) (sj : Single xs vd) (ss : Single xs sib) :
    3 ≤ xs.count .h := by
  obtain ⟨a⟩ := window ok A (by decide)
  obtain ⟨b⟩ := window ok H (by decide)
  obtain ⟨c⟩ := window ok S (by decide)
  obtain ⟨u⟩ := window ok P (by decide)
  obtain ⟨v⟩ := window ok Y (by decide)
  obtain ⟨i,li,ri,oi⟩ := (a.spec .h).mp (by decide)
  obtain ⟨j,lj,rj,oj⟩ := (b.spec .h).mp (by decide)
  obtain ⟨k,lk,rk,ok'⟩ := (c.spec .h).mp (by decide)
  have ij : i ≠ j := by
    intro eq
    subst j
    exact separate ok few a b oi ⟨li,ri⟩ ⟨lj,rj⟩
  have vowels : ∀ z ∈ decode .a 4, denote A z ∧ denote P z ∧ ¬ denote S z := by decide
  have voiced : ∀ z ∈ decode .jh 10, denote H z ∧ denote P z ∧
      denote Y z ∧ ¬ denote S z := by decide
  have sibilants : ∀ z ∈ decode .«ś» 13, denote S z ∧ denote Y z ∧
      ¬ denote H z ∧ ¬ denote P z ∧ ¬ denote A z := by decide
  obtain ⟨va,vp,ns⟩ := vowels _ hv
  obtain ⟨jh,jp,jy,js⟩ := voiced _ hj
  obtain ⟨sc,sy,sh,sp,sa⟩ := sibilants _ hs
  have := a.inside ok sv va
  have := a.outside ok sa
  have := b.inside ok sj jh
  have := b.outside ok sh
  have := c.inside ok ss sc
  have := c.outside ok js
  have := c.outside ok ns
  have := u.inside ok sv vp
  have := u.inside ok sj jp
  have := u.outside ok sp
  have := v.inside ok sj jy
  have := v.inside ok ss sy
  have : ¬ (v.lo ≤ k ∧ k < v.hi) := fun h =>
    (by decide : ¬ denote Y .h) ((v.spec _).mpr ⟨k,h.1,h.2,ok'⟩)
  have ik : i ≠ k := by omega
  have jk : j ≠ k := by omega
  rcases Nat.lt_or_gt_of_ne ij with h | h
  · rcases Nat.lt_or_gt_of_ne jk with h' | h'
    · exact TwelveLayout.count_three oi oj ok' h h'
    rcases Nat.lt_or_gt_of_ne ik with h'' | h''
    · exact TwelveLayout.count_three oi ok' oj h'' h'
    · exact TwelveLayout.count_three ok' oi oj h'' h
  · rcases Nat.lt_or_gt_of_ne ik with h' | h'
    · exact TwelveLayout.count_three oj oi ok' h h'
    rcases Nat.lt_or_gt_of_ne jk with h'' | h''
    · exact TwelveLayout.count_three oj ok' oi h'' h'
    · exact TwelveLayout.count_three ok' oj oi h'' h

/-- Original four-witness interface, independent of the orientation. -/
theorem third_h (ok : Represents xs ms) (few : ms.length ≤ 11)
    {vow vd vl sib : Sound} (hv : vow ∈ decode .a 4) (hj : vd ∈ decode .jh 10)
    (_hk : vl ∈ decode .kh 12) (hs : sib ∈ decode .«ś» 13)
    (sv : Single xs vow) (sj : Single xs vd) (_sk : Single xs vl) (ss : Single xs sib) :
    3 ≤ xs.count .h :=
  third_h_no_k ok few hv hj hs sv sj ss

/-- In reverse order a single central label can replace the sibilant
witness. The h of jhaL must precede the entirety of the yaR window, as
jhaL contains the voiced stop and excludes the central witness. Both
other h positions must follow the voiceless stop. -/
-- connects: Panini.Width | Panini.Derivation.TwelveLayout | reverse_three | In reverse order the third h is forced even without any single sibilant.
theorem reverse_three (ok : Represents xs ms) (few : ms.length ≤ 11)
    {vow mid vd vl : Sound} (hv : vow ∈ decode .a 4) (hm : mid ∈ decode .y 7)
    (hj : vd ∈ decode .jh 10) (hk : vl ∈ decode .kh 12)
    (sv : Single xs vow) (sm : Single xs mid) (sj : Single xs vd) (sk : Single xs vl)
    (vm : xs.idxOf vow > xs.idxOf mid) (mj : xs.idxOf mid > xs.idxOf vd)
    (jk : xs.idxOf vd > xs.idxOf vl) : 3 ≤ xs.count .h := by
  obtain ⟨a⟩ := window ok A (by decide)
  obtain ⟨b⟩ := window ok H (by decide)
  obtain ⟨c⟩ := window ok (.jh,14) (by decide)
  obtain ⟨v⟩ := window ok Y (by decide)
  obtain ⟨i,li,ri,oi⟩ := (a.spec .h).mp (by decide)
  obtain ⟨j,lj,rj,oj⟩ := (b.spec .h).mp (by decide)
  obtain ⟨k,lk,rk,ok'⟩ := (c.spec .h).mp (by decide)
  have ij : i ≠ j := by
    intro eq
    subst j
    exact separate ok few a b oi ⟨li,ri⟩ ⟨lj,rj⟩
  have vowels : ∀ z ∈ decode .a 4, denote A z := by decide
  have middle : ∀ z ∈ decode .y 7, denote Y z ∧ ¬ denote (.jh,14) z := by decide
  have voiced : ∀ z ∈ decode .jh 10, denote H z ∧ denote (.jh,14) z := by decide
  have voiceless : ∀ z ∈ decode .kh 12, denote Y z ∧ ¬ denote A z ∧ ¬ denote H z := by decide
  obtain ⟨my,mc⟩ := middle _ hm
  obtain ⟨jh,jc⟩ := voiced _ hj
  obtain ⟨ky,ka,kh⟩ := voiceless _ hk
  have := v.inside ok sm my
  have := v.inside ok sk ky
  have := c.inside ok sj jc
  have := c.outside ok mc
  have : ¬ (v.lo ≤ k ∧ k < v.hi) := fun h =>
    (by decide : ¬ denote Y .h) ((v.spec _).mpr ⟨k,h.1,h.2,ok'⟩)
  have left : k < xs.idxOf vl := by omega
  have := a.inside ok sv (vowels _ hv)
  have := b.inside ok sj jh
  have := a.outside ok ka
  have := b.outside ok kh
  rcases Nat.lt_or_gt_of_ne ij with h | h
  · exact TwelveLayout.count_three ok' oi oj (by omega) h
  · exact TwelveLayout.count_three ok' oj oi (by omega) h

private abbrev B : Code := (.a, 6)

/-- The h in haŚ lies to the right of every singleton in yaR. The
endpoint shared with haŚ therefore either requires all four semivowels
again, or introduces a label absent from aṆ₆ before reaching the vowel.
In either case a single semivowel is impossible. -/
-- connects: Panini.Width | Panini.Minimum | reverse_glides | Saturation forces a second copy of each of the four semivowels in the reverse orientation.
theorem reverse_glides (ok : Represents xs ms) (few : ms.length ≤ 11)
    {vow mid vd vl : Sound} (hv : vow ∈ decode .a 4) (_hm : mid ∈ decode .y 7)
    (hj : vd ∈ decode .jh 10) (hk : vl ∈ decode .kh 12)
    (sv : Single xs vow) (_sm : Single xs mid) (sj : Single xs vd) (sk : Single xs vl)
    (vm : xs.idxOf vow > xs.idxOf mid) (mj : xs.idxOf mid > xs.idxOf vd)
    (jk : xs.idxOf vd > xs.idxOf vl) :
    ∀ z ∈ [Sound.y,.v,.r,.l], ¬ Single xs z := by
  intro z hz sz
  obtain ⟨a⟩ := window ok B (by decide)
  obtain ⟨b⟩ := window ok H (by decide)
  obtain ⟨v⟩ := window ok Y (by decide)
  obtain ⟨j,lj,rj,oj⟩ := (b.spec .h).mp (by decide)
  have vowels : ∀ snd ∈ decode .a 4, denote B snd ∧ ¬ denote H snd := by decide
  have voiced : ∀ snd ∈ decode .jh 10, denote H snd := by decide
  have voiceless : ∀ snd ∈ decode .kh 12, denote Y snd ∧ ¬ denote H snd := by decide
  have glides : ∀ snd ∈ [Sound.y,.v,.r,.l], denote B snd ∧ denote Y snd := by decide
  obtain ⟨va,vb⟩ := vowels _ hv
  obtain ⟨ky,kh⟩ := voiceless _ hk
  obtain ⟨za,zy⟩ := glides _ hz
  have := b.inside ok sj (voiced _ hj)
  have := b.outside ok kh
  have := b.outside ok vb
  have := v.inside ok sk ky
  have := v.inside ok sz zy
  have : ¬ (v.lo ≤ j ∧ j < v.hi) := fun h =>
    (by decide : ¬ denote Y .h) ((v.spec _).mpr ⟨j,h.1,h.2,oj⟩)
  have early : xs.idxOf z < j := by omega
  obtain ⟨q,hq,w,eq⟩ := saturated ok few b.cut
  have check : ∀ c ∈ widthWitness, Incomparable c H ∨
      (¬ denote c .h ∧ ((∀ snd ∈ [Sound.y,.v,.r,.l], denote c snd) ∨
      ∃ snd ∈ decode c.1 c.2, ¬ denote B snd)) := by decide +kernel
  obtain ⟨nh,rest⟩ := (check q hq).resolve_left (fun inc => w.distinct b inc eq)
  have later : j < w.lo := by
    apply Nat.lt_of_not_ge
    intro le
    exact nh ((w.spec _).mpr ⟨j,le,by omega,oj⟩)
  rcases rest with all | ⟨snd,yes,no⟩
  · have := w.inside ok sz (all _ hz)
    omega
  · obtain ⟨k,lk,rk,ok'⟩ := (w.spec _).mp yes
    have := a.inside ok sv va
    have := a.inside ok sz za
    exact no ((a.spec _).mpr ⟨k,by omega,by omega,ok'⟩)

end Panini.Derivation.ThirdH
