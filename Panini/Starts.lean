import Panini.Frontier
import Panini.Tradeoff

/-!
# Keep the initial sounds of the 41 abbreviations

A different optimization problem. Require each interval to begin at
the first occurrence of its traditional initial sound. Its closing
position is still free. The inventory fixes both readings of aṆ and
the later reading of iṆ. No assumption on repetitions or sorting.
-/
namespace Panini.Starts

def Segment (xs : List Sound) (c : Code) (stop : Nat) :=
  ∀ x, denote c x ↔ ∃ i, xs.idxOf c.1 ≤ i ∧ i < stop ∧ Occurs xs x i

def Anchored (xs : List Sound) (ms : List Nat) :=
  ∀ c ∈ inventory, ∃ stop ∈ ms, Segment xs c stop

theorem forget {xs ms} (h : Anchored xs ms) : Represents xs ms := by
  intro c hc
  obtain ⟨e,he,hc⟩ := h c hc
  exact ⟨_,e,he,hc⟩

theorem first_before {xs : List Sound} {x : Sound} {i : Nat}
    (h : Occurs xs x i) : xs.idxOf x ≤ i := by
  unfold Occurs at h
  induction xs generalizing i with
  | nil => simp at h
  | cons current xs ih =>
    by_cases e : current = x
    · simp [List.idxOf_cons,e]
    · cases i with
      | zero => simp [e] at h
      | succ i =>
        simp at h
        have neq : (current == x) = false := by simp [e]
        simp [List.idxOf_cons,neq,ih h]

def family : List Code :=
  [(.y,13),(.y,12),(.jh,14),(.a,6),(.a,5),(.y,8),(.jh,10),
   (.y,7),(.i,2),(.bh,9),(.a,1),(.e,3),(.ai,4)]

def guide (a : Code) : Code :=
  match a.1 with
  | .a => (.a,4)
  | .y => (.y,8)
  | .jh => if a.2 = 10 then (.jh,9) else (.jh,12)
  | _ => a

def misses (p q : Code) :=
  (decode p.1 p.2).any fun x => !(decode q.1 q.2).contains x

/-- A third code has the same start as the larger set. It already
contains the smaller set's initial sound, but has not yet reached a
sound the smaller set excludes. That sound must follow the beginning
of the smaller interval, so sharing an endpoint is impossible. -/
def crosses (p q : Code) : Bool :=
  let r := guide p
  (inventory.contains r && r.1 == p.1 && (decode r.1 r.2).contains q.1) &&
    (decode p.1 p.2).any fun x =>
      !(decode r.1 r.2).contains x && !(decode q.1 q.2).contains x

def blocked (a b : Code) : Bool :=
  misses a b && (a.1 == b.1 || misses b a || crosses a b)

theorem certificate :
    family.length = 13 ∧ (∀ p ∈ family, p ∈ inventory) ∧
    family.Pairwise (fun p q => blocked p q = true) := by decide +kernel

theorem earlier {xs : List Sound} {p q : Code} {e : Nat}
    (hp : Segment xs p e) (hq : Segment xs q e) (m : misses p q = true) :
    xs.idxOf p.1 < xs.idxOf q.1 := by
  simp [misses] at m
  obtain ⟨x,hx,no⟩ := m
  obtain ⟨i,li,hi,hit⟩ := (hp x).mp hx
  apply Nat.lt_of_not_ge
  intro he
  exact no ((hq x).mpr ⟨i,Nat.le_trans he li,hi,hit⟩)

theorem disjoint {xs ms} (ok : Anchored xs ms) {p q : Code} {e : Nat}
    (hp : Segment xs p e) (hq : Segment xs q e) (bad : blocked p q = true) :
    False := by
  simp only [blocked,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at bad
  have lt := earlier hp hq bad.1
  rcases bad.2 with (eq | rev) | cut
  · rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  · exact Nat.lt_asymm lt (earlier hq hp rev)
  simp [crosses] at cut
  obtain ⟨⟨⟨mem,eq⟩,inside⟩,x,yes,noR,noQ⟩ := cut
  obtain ⟨t,_,hr⟩ := ok _ mem
  obtain ⟨j,_,hj,hit⟩ := (hr q.1).mp inside
  obtain ⟨i,li,hi,occ⟩ := (hp x).mp yes
  have hstart := first_before hit
  have hstop : t ≤ i := Nat.le_of_not_gt fun ne =>
    noR ((hr x).mpr ⟨i,by rw [eq];exact li,ne,occ⟩)
  exact noQ ((hq x).mpr ⟨i,by omega,hi,occ⟩)


theorem count {xs ms} (h : Anchored xs ms) {cs : List Code} {cuts : List Nat}
    (apart : cs.Pairwise (fun a b => blocked a b = true))
    (data : ∀ c ∈ cs, ∃ e ∈ cuts, Segment xs c e) :
    cs.length ≤ cuts.length := by
  induction cs generalizing cuts with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp apart
    obtain ⟨stop,hstop,hp⟩ := data p List.mem_cons_self
    have tail : ∀ q ∈ ps, ∃ e ∈ cuts.erase stop, Segment xs q e := by
      intro q hq
      obtain ⟨e,he,hseg⟩ := data q (List.mem_cons_of_mem p hq)
      have ne : e ≠ stop := by
        rintro rfl
        exact disjoint h hp hseg (before q hq)
      exact ⟨e,(List.mem_erase_of_ne ne).mpr he,hseg⟩
    have bound := ih rest tail
    rw [List.length_erase_of_mem hstop] at bound
    have := List.length_pos_of_mem hstop
    rw [List.length_cons]
    omega

-- coverage: 1.1.71 | lower | With each of 41 starts fixed to the first occurrence of its traditional sound, even arbitrary repetitions require thirteen distinct closing positions.
-- connects: Panini.Inventory | Panini.Intervals | lower | Thirteen classes are incompatible in pairs under the first-occurrence convention, including comparable classes.
theorem lower {xs ms} (h : Anchored xs ms) : 13 ≤ ms.length := by
  rw [← certificate.1]
  exact count h certificate.2.2 (fun c hc => h c (certificate.2.1 c hc))

def letters : List Marker :=
  [.V,.K,.«Ṅ»,.C,.«Ṭ»,.«Ṇ»,.M,.«Ñ»,.«Ṣ»,.«Ś»,.Y,.R,.L]

def boundary : Marker → Nat
  | .V => 3 | .K => 5 | .«Ṅ» => 7 | .C => 9 | .«Ṭ» => 13
  | .«Ṇ» => 14 | .M => 19 | .«Ñ» => 21 | .«Ṣ» => 24 | .«Ś» => 29
  | .Y => 39 | .R => 44 | .L => 45

def original (p : Code) : Marker :=
  ((rows[p.2 - 1]?).map Row.marker).getD .L

def name (p : Code) : Marker :=
  if p.2 = 1 then .V else if p.2 = 11 then .Y else original p

def Spells (xs : List Sound) (tag : Code → Marker) (stop : Marker → Nat) :=
  ∀ p ∈ inventory, Segment xs p (stop (tag p))

theorem anchored {xs tag stop} (h : Spells xs tag stop) :
    Anchored xs (letters.map stop) := by
  intro p hp
  have all : ∀ t : Marker, t ∈ letters := by intro t; cases t <;> decide
  exact ⟨_,List.mem_map_of_mem (all (tag p)),h p hp⟩

def unpack (xs : List Sound) (stop : Marker → Nat) (start : Sound) (last : Marker) :=
  (xs.take (stop last)).drop (xs.idxOf start)

private theorem realized :
    ∀ p ∈ inventory,
      let out := unpack Tradeoff.thirteenSounds boundary p.1 (name p)
      (∀ x ∈ out, denote p x) ∧ ∀ x ∈ decode p.1 p.2, x ∈ out := by decide +kernel

theorem feasible : Spells Tradeoff.thirteenSounds name boundary := by
  intro p hp x
  exact ⟨fun hx => mem_slice_iff.mp ((realized p hp).2 x hx),
    fun hx => (realized p hp).1 x (mem_slice_iff.mpr hx)⟩

theorem sizes : letters.length = 13 ∧ letters.Nodup ∧
    letters.map boundary = Tradeoff.thirteenEnds ∧
    (letters.map boundary).Nodup ∧ Tradeoff.thirteenSounds.length = 45 := by decide

theorem sound_minimum {xs tag stop} (h : Spells xs tag stop) : 45 ≤ xs.length :=
  Frontier.thirteen_lower_bound (forget (anchored h)) (by rw [List.length_map,sizes.1];exact Nat.le_refl _)


/-- A witness for each old closing letter that cannot share its cut
with short aṆ. For Ṇ use the i-initial group, allowing the long
a-initial group to serve as a second witness in the same column. -/
def keeper : Marker → Code
  | .«Ṇ» => (.i,6) | .K => (.a,2) | .«Ṅ» => (.e,3) | .C => (.a,4)
  | .«Ṭ» => (.a,5) | .M => (.a,7) | .«Ñ» => (.y,8) | .«Ṣ» => (.jh,9)
  | .«Ś» => (.a,10) | .V => (.ch,11) | .Y => (.kh,12)
  | .R => (.«ś»,13) | .L => (.a,14)

def short : Code := (.a,1)
def long : Code := (.a,6)

theorem obstruction (m : Marker) :
    keeper m ∈ inventory ∧ original (keeper m) = m ∧
    keeper m ≠ short ∧ keeper m ≠ long ∧ blocked (keeper m) short = true := by
  cases m <;> decide +kernel

def changes (tag : Code → Marker) :=
  inventory.filter (fun p => tag p != original p)

private theorem different {xs tag stop} (h : Spells xs tag stop)
    {p q : Code} (hp : p ∈ inventory) (hq : q ∈ inventory) (bad : blocked p q = true) :
    tag p ≠ tag q := by
  intro he
  have spec := h p hp
  rw [he] at spec
  exact disjoint (anchored h) spec (h q hq) bad

/-- No assignment on the original marker alphabet can retain forty
spellings. Even if short aṆ is moved to a new letter, at least one
of that letter's old classes must also be renamed. -/
-- coverage: 1.1.71 | two_changes | For one fixed cut per traditional marker and the first occurrence of each original initial sound, at least two of the 41 closing letters must change.
-- connects: Panini.Intervals | Panini.Table | two_changes | Incompatible classes constrain reassignment even with arbitrarily many sound repetitions.
theorem two_changes {xs tag stop} (h : Spells xs tag stop) :
    2 ≤ (changes tag).length := by
  let m := tag short
  obtain ⟨hp,old,ns,nl,bad⟩ := obstruction m
  have hs : short ∈ inventory := by decide
  have changed : keeper m ∈ changes tag := by
    have ne := different h hp hs bad
    exact List.mem_filter.mpr ⟨hp,by simpa [old,m] using ne⟩
  have another : ∃ p ∈ changes tag, keeper m ≠ p := by
    by_cases he : tag short = original short
    · have hl : long ∈ inventory := by decide
      have neq := different h hl hs (by decide)
      rw [he] at neq
      exact ⟨long,List.mem_filter.mpr ⟨hl,by simpa using
        (show tag long ≠ original long from neq)⟩,nl⟩
    · exact ⟨short,List.mem_filter.mpr ⟨hs,by simpa using he⟩,ns⟩
  obtain ⟨p,hp,ne⟩ := another
  have hn : [keeper m,p].Nodup := by simp [ne]
  exact length_le_of_cover hn (fun x hx => by
    simp at hx
    rcases hx with rfl | rfl <;> assumption)

theorem optimal :
    Spells Tradeoff.thirteenSounds name boundary ∧
    Tradeoff.thirteenSounds.length = 45 ∧
    changes name = [short,(.ch,11)] ∧
    (∀ xs tag stop, Spells xs tag stop →
      45 ≤ xs.length ∧ 2 ≤ (changes tag).length) :=
  ⟨feasible,sizes.2.2.2.2,by decide +kernel,fun _ _ _ h =>
    ⟨sound_minimum h,two_changes h⟩⟩

private theorem listed (x : Nat) (ms acc : List Nat) :
    x ∈ List.eraseDups.loop ms acc ↔ x ∈ ms ∨ x ∈ acc := by
  induction ms generalizing acc with
  | nil => simp [List.eraseDups.loop]
  | cons y ys ih =>
    simp only [List.eraseDups.loop]
    split
    · rename_i eq
      have hy : y ∈ acc := by simpa using eq
      rw [ih,List.mem_cons]
      constructor
      · exact Or.imp_left Or.inr
      · rintro ((rfl|hm)|ha)
        · exact Or.inr hy
        · exact Or.inl hm
        · exact Or.inr ha
    · simp only [ih,List.mem_cons]
      rw [or_assoc,or_left_comm]

theorem distinct {xs ms} (h : Anchored xs ms) : 13 ≤ ms.eraseDups.length := by
  apply lower (xs := xs)
  intro c hc
  obtain ⟨e,he,hs⟩ := h c hc
  exact ⟨e,(listed e ms []).mpr (.inl he),hs⟩

def Fits (slots cuts : Nat) : Prop :=
  ∃ xs ms, Anchored xs ms ∧ xs.length ≤ slots ∧ ms.length ≤ cuts

-- coverage: 1.1.71 | fits_iff | Preserving all initial sounds with first-occurrence lookup restricts the feasible budgets to the upward closure of (43,14) and (45,13).
-- connects: Panini.Frontier | Panini.Minimum | fits_iff | Combine the length bounds with the thirteen incompatible first-occurrence intervals.
theorem fits_iff (slots cuts : Nat) :
    Fits slots cuts ↔ (43 ≤ slots ∧ 14 ≤ cuts) ∨ (45 ≤ slots ∧ 13 ≤ cuts) := by
  constructor
  · rintro ⟨xs,ms,h,hs,hm⟩
    have := lower h
    have := minimum_length (forget h).realizes
    have := Frontier.thirteen_lower_bound (forget h)
    omega
  · rintro (⟨hs,hm⟩|⟨hs,hm⟩)
    · exact ⟨sounds,ends,fun c hc => ⟨_,(inventory_valid c hc).1,fun _ => mem_decode_iff⟩,hs,hm⟩
    · exact ⟨_,_,anchored feasible,hs,hm⟩

def read (start : Sound) (last : Marker) :=
  inventory.filter (fun p => p.1 == start && name p == last)

theorem round_trip :
    ∀ p ∈ inventory, read p.1 (name p) = [p] := by decide +kernel

theorem read_iff (p : Code) (start : Sound) (last : Marker) :
    p ∈ read start last ↔ p ∈ inventory ∧ p.1 = start ∧ name p = last := by
  simp [read]

theorem spelling_unique {p q : Code} (hp : p ∈ inventory) (hq : q ∈ inventory)
    (s : p.1 = q.1) (t : name p = name q) : p = q := by
  have mem := (read_iff p q.1 (name q)).mpr ⟨hp,s,t⟩
  simpa [round_trip q hq] using mem


/-! ## Rigidity of the two spelling changes

After assigning the short aṆ a letter m, the old holder keeper m
must leave. If short has itself moved, this exhausts the two edits.
For any proposed destination n of the displaced holder, we exhibit
a third class preventing one of these two assignments, with a single
exception. Keeping short in place displaces three holders at once.
-/

private theorem only_two {tag : Code → Marker} {p q r : Code}
    (budget : (changes tag).length ≤ 2)
    (hp : p ∈ changes tag) (hq : q ∈ changes tag) (ne : p ≠ q)
    (hr : r ∈ inventory) (rp : r ≠ p) (rq : r ≠ q) : tag r = original r := by
  apply Classical.byContradiction
  intro bad
  have mr : r ∈ changes tag := List.mem_filter.mpr ⟨hr,by simpa using bad⟩
  have hn : [r,p,q].Nodup := by simp [rp,rq,ne]
  have le : [r,p,q].length ≤ (changes tag).length :=
    length_le_of_cover hn (fun x hx => by
      simp at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
  simp only [List.length_cons,List.length_nil] at le
  omega

private theorem short_moves {xs tag stop} (h : Spells xs tag stop)
    (budget : (changes tag).length ≤ 2) : tag short ≠ Marker.«Ṇ» := by
  intro eq
  have hs : short ∈ inventory := by decide
  have gone (c : Code) (hc : c ∈ inventory) (old : original c = Marker.«Ṇ»)
      (bad : blocked c short = true) : c ∈ changes tag := by
    have n := different h hc hs bad
    rw [eq,←old] at n
    exact List.mem_filter.mpr ⟨hc,by simpa using n⟩
  have a := gone long (by decide) (by decide) (by decide)
  have b := gone (.i,6) (by decide) (by decide) (by decide)
  have y := gone (.y,6) (by decide) (by decide) (by decide)
  have stay := only_two (r := (.y,6)) budget a b (by decide)
    (by decide) (by decide) (by decide)
  have ne := (List.mem_filter.mp y).2
  simp [stay] at ne

private def third (m n : Marker) : Code :=
  match m with
  | .K => (.i,2) | .C => (.i,4) | .M => (.y,7)
  | .«Ṣ» => (.bh,9) | .«Ś» => (.j,10) | .Y => (.y,12)
  | .R => (.c,13) | .L => (.jh,14)
  | _ => match m,n with
    | _, .«Ṇ» => long
    | .«Ṅ», .C => (.e,4)
    | .«Ñ», .«Ś» => (.j,10)
    | .«Ñ», .L | .V, .L => (.jh,14)
    | _, _ => keeper n

private def clash (p q : Code) := blocked p q || blocked q p

private theorem third_valid (m n : Marker) :
    m = .«Ṇ» ∨ m = n ∨ (m = .V ∧ n = .Y) ∨
    (let p := third m n
     p ∈ inventory ∧ p ≠ short ∧ p ≠ keeper m ∧
       ((original p = m ∧ clash p short = true) ∨
        (original p = n ∧ clash p (keeper m) = true))) := by
  cases m <;> cases n <;> decide +kernel

private theorem no_clash {xs tag stop} (h : Spells xs tag stop)
    {p q : Code} (hp : p ∈ inventory) (hq : q ∈ inventory)
    (bad : clash p q = true) : tag p ≠ tag q := by
  rcases Bool.or_eq_true _ _ |>.mp bad with b|b
  · exact different h hp hq b
  · exact Ne.symm (different h hq hp b)


/-- On the 41 classes, the minimum-edit assignment of letters is
unique, even allowing extra sounds, unused positions, repeated
sounds and arbitrary orders of the thirteen markers. -/
-- coverage: 1.1.71 | rigid | Every valid assignment changing at most two spellings sends short aṆ to aV and chaV to chaY, and keeps every other closing letter.
-- connects: Panini.Table | Panini.Inventory | rigid | Rule out each rival letter reassignment by a third conflicting class in the given inventory.
theorem rigid {xs tag stop} (h : Spells xs tag stop)
    (budget : (changes tag).length ≤ 2) :
    ∀ p ∈ inventory, tag p = name p := by
  let m := tag short
  let n := tag (keeper m)
  have hs : short ∈ inventory := by decide
  have sm := short_moves h budget
  have hs' : short ∈ changes tag := List.mem_filter.mpr
    ⟨hs,by simpa using (show tag short ≠ original short from sm)⟩
  obtain ⟨hk,old,ns,_,bad⟩ := obstruction m
  have ne : n ≠ m := different h hk hs bad
  have hk' : keeper m ∈ changes tag := List.mem_filter.mpr
    ⟨hk,by simpa [old] using (show tag (keeper m) ≠ m from ne)⟩
  have fixed := @only_two tag short (keeper m)
  have rest (p : Code) := @fixed p budget hs' hk' (Ne.symm ns)
  have key : m = Marker.V ∧ n = Marker.Y := by
    rcases third_valid m n with wrong|same|good|data
    · exact False.elim (sm wrong)
    · exact False.elim (ne same.symm)
    · exact good
    obtain ⟨hp,a,b,d⟩ := data
    have keep := rest _ hp a b
    rcases d with ⟨e,cl⟩|⟨e,cl⟩
    · exact False.elim (no_clash h hp hs cl (keep.trans e))
    · exact False.elim (no_clash h hp hk cl (keep.trans e))
  have kh : keeper m = (.ch,11) := by rw [key.1]; rfl
  have ht : tag (keeper m) = Marker.Y := key.2
  have hn : ∀ p ∈ inventory, p ≠ short → p ≠ (.ch,11) → original p = name p := by
    decide +kernel
  intro p hp
  by_cases eq : p = short
  · subst p
    exact key.1
  by_cases ck : p = keeper m
  · rw [ck,ht,kh]
    rfl
  exact (rest p hp eq ck).trans (hn p hp eq (by rw [←kh];exact ck))

end Panini.Starts
