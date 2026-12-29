import Panini.Starts

/-!
# Which sounds have to be repeated?

Start each of the 41 intervals at the first occurrence of its
traditional initial sound. For thirteen available cuts even the
identities of the extra two sounds are forced. The argument does
not assume the minimum spelling changes, any assignment of letters,
or a bound on the length of the sound list.
-/
namespace Panini.Forced
open Starts

def common : List Code :=
  [(.a,7),(.a,6),(.a,5),(.y,8),(.jh,10),(.jh,9),(.«ś»,14),(.e,4),(.i,2),(.a,1),(.e,3)]

def yGroup : List Code := [(.y,12),(.jh,12),(.kh,12),(.ch,11)]

def rGroup : List Code := [(.y,13),(.jh,13),(.kh,13),(.c,13),(.«ś»,13)]

def Avoid (left right : List Code) :=
  ∀ p ∈ left, ∀ q ∈ right, (blocked p q || blocked q p) = true

def Locked (f g : List Code) :=
  f.length = 12 ∧ (∀ c ∈ f, c ∈ inventory) ∧
  f.Pairwise (fun p q => blocked p q = true) ∧
  (∀ c ∈ g, c ∈ inventory) ∧ Avoid f g

instance (f g : List Code) : Decidable (Locked f g) := by
  unfold Locked Avoid
  infer_instance

theorem locks :
    Locked ((.jh,13)::common) yGroup ∧ Locked ((.y,12)::common) rGroup := by
  decide +kernel

variable {xs : List Sound} {ms : List Nat}

private theorem rule_out (ok : Anchored xs ms) {p q : Code} {e t}
    (a : Segment xs p e) (b : Segment xs q t)
    (bad : (blocked p q || blocked q p) = true) : e ≠ t := by
  rintro rfl
  rcases Bool.or_eq_true _ _ |>.mp bad with l|r
  · exact disjoint ok a b l
  · exact disjoint ok b a r

/-- Two different stops for this group would leave only eleven
for a family requiring twelve. -/
theorem same_stop (ok : Anchored xs ms) (budget : ms.length ≤ 13)
    {f g} (lock : Locked f g) {p q : Code} (hp : p ∈ g) (hq : q ∈ g)
    {e t} (he : e ∈ ms) (ht : t ∈ ms) (a : Segment xs p e) (b : Segment xs q t) :
    e = t := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨size,inc,apart,_,avoid⟩ := lock
  have remains : ∀ c ∈ f, ∃ j ∈ (ms.erase e).erase t, Segment xs c j := by
    intro c hc
    obtain ⟨j,hj,seg⟩ := ok c (inc c hc)
    have ea := rule_out ok seg a (avoid c hc p hp)
    have eb := rule_out ok seg b (avoid c hc q hq)
    exact ⟨j,(List.mem_erase_of_ne eb).mpr ((List.mem_erase_of_ne ea).mpr hj),seg⟩
  have bound := count ok apart remains
  have keep := (List.mem_erase_of_ne (Ne.symm ne)).mpr ht
  rw [List.length_erase_of_mem keep,List.length_erase_of_mem he] at bound
  omega


def Together (xs : List Sound) (g : List Code) (e : Nat) :=
  ∀ c ∈ g, Segment xs c e

private theorem together (ok : Anchored xs ms) (budget : ms.length ≤ 13)
    {f g} (lock : Locked f g) {p : Code} (hp : p ∈ g) :
    ∃ e ∈ ms, Together xs g e := by
  obtain ⟨e,he,a⟩ := ok p (lock.2.2.2.1 p hp)
  refine ⟨e,he,fun q hq => ?_⟩
  obtain ⟨t,ht,b⟩ := ok q (lock.2.2.2.1 q hq)
  rw [same_stop ok budget lock hp hq he ht a b]
  exact b

/-- The interval from y to R includes ś, which the interval from y to
Y excludes. The first occurrence of y is fixed for both. -/
private theorem order {e t : Nat} (a : Together xs yGroup e) (b : Together xs rGroup t) :
    e < t := by
  obtain ⟨i,lo,hi,hit⟩ := (b (.y,13) (by decide) .«ś»).mp (by decide)
  have no : ¬ denote (.y,12) .«ś» := by decide
  have le := Nat.le_of_not_gt fun w => no
    ((a (.y,12) (by decide) _).mpr ⟨i,lo,w,hit⟩)
  exact Nat.lt_of_le_of_lt le hi

-- coverage: 1.1.71 | aligned | With thirteen cuts and the traditional first sounds, chaV, khaY, jhaY and yaY must all end together, before a common end for the five R classes.
-- connects: Panini.Starts | Panini.Intervals | aligned | Use twelve competing classes to force a shared endpoint and the first y to order the two stops.
theorem aligned (ok : Anchored xs ms) (budget : ms.length ≤ 13) :
    ∃ e ∈ ms, ∃ t ∈ ms, e < t ∧ Together xs yGroup e ∧ Together xs rGroup t := by
  obtain ⟨e,he,a⟩ := together ok budget locks.1 (p := (.y,12)) (by decide)
  obtain ⟨t,ht,b⟩ := together ok budget locks.2 (p := (.y,13)) (by decide)
  exact ⟨e,he,t,ht,order a b,a,b⟩

-- coverage: 1.1.71 | flanks | Both k and p must occur on both sides of a common ch, regardless of the letter assignment or the length of the list.
theorem flanks (ok : Anchored xs ms) (budget : ms.length ≤ 13) :
    ∃ j, Occurs xs .ch j ∧ ∀ x ∈ [Sound.k,.p],
      (∃ i, i < j ∧ Occurs xs x i) ∧ ∃ k, j < k ∧ Occurs xs x k := by
  obtain ⟨e,_,t,_,lt,a,b⟩ := aligned ok budget
  have cv := a (.ch,11) (by decide)
  have cr := b (.c,13) (by decide)
  obtain ⟨j,sj,hj,hit⟩ := (cv .ch).mp (by decide)
  have gap : j < xs.idxOf .c := by
    have no : ¬ denote (.c,13) .ch := by decide
    exact Nat.lt_of_not_ge fun h => no ((cr .ch).mpr ⟨j,h,Nat.lt_trans hj lt,hit⟩)
  refine ⟨j,hit,fun x hx => ?_⟩
  have facts : denote (.y,12) x ∧ ¬ denote (.ch,11) x ∧ denote (.c,13) x := by
    simp at hx
    rcases hx with rfl|rfl <;> decide
  obtain ⟨i,_,hi,left⟩ := (a (.y,12) (by decide) x).mp facts.1
  obtain ⟨k,lk,_,right⟩ := (cr x).mp facts.2.2
  have less : i < xs.idxOf .ch := Nat.lt_of_not_ge fun h =>
    facts.2.1 ((cv x).mpr ⟨i,h,hi,left⟩)
  exact ⟨⟨i,Nat.lt_of_lt_of_le less sj,left⟩,⟨k,Nat.lt_of_lt_of_le gap lk,right⟩⟩


private theorem perm_of_counts {want got : List Sound}
    (le : ∀ x, want.count x ≤ got.count x) (size : got.length ≤ want.length) :
    got.Perm want := by
  induction want generalizing got with
  | nil =>
    have : got = [] := by simpa using size
    rw [this]
  | cons x want ih =>
    have member : x ∈ got := by
      apply List.count_pos_iff.mp
      have h := le x
      simp at h
      omega
    have arrange := List.perm_cons_erase member
    refine arrange.trans (List.Perm.cons x (ih ?_ ?_))
    · intro letter
      have h := le letter
      rw [arrange.count_eq letter] at h
      simp only [List.count_cons] at h
      omega
    · rw [arrange.length_eq] at size
      simpa using size

def needed := Sound.h :: Sound.k :: Sound.p :: sounds.dropLast

private theorem multiplicity (x : Sound) :
    needed.count x = if x ∈ [Sound.h,.k,.p] then 2 else 1 := by
  cases x <;> decide

theorem forced_counts (ok : Anchored xs ms) (budget : ms.length ≤ 13) (x : Sound) :
    needed.count x ≤ xs.count x := by
  rw [multiplicity]
  split
  · rename_i among
    have rep : ¬ Single xs x := by
      rcases List.mem_cons.mp among with rfl|other
      · exact h_must_repeat (forget ok).realizes
      obtain ⟨j,_,all⟩ := flanks ok budget
      obtain ⟨⟨i,hi,a⟩,k,hk,b⟩ := all x other
      exact fun single => (Nat.ne_of_lt (Nat.lt_trans hi hk)) (single _ _ a b)
    have many := List.count_pos_iff.mpr (mem_erase_of_repeat rep)
    rw [List.count_erase_self] at many
    omega
  · exact List.count_pos_iff.mpr (covers_sounds (forget ok).realizes x)

-- coverage: 1.1.71 | exact_counts | Every shortest thirteen-stop table with the prescribed starts contains two copies each of h, k and p and one of every other sound.
-- connects: Panini.Minimum | Panini.Starts | exact_counts | Combine the compulsory second h with a shared end for chaV and yaY and a later end for caR.
theorem exact_counts (ok : Anchored xs ms) (budget : ms.length ≤ 13)
    (size : xs.length ≤ 45) (x : Sound) :
    xs.count x = if x ∈ [Sound.h,.k,.p] then 2 else 1 := by
  have perm := perm_of_counts (forced_counts ok budget) size
  exact (perm.count_eq x).trans (multiplicity x)


/-! ## Which final sounds can be preserved?

The four Y classes all end in p in the traditional recital. Sharing
their stop with chaV destroys this last member, since chaV omits p.
The m-initial class needs an additional argument involving yaÑ.
-/

theorem at_index {x : Sound} (h : x ∈ xs) : Occurs xs x (xs.idxOf x) := by
  unfold Occurs
  induction xs with
  | nil => simp at h
  | cons head xs ih =>
    by_cases ha : head = x
    · simp [List.idxOf_cons,ha]
    · have hx := (List.mem_cons.mp h).resolve_left (Ne.symm ha)
      have he : (head == x) = false := by simp [ha]
      simp [List.idxOf_cons,he,ih hx]

/-- No interval from m containing kh and jh but excluding y can
share its stop with a jh-initial class omitting kh. Indeed, yaY and
jhaY fix the order y before jh. Then yaÑ spans y to jh and omits kh.
The kh in maY has to occur at or after the first jh. -/
private theorem no_meeting (ok : Anchored xs ms) {e z} (all : Together xs yGroup e)
    (atM : Segment xs (.m,12) z) {c : Code}
    (head : c.1 = .jh) (noKh : ¬ denote c .kh) (atJ : Segment xs c z) : False := by
  have early : xs.idxOf .y < xs.idxOf .jh :=
    earlier (all (.y,12) (by decide)) (all (.jh,12) (by decide)) (by decide)
  have firstY := at_index (covers_sounds (forget ok).realizes .y)
  obtain ⟨i,_,hi,hit⟩ := (atM .jh).mp (by decide)
  have before := Nat.lt_of_lt_of_le early (first_before hit)
  have noY : ¬ denote (.m,12) .y := by decide
  have ym : xs.idxOf .y < xs.idxOf .m := Nat.lt_of_not_ge fun le =>
    noY ((atM .y).mpr ⟨_,le,Nat.lt_trans before hi,firstY⟩)
  obtain ⟨j,lj,hj,kh⟩ := (atM .kh).mp (by decide)
  have lt : j < xs.idxOf .jh := Nat.lt_of_not_ge fun eq =>
    noKh ((atJ .kh).mpr ⟨j,by rw [head];exact eq,hj,kh⟩)
  obtain ⟨t,_,ya⟩ := ok (.y,8) (by decide)
  obtain ⟨k,_,hk,jh⟩ := (ya .jh).mp (by decide)
  have missesKh : ¬ denote (.y,8) .kh := by decide
  exact missesKh ((ya .kh).mpr ⟨j,Nat.le_trans (Nat.le_of_lt ym) lj,
    Nat.lt_trans (Nat.lt_of_lt_of_le lt (first_before jh)) hk,kh⟩)

private theorem joint (ok : Anchored xs ms) (budget : ms.length ≤ 13)
    {e z} (all : Together xs yGroup e) (he : e ∈ ms)
    (atM : Segment xs (.m,12) z) (hz : z ∈ ms) : z = e := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨size,inc,apart,_,avoid⟩ := locks.1
  have spec : ∀ c ∈ ((.jh,13)::common),
      (blocked c (.m,12) || blocked (.m,12) c) = true ∨
      (c.1 = .jh ∧ ¬ denote c .kh) := by decide +kernel
  have remains : ∀ c ∈ ((.jh,13)::common),
      ∃ j ∈ (ms.erase z).erase e, Segment xs c j := by
    intro c hc
    obtain ⟨j,hj,seg⟩ := ok c (inc c hc)
    have ea : j ≠ z := by
      rcases spec c hc with bad|⟨a,b⟩
      · exact rule_out ok seg atM bad
      · rintro rfl
        exact no_meeting ok all atM a b seg
    have eb := rule_out ok seg (all (.y,12) (by decide)) (avoid c hc _ (by decide))
    exact ⟨j,(List.mem_erase_of_ne eb).mpr ((List.mem_erase_of_ne ea).mpr hj),seg⟩
  have bound := count ok apart remains
  have keep := (List.mem_erase_of_ne (Ne.symm ne)).mpr he
  rw [List.length_erase_of_mem keep,List.length_erase_of_mem hz] at bound
  omega


def four : List Code := [(.kh,12),(.jh,12),(.m,12),(.y,12)]

-- coverage: 1.1.71 | shared | Every permitted endpoint of every traditional Y group is also the endpoint of a valid chaV interval when thirteen stops suffice.
theorem shared (ok : Anchored xs ms) (budget : ms.length ≤ 13)
    {p : Code} (hp : p ∈ four) {z} (hz : z ∈ ms) (seg : Segment xs p z) :
    Segment xs (.ch,11) z := by
  obtain ⟨e,he,_,_,_,group,_⟩ := aligned ok budget
  have spec : ∀ q ∈ four, q = (.m,12) ∨ q ∈ yGroup := by decide
  have fix : z = e := by
    rcases spec p hp with rfl|inY
    · exact joint ok budget group he seg hz
    · exact same_stop ok budget locks.1 inY (by decide : (Sound.y,12) ∈ yGroup)
        hz he seg (group _ (by decide))
  rw [fix]
  exact group _ (by decide)

def slice (xs : List Sound) (p : Code) (z : Nat) :=
  (xs.take z).drop (xs.idxOf p.1)

private theorem tail_eq {p : Code} {z : Nat} (s : Segment xs p z) {x}
    (mem : denote p x) : (slice xs p z).getLast? = (xs.take z).getLast? := by
  have h : x ∈ slice xs p z := mem_slice_iff.mpr ((s x).mp mem)
  have hlen := List.length_pos_of_mem h
  unfold slice at hlen ⊢
  rw [List.length_drop] at hlen
  rw [List.getLast?_drop,if_neg (by omega)]

theorem last_differs (ok : Anchored xs ms) (budget : ms.length ≤ 13)
    {p : Code} (hp : p ∈ four) {z} (hz : z ∈ ms) (seg : Segment xs p z) :
    (slice xs p z).getLast? ≠ (decode p.1 p.2).getLast? := by
  have cv := shared ok budget hp hz seg
  have listed : ∀ q ∈ four, (decode q.1 q.2).getLast? = some Sound.p := by decide
  have tail := listed _ hp
  rw [tail_eq seg (List.mem_of_getLast? tail),tail,← tail_eq cv (x := .ch) (by decide)]
  intro bad
  have no : ¬ denote (.ch,11) .p := by decide
  exact no ((cv _).mpr (mem_slice_iff.mp (List.mem_of_getLast? bad)))

def changedLast (xs : List Sound) (endsAt : Code → Nat) :=
  inventory.filter (fun p => (slice xs p (endsAt p)).getLast? != (decode p.1 p.2).getLast?)

-- coverage: 1.1.71 | four_minimum | Four changes in final sound are necessary under the first-occurrence convention with thirteen stops, and the construction attains this minimum.
-- connects: Panini.Tradeoff | Panini.Starts | four_minimum | Compare the terminal sounds of all 41 realized intervals with those of the traditional citations.
theorem four_minimum :
    (Spells Tradeoff.thirteenSounds name boundary ∧
      changedLast Tradeoff.thirteenSounds (boundary ∘ name) = four) ∧
    ∀ (word : List Sound) (ms : List Nat) (endOf : Code → Nat), ms.length ≤ 13 →
      (∀ p ∈ inventory, endOf p ∈ ms ∧ Segment word p (endOf p)) →
      4 ≤ (changedLast word endOf).length := by
  refine ⟨⟨feasible,by decide +kernel⟩,?_⟩
  intro word cuts endOf budget ok
  have valid : Anchored word cuts := fun p hp => ⟨_,ok p hp⟩
  have distinct : four.Nodup := by decide
  have inside : ∀ q ∈ four, q ∈ inventory := by decide
  apply length_le_of_cover distinct
  intro p hp
  have hit := ok p (inside _ hp)
  have ne := last_differs valid budget hp hit.1 hit.2
  exact List.mem_filter.mpr ⟨inside _ hp,by simpa using ne⟩

end Panini.Forced
