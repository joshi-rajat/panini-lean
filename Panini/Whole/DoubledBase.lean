import Panini.Whole.CopyStem
import Panini.Certified.RootDoubling

/-!
# Changes at the two edges of a selected abhyāsa

This is an intermediate operation on the regular surviving-copy analysis
of `CopyStem`. The host at doubling and the radical visible at the vowel
decision can differ (e.g. the onset of the graded base at 7.4.80–81).
An optional replacement supplies that effective following material with
its continuation. Otherwise we read the entire remainder of the host.
For the caṅ test the visible material is through the end of the radical.
Lexical keys, effective kit history, ṇi history and losses are analysed
inputs. These operations neither validate those annotations against a
lexicon nor infer them from spelling.

Follow the readings in `Certified.RepeatedBase` and
`Certified.RootDoubling`, in particular Nyāsa at
[66](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.66.htm)
on the renewed consonant loss after ar, and at
[70](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.70.htm)
on an originally long ā. The base receives nuṭ only through that
lengthening. The final-vowel work uses Kāśikā on
[7.4](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/)
and the restricted transfer of Nyāsa at
[93](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.93.htm).
The lexical caṅ alternatives take precedence over both transferred
change and lengthening. Ordinary lengthening tests the copy *after*
any transfer, even when there was no transfer.

The output records a vowel stage. Other operations including palatal
and aspiration changes, later junctions, accent and inflection are
outside the projection. This path assumes no exceptional glide treatment,
Vedic prescription, intensive grading or earlier loss of the copy.
-/

namespace Panini.Whole.DoubledBase

open Batch.B126 (Phone Form)
open Certified.RepeatedBase
open Certified.RootDoubling (Stage LongCopy LongForm Seven Wrapping Replaced)
open Certified

/-- Lower priority proposals are visible only in the absence of *any*
higher one, including an explicitly licensed unchanged reading. -/
def prefer {α : Type} (xs ys : List α) := if xs.isEmpty then ys else xs

def Prior {α : Type} (p q : α → Prop) (z : α) :=
  p z ∨ ((¬ ∃ y, p y) ∧ q z)

theorem prefer_iff {α : Type} {xs ys : List α} {p q : α → Prop}
    (a : ∀ y, y ∈ xs ↔ p y) (b : ∀ y, y ∈ ys ↔ q y) (z : α) :
    z ∈ prefer xs ys ↔ Prior p q z := by
  simp only [Prior,← a,← b]
  cases xs <;> simp [prefer]

def keep (x : Form) (y : Form) := y = x

theorem singleton_iff (x y : Form) : y ∈ [x] ↔ keep x y := List.mem_singleton

/-- A bounded search for whole outputs. Even identity is checked by
the pertinent rule before it can suppress a lower priority reading. -/
def endings : Form := [.p .a,.p .i,.ii,.p .e,.aa,.uu,.rr]
def candidates (x : Form) := x :: endings.map fun v => x.dropLast ++ [v]

def trial (q : Copy) (y : Form) := {q with out := y}

private theorem ending {q : Copy} {u v : Phone} (h : FinalEdit q u [v])
    (hv : v ∈ endings) : q.out ∈ candidates q.form := by
  obtain ⟨p,hp,ho⟩ := h
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,hv,by simp [hp,ho]⟩)

private theorem changedU {q : Copy} (h : UEditSpec q) : q.out ∈ candidates q.form := by
  rcases h with h | h <;> exact ending h (by decide)

def ordinary (s : Stage) : Bool :=
  let q := s.current
  goLong q || bhu q || clean q || carry q || fill q ||
    sanA q || sanU q || sixSan q || RootDoubling.transfer s

def Ordinary (s : Stage) : Prop :=
  let q := s.current
  GoSpec q ∨ BhuSpec q ∨ CleanSpec q ∨ CarrySpec q ∨ FillSpec q ∨
    SanASpec q ∨ SanUSpec q ∨ SixSanSpec q ∨ RootDoubling.Transferred s

private theorem san_bound (q : Copy)
    (h : SanASpec q ∨ SanUSpec q ∨ SixSanSpec q) : q.out ∈ candidates q.form := by
  rcases h with a | u | six
  · exact ending a.2 (by decide)
  · exact changedU u.2.2
  · rcases six.2.2.2 with changed | ⟨_,same⟩
    · exact changedU changed
    · exact List.mem_cons.mpr (.inl same)

theorem ordinary_iff (s : Stage) : ordinary s = true ↔ Ordinary s := by
  simp only [ordinary,Ordinary,Bool.or_eq_true,exactGo.iff_spec,exactBhu.iff_spec,
    exactClean.iff_spec,exactCarry.iff_spec,exactFill.iff_spec,exactSanA.iff_spec,
    exactSanU.iff_spec,exactSixSan.iff_spec,RootDoubling.exactTransfer.iff_spec,or_assoc]

theorem ordinary_bound (s : Stage) (h : Ordinary s) :
    s.current.out ∈ candidates s.current.form := by
  rcases h with go | become | cl | ca | fi | rest
  · exact ending go.2.2.2 (by decide)
  · exact ending become.2.2 (by decide)
  · exact ending cl.2.2 (by decide)
  · exact ending ca.2.2 (by decide)
  · exact ending fi.2.2 (by decide)
  · rw [← or_assoc,← or_assoc] at rest
    rcases rest with direct | transferred
    · exact san_bound _ (or_assoc.mp direct)
    · exact san_bound (RootDoubling.forSan s.current) transferred.2

def special (q : Copy) := RootDoubling.seven q || RootDoubling.wrapping q || RootDoubling.count q

def Special (q : Copy) := Seven q ∨ Wrapping q ∨
  (q.trigger = .niCan ∧ q.root = "gaṇa" ∧ (Replaced q .ii ∨ Replaced q (.p .a)))

theorem special_iff (q : Copy) : special q = true ↔ Special q := by
  simp only [special,Special,Bool.or_eq_true,RootDoubling.exactSeven.iff_spec,
    RootDoubling.exactWrap.iff_spec,RootDoubling.exactCount.iff_spec,or_assoc]

theorem special_bound (q : Copy) (h : Special q) : q.out ∈ candidates q.form := by
  rcases h with ⟨_,_,_,_,h⟩ | ⟨_,_,h|h⟩ | ⟨_,_,⟨_,_,h⟩|⟨_,_,h⟩⟩ <;>
    exact ending h (by decide)

theorem long_bound (s : Stage) (h : LongCopy s) :
    s.current.out ∈ candidates s.current.form := by
  obtain ⟨_,_,xs,v,w,hv,_,hw,ho⟩ := h
  rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact List.mem_cons.mpr (.inl (ho.trans hv.symm))
  all_goals simp [candidates,endings,hv,ho]

def probes (x : Form) :=
  let ys := endings.map fun v => x.dropLast ++ [v]
  if x ∈ ys then ys else x :: ys

theorem probes_iff (x y : Form) : y ∈ probes x ↔ y ∈ candidates x := by
  dsimp only [probes,candidates]
  split
  · next h =>
    rw [List.mem_cons]
    exact ⟨Or.inr,fun k => k.elim (fun e => e.symm ▸ h) id⟩
  · rfl

def search (q : Copy) (test : Copy → Bool) :=
  (probes q.form).filter fun y => test (trial q y)

theorem search_iff {test : Copy → Bool} {spec : Copy → Prop}
    (cert : ∀ q, test q = true ↔ spec q)
    (bound : ∀ q, spec q → q.out ∈ candidates q.form)
    (q : Copy) (y : Form) :
    y ∈ search q test ↔ spec (trial q y) := by
  rw [search,List.mem_filter,cert,probes_iff]
  exact and_iff_right_of_imp (bound _)

abbrev Losses := List RootDoubling.Loss

def change (ds : Losses) (q : Copy) :=
  prefer (search q (fun r => ordinary ⟨r,ds⟩)) [q.form]

def Change (ds : Losses) (q : Copy) :=
  Prior (fun y => Ordinary ⟨trial q y,ds⟩) (keep q.form)

theorem change_iff (ds : Losses) (q : Copy) (y : Form) :
    y ∈ change ds q ↔ Change ds q y :=
  prefer_iff (search_iff (fun r => ordinary_iff ⟨r,ds⟩)
    (fun r => ordinary_bound ⟨r,ds⟩) q) (singleton_iff _) y

def lengthen (ds : Losses) (q : Copy) :=
  prefer (search q (fun r => RootDoubling.longCopy ⟨r,ds⟩)) [q.form]

def Lengthen (ds : Losses) (q : Copy) :=
  Prior (fun y => LongCopy ⟨trial q y,ds⟩) (keep q.form)

theorem lengthen_iff (ds : Losses) (q : Copy) (y : Form) :
    y ∈ lengthen ds q ↔ Lengthen ds q y :=
  prefer_iff (search_iff (fun r => RootDoubling.exactLongCopy.iff_spec ⟨r,ds⟩)
    (fun r => long_bound ⟨r,ds⟩) q) (singleton_iff _) y

def finals (ds : Losses) (q : Copy) :=
  prefer (search q special)
    ((change ds q).flatMap fun x => lengthen ds {q with form := x})

def Finals (ds : Losses) (q : Copy) := Prior (fun y => Special (trial q y))
  (fun y => ∃ x, Change ds q x ∧ Lengthen ds {q with form := x} y)

-- connects: Panini.Certified.RepeatedBase | Panini.Certified.RootDoubling | finals_iff | Transfer sees the following base, lengthening sees the transferred vowel and lexical overrides suppress both general stages.
theorem finals_iff (ds : Losses) (q : Copy) (y : Form) :
    y ∈ finals ds q ↔ Finals ds q y := by
  apply prefer_iff (search_iff special_iff special_bound q)
  intro z
  simp only [List.mem_flatMap,change_iff,lengthen_iff]

/-! The ar intermediate must undergo renewed consonant reduction before
either an initial a or a final a can be inspected. -/
def withR (q : Copy) := trial q (q.form.dropLast ++ [.p .a,.p .r])

def renew (q : Copy) :=
  if liquid (withR q) then CopyStem.reduce q.trigger (withR q).out else q.form

def Renewed (q : Copy) (x : Form) :=
  (∃ z, LiquidSpec (trial q z) ∧ CopyStem.Reduced q.trigger z x) ∨
  ((¬ ∃ z, LiquidSpec (trial q z)) ∧ x = q.form)

private theorem only_ar (q : Copy) (z : Form) (h : LiquidSpec (trial q z)) :
    z = (withR q).out := by
  rcases h.2 with ⟨p,hp,ho⟩ | ⟨p,hp,ho⟩ <;>
    simp only [trial] at hp ho <;> simp [withR,trial,hp,ho]

theorem renew_iff (q : Copy) (x : Form) : Renewed q x ↔ x = renew q := by
  have a : (∃ z, LiquidSpec (trial q z)) ↔ liquid (withR q) = true := by
    rw [exactLiquid.iff_spec]
    constructor
    · rintro ⟨z,h⟩
      rw [only_ar q z h] at h
      exact h
    · exact fun h => ⟨_,h⟩
  rw [Renewed,a,renew]
  split
  · next h =>
    have lic := (exactLiquid.iff_spec _).mp h
    have live : (withR q).out ≠ [] := by simp [withR,trial]
    simp only [h,not_true_eq_false,false_and,or_false]
    rw [← CopyStem.reduce_iff q.trigger _ _ lic.1 live]
    constructor
    · rintro ⟨z,hz,r⟩
      rw [only_ar _ _ hz] at r
      exact r
    · exact fun r => ⟨_,lic,r⟩
  · next h =>
    have no := mt a.mp h
    exact ⟨fun r => r.elim (fun ⟨z,p,_⟩ => (no ⟨z,p⟩).elim) And.right,
      fun r => Or.inr ⟨h,r⟩⟩

/-! nuṭ targets the base following the newly lengthened copy. -/
def initial (q : Copy) (v : Phone) : Initial :=
  ⟨trial q (.aa :: q.form.tail),v⟩

def nut (i : Initial) : Nut := ⟨i,.p .n :: i.q.base⟩

def after (i : Initial) :=
  if twoBase (nut i) || attain (nut i) then (nut i).baseOut else i.q.base

def After (i : Initial) (b : Form) :=
  let eligible := DoubleHal i.q.base ∨ i.q.root = "aśnoti"
  (eligible ∧ b = .p .n :: i.q.base) ∨ (¬eligible ∧ b = i.q.base)

theorem after_iff (i : Initial) (h : InitialSpec i) (b : Form) :
    After i b ↔ b = after i := by
  have fires : (twoBase (nut i) || attain (nut i)) = true ↔
      DoubleHal i.q.base ∨ i.q.root = "aśnoti" := by
    simp [exactTwoBase.iff_spec,exactAttain.iff_spec,TwoBaseSpec,AttainSpec,NutSpec,nut,h]
  simp only [After,after,fires]
  split <;> simp_all [nut]

def both (ds : Losses) (q : Copy) (v : Phone) :=
  let i := initial q v
  if initialLong i then [i.q.out ++ after i] else
    (finals ds q).map fun y => y ++ q.base

def Both (ds : Losses) (q : Copy) (v : Phone) (w : Form) :=
  (∃ y b, InitialSpec ⟨trial q y,v⟩ ∧ After ⟨trial q y,v⟩ b ∧ w = y ++ b) ∨
  ((¬ ∃ y, InitialSpec ⟨trial q y,v⟩) ∧ ∃ y, Finals ds q y ∧ w = y ++ q.base)

theorem both_iff (ds : Losses) (q : Copy) (v : Phone) (w : Form) :
    w ∈ both ds q v ↔ Both ds q v w := by
  have only (y : Form) (h : InitialSpec ⟨trial q y,v⟩) : y = (initial q v).q.out := by
    obtain ⟨_,_,xs,hx,hy⟩ := h
    simp only [trial] at hx hy
    simp [initial,trial,hx,hy]
  have atHead : (∃ y, InitialSpec ⟨trial q y,v⟩) ↔ initialLong (initial q v) = true := by
    rw [exactInitial.iff_spec]
    constructor
    · rintro ⟨y,h⟩
      rw [only y h] at h
      exact h
    · exact fun h => ⟨_,h⟩
  dsimp only [Both,both]
  rw [atHead]
  split
  · next h =>
    have a := (exactInitial.iff_spec _).mp h
    simp only [h,List.mem_singleton,not_true_eq_false,false_and,or_false]
    constructor
    · intro e
      exact ⟨_,_,a,(after_iff _ a _).mpr rfl,e⟩
    · rintro ⟨y,b,hy,hb,rfl⟩
      rw [only y hy] at hb ⊢
      exact congrArg (_ ++ ·) ((after_iff _ a b).mp hb)
  · next h =>
    have no := mt atHead.mp h
    rw [List.mem_map]
    constructor
    · rintro ⟨y,hy,e⟩
      exact Or.inr ⟨h,y,(finals_iff ..).mp hy,e.symm⟩
    · rintro (⟨y,_,h',_⟩ | ⟨_,y,hy,e⟩)
      · exact (no ⟨y,h'⟩).elim
      · exact ⟨y,(finals_iff ..).mpr hy,e.symm⟩

/-! Recover the trigger from the doubling trace. On this caṅ path the
loss log is complete, including dropped ṇi whenever present. The same
log also records material losses which can block the general rules. -/

structure Input where
  source : CopyStem.Input
  key : String
  effective : Option Form := none
  markers : List Sound := []
  losses : Losses := []

def lostNi : RootDoubling.Loss → Bool
  | .ni => true
  | .material _ => false

def cause (t : Trigger) (ds : Losses) :=
  if t == .can && ds.any lostNi then Trigger.niCan else t

theorem cause_iff (t : Trigger) (ds : Losses) :
    cause t ds = .niCan ↔ t = .niCan ∨ (t = .can ∧ .ni ∈ ds) := by
  have nh (d : RootDoubling.Loss) : lostNi d = true ↔ d = .ni := by cases d <;> simp [lostNi]
  simp only [cause,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,nh,exists_eq_right]
  split <;> simp_all

def frame (i : Input) (b : CopyStem.Pair) (e : CopyStem.Edit) : Copy :=
  { trigger := cause b.why i.losses, root := i.key, markers := i.markers, form := e.2,
    base := i.effective.getD (CopyStem.render (b.raw.second.text ++ b.raw.post)), out := [] }

def finish (i : Input) (t : CopyStem.Trace) :=
  let b := t.2.1
  let q := frame i b t.2.2
  (both i.losses {q with form := renew q} (CopyStem.vowel b.raw.first.vowel)).map
    fun w => CopyStem.render b.raw.pre ++ w

def run (i : Input) : List Form :=
  (CopyStem.pipeline.run i.source).flatMap fun p => finish i p.1

def Derivation (i : Input) (out : Form) :=
  ∃ p b e raw x w, CopyStem.Issued i.source p b ∧ CopyStem.Written b e raw ∧
    Renewed (frame i b e) x ∧
    Both i.losses {frame i b e with form := x} (CopyStem.vowel b.raw.first.vowel) w ∧
    out = CopyStem.render b.raw.pre ++ w

-- connects: Panini.Whole.CopyStem | Panini.Certified.RootDoubling | sound_complete | Use the original vowel of the selected span and the reduced copy separately, retaining caṅ losses through lexical competition.
theorem sound_complete (i : Input) (out : Form) : out ∈ run i ↔ Derivation i out := by
  rw [run,List.mem_flatMap]
  constructor
  · rintro ⟨⟨⟨p,b,e⟩,raw⟩,h,hw⟩
    obtain ⟨hb,he⟩ := (CopyStem.sound_complete _ _ _).mp h
    obtain ⟨w,hz,rfl⟩ := List.mem_map.mp hw
    exact ⟨p,b,e,raw,_,w,hb,he,(renew_iff _ _).mpr rfl,(both_iff ..).mp hz,rfl⟩
  · rintro ⟨p,b,e,raw,x,w,hb,he,hx,hw,rfl⟩
    rw [(renew_iff _ _).mp hx] at hw
    exact ⟨((p,b,e),raw),(CopyStem.sound_complete ..).mpr ⟨hb,he⟩,
      List.mem_map.mpr ⟨w,(both_iff ..).mpr hw,rfl⟩⟩

/-- Even a live general proposal for the same entry cannot supply an
additional vowel. In particular an applicable seven-root instruction
determines the complete copy independently of weight and deletion. -/
theorem seven_unique (ds : Losses) (q : Copy) (x : Form)
    (h : RootDoubling.seven (trial q x) = true) (y : Form) :
    y ∈ finals ds q ↔ y = x := by
  have s := (RootDoubling.exactSeven.iff_spec _).mp h
  have granted : Special (trial q x) := .inl s
  rw [finals_iff,Finals,Prior]
  constructor
  · rintro (a | ⟨no,_⟩)
    · obtain ⟨_,key,_,_,u,hu,hx⟩ := s
      rcases a with ⟨_,_,_,_,v,hv,hy⟩ | ⟨_,hk,_⟩ | ⟨_,hk,_⟩
      · simp only [trial] at hu hx hv hy
        have eq : v = u := by
          have same := congrArg List.dropLast (hv.symm.trans hu)
          simpa using same
        simp [hy,hx,eq]
      all_goals
        simp only [trial] at key hk
        rcases key with h|h|h|h|h|h|h <;> simp [h] at hk
    · exact (no ⟨x,granted⟩).elim
  · rintro rfl
    exact .inl granted

/-! Effective stages follow the local examples in RepeatedBase and
RootDoubling. The consonants in these tests are still pre-palatal and
pre-deaspiration. -/

private def arc : Input :=
  {source := ({outside := .lit},.root 0 (.one ⟨[],.a,[.r,.c]⟩)), key := "arc"}

private def ash (key : String) : Input :=
  {source := ({outside := .lit},.root 0 (.one ⟨[],.a,[.sh]⟩)), key := key}

private def past (key : String) (b : Batch.B123.Block) : Input :=
  {source := ({outside := .cang},.root 0 (.one b)), key := key,losses := [.ni]}

example : run arc = [[.aa,.p .n,.p .a,.p .r,.p .c]] ∧
    run (ash "aśnoti") = [[.aa,.p .n,.p .a,.p .«ś»]] ∧
    run (ash "aśnāti") = [[.aa,.p .a,.p .«ś»]] ∧
    run {arc with source := ({outside := .lit},.root 0 (.one ⟨[],.aa,[.r,.c]⟩))} =
      [[.p .a,.aa,.p .r,.p .c]] := by exact ⟨rfl,rfl,rfl,rfl⟩

example : run {source := ({outside := .shlu},.root 0 (.one ⟨[.bh],.rv,[]⟩)),key := "bhṛñ"} =
    [[.p .bh,.p .i,.p .bh,.p .«ṛ»]] ∧
    run {source := ({outside := .shlu},.root 0 (.one ⟨[],.rv,[]⟩)),key := "arti"} =
      [[.p .i,.p .«ṛ»]] := by exact ⟨rfl,rfl⟩

private def cook := past "pac" ⟨[.p],.a,[.c]⟩
private def wrap := past "veṣṭ" ⟨[.v],.e,[.ss,.tt]⟩
private def flow : Input :=
  {past "sravati" ⟨[.s,.r],.u,[]⟩ with effective := some [.p .s,.p .r,.p .a,.p .v]}

example : run cook = [[.p .p,.ii,.p .p,.p .a,.p .c]] ∧
    run {cook with losses := []} = [[.p .p,.p .a,.p .p,.p .a,.p .c]] ∧
    run {cook with losses := [.ni,.material [.p .a]]} = [[.p .p,.p .a,.p .p,.p .a,.p .c]] ∧
    run {cook with source := ({},cook.source.2)} = [] := by exact ⟨rfl,rfl,rfl,rfl⟩

example : run wrap =
    [[.p .v,.p .a,.p .v,.p .e,.p .«ṣ»,.p .«ṭ»],[.p .v,.p .i,.p .v,.p .e,.p .«ṣ»,.p .«ṭ»]] ∧
    run flow =
      [[.p .s,.p .u,.p .s,.p .r,.p .a,.p .v],[.p .s,.p .i,.p .s,.p .r,.p .a,.p .v]] := by
  exact ⟨rfl,rfl⟩

private def go : Input :=
  {source := ({outside := .lit},.root 0 (.one ⟨[],.i,[]⟩)),key := "iṇ",markers := [.k]}

example : run go = [[.ii,.p .i]] ∧ run {go with markers := []} = [[.p .i,.p .i]] ∧
    run {source := ({outside := .lit},.root 0 (.one ⟨[.bh],.uu,[]⟩)),key := "bhū"} =
      [[.p .bh,.p .a,.p .bh,.uu]] := ⟨rfl,rfl,rfl⟩

private def purify : Input :=
  {source := ({inside := .san},.root 0 (.two [.p] .uu [.s] .a [])),key := "pūṅ",
   effective := some [.p .p,.p .a,.p .v]}

example : run purify = [[.p .p,.p .i,.p .p,.p .a,.p .v]] ∧
    run {purify with effective := some [.p .p,.uu]} = [[.p .p,.p .u,.p .p,.uu]] := ⟨rfl,rfl⟩

private def splitCopy : Copy :=
  {trigger := .niCan,root := "dṝ",form := [.p .d,.p .a],base := [.p .d,.p .a,.p .r],out := []}

private def countCopy : Copy :=
  {splitCopy with root := "gaṇa",form := [.p .j,.p .a],base := [.p .g,.p .a,.p .«ṇ»]}

example : change [.ni] splitCopy = [[.p .d,.p .i]] ∧
    lengthen [.ni] {splitCopy with form := [.p .d,.p .i]} = [[.p .d,.ii]] ∧
    finals [.ni] splitCopy = [[.p .d,.p .a]] ∧
    finals [.ni,.material [.p .a]] countCopy = [[.p .j,.p .a],[.p .j,.ii]] := ⟨rfl,rfl,rfl,rfl⟩

/-! ## Intensive continuations

Separate path at the same reduced-copy stage, restricted to effective
a-final copies. Use the augment inventory at 84–85 and 90–92 on
analyses outside the additional lexical cases at 86–87. As in
`RootDoubling.Liquid`, take the radical vowel and coda at the decision
point independently of the later audible grade. A yaṅ-luk analysis
retains its trigger. The result records the copy, any audible extension
(including padāntavat status), and the following base.

The k of every successful extension controls 83. See Kāśikā at
[85](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.85.htm)
and [91](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.91.htm).
The distinction between no instruction and a short copy followed by
the long ī of a k-marked augment is preserved.
-/

structure IntensiveInput where
  reduced : Copy
  original : Phone
  coda : Form

def insertion (i : IntensiveInput) (a : Augmented) : Insertion :=
  ⟨i.reduced.trigger,i.reduced.root,i.reduced.form,i.reduced.base,i.original,a⟩

def grants (i : IntensiveInput) (a : Augmented) :=
  let s := insertion i a
  let u : RootDoubling.Liquid := ⟨s,i.coda⟩
  eight s || nasalIntensive s || RootDoubling.longRi u ||
    RootDoubling.middleChoice u || RootDoubling.finalChoice u

def Grants (i : IntensiveInput) (a : Augmented) :=
  let s := insertion i a
  let u : RootDoubling.Liquid := ⟨s,i.coda⟩
  EightSpec s ∨ NasalSpec s ∨
    (Intensive s.trigger ∧ RootDoubling.Penultimate u ∧ Attached s s.base (.sounds [.p .r,.ii])) ∨
    (s.trigger = .yanLuk ∧ RootDoubling.Penultimate u ∧ RootDoubling.Three u) ∨
    (s.trigger = .yanLuk ∧ s.originalVowel = .p .«ṛ» ∧ i.coda = [] ∧ RootDoubling.Three u)

theorem grants_iff (i : IntensiveInput) (a : Augmented) :
    grants i a = true ↔ Grants i a := by
  simp only [grants,Grants,Bool.or_eq_true,exactEight.iff_spec,exactNasal.iff_spec,
    RootDoubling.exactLongRi.iff_spec,RootDoubling.exactMiddle.iff_spec,
    RootDoubling.exactFinal.iff_spec,or_assoc]

def extras : List Extra :=
  [.sounds [.p .n,.ii],.anusvara true,.sounds [.p .r],.sounds [.p .r,.p .i],.sounds [.p .r,.ii]]

def add (i : IntensiveInput) (x : Extra) : Augmented :=
  ⟨i.reduced.form,x,.k,i.reduced.base⟩

private theorem inserted {i : IntensiveInput} {a : Augmented} {x : Extra}
    (h : Attached (insertion i a) i.reduced.base x) (hx : x ∈ extras) :
    a ∈ extras.map (add i) := by
  obtain ⟨c,k,e,b⟩ := h
  simp only [insertion] at c k e b
  exact List.mem_map.mpr ⟨x,hx,by cases a; simp_all [add]⟩

theorem grants_bound (i : IntensiveInput) (a : Augmented) (h : Grants i a) :
    a ∈ extras.map (add i) := by
  rcases h with e | n | r | m | f
  · exact inserted e.2.2 (by decide)
  · exact inserted n.2.2.2.2 (by decide)
  · exact inserted r.2.2 (by decide)
  · rcases m.2.2 with t | t | t <;> exact inserted t (by decide)
  · rcases f.2.2.2 with t | t | t <;> exact inserted t (by decide)

def choices (i : IntensiveInput) := (extras.map (add i)).filter (grants i)

theorem choices_iff (i : IntensiveInput) (a : Augmented) : a ∈ choices i ↔ Grants i a := by
  rw [choices,List.mem_filter,grants_iff]
  exact and_iff_right_of_imp (grants_bound i a)

def extensions (i : IntensiveInput) : List (Option Augmented) :=
  prefer ((choices i).map some) [none]

def Extension (i : IntensiveInput) (a : Option Augmented) :=
  (∃ x, Grants i x ∧ a = some x) ∨ ((¬ ∃ x, Grants i x) ∧ a = none)

theorem extensions_iff (i : IntensiveInput) (a : Option Augmented) :
    a ∈ extensions i ↔ Extension i a := by
  rw [extensions,prefer]
  cases h : choices i with
  | nil => simp [Extension,← choices_iff,h]
  | cons x xs =>
    simp only [Extension,← choices_iff,h,List.map_cons,List.isEmpty_cons,Bool.false_eq_true,
      ↓reduceIte]
    simp [eq_comm,or_and_right,exists_or]

def lengthSite (i : IntensiveInput) (a : Option Augmented) (y : Form) : LengthSite :=
  ⟨{trigger := i.reduced.trigger, root := i.reduced.root, prior := i.reduced.form.dropLast,
    focus := .p .a, out := y},a.toList.map fun x => [x.marker]⟩

theorem blocks (i : IntensiveInput) (a : Augmented) (h : a ∈ choices i) (y : Form) :
    intensiveLong (lengthSite i (some a) y) = false := by
  have b := grants_bound i a ((choices_iff ..).mp h)
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp b
  apply Bool.eq_false_iff.mpr
  intro success
  have t := (exactLength.iff_spec _).mp success
  exact t.2.1 [.k] (by simp [lengthSite,add]) (by simp)

def realize (i : IntensiveInput) (a : Option Augmented) :=
  let y := i.reduced.form.dropLast ++ [.aa]
  if intensiveLong (lengthSite i a y) then y else i.reduced.form

def Realized (i : IntensiveInput) (a : Option Augmented) :=
  Prior (fun y => LengthSpec (lengthSite i a y)) (keep i.reduced.form)

theorem realized_iff (i : IntensiveInput) (a : Option Augmented) (y : Form) :
    Realized i a y ↔ y = realize i a := by
  have only (z : Form) (h : LengthSpec (lengthSite i a z)) :
      z = i.reduced.form.dropLast ++ [.aa] := by
    obtain ⟨_,_,v,hv,ho⟩ := h
    simp [LengthPair,lengthSite] at hv
    simp [SiteResult,lengthSite,hv] at ho
    exact ho
  dsimp only [Realized,Prior,keep,realize]
  split <;> simp only [exactLength.iff_spec] at *
  · next h =>
    exact ⟨fun k => k.elim (only y) (fun ⟨no,_⟩ => (no ⟨_,h⟩).elim),
      fun e => .inl (by rw [e]; exact h)⟩
  · next h =>
    have no : ¬ ∃ z, LengthSpec (lengthSite i a z) := by
      rintro ⟨z,hz⟩
      rw [only z hz] at hz
      exact h hz
    exact ⟨fun k => k.elim (fun p => (no ⟨_,p⟩).elim) And.right,fun e => .inr ⟨no,e⟩⟩

abbrev Segments := Form × Option Extra × Form

def intensives (i : IntensiveInput) : List Segments :=
  if [Trigger.yan,.yanLuk].contains i.reduced.trigger &&
      i.reduced.form.getLast? == some (.p .a) then
    (extensions i).map fun a => (realize i a,a.map Augmented.followingCopy,i.reduced.base)
  else []

def Intense (i : IntensiveInput) (z : Segments) : Prop :=
  Intensive i.reduced.trigger ∧ (∃ p, i.reduced.form = p ++ [.p .a]) ∧
    ∃ a, Extension i a ∧ Realized i a z.1 ∧ z.2.1 = a.map Augmented.followingCopy ∧
      z.2.2 = i.reduced.base

-- connects: Panini.Certified.RepeatedBase | Panini.Certified.RootDoubling | intensive_iff | Each eligible k-marked extension vetoes lengthening of the same copy, including all three yaṅ-luk alternatives.
theorem intensive_iff (i : IntensiveInput) (z : Segments) :
    z ∈ intensives i ↔ Intense i z := by
  rcases z with ⟨c,e,b⟩
  have gate : ([Trigger.yan,.yanLuk].contains i.reduced.trigger &&
      i.reduced.form.getLast? == some (.p .a)) = true ↔
      Intensive i.reduced.trigger ∧ (∃ p, i.reduced.form = p ++ [.p .a]) := by
    simp [Intensive,List.getLast?_eq_some_iff]
  simp only [intensives,Intense,← and_assoc (a := Intensive _),← gate]
  split
  · next h =>
    simp only [h,true_and,List.mem_map,Prod.mk.injEq,extensions_iff,realized_iff]
    exact exists_congr fun a => and_congr_right fun _ =>
      and_congr eq_comm (and_congr eq_comm eq_comm)
  · next h => simp only [h,Bool.false_eq_true,false_and,List.not_mem_nil]

private def dance (t : Trigger) : IntensiveInput :=
  ⟨{trigger := t,root := "nṛt",form := [.p .n,.p .a],base := [.p .n,.p .«ṛ»,.p .t],out := []},
    .p .«ṛ»,[.p .t]⟩

private def variants (i : IntensiveInput) :=
  (intensives i).map fun z => (z.1,z.2.1)

example : variants (dance .yan) = [([.p .n,.p .a],some (.sounds [.p .r,.ii]))] ∧
    variants (dance .yanLuk) = [
      ([.p .n,.p .a],some (.sounds [.p .r])),
      ([.p .n,.p .a],some (.sounds [.p .r,.p .i])),
      ([.p .n,.p .a],some (.sounds [.p .r,.ii]))] ∧
    variants (dance .lit) = [] := by exact ⟨rfl,rfl,rfl⟩

private def draw : IntensiveInput :=
  ⟨{trigger := .yanLuk,root := "kṛ",form := [.p .c,.p .a],base := [.p .k,.p .a,.p .r],out := []},
    .p .«ṛ»,[]⟩

example : (variants draw).length = 3 ∧
    variants {draw with original := .rr} = [([.p .c,.aa],none)] := by exact ⟨rfl,rfl⟩

private def fall : IntensiveInput :=
  ⟨{trigger := .yan,root := "pat",form := [.p .p,.p .a],base := [.p .p,.p .a,.p .t],out := []},
    .p .a,[.p .t]⟩

private def restrain : IntensiveInput :=
  ⟨{trigger := .yan,root := "yam",form := [.p .y,.p .a],base := [.p .y,.p .a,.p .m],out := []},
    .p .a,[.p .m]⟩

example : variants fall = [([.p .p,.p .a],some (.sounds [.p .n,.ii]))] ∧
    variants restrain = [([.p .y,.p .a],some (.anusvara true))] ∧
    variants {restrain with original := .aa} = [([.p .y,.aa],none)] := by exact ⟨rfl,rfl,rfl⟩

/-! ## When the copy does not survive

Take the exceptional san group of 54–57, including both choices for
dambh and intransitive muc. This path enumerates just the group's
contributions. Silence elsewhere gives no output. Use the actual
earlier occurrence from the same doubling pass. A declined guṇa of
muc takes the surviving-copy route. For a realized edit, 58 removes
the entire copy and the end of the changed radical is available to
49. See Nyāsa at [54](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.54.htm)
and [58](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.58.htm),
and the intermediate is reading of `RepeatedBase`.

The supplied left and right parts surround the effective target vowel
of the radical at substitution. They may reflect independent earlier
changes, and exclude both the copy and the effective san itself. The
suffix is the analysed ārdhadhātuka san. Other changes at its boundary,
including any later devoicing and ṣatva, are outside this path.
-/

structure SanInput where
  source : CopyStem.Input
  root : Entry
  beforeVowel : Form
  afterVowel : Form
  right : Form := [.p .s,.p .a]
  ghu : Bool := false
  injury : Bool := false
  objects : List Nat := []

def event (i : SanInput) (b : CopyStem.Pair) (s : SanStep) : Desire :=
  ⟨i.root,b.why,i.right,i.ghu,i.injury,i.objects,s⟩

def steps : List SanStep :=
  [.vowel [.p .i,.p .s],.vowel [.ii],.vowel [.p .i],.guna [.p .o],.keepKit]

def available (i : SanInput) (b : CopyStem.Pair) :=
  steps.filter fun s =>
    let d := event i b s
    insertIs d || longOnly d || twoQuantities d || release d

def Available (i : SanInput) (b : CopyStem.Pair) (s : SanStep) :=
  let d := event i b s
  IsSpec d ∨ LongOnlySpec d ∨ TwoSpec d ∨ ReleaseSpec d

theorem available_iff (i : SanInput) (b : CopyStem.Pair) (s : SanStep) :
    s ∈ available i b ↔ Available i b s := by
  simp only [available,List.mem_filter,Bool.or_eq_true,exactIs.iff_spec,
    exactLongOnly.iff_spec,exactDambh.iff_spec,exactRelease.iff_spec,or_assoc]
  apply and_iff_right_of_imp
  intro h
  rcases h with a | a | a | a
  · rw [show s = .vowel [.p .i,.p .s] from a.2.2]
    decide
  · rw [show s = .vowel [.ii] from a.2.2]
    decide
  · rcases a.2.2 with e | e <;> simp only [event] at e <;> rw [e] <;> decide
  · rcases a.2.2.2 with e | e <;> simp only [event] at e <;> rw [e] <;> decide

def changed (i : SanInput) (s : SanStep) :=
  let vowel := match s with
    | .vowel xs | .guna xs => xs
    | .keepKit => [.p .u]
  i.beforeVowel ++ vowel ++ i.afterVowel

def loss (i : SanInput) (b : CopyStem.Pair) (s : SanStep) : Loss :=
  let afterCopy := changed i s ++ i.right
  ⟨event i b s,CopyStem.render b.raw.abhyaasa,afterCopy,afterCopy⟩

def contact (i : SanInput) (s : SanStep) (out : Form) : Junction :=
  {stem := changed i s,right := i.right,category := .ardhadhatuka,out := out}

def junction (i : SanInput) (s : SanStep) :=
  let t := (changed i s).dropLast ++ (.p .t :: i.right)
  if dental (contact i s t) then t else changed i s ++ i.right

def JunctionResult (i : SanInput) (s : SanStep) :=
  Prior (fun y => DentalSpec (contact i s y)) (keep (changed i s ++ i.right))

theorem junction_iff (i : SanInput) (s : SanStep) (w : Form) :
    JunctionResult i s w ↔ w = junction i s := by
  have only (y : Form) (h : DentalSpec (contact i s y)) :
      y = (changed i s).dropLast ++ (.p .t :: i.right) := by
    obtain ⟨_,_,_,xs,hx,hy⟩ := h
    simp only [contact] at hx hy
    simp [hx,hy]
  dsimp only [JunctionResult,Prior,keep,junction]
  split <;> simp only [exactDental.iff_spec] at *
  · next h => exact ⟨fun k => k.elim (only w) (fun ⟨no,_⟩ => (no ⟨_,h⟩).elim),
      fun e => .inl (by rw [e]; exact h)⟩
  · next h =>
    have no : ¬ ∃ y, DentalSpec (contact i s y) := by
      rintro ⟨y,hy⟩
      rw [only y hy] at hy
      exact h hy
    exact ⟨fun k => k.elim (fun p => (no ⟨_,p⟩).elim) And.right,fun e => .inr ⟨no,e⟩⟩

def retained (i : SanInput) : Input :=
  {source := i.source,key := "muc",effective := some (changed i .keepKit ++ i.right)}

def continueSan (i : SanInput) (p : CopyStem.Position) (b : CopyStem.Pair) (s : SanStep) :=
  if s == .keepKit then
    (CopyStem.transcribe b).flatMap fun z => finish (retained i) (p,b,z.1)
  else if removeCopy (loss i b s) then [junction i s] else []

def Continued (i : SanInput) (b : CopyStem.Pair) (s : SanStep) (out : Form) :=
  (s = .keepKit ∧ ∃ e raw x w, CopyStem.Written b e raw ∧
    Renewed (frame (retained i) b e) x ∧
    Both [] {frame (retained i) b e with form := x} (CopyStem.vowel b.raw.first.vowel) w ∧
    out = CopyStem.render b.raw.pre ++ w) ∨
  (LossSpec (loss i b s) ∧ JunctionResult i s out)

theorem continue_iff (i : SanInput) (p : CopyStem.Position) (b : CopyStem.Pair)
    (s : SanStep) (out : Form) :
    out ∈ continueSan i p b s ↔ Continued i b s out := by
  by_cases h : s = .keepKit
  · subst s
    have no : ¬ LossSpec (loss i b .keepKit) := fun t => t.2.1 rfl
    simp only [continueSan,beq_self_eq_true,↓reduceIte,List.mem_flatMap,
      Continued,no,false_and,or_false,true_and]
    constructor
    · rintro ⟨⟨e,raw⟩,he,hw⟩
      obtain ⟨w,hz,rfl⟩ := List.mem_map.mp hw
      exact ⟨e,raw,_,w,(CopyStem.transcribe_iff ..).mp he,
        (renew_iff ..).mpr rfl,(both_iff ..).mp hz,rfl⟩
    · rintro ⟨e,raw,x,w,he,hx,hw,rfl⟩
      rw [(renew_iff ..).mp hx] at hw
      exact ⟨(e,raw),(CopyStem.transcribe_iff ..).mpr he,
        List.mem_map.mpr ⟨w,(both_iff ..).mpr hw,rfl⟩⟩
  · simp only [continueSan,beq_iff_eq,h,↓reduceIte,Continued,false_and,false_or,junction_iff]
    split <;> simp_all only [exactCopyLoss.iff_spec,List.mem_singleton,List.not_mem_nil,
      true_and,false_and]

def desideratives (i : SanInput) :=
  (CopyStem.start i.source).flatMap fun z =>
    (available i z.2).flatMap fun s => continueSan i z.1 z.2 s

def Desiderative (i : SanInput) (out : Form) :=
  ∃ p b s, CopyStem.Issued i.source p b ∧ Available i b s ∧ Continued i b s out

-- connects: Panini.Whole.CopyStem | Panini.Certified.RepeatedBase | desire_iff | A realized san root edit consumes the actual selected copy and exposes the new final to dental substitution. Declined guṇa keeps the reduplicant.
theorem desire_iff (i : SanInput) (out : Form) :
    out ∈ desideratives i ↔ Desiderative i out := by
  simp only [desideratives,Desiderative,List.mem_flatMap,Prod.exists,CopyStem.start_iff,
    available_iff,continue_iff,exists_and_left]

private def measure : SanInput :=
  {source := ({inside := .san},.root 0 (.two [.m] .aa [.s] .a [])),root := .ma,
    beforeVowel := [.p .m],afterVowel := []}

private def free : SanInput :=
  {source := ({inside := .san},.root 0 (.two [.m] .u [.c,.s] .a [])),root := .muc,
    beforeVowel := [.p .m],afterVowel := [.p .c]}

example : desideratives measure = [[.p .m,.p .i,.p .t,.p .s,.p .a]] ∧
    desideratives {measure with right := [.p .i,.p .s,.p .a]} = [] ∧
    desideratives {measure with source := ({outside := .cang},measure.source.2)} = [] :=
  ⟨rfl,rfl,rfl⟩

example : desideratives free = [[.p .m,.p .o,.p .c,.p .s,.p .a],
      [.p .m,.p .u,.p .m,.p .u,.p .c,.p .s,.p .a]] ∧
    desideratives {free with objects := [1]} = [] := ⟨rfl,rfl⟩

example : desideratives
    {source := ({inside := .san},.root 0 (.two [] .aa [.p,.s] .a [])),
     root := .ap,beforeVowel := [],afterVowel := [.p .p]} = [[.ii,.p .p,.p .s,.p .a]] := rfl

/-! ## Glides before consonant deletion

The ordinary reduction can erase the very phoneme to be replaced.
Use the earlier span from the actual selection, at the second sound
of the dyut, svāpi and vyath copies. The complete new copy is spliced
into the doubled text, with the unaltered second occurrence still
visible. Stop before coalescence at 6.1.108 and later reduction.
See the Kāśikā and Nyāsa at
[67](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.67.htm)
and [68](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.68.htm).
-/

structure GlideInput where
  source : CopyStem.Input
  key : String
  intervening : List String := []

def glideSite (i : GlideInput) (b : CopyStem.Pair) (x g : Phone) (t y : Form) : Site :=
  {trigger := b.why,root := i.key,prior := [x],focus := g,rest := t,
    intervening := i.intervening,out := y}

def vocalize (i : GlideInput) (b : CopyStem.Pair) (xs : Form) :=
  match xs with
  | x :: g :: t =>
    [x :: .p .i :: t,x :: .p .u :: t].filter fun y =>
      let s := glideSite i b x g t y
      glide s || vyath s
  | _ => []

def Vocalized (i : GlideInput) (b : CopyStem.Pair) (xs y : Form) :=
  ∃ x g t, xs = x :: g :: t ∧
    (GlideSpec (glideSite i b x g t y) ∨ VyathSpec (glideSite i b x g t y))

theorem vocalize_iff (i : GlideInput) (b : CopyStem.Pair) (xs y : Form) :
    y ∈ vocalize i b xs ↔ Vocalized i b xs y := by
  match xs with
  | [] | [_] => simp [vocalize,Vocalized]
  | x :: g :: t =>
    simp only [vocalize,Vocalized,List.mem_filter,Bool.or_eq_true,exactGlide.iff_spec,
      exactVyath.iff_spec,List.cons.injEq,and_assoc,exists_and_left,exists_eq_left']
    apply and_iff_right_of_imp
    rintro (⟨_,⟨_,_,h⟩|⟨_,_,_,h⟩⟩|⟨_,_,_,h⟩) <;>
      simp [SiteResult,glideSite] at h <;> simp [h]

theorem selected_splice (i : CopyStem.Input) (p : CopyStem.Position) (b : CopyStem.Pair)
    (h : CopyStem.Issued i p b) (y : Form) :
    CopyStem.splice (CopyStem.render b.raw.text) p.single y =
      CopyStem.render b.raw.pre ++ y ++ CopyStem.render (b.raw.second.text ++ b.raw.post) := by
  obtain ⟨_,_,_,host,_,_,loc⟩ := h
  rw [CopyStem.position_iff] at loc
  subst p
  have interval : (CopyStem.position host b.raw).single =
      CopyStem.region (CopyStem.render b.raw.pre) (CopyStem.render b.raw.abhyaasa) := by
    simp [CopyStem.position,CopyStem.region,CopyStem.render]
  have parts : CopyStem.render b.raw.text =
      CopyStem.render b.raw.pre ++ CopyStem.render b.raw.abhyaasa ++
        CopyStem.render (b.raw.second.text ++ b.raw.post) := by
    simp [CopyStem.render,Batch.B123.Copies.text,Batch.B123.Copies.abhyasta,List.append_assoc]
  rw [parts,interval,CopyStem.splice_region]

def glides (i : GlideInput) :=
  (CopyStem.start i.source).flatMap fun z =>
    let d := z.2.raw
    (vocalize i z.2 (CopyStem.render d.abhyaasa)).map fun y =>
      CopyStem.splice (CopyStem.render d.text) z.1.single y

def GlideResult (i : GlideInput) (out : Form) :=
  ∃ p b y, CopyStem.Issued i.source p b ∧
    Vocalized i b (CopyStem.render b.raw.abhyaasa) y ∧
    out = CopyStem.render b.raw.pre ++ y ++ CopyStem.render (b.raw.second.text ++ b.raw.post)

-- connects: Panini.Whole.CopyStem | Panini.Certified.RepeatedBase | glides_iff | Before ordinary loss replace just the marked occurrence of the glide and recover the untouched right context from its span.
theorem glides_iff (i : GlideInput) (out : Form) :
    out ∈ glides i ↔ GlideResult i out := by
  rw [glides,List.mem_flatMap]
  constructor
  · rintro ⟨⟨p,b⟩,h,ho⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ho
    have sel := (CopyStem.start_iff ..).mp h
    exact ⟨p,b,y,sel,(vocalize_iff ..).mp hy,selected_splice _ _ _ sel _⟩
  · rintro ⟨p,b,y,h,hy,rfl⟩
    exact ⟨(p,b),(CopyStem.start_iff ..).mpr h,
      List.mem_map.mpr ⟨y,(vocalize_iff ..).mpr hy,selected_splice _ _ _ h _⟩⟩

example : glides {source := ({outside := .lit},.root 0 (.one ⟨[.d,.y],.u,[.t]⟩)),key := "dyut"} =
    [[.p .d,.p .i,.p .u,.p .t,.p .d,.p .y,.p .u,.p .t]] := rfl

private def shiver : GlideInput :=
  ⟨({outside := .lit},.root 0 (.one ⟨[.v,.y],.a,[.th]⟩)),"vyath",[]⟩

private def sleep : GlideInput :=
  ⟨({inside := .san},.root 0 (.two [.s,.v] .aa [.p,.s] .a [])),"svāpi",[]⟩

example : glides shiver =
    [[.p .v,.p .i,.p .a,.p .th,.p .v,.p .y,.p .a,.p .th]] ∧
    glides {shiver with source := ({inside := .yang},shiver.source.2)} = [] ∧
    glides sleep =
      [[.p .s,.p .u,.aa,.p .p,.p .s,.p .s,.p .v,.aa,.p .p,.p .s,.p .a]] ∧
    glides {sleep with intervening := ["ṇvul","kyac"]} = [] := ⟨rfl,rfl,rfl,rfl⟩

/-! ## The cited Vedic perfect

A separate reading for the one word sasūva. Take a liṭ analysis as
input, allowing either register. General 6.1.8 can leave a Vedic host
undoubled. Here the actual earlier occurrence must supply su by regular
shortening and consonant reduction before the nipātana can give sa with
vuk and the parasmaipada ending. The radical of the exceptional form
is read back from the second occurrence, which must cover the entire
root. The slot, radical, register
and entire result are checked together by 7.4.74 as in
[the Siddhāntakaumudī](https://sanskritvidya.com/panini/7/4/74).
No other words by analogy are inferred.
-/

structure PerfectInput where
  source : Batch.B123.Stage
  key : String
  nigama : Bool
  person : RootDoubling.Person
  number : RootDoubling.Number
  voice : RootDoubling.Voice

def perfectTrial (i : PerfectInput) (s : Batch.B123.Stage) : Reduplication.Doubling :=
  ⟨i.source,.other,.lit,.other,i.nigama,s⟩

def perfectCopies (i : PerfectInput) : List Batch.B123.Copies :=
  match i.source with
  | .root _ h =>
    let d := Batch.B123.double h
    if Reduplication.perform Reduplication.litSite (perfectTrial i (.copied d)) then [d] else []
  | _ => []

theorem perfectCopies_iff (i : PerfectInput) (d : Batch.B123.Copies) :
    d ∈ perfectCopies i ↔ Reduplication.Perfect (perfectTrial i (.copied d)) := by
  have only (z : Batch.B123.Copies) :
      Reduplication.Perfect (perfectTrial i (.copied z)) ↔
        ∃ n h, i.source = .root n h ∧ z = Batch.B123.double h := by
    simp only [Reduplication.Perfect,perfectTrial,Reduplication.Regular,Reduplication.Formed,Batch.B123.Stage.copied.injEq]
    constructor
    · rintro ⟨_,n,h,e,(⟨w,rfl,hc⟩ | ⟨_,other⟩)⟩
      · exact ⟨n,h,e,(CopyStem.target_unique ..).mp hc⟩
      · rw [e] at other
        contradiction
    · rintro ⟨n,h,e,rfl⟩
      exact ⟨.inl trivial,n,h,e,.inl ⟨_,rfl,(CopyStem.target_unique ..).mpr rfl⟩⟩
  cases e : i.source <;> simp [perfectCopies,e,only,Reduplication.exactLit.iff_spec,and_assoc,exists_and_left]

def cite (i : PerfectInput) (d : Batch.B123.Copies) (x out : Form) : RootDoubling.Perfect :=
  ⟨i.nigama,i.key,CopyStem.render d.second.text,.lit,i.person,i.number,i.voice,x,out⟩

def citation (i : PerfectInput) (d : Batch.B123.Copies) (e : CopyStem.Edit) : List Form :=
  let x := e.2.dropLast ++ [.p .a]
  let w := x ++ CopyStem.render d.second.text ++ [.p .v,.p .a]
  if e.2.getLast? == some (.p .u) && RootDoubling.birth (cite i d x w) then [w] else []

def Citation (i : PerfectInput) (d : Batch.B123.Copies) (e : CopyStem.Edit) (w : Form) :=
  ∃ xs, e.2 = xs ++ [.p .u] ∧ RootDoubling.Birth (cite i d (xs ++ [.p .a]) w)

theorem citation_iff (i : PerfectInput) (d : Batch.B123.Copies) (e : CopyStem.Edit) (w : Form) :
    w ∈ citation i d e ↔ Citation i d e w := by
  dsimp only [citation,Citation]
  split
  · next h =>
    rw [Bool.and_eq_true,beq_iff_eq,List.getLast?_eq_some_iff,RootDoubling.exactBirth.iff_spec] at h
    obtain ⟨⟨p,hp⟩,h⟩ := h
    simp only [hp,List.dropLast_concat] at h ⊢
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨p,rfl,h⟩
    · rintro ⟨s,_,hs⟩
      have uniq (z t : Form) (hz : RootDoubling.Birth (cite i d z t)) :
          t = [.p .s,.p .a,.p .s,.uu,.p .v,.p .a] := hz.2.2.2.2.2.2.2.2
      exact (uniq _ _ hs).trans (uniq _ _ h).symm
  · next h =>
    simp only [List.not_mem_nil,false_iff]
    rintro ⟨p,hp,hs⟩
    apply h
    have eq : w = (p ++ [.p .a]) ++ CopyStem.render d.second.text ++ [.p .v,.p .a] := by
      obtain ⟨_,_,rad,_,_,_,_,syll,result⟩ := hs
      simp only [cite] at rad syll result
      rw [result,syll,rad]
      rfl
    rw [eq] at hs
    rw [Bool.and_eq_true,beq_iff_eq,RootDoubling.exactBirth.iff_spec]
    simp only [hp,List.dropLast_concat]
    exact ⟨by simp,hs⟩

def entire (d : Batch.B123.Copies) := d.pre.isEmpty && d.post.isEmpty

def citedPerfect (i : PerfectInput) : List Form :=
  ((perfectCopies i).filter entire).flatMap fun d =>
    (CopyStem.transcribe ⟨.lit,d⟩).flatMap fun z => citation i d z.1

def CitedPerfect (i : PerfectInput) (w : Form) :=
  ∃ d e raw, Reduplication.Perfect (perfectTrial i (.copied d)) ∧
    d.pre = [] ∧ d.post = [] ∧ CopyStem.Written ⟨.lit,d⟩ e raw ∧ Citation i d e w

-- connects: Panini.Certified.Reduplication | Panini.Certified.RootDoubling | cited_iff | The Nigama form requires the reduced su furnished by the copied liṭ alternative. Its second occurrence supplies the radical before vuk.
theorem cited_iff (i : PerfectInput) (w : Form) : w ∈ citedPerfect i ↔ CitedPerfect i w := by
  simp only [citedPerfect,CitedPerfect,List.mem_flatMap,Prod.exists,perfectCopies_iff,
    List.mem_filter,entire,Bool.and_eq_true,List.isEmpty_iff,CopyStem.transcribe_iff,
    citation_iff,exists_and_left,and_assoc]

private def birth : PerfectInput :=
  ⟨.root 0 (.one ⟨[.s],.uu,[]⟩),"ṣūṅ",true,.third,.one,.parasmai⟩

example : Reduplication.perform Reduplication.litSite (perfectTrial birth birth.source) = true ∧
    citedPerfect birth = [[.p .s,.p .a,.p .s,.uu,.p .v,.p .a]] ∧
    citedPerfect {birth with nigama := false} = [] ∧
    citedPerfect {birth with voice := .atmane} = [] ∧
    citedPerfect {birth with source := .root 0 (.two [] .a [.s] .uu [])} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.DoubledBase
