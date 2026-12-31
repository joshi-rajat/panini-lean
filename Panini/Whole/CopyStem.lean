import Panini.Whole.Pass
import Panini.Certified.Reduplication
import Panini.Certified.RepeatedBase

/-!
# From an analysed root to the reduced first occurrence

An unaccented, non-Vedic **intermediate** operation. The caller supplies
the stage visible for copying, after relevant substitutions, augments,
deletions and any sthānivad treatment. San or yaṅ forms part of the host,
whereas liṭ (including eligible kvasu), ślu and caṅ are external. Only a
single triggering layer is in scope. Combined inner and external triggers
require scheduling outside this pass. The root need not be monosyllabic.

The Kāśikā on [6.1.1–11](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/)
supplies the regular first and second ekāc readings and designations.
We follow the ablative interpretation of [6.1.3](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.3.htm)
for indr-, protecting only n, and the internal suffix interpretation of
[6.1.9](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.9.htm)
for und-i-ṣ. Spans refer to the raw doubled text, before shortening.
The copy alone undergoes [7.4.59](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.59.htm)
and [7.4.60](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.60.htm)
with the overriding initial khay treatment and khar supplement for tuk
of [7.4.61](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.61.htm).

We assume the ordinary copy survives to this point. This does not decide
lexical substitutions, special third-ekāc proposals or copy loss, assign
the separate lexical abhyasta of 6.1.6 or Vedic lengths of 6.1.7, or
continue to palatalization, deaspiration, further grading or inflection.
The negative results concern this regular route only.
-/

namespace Panini.Whole.CopyStem

open Batch Certified Batch.B123 Certified.Reduplication
open Batch.B126 (Form)

structure Context where
  entry : LiEntry := .other
  inside : Inside := .other
  outside : Outside := .other

abbrev Input := Context × Stage

def Licensed (c : Context) : Prop :=
  (c.outside = .other ∧ (c.inside = .san ∨ c.inside = .yang)) ∨
  (c.inside = .other ∧
    ((c.outside = .lit ∨ (c.outside = .kvasu ∧ c.entry = .other)) ∨
      c.outside = .shlu ∨ c.outside = .cang))

def Domain (i : Input) := Licensed i.1 ∧ ∃ n h, i.2 = .root n h

def cause (c : Context) : RepeatedBase.Trigger :=
  match c.inside with
  | .san => .san
  | .yang => .yan
  | .other => match c.outside with
    | .lit | .kvasu => .lit
    | .shlu => .slu
    | .cang => .can
    | .other => .none

theorem cause_active {c : Context} (h : Licensed c) : RepeatedBase.InScope (cause c) := by
  rcases c with ⟨e,i,o⟩
  cases i <;> cases o <;> simp [Licensed,cause,RepeatedBase.InScope] at h ⊢

def launch (i : Input) (d : Copies) : Bool :=
  let q : Doubling := ⟨i.2,i.1.entry,i.1.outside,i.1.inside,false,.copied d⟩
  (i.1.outside == .other && perform sanYangSite q) ||
  (i.1.inside == .other &&
    (perform litSite q || perform shluSite q || perform cangSite q))

def Target (h : Host) (d : Copies) := FirstCopy ⟨h,d⟩ ∨ SecondCopy ⟨h,d⟩

theorem target_unique (h : Host) (d : Copies) : Target h d ↔ d = double h := by
  simp only [Target,← exactFirst.iff_spec,← exactSecond.iff_spec,licenseCopy,
    Bool.and_eq_true,beq_iff_eq]
  cases secondSite h <;> simp [eq_comm]

theorem launch_iff (c : Context) (n : Nat) (h : Host) (d : Copies) :
    launch (c,.root n h) d = true ↔ Licensed c ∧ Target h d := by
  simp only [launch,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    exactSanYang.iff_spec,exactLit.iff_spec,exactShlu.iff_spec,exactCang.iff_spec,
    Perfect,SanYang,Shlu,Cang,← or_and_right,← and_assoc]
  simp [Regular,Formed,Target,Licensed,or_assoc,and_assoc]

/-! Report which portion was selected, including whether a consonant
stayed behind. This is a property of the actual intervening cluster. -/

inductive Locus where
  | initial | second | afterProtected
  deriving DecidableEq, Repr

def locate : Host → Locus
  | .many [] _ m _ _ _ =>
    if skipRun ⟨m,(cut m).1,(cut m).2⟩ then .afterProtected else .second
  | _ => .initial

def AtSite (h : Host) (p : Locus) : Prop :=
  match h with
  | .many [] _ m _ _ _ =>
    ((∃ x xs, Omit m x xs) ∧ p = Locus.afterProtected) ∨
    ((¬ ∃ x xs, Omit m x xs) ∧ p = Locus.second)
  | _ => p = Locus.initial

theorem omission_iff (m : List C) :
    skipRun ⟨m,(cut m).1,(cut m).2⟩ = true ↔ ∃ x xs, Omit m x xs := by
  rw [exactCluster.iff_spec]
  constructor
  · rintro ⟨x,_,k⟩
    exact ⟨x,_,k⟩
  · intro k
    rcases (division_ok m (cut m).1 (cut m).2).mp rfl with ⟨_,_,n⟩ | yes
    · exact (n k).elim
    · exact yes

theorem locus_iff (h : Host) (p : Locus) : AtSite h p ↔ p = locate h := by
  cases h with
  | one _ => rfl
  | many start v m w t rest =>
    cases start with
    | cons _ _ => rfl
    | nil =>
      simp only [AtSite,locate,← omission_iff]
      cases skipRun ⟨m,(cut m).1,(cut m).2⟩ <;> simp

structure Position where
  locus : Locus
  single : Span
  joint : Span
  deriving DecidableEq, Repr

def position (h : Host) (d : Copies) : Position :=
  ⟨locate h,⟨d.pre.length,(d.pre ++ d.abhyaasa).length⟩,
    ⟨d.pre.length,(d.pre ++ d.abhyasta).length⟩⟩

def Located (h : Host) (p : Position) (d : Copies) :=
  AtSite h p.locus ∧ Abhyasa ⟨.chapter d,p.single⟩ ∧ Abhyasta ⟨.chapter d,p.joint⟩

theorem position_iff (h : Host) (p : Position) (d : Copies) :
    Located h p d ↔ p = position h d := by
  rcases p with ⟨l,a,b⟩
  simp only [Located,locus_iff,← exactAbhyasa.iff_spec,← exactAbhyasta.iff_spec,
    mark, Bool.false_eq_true, ↓reduceIte,beq_iff_eq,position,Position.mk.injEq]

structure Pair where
  why : RepeatedBase.Trigger
  raw : Copies
  deriving DecidableEq

def Issued (i : Input) (p : Position) (b : Pair) : Prop :=
  Licensed i.1 ∧ b.why = cause i.1 ∧ ∃ n h, i.2 = .root n h ∧
    Target h b.raw ∧ Located h p b.raw

def start (i : Input) : List (Position × Pair) :=
  match i.2 with
  | .root _ h =>
    let d := double h
    if launch i d then [(position h d,⟨cause i.1,d⟩)] else []
  | _ => []

theorem start_iff (i : Input) (p : Position) (b : Pair) :
    (p,b) ∈ start i ↔ Issued i p b := by
  rcases i with ⟨c,s⟩
  rcases b with ⟨tr,d⟩
  cases s with
  | nonverbal _ | copied _ => simp [start,Issued]
  | root n h =>
    have fire : launch (c,.root n h) (double h) = true ↔ Licensed c := by
      rw [launch_iff,target_unique,and_iff_left rfl]
    by_cases hc : Licensed c
    · simp [start,fire,Issued,hc,target_unique,position_iff,and_assoc]
      constructor
      · rintro ⟨rfl,rfl,rfl⟩
        exact ⟨rfl,rfl,rfl⟩
      · rintro ⟨rfl,rfl,rfl⟩
        exact ⟨rfl,rfl,rfl⟩
    · simp [start,fire,hc,Issued]

def select : Pass Input Position Pair where
  accepts := Domain
  allows := Issued
  run := start
  checked := start_iff
  progress := by
    rintro ⟨c,s⟩
    constructor
    · rintro ⟨hc,n,h,hs⟩
      exact ⟨position h (double h),⟨cause c,double h⟩,hc,rfl,n,h,hs,
        (target_unique _ _).mpr rfl,(position_iff _ _ _).mpr rfl⟩
    · rintro ⟨_,_,hc,_,n,h,hs,_⟩
      exact ⟨hc,n,h,hs⟩

/-! Transport the selected copy to the 7.4 inventory, preserving
one symbol per segment and all untouched lengths. -/

def consSound : C → Sound
  | .k => .k | .kh => .kh | .g => .g | .gh => .gh | .ng => .«ṅ»
  | .c => .c | .ch => .ch | .j => .j | .jh => .jh | .ny => .«ñ»
  | .tt => .«ṭ» | .tth => .«ṭh» | .dd => .«ḍ» | .ddh => .«ḍh» | .nn => .«ṇ»
  | .t => .t | .th => .th | .d => .d | .dh => .dh | .n => .n
  | .p => .p | .ph => .ph | .b => .b | .bh => .bh | .m => .m
  | .y => .y | .r => .r | .l => .l | .v => .v
  | .sh => .«ś» | .ss => .«ṣ» | .s => .s | .h => .h

def vowel : V → B126.Phone
  | .a => .p .a | .aa => .aa | .i => .p .i | .ii => .ii
  | .u => .p .u | .uu => .uu | .rv => .p .«ṛ» | .rrv => .rr
  | .lv => .p .«ḷ» | .e => .p .e | .ai => .p .ai | .o => .p .o | .au => .p .au

def transfer : Phone → B126.Phone
  | .con x => .p (consSound x)
  | .vow v => vowel v

def render (s : Text) : Form := s.map transfer

def shortVowel : V → B126.Phone
  | .a | .aa => .p .a
  | .i | .ii | .e | .ai => .p .i
  | .u | .uu | .o | .au => .p .u
  | .rv | .rrv => .p .«ṛ»
  | .lv => .p .«ḷ»

theorem short_iff (v : V) (x : B126.Phone) :
    RepeatedBase.ShortMate (vowel v) x ↔ x = shortVowel v := by
  cases v <;> simp [RepeatedBase.ShortMate,vowel,shortVowel]

def atVowel (b : Pair) (y : Form) : RepeatedBase.Site :=
  let a := b.raw.first
  {trigger := b.why, root := "", prior := render (consonants a.onset),
   focus := vowel a.vowel, rest := render (consonants a.coda), out := y}

theorem same_copy (b : Pair) (y : Form) :
    let q := atVowel b y
    q.prior ++ q.focus :: q.rest = render b.raw.abhyaasa := by
  simp [atVowel,render,Copies.abhyaasa,Block.text,transfer]

def brief (a : Block) : Form :=
  render (consonants a.onset) ++ shortVowel a.vowel :: render (consonants a.coda)

theorem has_nucleus (a : Block) : brief a ≠ [] := by simp [brief]

theorem short_spec (b : Pair) (y : Form) :
    RepeatedBase.ShortSpec (atVowel b y) ↔
    RepeatedBase.InScope b.why ∧ y = brief b.raw.first := by
  simp [RepeatedBase.ShortSpec,atVowel,short_iff,RepeatedBase.SiteResult,brief]

/-! The next classifier receives the shortened **first** occurrence,
not the original root or any of its excluded initial consonants.
The two rules are nonlexical, so no dictionary key is needed. -/

def copy (t : RepeatedBase.Trigger) (x y : Form) : RepeatedBase.Copy :=
  {trigger := t, root := "", form := x, out := y}

def normal : Form → Form
  | [] => []
  | x :: xs => x :: xs.filter B126.Phone.vowel

def special : Form → Form
  | _ :: y :: xs => y :: xs.filter B126.Phone.vowel
  | _ => []

def Reduced (t : RepeatedBase.Trigger) (x y : Form) :=
  RepeatedBase.SibilantSpec (copy t x y) ∨
    ((¬ ∃ z, RepeatedBase.SibilantSpec (copy t x z)) ∧
      RepeatedBase.OrdinarySpec (copy t x y))

theorem normal_iff (t : RepeatedBase.Trigger) (x y : Form)
    (active : RepeatedBase.InScope t) (live : x ≠ []) :
    RepeatedBase.OrdinarySpec (copy t x y) ↔ y = normal x := by
  rw [← RepeatedBase.exactFirst.iff_spec]
  cases x with
  | nil => contradiction
  | cons a xs =>
    cases t <;> simp [RepeatedBase.InScope] at active
    all_goals
      change (true && true && (y == normal (a :: xs))) = true ↔ _
      simp

theorem special_result (t : RepeatedBase.Trigger) (x y : Form)
    (ok : RepeatedBase.SibilantSpec (copy t x y)) : y = special x := by
  rw [← RepeatedBase.exactKhay.iff_spec] at ok
  match x with
  | [] | [_] => simp [RepeatedBase.afterSibilant,copy] at ok
  | _ :: _ :: _ =>
    simp [RepeatedBase.afterSibilant,copy] at ok
    exact ok.2.2

def prefer (t : RepeatedBase.Trigger) (x : Form) :=
  RepeatedBase.afterSibilant (copy t x (special x))

theorem prefer_iff (t : RepeatedBase.Trigger) (x : Form) :
    prefer t x = true ↔ ∃ y, RepeatedBase.SibilantSpec (copy t x y) := by
  rw [prefer,RepeatedBase.exactKhay.iff_spec]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨y,hy⟩
    rw [← special_result _ _ _ hy]
    exact hy

def reduce (t : RepeatedBase.Trigger) (x : Form) :=
  if prefer t x then special x else normal x

theorem reduce_iff (t : RepeatedBase.Trigger) (x y : Form)
    (active : RepeatedBase.InScope t) (live : x ≠ []) :
    Reduced t x y ↔ y = reduce t x := by
  rw [Reduced,← prefer_iff,normal_iff _ _ _ active live,reduce]
  split
  · next h =>
    simp only [h,not_true_eq_false,false_and,or_false]
    constructor
    · exact special_result _ _ _
    · rintro rfl
      exact (RepeatedBase.exactKhay.iff_spec _).mp h
  · next h =>
    have no := mt (prefer_iff t x).mpr h
    have hy : ¬ RepeatedBase.SibilantSpec (copy t x y) := fun p => no ⟨y,p⟩
    simp [h,hy]

/-! Two finite passes. The second records both the shortened copy
before consonant loss and the smaller copy actually inserted. -/

abbrev Edit := Form × Form

def Written (b : Pair) (e : Edit) (out : Form) :=
  RepeatedBase.ShortSpec (atVowel b e.1) ∧
  Reduced b.why e.1 e.2 ∧
  out = render b.raw.pre ++ e.2 ++ render (b.raw.second.text ++ b.raw.post)

def write (b : Pair) : Edit × Form :=
  let x := brief b.raw.first
  let y := reduce b.why x
  ((x,y),render b.raw.pre ++ y ++ render (b.raw.second.text ++ b.raw.post))

def transcribe (b : Pair) : List (Edit × Form) :=
  if RepeatedBase.shorten (atVowel b (brief b.raw.first)) then [write b] else []

theorem ready_iff (b : Pair) :
    RepeatedBase.shorten (atVowel b (brief b.raw.first)) = true ↔
      RepeatedBase.InScope b.why := by
  rw [RepeatedBase.exactShort.iff_spec,short_spec,and_iff_left rfl]

theorem transcribe_iff (b : Pair) (e : Edit) (out : Form) :
    (e,out) ∈ transcribe b ↔ Written b e out := by
  rcases e with ⟨x,y⟩
  simp only [Written,short_spec,transcribe]
  by_cases active : RepeatedBase.InScope b.why
  · rw [if_pos ((ready_iff b).mpr active)]
    simp only [write,List.mem_singleton,Prod.mk.injEq,active,true_and]
    constructor
    · rintro ⟨⟨rfl,rfl⟩,rfl⟩
      exact ⟨rfl,(reduce_iff _ _ _ active (has_nucleus _)).mpr rfl,rfl⟩
    · rintro ⟨rfl,hy,rfl⟩
      rw [(reduce_iff _ _ _ active (has_nucleus _)).mp hy]
      exact ⟨⟨rfl,rfl⟩,rfl⟩
  · rw [if_neg (mt (ready_iff b).mp active)]
    simp [active]

def finish : Pass Pair Edit Form where
  accepts b := RepeatedBase.InScope b.why
  allows := Written
  run := transcribe
  checked := transcribe_iff
  progress := by
    intro b
    constructor
    · intro active
      refine ⟨(write b).1,(write b).2,(transcribe_iff _ _ _).mp ?_⟩
      rw [transcribe,if_pos ((ready_iff b).mpr active)]
      exact List.mem_singleton.mpr rfl
    · rintro ⟨_,_,hs,_⟩
      exact ((short_spec _ _).mp hs).1

theorem feeds : select.Feeds finish := by
  intro i p b issued
  change RepeatedBase.InScope b.why
  rw [issued.2.1]
  exact cause_active issued.1

abbrev Trace := Position × Pair × Edit

def pipeline : Pass Input Trace Form := select.chain finish feeds

def Derivation (i : Input) (t : Trace) (out : Form) :=
  Issued i t.1 t.2.1 ∧ Written t.2.1 t.2.2 out

-- connects: Panini.Certified.Reduplication | Panini.Certified.RepeatedBase | sound_complete | Select the ekāc under the actual trigger and cluster exclusion, mark the first and collective spans, then shorten and reduce only that first occurrence with khay priority.
theorem sound_complete (i : Input) (t : Trace) (out : Form) :
    (t,out) ∈ pipeline.run i ↔ Derivation i t out := pipeline.checked i t out

theorem forms_iff (i : Input) (out : Form) :
    out ∈ pipeline.outputs i ↔ ∃ p b e, Issued i p b ∧ Written b e out := by
  rw [pipeline.realizes]
  constructor
  · rintro ⟨⟨p,b,e⟩,h⟩
    exact ⟨p,b,e,h⟩
  · rintro ⟨p,b,e,h⟩
    exact ⟨⟨p,b,e⟩,h⟩

def witness (c : Context) (h : Host) : Trace × Form :=
  let b := Pair.mk (cause c) (double h)
  ((position h b.raw,b,(write b).1),(write b).2)

/-- Exact cardinality, with the actual successful history and word. -/
theorem progress (c : Context) (n : Nat) (h : Host) (ok : Licensed c) :
    pipeline.run (c,.root n h) = [witness c h] := by
  have launchable := (launch_iff c n h (double h)).mpr ⟨ok,(target_unique _ _).mpr rfl⟩
  have writable := (ready_iff ⟨cause c,double h⟩).mpr (cause_active ok)
  simp [pipeline,Pass.chain,select,finish,start,launchable,transcribe,writable,witness]

theorem rejects (i : Input) : pipeline.run i = [] ↔ ¬ Domain i := by
  change pipeline.run i = [] ↔ ¬ pipeline.accepts i
  rw [pipeline.productive]
  cases pipeline.run i <;> simp

/-- Each call is two acyclic passes. Host and phone operations only
inspect constructors and traverse finite lists. No search fuel. -/
theorem bound (i : Input) : (pipeline.run i).length ≤ 1 := by
  by_cases ok : Domain i
  · rcases i with ⟨c,s⟩
    obtain ⟨hc,n,h,hs⟩ := ok
    change s = .root n h at hs
    rw [hs,progress c n h hc]
    simp
  · rw [(rejects i).mpr ok]
    simp

/-! Replay the edit on the actual raw text rather than a record of
equal substrings. Erasing precisely that same interval recovers the
input, even if material precedes the copy or follows the pair. -/

def region (l m : Form) : Span := ⟨l.length,(l ++ m).length⟩

def readSpan (w : Form) (s : Span) := (w.drop s.first).take (s.stop - s.first)
def splice (w : Form) (s : Span) (y : Form) := w.take s.first ++ y ++ w.drop s.stop

theorem read_region (l m r : Form) : readSpan (l ++ m ++ r) (region l m) = m := by
  simp [readSpan,region,List.append_assoc,Nat.add_sub_cancel_left]

theorem splice_region (l m r y : Form) :
    splice (l ++ m ++ r) (region l m) y = l ++ y ++ r := by
  simp only [splice,region,List.drop_left]
  simp [List.append_assoc]

-- connects: Panini.Certified.Reduplication | Panini.Certified.RepeatedBase | replay | Both raw intervals read back their designated material. Replacing the first by the licensed reduced copy gives the result, and deleting it exactly recovers the input.
theorem replay (i : Input) (p : Position) (b : Pair) (e : Edit) (out : Form)
    (ok : ((p,b,e),out) ∈ pipeline.run i) :
    let w := render b.raw.text
    readSpan w p.single = render b.raw.abhyaasa ∧
    readSpan w p.joint = render b.raw.abhyasta ∧
    splice w p.single e.2 = out ∧ splice w p.single [] = render i.2.text := by
  have evidence : Issued i p b ∧ Written b e out := (sound_complete _ _ _).mp ok
  obtain ⟨⟨_,_,n,h,stage,target,place⟩,_,_,written⟩ := evidence
  rw [position_iff] at place
  subst p
  have single : (position h b.raw).single =
      region (render b.raw.pre) (render b.raw.abhyaasa) := by
    simp [position,region,render]
  have joint : (position h b.raw).joint =
      region (render b.raw.pre) (render b.raw.abhyasta) := by
    simp [position,region,render]
  have firstSplit : render b.raw.text = render b.raw.pre ++ render b.raw.abhyaasa ++
      render (b.raw.second.text ++ b.raw.post) := by
    simp [render,Copies.text,Copies.abhyasta,List.append_assoc]
  have bothSplit : render b.raw.text = render b.raw.pre ++ render b.raw.abhyasta ++
      render b.raw.post := by simp [render,Copies.text]
  refine ⟨?_,?_,?_,?_⟩
  · rw [firstSplit,single,read_region]
  · rw [bothSplit,joint,read_region]
  · rw [firstSplit,single,splice_region,written]
  · rw [firstSplit,single,splice_region,List.append_nil,stage,(target_unique _ _).mp target]
    have preserved := congrArg render (choose_reassembles h)
    simpa [render,Stage.text,double,List.append_assoc] using preserved

/-! Worked hosts and near misses, at the end of the specified stage. -/

private def und : Host := .two [] .u [.n,.d] .i [.ss]
private def desire : Context := {inside := .san}
private def ask (h : Host) : Input := (desire,.root 0 h)

theorem und_site :
    ((pipeline.run (ask und)).map (fun z => z.1.1)) =
      [⟨.afterProtected,⟨2,5⟩,⟨2,8⟩⟩] ∧
    pipeline.outputs (ask und) =
      [[.p .u,.p .n,.p .d,.p .i,.p .d,.p .i,.p .«ṣ»]] ∧
    [.p .u,.p .n,.p .i,.p .n,.p .d,.p .i,.p .«ṣ»] ∉
      pipeline.outputs (ask und) := by decide

/-- The protected n of und contrasts with a singleton n. In uch
after tuk the t is included in the raw copy, then displaced by ch. -/
theorem cluster_controls :
    pipeline.outputs (ask (.two [] .a [.n] .i [.ss])) =
      [[.p .a,.p .n,.p .i,.p .n,.p .i,.p .«ṣ»]] ∧
    pipeline.outputs (ask (.two [] .u [.t,.ch] .i [.ss])) =
      [[.p .u,.p .ch,.p .i,.p .t,.p .ch,.p .i,.p .«ṣ»]] ∧
    [.p .u,.p .t,.p .i,.p .t,.p .ch,.p .i,.p .«ṣ»] ∉
      pipeline.outputs (ask (.two [] .u [.t,.ch] .i [.ss])) := by decide

/-- In the perfect of ḍhauk the original au is preserved. The
copy is still aspirated here. A mere missing suffix is not ślu. -/
theorem trigger_controls :
    let hu := Host.one ⟨[.h],.u,[]⟩
    pipeline.outputs ({outside := .lit},.root 0 (.one ⟨[.ddh],.au,[.k]⟩)) =
      [[.p .«ḍh»,.p .u,.p .«ḍh»,.p .au,.p .k]] ∧
    pipeline.outputs ({outside := .shlu},.root 0 hu) =
      [[.p .h,.p .u,.p .h,.p .u]] ∧
    pipeline.run ({},.root 0 hu) = [] ∧
    pipeline.run (desire,.copied (double und)) = [] ∧
    pipeline.run (desire,.nonverbal und.text) = [] ∧
    pipeline.run ({desire with outside := .lit},.root 0 und) = [] ∧
    pipeline.run ({outside := .kvasu,entry := .sah},.root 0 (.one sah)) = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.CopyStem
