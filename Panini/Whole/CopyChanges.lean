import Panini.Whole.CopyStem
import Panini.Certified.RootDoubling

/-!
# The intensive of k-initial roots, through the changes to the copy

This pass starts at an analysed, surviving yaṅ, in the regular **copied**
branch of 6.1.9. The y and a belong to the host. On the three ku entries
the visible root is already kū (the stage after 7.4.25). For the open
classes we accept an effective k-i/u plus one or more consonants, or k-ṛ
plus a single consonant. Lexical existence is assumed
for these regular inputs. In the latter class kṛṣ denotes the plough
entry. No competing lexical change, yaṅ-luk, earlier optional Vedic
noncopy, named Vedic form, accent, further root treatment or inflection
is generated. The output still contains ya. The register theorem below
checks the copied branch itself against 6.1.9 in either register.

* [Kāśikā and Nyāsa on 7.4.63](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.63.htm)
  distinguish kavate from kauti and kuvate, with 7.4.25 on the root and
  7.4.82 on the copy. The ordinary change is
  [7.4.62](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.62.htm).
* [7.4.64](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.64.htm)
  contrasts Vedic and ordinary kṛṣ. Follow the Nyāsa's explicit rī here
  (the displayed Kāśikā example on that page has short i).
* [Nyāsa on 7.4.66](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.66.htm)
  gives a with r and renewed consonant loss before the augment.
  [7.4.90](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.90.htm)
  uses the short penultimate ṛ reading, omitting the cluster extension.
  The augment's marker matters to [7.4.83](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.83.htm).
  [7.4.82](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.82.htm)
  sees only a surviving ik.
-/

namespace Panini.Whole.CopyChanges

open Batch.B123 (C V Host Stage consonants)
open Batch.B126 (Phone Form)
open Certified.Reduplication (Inside)
open Certified.RepeatedBase

inductive Reading where
  | kavate | kauti | kuvate

inductive Entry where
  | ku (reading : Reading)
  | closedI (last : C) (more : List C)
  | closedU (last : C) (more : List C)
  | liquid (last : C)

def Entry.key : Entry → String
  | .ku .kavate => "kavate"
  | .ku .kauti => "kauti"
  | .ku .kuvate => "kuvate"
  | .liquid .ss => "kṛṣ"
  | _ => "other"

def Entry.nucleus : Entry → V
  | .ku _ => .uu
  | .closedI .. => .i
  | .closedU .. => .u
  | .liquid _ => .rv

def Entry.coda : Entry → List C
  | .ku _ => []
  | .closedI x xs | .closedU x xs => x :: xs
  | .liquid con => [con]

def Entry.host (e : Entry) : Host := .two [.k] e.nucleus (e.coda ++ [.y]) .a []

def phones (cs : List C) := CopyStem.render (consonants cs)
def Entry.base (e : Entry) : Form := .p .k :: CopyStem.vowel e.nucleus :: phones e.coda
def Entry.brief (e : Entry) := CopyStem.shortVowel e.nucleus

theorem host_split (e : Entry) :
    CopyStem.render e.host.text = e.base ++ [.p .y,.p .a] := by
  simp [Entry.host,Host.two,Host.text,Entry.base,phones,
    CopyStem.render,consonants,CopyStem.transfer,CopyStem.consSound,
    Batch.B123.trailing]
  rfl

structure Input where
  entry : Entry
  vedic : Bool
  inside : Inside
  stage : Stage

def source (i : Input) : CopyStem.Input := ({inside := i.inside},i.stage)

def Domain (i : Input) : Prop :=
  i.inside = .yang ∧ ∃ n, i.stage = .root n i.entry.host

def ready (i : Input) : Bool :=
  i.inside == .yang && match i.stage with
    | .root _ h => h == i.entry.host
    | _ => false

theorem ready_iff (i : Input) : ready i = true ↔ Domain i := by
  rcases i with ⟨e,b,k,s⟩
  cases s <;> simp [ready,Domain]

abbrev History := CopyStem.Trace × Form

def intensive : CopyStem.Context := {inside := .yang}
def earlier (e : Entry) : History := CopyStem.witness intensive e.host
def reduced (h : History) : Form := h.1.2.2.2

theorem first_run (i : Input) (ok : Domain i) :
    CopyStem.pipeline.run (source i) = [earlier i.entry] := by
  obtain ⟨hi,n,hs⟩ := ok
  unfold source
  rw [hi,hs]
  exact CopyStem.progress intensive n i.entry.host (Or.inl ⟨rfl,Or.inr rfl⟩)

private theorem c_sound (con : C) :
    (Phone.p (CopyStem.consSound con)).vowel = false ∧
      (Phone.p (CopyStem.consSound con)).hal = true := by
  cases con <;> decide

private theorem no_nucleus (cs : List C) : (phones cs).filter Phone.vowel = [] := by
  induction cs with
  | nil => rfl
  | cons con cs ih =>
    change (Phone.p (CopyStem.consSound con) :: phones cs).filter Phone.vowel = []
    simp [List.filter_cons,(c_sound con).1,ih]

/-- Includes y in the first ekāc. Even an arbitrarily long root coda
is discarded from the copy, leaving the one short nucleus. -/
theorem exposed (e : Entry) : reduced (earlier e) = [.p .k,e.brief] := by
  let cs := phones (e.coda ++ [.y])
  change CopyStem.reduce .yan (.p .k :: e.brief :: cs) = _
  have pref : CopyStem.prefer .yan (.p .k :: e.brief :: cs) = false := by
    cases e <;> rfl
  have vowel : e.brief.vowel = true := by cases e <;> rfl
  have tail : cs.filter Phone.vowel = [] := no_nucleus _
  simp [CopyStem.reduce,pref,CopyStem.normal,List.filter_cons,vowel,tail]

theorem old_word (e : Entry) :
    (earlier e).2 = reduced (earlier e) ++ CopyStem.render e.host.text := by
  let x := Batch.B123.Block.mk [.k] e.nucleus (e.coda ++ [.y])
  change [] ++ reduced (earlier e) ++ CopyStem.render (x.text ++ [.vow .a]) = _
  simp [x,Batch.B123.Block.text,Entry.host,Host.two,Host.text,Batch.B123.trailing]
  rfl

/-! A prohibition is a positive verdict for the unchanged initial.
The absence test quantifies over every possible proposed replacement. -/

def atHead (i : Input) (v p : Phone) : Site :=
  {trigger := .yan, root := i.entry.key, focus := .p .k, rest := [v],
   vedic := i.vedic, out := [p,v]}

def Protect (i : Input) (v p : Phone) :=
  KavSpec (atHead i v p) ∨ PloughSpec (atHead i v p)

def Initial (i : Input) (v p : Phone) :=
  Protect i v p ∨ ((¬∃ z, Protect i v z) ∧ PalatalSpec (atHead i v p))

def veto (i : Input) (v : Phone) :=
  kavate (atHead i v (.p .k)) || plough (atHead i v (.p .k))

def onset (i : Input) (v : Phone) : Phone := if veto i v then .p .k else .p .c

theorem protects (i : Input) (v p : Phone) :
    Protect i v p ↔ veto i v = true ∧ p = .p .k := by
  rw [veto,Bool.or_eq_true,exactKavate.iff_spec,exactPlough.iff_spec]
  simp [Protect,KavSpec,PloughSpec,SiteResult,atHead,or_and_right,and_assoc]

theorem onset_iff (i : Input) (v p : Phone) : Initial i v p ↔ p = onset i v := by
  have ordinaryPal : PalatalSpec (atHead i v p) ↔ p = .p .c := by
    constructor
    · rintro ⟨_,x,hx,ho⟩
      simp [PalatalMate,atHead] at hx
      simpa [SiteResult,atHead,hx] using ho
    · rintro rfl
      apply (exactPalatal.iff_spec _).mp
      change (true && ([Phone.p .c,v] == [.p .c,v])) = true
      simp
  cases h : veto i v <;> simp [Initial,protects,ordinaryPal,onset,h]

/-! The second choice is about the **surviving vowel of this copy**.
Keep the root separately for the penult check. In the liquid branch
r from the replacement and r from the augment have distinct histories. -/

def query (e : Entry) (s y : Form) : Copy :=
  {trigger := .yan,root := e.key,form := s,base := e.base,out := y}

def site (e : Entry) (s : Form) (a : Augmented) : Certified.RootDoubling.Liquid :=
  ⟨⟨.yan,e.key,s,e.base,CopyStem.vowel e.nucleus,a⟩,phones e.coda⟩

def soundRi : Form := [.p .r,.ii]

def augment (e : Entry) (s : Form) : Augmented := ⟨s,.sounds soundRi,.k,e.base⟩

def lengthAt (e : Entry) (p : Phone) (a : Augmented) (out : Form) : LengthSite :=
  ⟨{trigger := .yan,root := e.key,prior := [p],focus := .p .a,out := out},[[a.marker]]⟩

def after (a : Augmented) : Form :=
  match a.followingCopy with
  | .sounds xs => xs
  | .anusvara _ => []

def WithRi (e : Entry) (p : Phone) (s out : Form) : Prop :=
  ∃ a, Certified.RootDoubling.Penultimate (site e s a) ∧
    Attached (site e s a).site e.base (.sounds soundRi) ∧
    (¬ ∃ z, LengthSpec (lengthAt e p a z)) ∧
    out = a.copy ++ after a

def Vowel (e : Entry) (p v : Phone) (out : Form) : Prop :=
  ((¬ ∃ z, LiquidSpec (query e [p,v] z)) ∧ GradeSpec (query e [p,v] out)) ∨
    ∃ ar s, LiquidSpec (query e [p,v] ar) ∧ OrdinarySpec (query e ar s) ∧
      WithRi e p s out

def close (e : Entry) (p v : Phone) : Form :=
  let ar : Form := [p,.p .a,.p .r]
  if liquid (query e [p,v] ar) then
    let a := augment e (CopyStem.normal ar)
    let stem := if intensiveLong (lengthAt e p a [p,.aa]) then [p,.aa] else a.copy
    stem ++ after a
  else if v == .p .i then [p,.p .e] else [p,.p .o]

private theorem end_iff (e : Entry) (p v x : Phone) (ys out : Form) :
    FinalEdit (query e [p,v] out) x ys ↔ v = x ∧ out = p :: ys := by
  change (∃ xs : Form, [p,v] = xs ++ [x] ∧ out = xs ++ ys) ↔ _
  constructor
  · rintro ⟨xs,h,ho⟩
    have last := congrArg List.getLast? h
    simp at last
    subst x
    have eq : [p] = xs := List.append_cancel_right
      (show [p] ++ [v] = xs ++ [v] from h)
    exact ⟨rfl,by rw [ho,← eq]; rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨[p],rfl,rfl⟩

private theorem ar_iff (e : Entry) (p v : Phone) (z : Form) :
    LiquidSpec (query e [p,v] z) ↔
    (v = .p .«ṛ» ∨ v = .rr) ∧ z = [p,.p .a,.p .r] := by
  have active : InScope (query e [p,v] z).trigger := ⟨by exact nofun,by exact nofun⟩
  simp only [LiquidSpec,active,true_and,end_iff,or_and_right]

private theorem ik_iff (e : Entry) (p v : Phone) (out : Form)
    (hv : v = .p .i ∨ v = .p .u) :
    GradeSpec (query e [p,v] out) ↔ out = if v == .p .i then [p,.p .e] else [p,.p .o] := by
  constructor
  · rintro ⟨_,x,ys,gu,edit⟩
    obtain ⟨rfl,rfl⟩ := (end_iff _ _ _ _ _ _).mp edit
    rcases hv with rfl | rfl <;> simp [Guna,Phone.radical] at gu <;> rw [gu] <;> rfl
  · rintro rfl
    apply (exactGrade.iff_spec _).mp
    rcases hv with rfl | rfl
    · change [([p,.p .e] : Form)].contains [p,.p .e] = true
      simp
    · change [([p,.p .o] : Form)].contains [p,.p .o] = true
      simp

private theorem no_length (e : Entry) (p : Phone) (s : Form) :
    ¬∃ z, LengthSpec (lengthAt e p (augment e s) z) := by
  rintro ⟨z,_,hk,_⟩
  exact hk [.k] (by simp [lengthAt,augment]) (by simp)

private theorem ri_iff (con : C) (p : Phone) (s out : Form) :
    WithRi (.liquid con) p s out ↔ out = s ++ soundRi := by
  constructor
  · rintro ⟨a,_,⟨hc,_,he,_⟩,_,ho⟩
    change a.copy = s at hc
    change a.followingCopy = .sounds soundRi at he
    rw [ho,hc,after,he]
  · intro ho
    let e := Entry.liquid con
    let a := augment e s
    have license : Certified.RootDoubling.longRi (site e s a) = true := by
      change ((true && (true && true && ((Phone.p (CopyStem.consSound con)).hal && true))) &&
        ([a].contains a)) = true
      simp [(c_sound con).2]
    have h := (Certified.RootDoubling.exactLongRi.iff_spec _).mp license
    exact ⟨a,h.2.1,h.2.2,no_length e p s,ho⟩

theorem close_iff (e : Entry) (p : Phone) (out : Form) :
    Vowel e p e.brief out ↔ out = close e p e.brief := by
  have dropR (s : Form) :
      OrdinarySpec (query e [p,.p .a,.p .r] s) ↔ s = [p,.p .a] := by
    rw [← exactFirst.iff_spec]
    change (true && true && (s == [p,.p .a])) = true ↔ _
    simp
  have ik (h : e.brief = .p .i ∨ e.brief = .p .u) :
      Vowel e p e.brief out ↔ out = close e p e.brief := by
    have no (z : Form) : ¬LiquidSpec (query e [p,e.brief] z) := by
      rw [ar_iff]
      rcases h with h | h <;> simp [h]
    simp only [Vowel,close,exactLiquid.iff_spec,no,ik_iff _ _ _ _ h]
    simp
  cases e with
  | ku _ | closedU _ _ => exact ik (Or.inr rfl)
  | closedI _ _ => exact ik (Or.inl rfl)
  | liquid con =>
    have vetoLength : intensiveLong
        (lengthAt (.liquid con) p (augment (.liquid con) [p,.p .a]) [p,.aa]) ≠ true :=
      fun h => no_length _ _ _ ⟨_,(exactLength.iff_spec _).mp h⟩
    change Vowel (.liquid con) p (.p .«ṛ») out ↔ out = close (.liquid con) p (.p .«ṛ»)
    simp only [Vowel,close,exactLiquid.iff_spec,ar_iff,eq_self,true_or,true_and,
      ↓reduceIte]
    simp only [exists_eq_left, exists_and_left, exists_eq_left',dropR,exists_eq, not_true_eq_false,false_and,false_or]
    have normal : CopyStem.normal [p,.p .a,.p .r] = [p,.p .a] := rfl
    simp only [normal,if_neg vetoLength,ri_iff]
    rfl

/-! Use the actual reduced copy from the previous history. The two
phone pattern below is total on every accepted history by exposed. -/

def Edited (i : Input) (s y : Form) :=
  ∃ v p, s = [.p .k,v] ∧ Initial i v p ∧ Vowel i.entry p v y

def edit (i : Input) : Form → Form
  | [.p .k,v] => close i.entry (onset i v) v
  | s => s

theorem edit_iff (i : Input) (y : Form) :
    Edited i (reduced (earlier i.entry)) y ↔ y = edit i (reduced (earlier i.entry)) := by
  rw [exposed]
  simp only [Edited,edit,List.cons.injEq,and_true,true_and,exists_and_left,onset_iff]
  constructor
  · rintro ⟨v,rfl,p,rfl,h⟩
    exact (close_iff _ _ _).mp h
  · rintro rfl
    exact ⟨_,rfl,_,rfl,(close_iff _ _ _).mpr rfl⟩

def Derivation (i : Input) (h : History) (word : Form) :=
  Domain i ∧ CopyStem.Derivation (source i) h.1 h.2 ∧
    ∃ y, Edited i (reduced h) y ∧ word = y ++ CopyStem.render i.stage.text

def replace (i : Input) (h : History) : Form :=
  edit i (reduced h) ++ h.2.drop (reduced h).length

def run (i : Input) : List (History × Form) :=
  if ready i then (CopyStem.pipeline.run (source i)).map (fun h => (h,replace i h)) else []

def witness (i : Input) := (earlier i.entry,replace i (earlier i.entry))

theorem progress (i : Input) (ok : Domain i) : run i = [witness i] := by
  rw [run,if_pos ((ready_iff _).mpr ok),first_run i ok]
  rfl

theorem rejects (i : Input) (bad : ¬Domain i) : run i = [] := by
  rw [run,if_neg (mt (ready_iff _).mp bad)]

/-- Although the previous run reduced the copy, the entire remaining
host is recoverable from that very word at the new boundary. -/
theorem replace_iff (i : Input) (ok : Domain i) (word : Form) :
    word = replace i (earlier i.entry) ↔
      ∃ y, Edited i (reduced (earlier i.entry)) y ∧
        word = y ++ CopyStem.render i.stage.text := by
  obtain ⟨_,n,hs⟩ := ok
  simp only [replace,old_word,List.drop_left,edit_iff,exists_eq_left,hs,Stage.text]

-- connects: Panini.Whole.CopyStem | Panini.Certified.RepeatedBase | sound_complete | On the actual reduced copy resolve the competing k and c readings before editing its single surviving vowel and rejoining the untouched host.
theorem sound_complete (i : Input) (h : History) (word : Form) :
    (h,word) ∈ run i ↔ Derivation i h word := by
  by_cases ok : Domain i
  · rw [progress i ok,Derivation,← CopyStem.sound_complete,first_run i ok]
    simp only [List.mem_singleton,witness,Prod.mk.injEq,ok,true_and,Prod.eta]
    exact and_congr_right fun e => by rw [e,replace_iff _ ok]
  · simp [rejects i ok,Derivation,ok]

def pipeline : Pass Input History Form where
  accepts := Domain
  allows := Derivation
  run := run
  checked := sound_complete
  progress := by
    intro i
    constructor
    · intro ok
      exact ⟨_,_,(sound_complete _ _ _).mp
        (by rw [progress i ok]; exact List.mem_singleton.mpr (Prod.eta (witness i)))⟩
    · rintro ⟨_,_,ok,_⟩
      exact ok

/-- Project away the history without losing the actual intermediate copy. -/
theorem outputs_iff (i : Input) (word : Form) :
    word ∈ pipeline.outputs i ↔ Domain i ∧
      ∃ t raw y, CopyStem.Derivation (source i) t raw ∧
        Edited i t.2.2.2 y ∧ word = y ++ CopyStem.render i.stage.text := by
  rw [pipeline.realizes]
  constructor
  · rintro ⟨⟨t,raw⟩,ok,d,y,h,w⟩
    exact ⟨ok,t,raw,y,d,h,w⟩
  · rintro ⟨ok,t,raw,y,d,h,w⟩
    exact ⟨⟨t,raw⟩,ok,d,y,h,w⟩

/-- Acyclic composition. The copy pipeline traverses finite lists,
then a fixed sequence of local decisions and a single splice follows. -/
theorem bound (i : Input) : (run i).length ≤ 1 := by
  by_cases ok : Domain i
  · rw [progress i ok]
    exact Nat.le_refl _
  · rw [rejects i ok]
    exact Nat.zero_le _

-- connects: Panini.Certified.Reduplication | Panini.Whole.CopyStem | register | The copied path reused from CopyStem is a legal formed branch in the supplied register, including chandas.
theorem register (i : Input) (h : History) (word : Form) (mem : (h,word) ∈ run i) :
    Certified.Reduplication.perform Certified.Reduplication.sanYangSite
      ⟨i.stage,.other,.other,i.inside,i.vedic,.copied h.1.2.1.raw⟩ = true := by
  obtain ⟨ok,⟨⟨_,_,n,b,hs,ht,_⟩,_⟩,_⟩ := (sound_complete i h word).mp mem
  apply (Certified.Reduplication.exactSanYang.iff_spec _).mpr
  exact ⟨Or.inr ok.1,n,b,hs,Or.inl ⟨_,rfl,ht⟩⟩

-- connects: Panini.Certified.RepeatedBase | Panini.Certified.RootDoubling | liquid_output | After the liquid substitution and renewed consonant loss insert precisely one rī, retaining short a under its k marker.
theorem liquid_output (con : C) (b : Bool) (n : Nat) :
    let e := Entry.liquid con
    let i : Input := ⟨e,b,.yang,.root n e.host⟩
    pipeline.outputs i =
      [[onset i (.p .«ṛ»),.p .a,.p .r,.ii] ++ e.base ++ [.p .y,.p .a]] := by
  intro e i
  have ok : Domain i := ⟨rfl,n,rfl⟩
  have bare (p : Phone) : close e p (.p .«ṛ») = [p,.p .a,.p .r,.ii] := by
    have step : Vowel e p e.brief [p,.p .a,.p .r,.ii] := by
      refine Or.inr ⟨[p,.p .a,.p .r],[p,.p .a],?_,?_,(ri_iff _ _ _ _).mpr rfl⟩
      · exact (ar_iff _ _ _ _).mpr ⟨Or.inl rfl,rfl⟩
      · apply (exactFirst.iff_spec _).mp
        change (true && true && ([p,Phone.p .a] == [p,.p .a])) = true
        simp
    exact ((close_iff _ _ _).mp step).symm
  change (run i).map Prod.snd = _
  rw [progress _ ok]
  change [replace i (earlier e)] = _
  rw [replace,old_word,List.drop_left,exposed]
  change [close e _ (.p .«ṛ») ++ _] = _
  rw [bare,host_split,List.append_assoc]
  rfl

private def ask (e : Entry) (b : Bool := false) : Input := ⟨e,b,.yang,.root 0 e.host⟩

private def koku : Form := [.p .k,.p .o,.p .k,.uu,.p .y,.p .a]
private def coku : Form := [.p .c,.p .o,.p .k,.uu,.p .y,.p .a]

/-- Same stage text in each case. The lexical entry alone differs. -/
theorem homographs :
    pipeline.outputs (ask (.ku .kavate)) = [koku] ∧
    coku ∉ pipeline.outputs (ask (.ku .kavate)) ∧
    pipeline.outputs (ask (.ku .kauti)) = [coku] ∧
    pipeline.outputs (ask (.ku .kuvate)) = [coku] ∧
    koku ∉ pipeline.outputs (ask (.ku .kuvate)) := by decide

private def ploughed (p : Phone) : Form :=
  [p,.p .a,.p .r,.ii,.p .k,.p .«ṛ»,.p .«ṣ»,.p .y,.p .a]

theorem registers :
    pipeline.outputs (ask (.liquid .ss) true) = [ploughed (.p .k)] ∧
    ploughed (.p .c) ∉ pipeline.outputs (ask (.liquid .ss) true) ∧
    pipeline.outputs (ask (.liquid .ss)) = [ploughed (.p .c)] ∧
    ploughed (.p .k) ∉ pipeline.outputs (ask (.liquid .ss)) ∧
    [.p .k,.aa,.p .r,.ii,.p .k,.p .«ṛ»,.p .«ṣ»,.p .y,.p .a] ∉
      pipeline.outputs (ask (.liquid .ss) true) := by decide

/-- Shape controls for both open classes. These test the segmental
operation on supplied hosts, independently of lexical attestation. -/
theorem closed_controls :
    pipeline.outputs (ask (.closedI .r [.t])) =
      [[.p .c,.p .e,.p .k,.p .i,.p .r,.p .t,.p .y,.p .a]] ∧
    pipeline.outputs (ask (.closedU .p [])) =
      [[.p .c,.p .o,.p .k,.p .u,.p .p,.p .y,.p .a]] ∧
    [.p .k,.p .o,.p .k,.p .u,.p .p,.p .y,.p .a] ∉
      pipeline.outputs (ask (.closedU .p [])) := by decide

theorem stage_controls :
    run {(ask (.ku .kavate)) with inside := .san} = [] ∧
    run {(ask (.ku .kavate)) with stage := .root 0 (.two [.k] .u [.y] .a [])} = [] ∧
    run {(ask (.liquid .ss)) with stage := .root 0 (.two [.k] .rv [.ss] .a [])} = [] ∧
    run {(ask (.liquid .ss)) with stage := .copied (Batch.B123.double
      (Entry.liquid .ss).host)} = [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Panini.Whole.CopyChanges
