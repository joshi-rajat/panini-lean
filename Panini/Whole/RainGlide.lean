import Panini.Whole.FinalLoss
import Panini.Whole.CallingBase
import Panini.Certified.StemElisions

/-!
# Which bhū loses its vowel before au and jas?

Ordinary masculine agent nouns, with bhū 'come into being / be', present
agency, a previously assigned nominative and an ordinary count. In this
two-entry lexicon the nominal varṣā with the residual role and kind tag
means the temporal locus 'in the rains' (the rain-born frog). The other
reading is a debt guarantor with prati. The first member's internal case
loss and the lexical readings are given. We test the supplied relation,
time, parties and purpose. No name reading, other residual role, Vedic
option, supplementary compound, accent or connected speech.

* Kāśikā 3.2.76, 179 on the general kvip proposal and the intermediary
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
* Bālamanoramā at 6.4.83 explains varṣāsu bhavati. Nyāsa at 6.4.84
  supplies the kvip analysis and the exception to the prohibition.
  Tattvabodhinī there gives the competition with uvaṅ and the frog reading.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.83.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.84.htm
* Kāśikā 6.4.84–85 attests the two duals and plurals in examples below.
  Nyāsa at 85 treats final bhū and identifies the surety's kvip.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.85.htm

FinalLoss stops at the singular for bhū. Reuse its marker analysis,
exposed root, and pause processing. Here the consonant-initial singular
falls out at the actual glide test. Dual and plural alone reach a word.
The competing prescriptions are tested at one exposed aṅga, without a
general scheduling claim for earlier vowel coalescence or other grades.
-/

namespace Panini.Whole.RainGlide

open Batch Certified Integration
open B063 (Count)
open FinalLoss (Scene Trace)
open CallingBase (slp)

inductive Member where
  | rains | guarantor
  deriving DecidableEq

def companion : Member → B043.Companion
  | .rains => .nominal "varṣā" .other .kind
  | .guarantor => .preverb "prati"

def front : Member → B126.Form
  | .rains => [.p .v,.p .a,.p .r,.p .«ṣ»,.aa]
  | .guarantor => [.p .p,.p .r,.p .a,.p .t,.p .i]

def Reading (x : Scene) (m : Member) :=
  x.root = .bhu ∧ x.denotes = .agent ∧ x.companion = companion m ∧
  x.time = .present ∧
  match m with
  | .rains => x.parties = none ∧ x.security = false
  | .guarantor => x.security = true ∧
      (x.parties = some (.creditor,.debtor) ∨ x.parties = some (.debtor,.creditor))

open RecurringActs in
def grant (x : Scene) (m : Member) :=
  let q := attach (FinalLoss.frame x) "kvip"
  x.root == .bhu && generalKvip q && x.companion == companion m &&
    match m with
    | .rains => x.time == .present && x.parties.isNone && !x.security
    | .guarantor => surety q

open RecurringActs in
theorem grant_iff (x : Scene) (m : Member) : grant x m ↔ Reading x m := by
  have k (f : Frame) : Takes (attach f "kvip") "kvip" :=
    ⟨_,rfl,(formation_iff ..).mpr rfl⟩
  simp only [grant,Reading,Bool.and_eq_true,beq_iff_eq,FinalLoss.candidate,and_assoc]
  refine and_congr_right fun hr => and_congr_right fun ha => and_congr_right fun _ => ?_
  cases m with
  | rains => simp [and_assoc]
  | guarantor =>
    rw [exactSurety.iff_spec]
    simp only [SuretySpec,k]
    cases hs : x.security <;>
      simp [attach,attachAs,FinalLoss.frame,FinalLoss.key,Agent,Intermediary,hr,ha,hs]

def select (x : Scene) : Option Member :=
  if grant x .rains then some .rains
  else if grant x .guarantor then some .guarantor else none

theorem select_iff (x : Scene) (m : Member) : select x = some m ↔ Reading x m := by
  unfold select
  split
  · rename_i a
    rw [grant_iff] at a
    cases m
    · exact iff_of_true rfl a
    · exact iff_of_false (by decide) (fun b => by
        have h := a.2.2.1.symm.trans b.2.2.1
        exact (by decide : companion .rains ≠ companion .guarantor) h)
  · rename_i a
    rw [grant_iff] at a
    split <;> rename_i b <;> rw [grant_iff] at b <;> cases m <;> simp [a,b]

def exposed (h : Trace) := (FinalLoss.vi (FinalLoss.current .bhu h)).out

def issuance (m : Member) (h : Trace) : Feminines.SupQuery :=
  let base := FinalLoss.text (front m ++ exposed h)
  let tag := Derivation.Markers.spell (FinalLoss.teaching h.num)
  ⟨.stem,base,.nom,h.num,(base,Nominal.notationOf tag)⟩

def issue (m : Member) (h : Trace) :=
  LexicalChanges.loseVi (FinalLoss.vi (FinalLoss.current .bhu h)) &&
    Feminines.inflect (issuance m h)

theorem issue_ok (m : Member) (n : Count) : issue m (FinalLoss.changes .bhu n) := by
  let h := FinalLoss.changes .bhu n
  have lic : FinalLoss.Licensed .bhu h := (FinalLoss.licensed_iff ..).mpr rfl
  rw [issue,Bool.and_eq_true,LexicalChanges.exactVi.iff_spec,Feminines.exactSup.iff_spec]
  refine ⟨lic.2.2.1,Or.inl rfl,?_⟩
  change (_,Nominal.notationOf (Derivation.Markers.spell (FinalLoss.teaching n))) =
    (_,B063.sup .nom n)
  rw [(FinalLoss.alignment n).2.2.2.2.2.1,(Nominal.recitations .nom n).2.1]
  rfl

def prepare (x : Scene) : Option (Member × Trace) :=
  (select x).bind fun m => (NumberCase.number? x.people).bind fun n =>
    let h := FinalLoss.changes .bhu n
    if issue m h then some (m,h) else none

def Prepared (x : Scene) (m : Member) (h : Trace) :=
  Reading x m ∧ Nominal.Numbered x.people h.num ∧ FinalLoss.Licensed .bhu h

-- connects: Panini.Certified.RecurringActs | Panini.Whole.FinalLoss | prepare_iff | The readings grant kvip and carry its exposed edge and the recited nominative markers into the same trace.
-- connects: Panini.Whole.Attachment | Panini.Certified.Feminines | prepare_iff | The counted column selects the candidate citation actually checked on the post-loss stem.
theorem prepare_iff (x : Scene) (m : Member) (h : Trace) :
    prepare x = some (m,h) ↔ Prepared x m h := by
  simp only [prepare,Option.bind_eq_some,select_iff,issue_ok,if_true,Option.some.injEq,
    Prod.mk.injEq,Nominal.column,Prepared,FinalLoss.licensed_iff]
  constructor
  · rintro ⟨m',a,n,b,e,f⟩
    subst m h
    exact ⟨a,b,rfl⟩
  · rintro ⟨a,b,c⟩
    exact ⟨m,a,h.num,b,rfl,c.symm⟩

/-! ## Competing operations on the same exposed sounds -/

inductive Tail where
  | v | uv
  deriving DecidableEq

def sounds : Tail → B126.Form
  | .v => [.p .v]
  | .uv => [.p .u,.p .v]

def before (m : Member) (h : Trace) := front m ++ (exposed h).dropLast
def last (h : Trace) := (slp (exposed h)).getLast?.getD ' '
def after (h : Trace) := if h.drop then [] else FinalLoss.suffix h.num
def amended (m : Member) (h : Trace) (t : Tail) := before m h ++ sounds t

def general (m : Member) (h : Trace) : StemChanges.Many :=
  {source := .root, prior := if m == .rains then .karaka else .gati,
   outside := slp (front m), internal := slp (exposed h).dropLast, last := last h,
   affix := {tag := .other,sounds := slp (after h)}, sup := true,
   out := slp (amended m h .v)}

def expansion (m : Member) (h : Trace) : StemChanges.Simple :=
  {source := .root,left := slp (before m h),last := last h,
   following := (general m h).affix,out := slp (amended m h .uv)}

/-- First forget lexical exceptions and test the final root as bhū.
The word-specific test below restores the full lexical identity. -/
def rootView (m : Member) (h : Trace) : StemElisions.Glide :=
  {left := slp (before m h),last := last h,source := .bhu,
   link := if m == .rains then .karaka else .gati,
   following := {sounds := (general m h).affix.sounds,series := .nominal},
   out := slp (amended m h .uv)}

def wholeView (m : Member) (h : Trace) : StemElisions.Glide :=
  {rootView m h with
    source := if m == .rains then .varshabhu else .bhu
    out := slp (amended m h .v)}

def Glide (m : Member) (h : Trace) :=
  StemChanges.ManyV (general m h) ∧
    (¬StemElisions.Block (rootView m h) ∨ StemElisions.Rainy (wholeView m h))

def Retain (m : Member) (h : Trace) :=
  StemChanges.Extended (expansion m h) ∧ StemElisions.Block (rootView m h)

def Winner (m : Member) (h : Trace) : Tail → Prop
  | .v => Glide m h
  | .uv => Retain m h ∧ ¬ Glide m h

def resolve (m : Member) (h : Trace) : Option Tail :=
  let barred := StemElisions.pair false (rootView m h)
  if StemChanges.manyV (general m h) && (!barred || StemElisions.rainy (wholeView m h))
    then some .v
  else if StemChanges.extended (expansion m h) && barred then some .uv else none

-- connects: Panini.Certified.StemChanges | Panini.Certified.StemElisions | resolve_iff | Apply the bhū prohibition to the general yaṇ proposal and allow its specific reinstatement before considering uvaṅ.
theorem resolve_iff (m : Member) (h : Trace) (t : Tail) :
    resolve m h = some t ↔ Winner m h t := by
  have s : (StemChanges.manyV (general m h) &&
      (!StemElisions.pair false (rootView m h) || StemElisions.rainy (wholeView m h))) ↔
      Glide m h := by
    simp only [Glide,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      StemChanges.exactManyV.iff_spec,StemElisions.exactBlock.iff_spec,
      StemElisions.exactRainy.iff_spec]
  have l : (StemChanges.extended (expansion m h) && StemElisions.pair false (rootView m h)) ↔
      Retain m h := by
    simp only [Retain,Bool.and_eq_true,StemChanges.exactExtended.iff_spec,
      StemElisions.exactBlock.iff_spec]
  unfold resolve
  dsimp only
  split
  · rename_i a
    rw [s] at a
    cases t <;> simp [Winner,a]
  · rename_i a
    rw [s] at a
    split <;> rename_i b <;> rw [l] at b <;> cases t <;> simp [Winner,a,b]

/-- In both lexical families the two general proposals and the root-level
bar are live in exactly the nonsingular columns. The lexical exception
therefore changes a result even when the onset and final root agree. -/
theorem contest (m : Member) (n : Count) :
    let h := FinalLoss.changes .bhu n
    (StemChanges.ManyV (general m h) ↔ n ≠ .sg) ∧
    (StemChanges.Extended (expansion m h) ↔ n ≠ .sg) ∧
    (StemElisions.Block (rootView m h) ↔ n ≠ .sg) ∧
    (StemElisions.Rainy (wholeView m h) ↔ m = .rains ∧ n ≠ .sg) := by
  dsimp only
  rw [← StemChanges.exactManyV.iff_spec,← StemChanges.exactExtended.iff_spec,
    ← StemElisions.exactBlock.iff_spec,← StemElisions.exactRainy.iff_spec]
  cases m <;> cases n <;> decide +kernel

def reflex : Member → Tail
  | .rains => .v
  | .guarantor => .uv

theorem priority (m : Member) (n : Count) (t : Tail) :
    Winner m (FinalLoss.changes .bhu n) t ↔ n ≠ .sg ∧ t = reflex m := by
  obtain ⟨a,b,c,d⟩ := contest m n
  cases t <;> simp only [Winner,Glide,Retain,a,b,c,d] <;> cases m <;> cases n <;> decide

structure History where
  member : Member
  trace : Trace
  tail : Tail

def joined (m : Member) (h : Trace) (t : Tail) :=
  FinalLoss.text (amended m h t ++ after h)

def Derives (x : Scene) (r : History) (w : String) :=
  Prepared x r.member r.trace ∧ Winner r.member r.trace r.tail ∧
    FinalLoss.Paused (joined r.member r.trace r.tail) w

def run (x : Scene) : List (History × String) :=
  ((prepare x).bind fun p => (resolve p.1 p.2).map fun t =>
    (History.mk p.1 p.2 t,FinalLoss.pause (joined p.1 p.2 t))).toList

-- connects: Panini.Whole.FinalLoss | Panini.Certified.StemElisions | complete | Resolve the actual post-kvip contact, retain the chosen vowel treatment in the history and pass the resulting word to ru and visarga.
theorem complete (x : Scene) (r : History) (w : String) :
    (r,w) ∈ run x ↔ Derives x r w := by
  rcases r with ⟨m,h,t⟩
  simp only [run,Option.mem_toList,Option.mem_def,Option.bind_eq_some,Option.map_eq_some',
    Prod.exists,Prod.mk.injEq,History.mk.injEq,prepare_iff,resolve_iff,Derives,FinalLoss.pause_iff]
  constructor
  · rintro ⟨m',h',a,t',b,⟨e,f,g⟩,k⟩
    subst m h t
    exact ⟨a,b,k.symm⟩
  · rintro ⟨a,b,k⟩
    exact ⟨m,h,a,t,b,⟨rfl,rfl,rfl⟩,k.symm⟩

def Domain (x : Scene) := (∃ m, Reading x m) ∧ 2 ≤ x.people

theorem progress (x : Scene) : Domain x ↔ ∃ r w, Derives x r w := by
  constructor
  · rintro ⟨⟨m,a⟩,p⟩
    have col : ∃ n, Nominal.Numbered x.people n ∧ n ≠ .sg := by
      by_cases two : x.people = 2
      · exact ⟨.du,two,by decide⟩
      · exact ⟨.pl,show 3 ≤ x.people by omega,by decide⟩
    obtain ⟨n,num,ne⟩ := col
    let h := FinalLoss.changes .bhu n
    exact ⟨⟨m,h,reflex m⟩,FinalLoss.pause (joined m h (reflex m)),
      ⟨a,num,(FinalLoss.licensed_iff ..).mpr rfl⟩,
      (priority m n _).mpr ⟨ne,rfl⟩,(FinalLoss.pause_iff ..).mpr rfl⟩
  · rintro ⟨⟨m,h,t⟩,_,⟨a,b,c⟩,d,_⟩
    refine ⟨⟨m,a⟩,?_⟩
    change Winner m h t at d
    change Nominal.Numbered x.people h.num at b
    change FinalLoss.Licensed .bhu h at c
    rw [(FinalLoss.licensed_iff ..).mp c] at d
    have ne := ((priority ..).mp d).1
    cases k : h.num <;> rw [k] at b ne <;> simp [Nominal.Numbered] at b ne <;> omega

def grammar : Pass Scene History String := ⟨Domain,Derives,run,complete,progress⟩

theorem sound_complete (x : Scene) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ r, Derives x r w := grammar.realizes x w

/-- Two bounded selections and one priority decision, then a single
pause operation. The remaining scans are structural over finite lists. -/
theorem bound (x : Scene) : (run x).length ≤ 1 := by
  unfold run
  cases (prepare x).bind _ <;> simp

/-- The fourth character from the end distinguishes uv from v in this
restricted language. Recover the counted column using the earlier reader. -/
def recover (w : String) : Member × Option Count :=
  (if w.data.reverse[3]? == some 'u' then .guarantor else .rains,FinalLoss.readNumber w)

theorem readback {x : Scene} {r : History} {w : String} (d : Derives x r w) :
    recover w = (r.member,some r.trace.num) := by
  rcases r with ⟨m,h,t⟩
  change Prepared x m h ∧ Winner m h t ∧ FinalLoss.Paused (joined m h t) w at d
  obtain ⟨⟨_,_,c⟩,a,b⟩ := d
  have e := (FinalLoss.licensed_iff ..).mp c
  rw [(FinalLoss.pause_iff ..).mp b]
  change recover _ = (m,some h.num)
  generalize h.num = n at e ⊢
  rw [e] at a ⊢
  obtain ⟨ne,rfl⟩ := (priority ..).mp a
  cases n <;> cases m <;> first | contradiction | rfl

theorem separates {x y : Scene} {w : String}
    (a : w ∈ grammar.outputs x) (b : w ∈ grammar.outputs y) :
    x.companion = y.companion ∧ NumberCase.number? x.people = NumberCase.number? y.people := by
  obtain ⟨_,da⟩ := (sound_complete ..).mp a
  obtain ⟨_,db⟩ := (sound_complete ..).mp b
  obtain ⟨eq,nums⟩ := Prod.mk.inj ((readback da).symm.trans (readback db))
  rw [da.1.1.2.2.1,db.1.1.2.2.1,eq,(Nominal.column ..).mpr da.1.2.1,
    (Nominal.column ..).mpr db.1.2.1]
  exact ⟨rfl,nums⟩

def frog (k : Nat) : Scene :=
  {root := .bhu,companion := .nominal "varṣā" .other .kind,people := k,time := .present}
def bond (k : Nat) : Scene := {FinalLoss.surety with people := k}

theorem examples :
    grammar.outputs (frog 2) = ["varṣābhvau"] ∧
    grammar.outputs (frog 5) = ["varṣābhvaḥ"] ∧
    grammar.outputs (bond 2) = ["pratibhuvau"] ∧
    grammar.outputs (bond 3) = ["pratibhuvaḥ"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    FinalLoss.grammar.outputs (bond 1) = ["pratibhūḥ"] ∧
    grammar.outputs (bond 1) = [] ∧ grammar.outputs (frog 0) = [] ∧
    grammar.outputs {bond 2 with security := false} = [] ∧
    grammar.outputs {bond 2 with parties := some (.debtor,.debtor)} = [] ∧
    grammar.outputs {frog 5 with companion := .nominal "varṣā" .object .kind} = [] ∧
    "varṣābhuvaḥ" ∉ grammar.outputs (frog 5) ∧
    "pratibhvau" ∉ grammar.outputs (bond 2) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [examples.2.1,examples.2.2.1]
  decide

end Panini.Whole.RainGlide
