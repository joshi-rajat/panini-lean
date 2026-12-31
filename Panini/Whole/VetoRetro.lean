import Panini.Whole.CopyStem
import Panini.Whole.PrefixStack
import Panini.Certified.AgreementEndings
import Panini.Certified.VerbAlternation
import Panini.Certified.ConsonantChoice
import Panini.Certified.SibilantCases

/-!
# Two root-derived sibilants under the same preverb

The comparison is between the intensive and desiderative of sic and
the perfect of sad. Each has a surviving copy. In all three the preverb
reaches both positions. A prohibition can protect both positions (sic
before yaṅ) or only the radical (sad before liṭ). In the desiderative the
third s belongs to san. Its own conditioning k comes from c before s.
We follow the Kāśikā on 8.3.64 in taking the preverb route independently
of the restriction on a proposal from the copy itself in 8.3.61.

* [Preverb, copy and radical at 8.3.64–66](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/)
* [Kāśikā on 8.3.112](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.112.htm)
  contrasts abhisesicyate and abhiṣiṣikṣati. Its explicit exception to
  the pada-initial prohibition leaves the intensive prohibition in force.
* [Kāśikā on 8.3.118](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.118.htm)
  gives the four preverbs for sad. We leave svañj outside this result.
* [Copy guṇa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.82.htm)
  and [a before ṇit](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm).

The scope is the cited pairs in ordinary saṃhitā. Inputs supply the
lexical entry, selected formation and a single immediately preceding
particle with its dependencies. The fixed third singular cells carry
the admitted endings ti, te and a (active ṇal), with marker removal
and voice entitlement assumed. The root hosts use audible sa and ya.
There is no augment, extra preverb, Vedic option or independent
proposal to substitute ṣ. Accent and word-external sandhi are omitted.
-/

namespace Panini.Whole.VetoRetro

open Certified
open Batch.B126 (Form Phone)
open Retroflexion (Letter)

inductive Prep where | abhi | pari | ni | vi
  deriving DecidableEq

def Prep.key : Prep → String
  | .abhi => "abhi" | .pari => "pari" | .ni => "ni" | .vi => "vi"

def Prep.name : Prep → Retroflexion.Preverb
  | .abhi => .abhi | .pari => .pari | .ni => .ni | .vi => .vi

def Prep.phones : Prep → Form
  | .abhi => [.p .a,.p .bh,.p .i]
  | .pari => [.p .p,.p .a,.p .r,.p .i]
  | .ni => [.p .n,.p .i]
  | .vi => [.p .v,.p .i]

inductive Formation where | desire | intensive | perfect
  deriving DecidableEq

def Formation.root : Formation → String
  | .perfect => "sad"
  | _ => "sic"

def Formation.affix : Formation → String
  | .desire => "san" | .intensive => "yaṅ" | .perfect => "liṭ"

structure Request where
  prep : Prep
  entry : String
  formation : Formation
  verb : Nat
  related : List Nat
  reference : Certified.Particles.Reference := .nonSubstantial
  joined : Bool := true

def action (x : Request) : Certified.Particles.Action :=
  {node := x.verb,root := .other x.entry}

def token (x : Request) : Stack.Token :=
  {word := x.prep.key,related := x.related,reference := x.reference}

def gate (x : Request) :=
  x.joined && Stack.marked (action x) (token x) && x.entry == x.formation.root &&
    (x.prep == .abhi || (x.prep == .pari && x.formation == .desire) ||
      x.formation == .perfect)

def Domain (x : Request) :=
  x.joined = true ∧ x.reference = .nonSubstantial ∧ x.verb ∈ x.related ∧
  x.entry = x.formation.root ∧
    (x.prep = .abhi ∨ (x.prep = .pari ∧ x.formation = .desire) ∨ x.formation = .perfect)

theorem gate_iff (x : Request) : gate x = true ↔ Domain x := by
  have lex (p : Prep) : p.key ∈ Batch.B015.pradi := by cases p <;> decide
  simp [gate,Stack.marked_iff,Stack.Member,token,action,lex,Domain,and_assoc,or_assoc]

/-! The 6.1 and 7.4 copy pass returns a phone list. Its first two
segments are the reduced copy in these hosts. The two s onsets must
still be present when the record is split below. -/

def context : Formation → CopyStem.Context
  | .desire => {inside := .san}
  | .intensive => {inside := .yang}
  | .perfect => {outside := .lit}

def host : Formation → Batch.B123.Host
  | .desire => .two [.s] .i [.c,.s] .a []
  | .intensive => .two [.s] .i [.c,.y] .a []
  | .perfect => .one ⟨[.s],.a,[.d]⟩

def source (x : Request) : CopyStem.Input :=
  (context x.formation,.root x.verb (host x.formation))

def copyGrade (w : Form) : RepeatedBase.Copy :=
  {trigger := .yan,root := "sic",form := w.take 2,base := w.drop 2,
    out := (w.take 2).set 1 (.p .e)}

def hardSite (w : Form) : ConsonantChoice.Contact :=
  {x := (w[4]?.map Phone.radical).getD .h, right := (w.drop 5).map Phone.radical,
   padaEnd := false, root := some "sic", affixes := ["san"], out := .k}

def hard (w : Form) := w.set 4 (.p .k)

def affixSite (u : Form) : SibilantLimits.Source :=
  {inAffix := true,root := "sic",site := {
    before := (u.take 5).map Letter.simple
    focus := (u[5]?.map Letter.simple).getD .other
    after := (u.drop 6).map Letter.simple
    out := (u.set 5 (.p .«ṣ»)).map Letter.simple}}

def perfectEnding : AgreementEndings.Ask AgreementEndings.Cell String :=
  ⟨⟨.lit,.para,.prathama,.sg⟩,"ṇal"⟩

/-- Only the letters of the copied sad stem are transcribed to SLP1
for the penult check. A question mark is outside its vowel inventory. -/
def code : Phone → Char
  | .p .s => 's' | .p .a => 'a' | .p .d => 'd' | .aa => 'A' | _ => '?'

def longSite (w : Form) : VerbAlternation.Site :=
  {left := (w.take 3).map code,trial := (w[3]?.map code).getD '?',
   right := (w.drop 4).map code,abhyasta := true,
   a := {cls := .ardha,tag := .nal,tin := true,text := ['a'],marks := [.nn]},
   out := (w.set 3 .aa).map code}

def ready (f : Formation) (w : Form) : Bool :=
  match f with
  | .desire => ConsonantChoice.cu (hardSite w) && SibilantLimits.suffixS (affixSite (hard w))
  | .intensive => RepeatedBase.intensiveGrade (copyGrade w)
  | .perfect => AgreementEndings.test AgreementEndings.perfect perfectEnding &&
      VerbAlternation.penultRun (longSite w)

def Licensed (f : Formation) (w : Form) : Prop :=
  match f with
  | .desire => ConsonantChoice.CuSpec (hardSite w) ∧
      SibilantLimits.SuffixSSpec (affixSite (hard w))
  | .intensive => RepeatedBase.GradeSpec (copyGrade w)
  | .perfect => AgreementEndings.perfectSpec perfectEnding ∧
      VerbAlternation.Penult (longSite w)

-- connects: Panini.Certified.ConsonantChoice | Panini.Certified.SibilantLimits | ready_iff | Before san the certified velar replacement enters the actual left window of suffixal s.
theorem ready_iff (f : Formation) (w : Form) : ready f w = true ↔ Licensed f w := by
  cases f <;> simp only [ready,Licensed,Bool.and_eq_true,ConsonantChoice.exactCu.iff_spec,
    SibilantLimits.exactSuffixS.iff_spec,RepeatedBase.exactGrade.iff_spec,
    AgreementEndings.exactPerfectActive.iff_spec,VerbAlternation.exactPenult.iff_spec]

def inflect (f : Formation) (w : Form) : Form :=
  match f with
  | .desire => (hard w).set 5 (.p .«ṣ») ++ [.p .t,.p .i]
  | .intensive => (copyGrade w).out ++ w.drop 2 ++ [.p .t,.p .e]
  | .perfect => w.set 3 .aa ++ [.p .a]

def dental : Phone := .p .s
def retro : Phone := .p .«ṣ»

structure Frame where
  prep : Prep
  formation : Formation
  vowel : Phone
  remainder : Form
  deriving DecidableEq

def frame (x : Request) (w : Form) : Frame :=
  let u := inflect x.formation w
  ⟨x.prep,x.formation,u[1]?.getD (.p .a),u.drop 3⟩

def Frame.body (q : Frame) := dental :: q.vowel :: dental :: q.remainder

def firstRun (x : Request) : List (CopyStem.Trace × Frame) :=
  if gate x then
    ((CopyStem.pipeline.run (source x)).filter fun h =>
      ready x.formation h.2 && inflect x.formation h.2 == (frame x h.2).body).map
        fun h => (h.1,frame x h.2)
  else []

def Prepared (x : Request) (t : CopyStem.Trace) (q : Frame) :=
  Domain x ∧ ∃ w, CopyStem.Derivation (source x) t w ∧ Licensed x.formation w ∧
    q.prep = x.prep ∧ q.formation = x.formation ∧ inflect x.formation w = q.body

-- connects: Panini.Whole.CopyStem | Panini.Certified.RepeatedBase | first_iff | The actual reduced copy is the input of the intensive guṇa test and both dental onsets must survive.
theorem first_iff (x : Request) (t : CopyStem.Trace) (q : Frame) :
    (t,q) ∈ firstRun x ↔ Prepared x t q := by
  rw [firstRun]
  split
  · rename_i h
    have d := (gate_iff x).mp h
    simp only [List.mem_map,List.mem_filter,Bool.and_eq_true,ready_iff,beq_iff_eq,
      Prod.mk.injEq,Prepared,d,true_and]
    constructor
    · rintro ⟨⟨u,w⟩,⟨c,a,e⟩,j,k⟩
      change u = t at j
      change frame x w = q at k
      subst u
      subst q
      exact ⟨w,(CopyStem.sound_complete ..).mp c,a,rfl,rfl,e⟩
    · rintro ⟨w,c,a,p,f,e⟩
      have eq : frame x w = q := by
        rcases q with ⟨b,g,v,r⟩
        change b = x.prep at p
        change g = x.formation at f
        subst b
        subst g
        unfold frame
        rw [e]
        rfl
      exact ⟨(t,w),⟨(CopyStem.sound_complete ..).mpr c,a,by
        change inflect x.formation w = (frame x w).body
        rw [eq]
        exact e⟩,rfl,eq⟩
  · rename_i h
    simp [Prepared,mt (gate_iff x).mpr h]

/-- Independent landmarks at the entrance to the two-site operation. -/
def copyVowel : Formation → Phone
  | .desire => .p .i | .intensive => .p .e | .perfect => .p .a

def continuation : Formation → Form
  | .desire => [.p .i,.p .k,retro,.p .a,.p .t,.p .i]
  | .intensive => [.p .i,.p .c,.p .y,.p .a,.p .t,.p .e]
  | .perfect => [.aa,.p .d,.p .a]

def boundary (x : Request) : Frame :=
  ⟨x.prep,x.formation,copyVowel x.formation,continuation x.formation⟩

def history (f : Formation) := (CopyStem.witness (context f) (host f)).1

theorem first_progress (x : Request) (h : Domain x) :
    firstRun x = [(history x.formation,boundary x)] := by
  have active (f : Formation) : CopyStem.Licensed (context f) := by
    cases f <;> simp [CopyStem.Licensed,context]
  rw [firstRun,if_pos ((gate_iff x).mpr h),source,CopyStem.progress _ _ _ (active _)]
  unfold boundary
  cases x with
  | mk p r f n l a j => cases f <;> rfl

def prepare : Pass Request CopyStem.Trace Frame where
  accepts := Domain
  allows := Prepared
  run := firstRun
  checked := first_iff
  progress := by
    intro x
    constructor
    · intro h
      exact ⟨history x.formation,boundary x,(first_iff _ _ _).mp
        (by rw [first_progress x h]; exact List.mem_singleton.mpr rfl)⟩
    · rintro ⟨_,_,h,_⟩
      exact h

/-! The only governing verb remaining after attachment is indexed
locally by 0. The prefix edge is kept separate from the full surface
window, which also includes any intervening copy. -/

def window (l r : Form) (sym : Sound) : Retroflexion.Site :=
  {before := l.map Letter.simple,after := r.map Letter.simple,
   out := l.map Letter.simple ++ Retroflexion.lit sym :: r.map Letter.simple}

def grant (p : Prep) (f : Formation) (copy : Bool) (l r : Form) : SibilantCases.Verbal :=
  {prep := p.name,edge := p.phones.map Letter.simple,
   item := if f == .perfect then .sad else .sic,
   atCopy := copy,gap := if copy then [] else [.copy],site := window l r .«ṣ»}

def bar (p : Prep) (f : Formation) (copy : Bool) (l r : Form) : SibilantLimits.Attempt :=
  {part := if copy then .copy else .radical,root := f.root,suffix := f.affix,
   origin := .preverb p.name 0 (if copy then [] else [.copy]),site := window l r .s}

def propose (p : Prep) (f : Formation) (copy : Bool) (l r : Form) :=
  let q := grant p f copy l r
  SibilantCases.reachCopy q &&
    (SibilantCases.eleven q || SibilantCases.expanded SibilantCases.sit q)

def veto (p : Prep) (f : Formation) (copy : Bool) (l r : Form) :=
  let q := bar p f copy l r
  SibilantLimits.intensive q || SibilantLimits.laterS q

open SibilantCases in
theorem both_reached (p : Prep) (f : Formation) (copy : Bool) (l r : Form) :
    propose p f copy l r = true := by
  have cause : Retroflexion.Governs (p.phones.map Letter.simple).reverse := by
    rw [← Retroflexion.governs_iff]
    cases p <;> decide
  have allowed : p.name ≠ .prati := by cases p <;> decide
  simp only [propose,Bool.and_eq_true,Bool.or_eq_true,exactCopy.iff_spec,
    exactEleven.iff_spec,exactSit.iff_spec]
  cases f <;> cases copy <;>
    simp [ReachCopySpec,ElevenSpec,Expanded,Linked,BeforeSita,InitialGroup,
      SitSpec,FromPrefix,Full,Earlier,Later,Repeated,grant,Retroflexion.Input,
      Retroflexion.Result,window,cause,allowed]

open SibilantLimits in
theorem veto_iff (p : Prep) (f : Formation) (copy : Bool) (l r : Form) :
    veto p f copy l r = true ↔ f = .intensive ∨ (f = .perfect ∧ copy = false) := by
  simp only [veto,Bool.or_eq_true,exactIntensive.iff_spec,exactLaterS.iff_spec]
  cases f <;> cases copy <;>
    simp [IntensiveSpec,LaterSSpec,RadicalS,bar,Formation.root,Formation.affix,
      Retroflexion.Input,Retroflexion.Result,window]

def choose (p : Prep) (f : Formation) (copy : Bool) (l r : Form) : Phone :=
  if propose p f copy l r && !veto p f copy l r then retro else dental

def Protected (f : Formation) (copy : Bool) :=
  f = .intensive ∨ (f = .perfect ∧ copy = false)

-- connects: Panini.Certified.SibilantCases | Panini.Certified.SibilantLimits | priority | Both preverb proposals reach their sites. Only a prohibition on the particular occurrence retains s.
theorem priority (p : Prep) (f : Formation) (copy : Bool) (l r : Form) (z : Phone) :
    choose p f copy l r = z ↔
      (Protected f copy ∧ z = dental) ∨ (¬ Protected f copy ∧ z = retro) := by
  have b : veto p f copy l r = true ↔ Protected f copy := veto_iff ..
  rw [choose,both_reached]
  cases h : veto p f copy l r <;> simp [← b,h,eq_comm]

abbrev Edits := Phone × Phone

/-- The second window contains the winning first segment, including
when it is a retroflex followed by a short a in the perfect. -/
def edit (q : Frame) : Edits :=
  let c := choose q.prep q.formation true q.prep.phones
    (q.vowel :: dental :: q.remainder)
  let d := choose q.prep q.formation false (q.prep.phones ++ [c,q.vowel]) q.remainder
  (c,d)

def CopyAt (f : Formation) (c : Phone) :=
  (f = .intensive ∧ c = dental) ∨ (f ≠ .intensive ∧ c = retro)

def RootAt (f : Formation) (d : Phone) :=
  (f = .desire ∧ d = retro) ∨ (f ≠ .desire ∧ d = dental)

theorem edit_iff (q : Frame) (e : Edits) :
    edit q = e ↔ CopyAt q.formation e.1 ∧ RootAt q.formation e.2 := by
  rcases e with ⟨c,d⟩
  simp only [edit,Prod.mk.injEq,priority]
  cases q.formation <;> simp [Protected,CopyAt,RootAt]

def write (q : Frame) (e : Edits) :=
  q.prep.phones ++ e.1 :: q.vowel :: e.2 :: q.remainder

def finish : Pass Frame Edits Form where
  accepts _ := True
  allows q e w := CopyAt q.formation e.1 ∧ RootAt q.formation e.2 ∧ w = write q e
  run q := [(edit q,write q (edit q))]
  checked := by
    intro q e w
    rw [List.mem_singleton,Prod.mk.injEq,← and_assoc,← edit_iff]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
  progress := by
    intro q
    have a := (edit_iff q (edit q)).mp rfl
    exact iff_of_true trivial ⟨edit q,_,a.1,a.2,rfl⟩

theorem feeds : prepare.Feeds finish := fun _ _ _ _ => trivial

def pipeline := prepare.chain finish feeds

def Path (x : Request) (t : CopyStem.Trace) (q : Frame) (e : Edits) (w : Form) :=
  Prepared x t q ∧ CopyAt q.formation e.1 ∧ RootAt q.formation e.2 ∧
    w = q.prep.phones ++ e.1 :: q.vowel :: e.2 :: q.remainder

-- connects: Panini.Whole.CopyStem | Panini.Certified.SibilantLimits | path_iff | Carry the reduced abhyāsa into a distinct surface site from the radical and resolve the two prohibitions there.
theorem path_iff (x : Request) (t : CopyStem.Trace) (q : Frame) (e : Edits) (w : Form) :
    ((t,q,e),w) ∈ pipeline.run x ↔ Path x t q e w := pipeline.checked x (t,q,e) w

def Surface (x : Request) (w : Form) :=
  Domain x ∧ ∃ c d, CopyAt x.formation c ∧ RootAt x.formation d ∧
    w = x.prep.phones ++ c :: copyVowel x.formation :: d :: continuation x.formation

-- connects: Panini.Certified.SibilantCases | Panini.Certified.SibilantLimits | sound_complete | From a joined governing preverb through the two inherited proposals to the exact independent set of words.
theorem sound_complete (x : Request) (w : Form) :
    w ∈ pipeline.outputs x ↔ Surface x w := by
  rw [pipeline.realizes]
  constructor
  · rintro ⟨⟨t,q,e⟩,h⟩
    have a := (path_iff x t q e w).mp ((pipeline.checked _ _ _).mpr h)
    have m := (first_iff x t q).mpr a.1
    have d := a.1.1
    rw [first_progress x d,List.mem_singleton,Prod.mk.injEq] at m
    rw [m.2] at a
    exact ⟨d,e.1,e.2,a.2⟩
  · rintro ⟨d,c,r,h⟩
    have m : Prepared x (history x.formation) (boundary x) :=
      (first_iff ..).mp (by rw [first_progress x d]; exact List.mem_singleton.mpr rfl)
    exact ⟨(history x.formation,boundary x,(c,r)),m,h⟩

def witness (x : Request) :=
  let q := boundary x
  ((history x.formation,q,edit q),write q (edit q))

/-- A concrete complete history for every admitted request. -/
theorem progress (x : Request) (h : Domain x) : pipeline.run x = [witness x] := by
  simp [pipeline,Pass.chain,prepare,first_progress x h,finish,witness]

theorem rejects (x : Request) : pipeline.run x = [] ↔ ¬Domain x := by
  change pipeline.run x = [] ↔ ¬pipeline.accepts x
  rw [pipeline.productive]
  cases pipeline.run x <;> simp

/-- A finite dependency scan and the terminating copy pass precede a
fixed number of phone-list traversals and exactly two decisions. -/
theorem bound (x : Request) : (pipeline.run x).length ≤ 1 := by
  by_cases h : Domain x
  · rw [progress x h]
    exact Nat.le_refl _
  · rw [(rejects x).mpr h]
    exact Nat.zero_le _

private def pour (f : Formation) : Request :=
  {prep := .abhi,entry := "sic",formation := f,verb := 8,related := [3,8]}

private def sit : Request := {pour .perfect with entry := "sad"}

/-- The same lexical verb and prefix. Changing the suffix reverses
both decisions. The third retroflex in the second word is suffixal. -/
theorem opposing :
    pipeline.outputs (pour .intensive) =
      [[.p .a,.p .bh,.p .i,dental,.p .e,dental,.p .i,.p .c,.p .y,.p .a,.p .t,.p .e]] ∧
    pipeline.outputs (pour .desire) =
      [[.p .a,.p .bh,.p .i,retro,.p .i,retro,.p .i,.p .k,retro,.p .a,.p .t,.p .i]] ∧
    pipeline.outputs sit =
      [[.p .a,.p .bh,.p .i,retro,.p .a,dental,.aa,.p .d,.p .a]] := by decide

theorem controls :
    [.p .a,.p .bh,.p .i,retro,.p .e,retro,.p .i,.p .c,.p .y,.p .a,.p .t,.p .e] ∉
      pipeline.outputs (pour .intensive) ∧
    [.p .n,.p .i,retro,.p .a,retro,.aa,.p .d,.p .a] ∉
      pipeline.outputs {sit with prep := .ni} ∧
    pipeline.outputs {sit with prep := .ni} =
      [[.p .n,.p .i,retro,.p .a,dental,.aa,.p .d,.p .a]] ∧
    pipeline.outputs {sit with related := [3,7]} = [] ∧
    pipeline.outputs {pour .intensive with joined := false} = [] ∧
    pipeline.outputs (pour .perfect) = [] := by decide

end Panini.Whole.VetoRetro
