import Panini.Whole.Address
import Panini.Certified.RecurringActs
import Panini.Certified.Pause
import Panini.Derivation.Markers
import Panini.Grammar.Phonemes

/-!
# The two different losses in a kvip nominative

Ordinary masculine agents at pause, with the nominative already assigned.
The short roots are past pressing and piling in object compounds. The long
root is present bhū in the singular legal sense with prati. The inputs
give lexical identities, analyzed companions, bare first members, roles,
time, number of agents and (for the surety) the parties and purpose.
They do not give a suffix, its surviving letters or a proposed output.

Kāśikā 3.2.90–91 supplies all six cells of the short pair, 3.2.179 the
surety. The vi citation retains recitational i while the body lacks it.
Tuk is tested against the marked suffix before discarding the singleton v.
The now exposed stem edge is the left neighbor of the nominal residue.
This extends the singular examples in PastAgents with marker histories,
the other columns, the long-vowel contrast and the path to visarga.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
* https://samskritsamhita.org/book/laghu-siddhanta-kaumudi/node/c9b05005aafd2c0cc84bd3283
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm

The root entries start after marker separation. No inner sup, crossing
preverb, name, altar reading, Vedic śi, vocative, accent or external
saṃhitā is derived here. Final t uses the unvoiced pause spelling in
the examples. No claim about other pause variants or unattested roots.
-/

namespace Panini.Whole.FinalLoss
open Batch Certified Derivation Integration
open B063 (Count)
open B126 (Phone Form)
open RecurringActs (Referent)
open LexicalChanges (LossSite TukSite ViSite)

inductive Root where
  | su | ci | bhu
  deriving DecidableEq, Repr

structure Scene where
  root : Root
  companion : B043.Companion
  people : Nat
  time : RecurringActs.Time := .past
  denotes : B043.Role := .agent
  parties : Option (Referent × Referent) := none
  security : Bool := false

def key : Root → String
  | .su => "suñ"
  | .ci => "ci"
  | .bhu => "bhū"

def frame (x : Scene) : RecurringActs.Frame :=
  {root := key x.root, u := x.companion, meaning := x.denotes, time := x.time,
   between := x.parties, traits := if x.security then [.debtSecurity] else []}

def companionText (x : Scene) :=
  match x.companion with
  | .preverb s | .nominal s _ _ => s
  | .bare => ""

open RecurringActs in
/-- In the past, object-linked domain, the veto alone eliminates a
different object from the general agent offer. -/
def eligible (x : Scene) :=
  let f := frame x
  generalKvip (attach f "kvip") &&
    match x.root with
    | .su => f.time == .past && linked f .object && !press (vetoTrial f "kvip")
    | .ci => f.time == .past && linked f .object && !pile (vetoTrial f "kvip")
    | .bhu => x.companion == .preverb "prati" && x.people == 1 && surety (attach f "kvip")

def Reading (x : Scene) :=
  x.denotes = .agent ∧
  match x.root with
  | .su => x.time = .past ∧ ∃ d, x.companion = .nominal "soma" .object d
  | .ci => x.time = .past ∧ ∃ d, x.companion = .nominal "agni" .object d
  | .bhu => x.companion = .preverb "prati" ∧ x.people = 1 ∧ x.time = .present ∧
      x.security = true ∧
      (x.parties = some (.creditor,.debtor) ∨ x.parties = some (.debtor,.creditor))

section
open RecurringActs

private theorem marked (f : Frame) : Takes (attach f "kvip") "kvip" :=
  ⟨_,rfl,(formation_iff ..).mpr rfl⟩

theorem candidate (x : Scene) :
    generalKvip (attach (frame x) "kvip") = true ↔ x.denotes = .agent := by
  rw [exactGeneralKvip.iff_spec,GeneralKvipSpec,and_iff_left (marked _)]
  rfl

private theorem prohibition (f : Frame) (a : Agent f) (p : f.time = .past)
    (test : Prop) :
    Limited (vetoTrial f "kvip") True True test ↔ ¬ test := by
  have bar : Bars (forbid f "kvip") "kvip" := ⟨_,rfl,(formation_iff ..).mpr rfl⟩
  have neg : ¬ Takes (forbid f "kvip") "kvip" := by
    rintro ⟨_,h,_⟩
    contradiction
  simp [Limited, LocalAgent, Limits, vetoTrial, show (forbid f "kvip").f = f from rfl,
    a,p,bar,neg]

private theorem object_word (x : Scene) (s : String) :
    Linked (frame x) .object ∧ (frame x).word = s ↔
      ∃ d, x.companion = .nominal s .object d := by
  change ((∃ t d, x.companion = .nominal t .object d) ∧ (frame x).word = s) ↔ _
  constructor
  · rintro ⟨⟨t,d,h⟩,e⟩
    have k : t = s := by simpa [Frame.word,frame,h] using e
    exact ⟨d,k ▸ h⟩
  · rintro ⟨d,h⟩
    exact ⟨⟨s,d,h⟩,by simp [Frame.word,frame,h]⟩

theorem eligible_iff (x : Scene) : eligible x = true ↔ Reading x := by
  simp only [eligible,Bool.and_eq_true,candidate,Reading]
  apply and_congr_right
  intro agent
  have a : Agent (frame x) := agent
  cases h : x.root with
  | su =>
    simp only [Bool.and_eq_true,beq_iff_eq,linked_iff,Bool.not_eq_true',← Bool.not_eq_true,exactPress.iff_spec]
    rw [and_assoc]
    apply and_congr_right
    intro p
    have eq : (frame x).root = "suñ" := by simp [frame,h,key]
    change (Linked (frame x) .object ∧ ¬(Linked (frame x) .object ∧
      Limited (vetoTrial (frame x) "kvip") True ((frame x).root = "suñ")
        ((frame x).word = "soma"))) ↔ _
    rw [← object_word,eq,eq_self,prohibition _ a p]
    exact and_congr_right fun l => by simp [l]
  | ci =>
    simp only [Bool.and_eq_true,beq_iff_eq,linked_iff,Bool.not_eq_true',← Bool.not_eq_true,exactPile.iff_spec]
    rw [and_assoc]
    apply and_congr_right
    intro p
    have eq : (frame x).root = "ci" := by simp [frame,h,key]
    change (Linked (frame x) .object ∧ ¬(Linked (frame x) .object ∧
      Limited (vetoTrial (frame x) "kvip") True ((frame x).root = "ci")
        ((frame x).word = "agni"))) ↔ _
    rw [← object_word,eq,eq_self,prohibition _ a p]
    exact and_congr_right fun l => by simp [l]
  | bhu =>
    have v : (attach (frame x) "kvip").f = frame x := rfl
    simp only [Bool.and_eq_true,beq_iff_eq,exactSurety.iff_spec,SuretySpec,marked,v,a,
      Intermediary]
    cases sec : x.security <;> simp [frame,h,key,sec,and_assoc]
end

/-! ## Affix markers and the actual stem edge -/

def taught : List B008.Phone :=
  [.c (.stop .velar .voiceless),.c .v,B008.oral .i,.c (.stop .labial .voiceless)]

def log := Markers.parse (.affix false false) taught

/-- Restricted to the two dictionaries below. The alignment lemma checks
every retained sound and every marker used by the computation. -/
def project : B008.Phone → Option Phone
  | .c .v => some (.p .v)
  | .c .s => some (.p .s)
  | .v .i _ false => some (.p .i)
  | .v .a _ false => some (.p .a)
  | .v .au _ false => some (.p .au)
  | _ => none

def common := (Markers.audible log).filterMap project

def krt : B126.Affix :=
  let tags := (Markers.deleted log).filterMap fun p =>
    match p with
    | .c (.stop .velar .voiceless) => some Sound.k
    | .c (.stop .labial .voiceless) => some Sound.p
    | _ => none
  ⟨.krt,tags,common.dropLast⟩

def teaching : Count → List B008.Phone
  | .sg => Address.taught
  | .du => [B008.oral .au]
  | .pl => [.c (.stop .palatal .voiced),B008.oral .a,.c .s]

def suffix (n : Count) : Form :=
  (Markers.audible (Markers.parse Address.domain (teaching n))).filterMap project

def text (f : Form) := Nasal.spell (f.map Grammar.Phonemes.from126)

theorem alignment (n : Count) :
    Markers.source log = taught ∧ Markers.spell taught = "kvip" ∧
    Markers.spell (Markers.deleted log) = "kp" ∧
    Markers.spell (Markers.audible log) = text common ∧
    krt = LexicalChanges.kvip ∧
    Markers.spell (teaching n) = Nominal.recorded .nom n ∧
    Markers.spell (B008.surface Address.domain (teaching n)) = text (suffix n) := by
  cases n <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def onset : Root → Phone
  | .su => .p .«ṣ»
  | .ci => .p .c
  | .bhu => .p .bh

def vowel : Root → Phone
  | .su => .p .u
  | .ci => .p .i
  | .bhu => .uu

def initial (r : Root) : LexicalChanges.Initial :=
  ⟨.lexicalRoot,onset r,[vowel r],[.p .s,vowel r]⟩

def first (r : Root) (dental : Bool) : Phone := if dental then .p .s else onset r

def trial (r : Root) (d : Bool) : TukSite :=
  ⟨[first r d],vowel r,.internal,true,krt,[first r d,vowel r,.p .t]⟩

structure Edge where
  left : Form
  last : Phone

def Edge.sounds (e : Edge) := e.left ++ [e.last]

def edge (r : Root) (d t : Bool) : Edge :=
  if t then ⟨[first r d,vowel r],.p .t⟩ else ⟨[first r d],vowel r⟩

def vi (e : Edge) : ViSite := ⟨e.sounds,krt.family,common,krt.body,e.sounds⟩

def ending (e : Edge) (n : Count) : LossSite :=
  let name := Nominal.notationOf (Nominal.recorded .nom n)
  ⟨e.left,e.last,.neither,if name == "su" then .su else .other,false,
    (suffix n).headD (.p .s),(suffix n).tail,(vi e).out⟩

private theorem vi_ok (e : Edge) : LexicalChanges.LostVi (vi e) := ⟨rfl,rfl,rfl,rfl⟩

structure Trace where
  num : Count
  dental : Bool
  tuk : Bool
  drop : Bool
  deriving DecidableEq, Repr

def changes (r : Root) (n : Count) : Trace :=
  let d := LexicalChanges.lowerS (initial r)
  let t := LexicalChanges.krtT (trial r d)
  let e := edge r d t
  ⟨n,d,t,LexicalChanges.loss68 (ending e n)⟩

def current (r : Root) (h : Trace) := edge r h.dental h.tuk

def Licensed (r : Root) (h : Trace) :=
  (h.dental = true ↔ LexicalChanges.DentalS (initial r)) ∧
  (h.tuk = true ↔ LexicalChanges.Tuk (trial r h.dental)) ∧
  LexicalChanges.LostVi (vi (current r h)) ∧
  (h.drop = true ↔ LexicalChanges.EndingLoss (ending (current r h) h.num))

private theorem same (a b : Bool) : (a = true ↔ b = true) ↔ a = b := by
  cases a <;> cases b <;> decide

theorem licensed_iff (r : Root) (h : Trace) : Licensed r h ↔ h = changes r h.num := by
  rcases h with ⟨n,d,t,s⟩
  simp only [Licensed,← LexicalChanges.exactDentalS.iff_spec,← LexicalChanges.exactKrtT.iff_spec,
    ← LexicalChanges.exactEnding.iff_spec,vi_ok,true_and,same,current,changes,Trace.mk.injEq]
  apply and_congr_right
  intro hd
  rw [hd]
  apply and_congr_right
  intro ht
  rw [ht]

/-- In a valid trace the endpoint test occurs after complete loss of v. -/
def visible (x : Scene) (h : Trace) :=
  let e := current x.root h
  companionText x ++ text ((vi e).out ++ if h.drop then [] else suffix h.num)

def pause (w : String) : String :=
  let b := w.data.dropLast
  if w.data.getLast? == some 's' && Pause.ruRun ⟨b,'s',true,(b,.ru)⟩ &&
      Pause.visargaRun ⟨b,.ru,.pause,b ++ ['ḥ']⟩ then String.mk (b ++ ['ḥ']) else w

def Paused (u w : String) :=
  (u.data.getLast? ≠ some 's' ∧ w = u) ∨
  (u.data.getLast? = some 's' ∧ ∃ m : List Char × B191.Phone,
    Pause.Ru ⟨u.data.dropLast,'s',true,m⟩ ∧ Pause.Visarga ⟨m.1,m.2,.pause,w.data⟩)

theorem pause_iff (u w : String) : Paused u w ↔ w = pause u := by
  simp only [Paused,← Pause.exactRu.iff_spec,← Pause.exactVisarga.iff_spec,Pause.pausal_iff,
    pause,(Pause.ordinary u.data.dropLast).1,(Pause.ordinary u.data.dropLast).2,
    Bool.and_true,beq_iff_eq]
  cases w
  by_cases last : u.data.getLast? = some 's' <;> simp [last]

def Derives (x : Scene) (h : Trace) (w : String) :=
  Reading x ∧ Nominal.Numbered x.people h.num ∧ Licensed x.root h ∧ Paused (visible x h) w

def run (x : Scene) : List (Trace × String) :=
  if eligible x then
    (NumberCase.number? x.people).toList.flatMap fun n =>
      let h := changes x.root n
      if LexicalChanges.loseVi (vi (current x.root h)) then [(h,pause (visible x h))] else []
  else []

theorem reduced (x : Scene) :
    run x = if eligible x then
      ((NumberCase.number? x.people).map fun n =>
        let h := changes x.root n
        (h,pause (visible x h))).toList else [] := by
  have ok (e : Edge) := (LexicalChanges.exactVi.iff_spec (vi e)).mpr (vi_ok e)
  unfold run
  split
  · cases NumberCase.number? x.people <;> simp [ok]
  · rfl

-- connects: Panini.Certified.RecurringActs | Panini.Certified.LexicalChanges | exact | Restrict the agent proposal, then take the actual marked kvip through tuk and v loss to the selected nominative.
-- connects: Panini.Whole.Address | Panini.Certified.Pause | exact | The su marker record leaves an s which only reaches the pausal ru rule when the newly exposed edge licenses retention.
theorem exact (x : Scene) (h : Trace) (w : String) :
    (h,w) ∈ run x ↔ Derives x h w := by
  rw [reduced]
  simp only [Derives,licensed_iff,pause_iff,← Nominal.column,← eligible_iff]
  split
  · rename_i a
    simp only [a,true_and,Option.mem_toList,Option.mem_def,Option.map_eq_some',Prod.mk.injEq]
    constructor
    · rintro ⟨n,m,rfl,rfl⟩
      exact ⟨m,rfl,rfl⟩
    · rintro ⟨m,e,rfl⟩
      exact ⟨h.num,m,e.symm,by rw [← e]⟩
  · rename_i a
    simp [a]

def Accepts (x : Scene) := Reading x ∧ 0 < x.people

theorem progress (x : Scene) : Accepts x ↔ ∃ h w, Derives x h w := by
  constructor
  · rintro ⟨a,p⟩
    cases num : NumberCase.number? x.people with
    | none => exact ((Nat.ne_of_gt p) ((NumberCase.count_iff _).1.mp num)).elim
    | some n =>
      let h := changes x.root n
      exact ⟨h,pause (visible x h),a,(Nominal.column _ n).mp num,
        (licensed_iff ..).mpr rfl,(pause_iff ..).mpr rfl⟩
  · rintro ⟨h,_,a,m,_⟩
    refine ⟨a,?_⟩
    cases k : h.num <;> rw [k] at m <;> simp only [Nominal.Numbered] at m <;> omega

def grammar : Pass Scene Trace String := ⟨Accepts,Derives,run,exact,progress⟩

/-- All scans are structural on input strings or fixed citations. One
column, three Boolean tests and one pausal edit allow at most one path. -/
theorem bound (x : Scene) : (run x).length ≤ 1 := by
  rw [reduced]
  split
  · cases NumberCase.number? x.people <;> simp
  · decide

theorem endpoint {x : Scene} {h : Trace} {w : String} (d : Derives x h w) :
    (h.dental = true ↔ x.root = .su) ∧ (h.tuk = true ↔ x.root ≠ .bhu) ∧
    (h.drop = true ↔ x.root ≠ .bhu ∧ x.people = 1) := by
  have k := (licensed_iff ..).mp d.2.2.1
  have m : h.num = .sg ↔ x.people = 1 := by
    have hn := d.2.1
    cases e : h.num <;> rw [e] at hn <;> simp [Nominal.Numbered] at hn ⊢ <;> omega
  rw [← m]
  generalize h.num = n at k
  rw [k]
  cases x.root <;> cases n <;> decide +kernel

/-- The singular loss changes its applicability if one inspects the bare
vowel instead of the augmented edge. This only compares sites and does
not license adding t to a long root. -/
theorem contact (r : Root) (d : Bool) :
    ¬ LexicalChanges.EndingLoss (ending (edge r d false) .sg) ∧
      LexicalChanges.EndingLoss (ending (edge r d true) .sg) := by
  rw [← LexicalChanges.exactEnding.iff_spec,← LexicalChanges.exactEnding.iff_spec]
  cases r <;> cases d <;> decide +kernel

/-- Recover the nominal column from the end of a derived word alone.
This is a projection on the stated language, not a general word validator. -/
def readNumber (w : String) : Option Count :=
  match w.data.reverse with
  | 't' :: _ | 'ḥ' :: 'ū' :: _ => some .sg
  | 'u' :: 'a' :: _ => some .du
  | 'ḥ' :: 'a' :: _ => some .pl
  | _ => none

private def leftMember : Root → String
  | .su => "soma"
  | .ci => "agni"
  | .bhu => "prati"

private theorem member {x : Scene} (r : Reading x) : companionText x = leftMember x.root := by
  have h := r.2
  cases e : x.root <;> rw [e] at h
  · obtain ⟨_,_,k⟩ := h
    simp [companionText,k,leftMember]
  · obtain ⟨_,_,k⟩ := h
    simp [companionText,k,leftMember]
  · simp [companionText,h.1,leftMember]

theorem readback {x : Scene} {h : Trace} {w : String} (d : Derives x h w) :
    readNumber w = some h.num := by
  have t := (licensed_iff ..).mp d.2.2.1
  rw [(pause_iff ..).mp d.2.2.2]
  generalize h.num = n at t ⊢
  rw [t,visible,member d.1]
  cases x.root <;> cases n <;> rfl

theorem no_syncretism {x y : Scene} {w : String}
    (hx : w ∈ grammar.outputs x) (hy : w ∈ grammar.outputs y) :
    NumberCase.number? x.people = NumberCase.number? y.people := by
  obtain ⟨h,dh⟩ := (grammar.realizes ..).mp hx
  obtain ⟨k,dk⟩ := (grammar.realizes ..).mp hy
  have dx : Derives x h w := dh
  have dy : Derives y k w := dk
  rw [(Nominal.column ..).mpr dx.2.1,(Nominal.column ..).mpr dy.2.1,
    ← readback dx,← readback dy]

def pressing : Scene := ⟨.su,.nominal "soma" .object .particular,1,.past,.agent,none,false⟩
def piling : Scene := {pressing with root := .ci, companion := .nominal "agni" .object .particular}
def surety : Scene :=
  {root := .bhu,companion := .preverb "prati",people := 1,time := .present,
   parties := some (.debtor,.creditor),security := true}

theorem paradigms :
    grammar.outputs pressing = ["somasut"] ∧
    grammar.outputs {pressing with people := 2} = ["somasutau"] ∧
    grammar.outputs {pressing with people := 7} = ["somasutaḥ"] ∧
    grammar.outputs piling = ["agnicit"] ∧
    grammar.outputs {piling with people := 2} = ["agnicitau"] ∧
    grammar.outputs {piling with people := 3} = ["agnicitaḥ"] ∧
    grammar.outputs surety = ["pratibhūḥ"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem rejects :
    run {pressing with time := .present} = [] ∧
    run {piling with denotes := .object} = [] ∧
    run {piling with companion := .nominal "agni" .instrument .particular} = [] ∧
    run {piling with people := 0} = [] ∧
    run {surety with security := false} = [] ∧
    run {surety with parties := some (.creditor,.creditor)} = [] ∧
    "somaṣut" ∉ grammar.outputs pressing ∧ "somasutaḥ" ∉ grammar.outputs pressing ∧
    "agnici" ∉ grammar.outputs piling ∧ "agnicitḥ" ∉ grammar.outputs piling ∧
    "pratibhūt" ∉ grammar.outputs surety ∧ "pratibhū" ∉ grammar.outputs surety := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [paradigms.1,paradigms.2.2.2.1,paradigms.2.2.2.2.2.2]
  decide

theorem overridden :
    let x := {pressing with companion := .nominal "surā" .object .particular}
    RecurringActs.generalKvip (RecurringActs.attach (frame x) "kvip") = true ∧
    RecurringActs.press (RecurringActs.vetoTrial (frame x) "kvip") = true ∧
    run x = [] := ⟨rfl,rfl,rfl⟩

end Panini.Whole.FinalLoss
