import Panini.Whole.VerbVoiceSelection
import Panini.Certified.ItMarkers

/-!
# From the agent of a reciprocal act to the ordered liṭ replacements

Consider a simple agent use at a finite liṭ position. Compare the task
exchange grant with both its prohibitions, the independent grants for
ḍukrīñ and dāñ, principal result for those same ñit roots, the spoken
indication option and the residue. The control class has none of these
lexical or marker privileges. Assume no additional pada grounds. The
party controlling agreement supplies the owner comparison for an opening
and the recipient test for the result. As in B009, all assignments of
tasks and linked words concern this act, including tasks of individual
members of a group. The result ledger can include other events.

At 3.4.81 and 82 check proposed *whole* ordered tables, consulting the
approved pairs at the actual tiṅ citation. At 82 also check continuation
of liṭ from 81. This is conditional on a supplied textual analysis under
the marked readings of 1.3.10–11 in Certified.ItMarkers. No traditional
accent location is reconstructed here. Missing evidence prevents a
derivation by the affected table alone. In particular it never licenses
a fallback to a lower priority replacement or a different series.
The result retains the source occurrence and the ending at the local
replacement stage of Certified.AgreementEndings, before stem work or
further phonology. The perfect setting is supplied, not inferred.

Readings and contrasts follow Certified.ItMarkers at 1.3.14–16, 18
and 20, Certified.ActiveChoice at 72 and 77, and the ordered whole
substitutions in Certified.AgreementEndings at 3.4.79–82. Kāśikā
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.20.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
-/

namespace Panini.Whole.InheritedVoice
open Batch Grammar Certified ItMarkers
open B018 (Pada)
open VerbVoiceSelection (resolve resolve_iff issue issue_iff)

inductive Base where
  | buy | give | other
  deriving DecidableEq

def Base.root : Base → B009.Root
  | .buy => .kriBuy
  | .give => .daGive
  | .other => .other

structure Event where
  base : Base
  actor : Personal.Party := ⟨1,1⟩
  pronoun : Option B018.Associate := none
  left : List B009.Left := []
  act : Act := .other
  tasks : List (Nat × Nat) := []
  senses : List Meaning := []
  preverbSenses : List Meaning := []
  linked : List String := []
  token : Nat := 0
  facts : List (Nat × ActiveChoice.Fact) := []

def slot (a : Personal.Agreement) : B009.Slot :=
  ⟨match a.person with
   | .prathama => .prathama | .madhyama => .madhyama | .uttama => .uttama,
   match a.number with
   | .eka => .singular | .dvi => .dual | .bahu => .plural⟩

def ask (a : Personal.Agreement) : Selection :=
  ⟨.finite (slot a),.tang (B009.ending (slot a))⟩

theorem middle_ask (a : Personal.Agreement) : middle (ask a) :=
  .inr ⟨_,congrArg Target.finite ((B009.ending_iff _ _).mp rfl).symm,rfl⟩

/-! ## Bilateral action, then two independent objections

Project just the tasks for the prima facie decision. Both objections
inspect the full record. The result agrees with simultaneous evaluation
of 14 on the full record, even if both prohibitions hold. -/

def trade (x : Event) : Exchange :=
  ⟨.agent,x.tasks,x.senses,x.preverbSenses,x.linked⟩

def reciprocalGrant (x : Event) (a : Personal.Agreement) :=
  exchange (⟨.agent,x.tasks,[],[],[]⟩,ask a) &&
    !(objectTo classVeto (trade x,.barExchangeMiddle) ||
      objectTo explicitVeto (trade x,.barExchangeMiddle))

def Reversed (x : Event) :=
  ∃ i j, i ≠ j ∧ (i,j) ∈ x.tasks ∧ (j,i) ∈ x.tasks

def Reciprocal (x : Event) :=
  Reversed x ∧ ¬ classSpec (trade x) ∧ ¬ explicitSpec (trade x)

theorem reciprocal_iff (x : Event) (a : Personal.Agreement) :
    reciprocalGrant x a = true ↔ Reciprocal x := by
  have first : exchange (⟨.agent,x.tasks,[],[],[]⟩,ask a) = true ↔ Reversed x := by
    simp [exactExchange.iff_spec,exchangeSpec,reverseTasks,classSpec,explicitSpec,
      middle_ask,Reversed]
  have task : reverseTasks (trade x) ↔ Reversed x := by simp [reverseTasks,trade,Reversed]
  simp only [reciprocalGrant,Bool.and_eq_true,first,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    Bool.or_eq_true,exactMotion.iff_spec,exactExplicit.iff_spec,objectionSpec,
    task,and_true,not_or,Reciprocal]
  exact and_congr_right fun h => by simp [h]

theorem staging (x : Event) (a : Personal.Agreement) :
    reciprocalGrant x a = exchange (trade x,ask a) := by
  apply Bool.eq_iff_iff.mpr
  simp [reciprocal_iff,exactExchange.iff_spec,exchangeSpec,middle_ask,Reciprocal,
    reverseTasks,trade,Reversed]

def Near (x : Event) (p : B009.Preverb) :=
  ∃ k rest, x.left = List.replicate k .augment ++ .upasarga p :: rest

def Lexical (x : Event) :=
  (x.base = .buy ∧ (Near x .pari ∨ Near x .vi ∨ Near x .ava)) ∨
  (x.base = .give ∧ Near x .aa ∧
    (x.act = .other ∨ ∃ n, x.act = .opening (.bodily n) ∧ n ≠ x.actor.id))

def verb (x : Event) (a : Personal.Agreement) : Verb :=
  {root := x.base.root,left := x.left,ask := ask a}

def lexicalGrant (x : Event) (a : Personal.Agreement) :=
  buy (verb x a) || ItMarkers.take ⟨verb x a,x.actor.id,x.act⟩

theorem lexical_iff (x : Event) (a : Personal.Agreement) :
    lexicalGrant x a = true ↔ Lexical x := by
  have b : x.base.root = .kriBuy ↔ x.base = .buy := by cases x.base <;> decide
  have g : x.base.root = .daGive ↔ x.base = .give := by cases x.base <;> decide
  simp [lexicalGrant,exactBuy.iff_spec,exactGiving.iff_spec,buySpec,takeSpec,
    lexicalSpec,verb,middle_ask,b,g,precedes,Lexical,Near]

/-! ## A word about the result can reopen just the ñit ground -/

def benefit (x : Event) (a : Personal.Agreement) : ActiveChoice.Query :=
  {stem := .plain .other,actor := x.actor.id,event := x.token,facts := x.facts,
   marks := if x.base = .other then [] else [.nya],
   candidate := .ting (VerbVoiceSelection.cell a .atmane)}

def Principal (x : Event) (i : Nat) :=
  (x.token,ActiveChoice.Fact.principal i x.actor.id) ∈ x.facts

def Spoken (x : Event) :=
  ∃ i, Principal x i ∧ (x.token,ActiveChoice.Fact.cue i x.actor.id) ∈ x.facts

def Required (x : Event) :=
  Reciprocal x ∨ Lexical x ∨ (x.base ≠ .other ∧ (∃ i, Principal x i) ∧ ¬Spoken x)

def Optional (x : Event) := x.base ≠ .other ∧ Spoken x

def required (x : Event) (a : Personal.Agreement) :=
  reciprocalGrant x a || lexicalGrant x a ||
    ActiveChoice.benefitMiddle ActiveChoice.marked (benefit x a)

def optional (x : Event) (a : Personal.Agreement) :=
  ActiveChoice.both ActiveChoice.explicitWord (benefit x a)

open ActiveChoice in
private theorem benefit_tests (x : Event) (a : Personal.Agreement) :
    Middle (benefit x a) ∧ (MarkedBase (benefit x a) ↔ x.base ≠ .other) := by
  refine ⟨⟨rfl,.inl ⟨_,rfl,VerbVoiceSelection.high a⟩⟩,?_⟩
  cases h : x.base <;> simp [MarkedBase,benefit,h]

open ActiveChoice in
theorem required_iff (x : Event) (a : Personal.Agreement) :
    required x a = true ↔ Required x := by
  obtain ⟨m,b⟩ := benefit_tests x a
  simp only [required,Bool.or_eq_true,reciprocal_iff,lexical_iff,exactMarked.iff_spec,
    ForActor,m,b,and_true,or_assoc]
  rfl

open ActiveChoice in
theorem optional_iff (x : Event) (a : Personal.Agreement) :
    optional x a = true ↔ Optional x := by
  obtain ⟨m,b⟩ := benefit_tests x a
  simp only [optional,exactWord.iff_spec,Explicit,m,b,or_true,and_true]
  simp [ApaVad,NicBase,Control,Bare,benefit,Optional,WordEvidence,Has,Spoken,Principal]

def series (x : Event) (a : Personal.Agreement) :=
  resolve x.token a (required x a) (optional x a) false

def Licensed (x : Event) : Pada → Prop
  | .atmane => Required x ∨ Optional x
  | .parasmai => ¬Required x

theorem series_iff (x : Event) (a : Personal.Agreement) (p : Pada) :
    p ∈ series x a ↔ Licensed x p := by
  rw [series,resolve_iff (required_iff x a) (optional_iff x a) (D := False) (by simp)]
  cases p <;> simp [VerbVoiceSelection.Allowed,Licensed]

/-! ## A marked transmission of 3.4.81–82

The two tables have different ranges. In particular 81 never pairs
the intervening ātām. The inherited term and the two pairing signs
are independent observations supplied by textual analysis. -/

structure Table where
  signs : Signs
  rows : List (String × String)

structure Text where
  middle : Table
  active : Table
  litSigns : Signs
  last : Nat

def carry (t : Text) : Inheritance := ⟨[⟨"liṭ",81,t.last,t.litSigns⟩],82,"liṭ"⟩

def Signed (s : Signs) := ∃ p, (p,B008.Accent.svarita) ∈ s

def Continued (t : Text) := 82 ≤ t.last ∧ Signed t.litSigns

theorem continued_iff (t : Text) : inheritTerm (carry t) = true ↔ Continued t := by
  simp [exactInheritance.iff_spec,inheritanceSpec,carry,Continued,Signed]

def short (t : Text) : Pairing :=
  ⟨t.middle.signs,"ta",["jha"],"eś",["irec"],t.middle.rows⟩

def long (t : Text) : Pairing :=
  ⟨t.active.signs,"tip",(B018.tingNames.toList.take 9).tail,
    "ṇal",AgreementEndings.series.tail,t.active.rows⟩

def Ordered (b : Table) (before after : List String) :=
  Signed b.signs ∧ b.rows.map Prod.fst = before ∧ b.rows.map Prod.snd = after

def Two (t : Text) := Ordered t.middle ["ta","jha"] ["eś","irec"]

def Nine (t : Text) :=
  Ordered t.active (B018.tingNames.toList.take 9) AgreementEndings.series

def readTable (q : Pairing) (source : String) :=
  if pair q then (q.out.lookup source).toList else []

private theorem read_iff (q : Pairing) (s w : String) :
    w ∈ readTable q s ↔ pairingSpec q ∧
      w ∈ (((q.head :: q.more).zip (q.later :: q.rest)).lookup s).toList := by
  unfold readTable
  split
  · next h =>
    have g := (exactAssignment.iff_spec q).mp h
    rw [and_iff_right g,List.zip_of_prod g.2.1 g.2.2]
  · next h => simp [mt (exactAssignment.iff_spec q).mpr h]

def cell (p : Pada) (e : Agreement.Ending) : AgreementEndings.Cell :=
  ⟨.lit,Personal.to62 p,Personal.person62 e.person,Personal.number62 e.number⟩

def ordinary (k : AgreementEndings.Middle) (e : Agreement.Ending) : List String :=
  let m := AgreementEndings.middle (cell .atmane e)
  if m.1 = k then [m.2] else []

open AgreementEndings (middleRun middleSpec) in
private theorem ordinary_iff (k : AgreementEndings.Middle) (e : Agreement.Ending) (w : String) :
    w ∈ ordinary k e ↔ middleSpec k ⟨cell .atmane e,w⟩ := by
  have step : middleRun k ⟨cell .atmane e,w⟩ = true ↔ middleSpec k ⟨cell .atmane e,w⟩ := by
    cases k
    · exact AgreementEndings.exactTi.iff_spec _
    · exact AgreementEndings.exactThas.iff_spec _
    · exact AgreementEndings.exactPerfectMiddle.iff_spec _
  rw [← step]
  have a : (cell .atmane e).mode.marker = some 'ṭ' := rfl
  have b : (cell .atmane e).pada = .atma := rfl
  simp only [middleRun,a,b,beq_self_eq_true,Bool.true_and,beq_iff_eq,ordinary]
  cases AgreementEndings.middle (cell .atmane e) with
  | mk j s =>
    by_cases h : j = k
    · simp [h,eq_comm]
    · simp [h]

private theorem short_iff (t : Text) (u : B018.Person) (n : B018.Vacana) (w : String) :
    let e := Agreement.make .atmane u n
    w ∈ readTable (short t) e.citation ↔
      Two t ∧ AgreementEndings.middleSpec .perfect ⟨cell .atmane e,w⟩ := by
  dsimp only
  rw [read_iff,← ordinary_iff]
  refine and_congr Iff.rfl ?_
  cases u <;> cases n <;> rfl

private theorem long_iff (t : Text) (u : B018.Person) (n : B018.Vacana) (w : String) :
    let e := Agreement.make .parasmai u n
    w ∈ readTable (long t) e.citation ↔
      Nine t ∧ AgreementEndings.perfectSpec ⟨cell .parasmai e,w⟩ := by
  dsimp only
  rw [read_iff,← AgreementEndings.exactPerfectActive.iff_spec,AgreementEndings.test_iff]
  refine and_congr Iff.rfl ?_
  cases u <;> cases n <;> rfl

def finish (t : Text) (p : Pada) (e : Agreement.Ending) : List String :=
  match p with
  | .atmane => ordinary .ti e ++ ordinary .thas e ++ readTable (short t) e.citation
  | .parasmai =>
    if inheritTerm (carry t) then readTable (long t) e.citation else []

def Replacement (t : Text) (p : Pada) (e : Agreement.Ending) (w : String) :=
  let q : AgreementEndings.Ask _ _ := ⟨cell p e,w⟩
  match p with
  | .atmane => AgreementEndings.middleSpec .ti q ∨ AgreementEndings.middleSpec .thas q ∨
      (Two t ∧ AgreementEndings.middleSpec .perfect q)
  | .parasmai => Continued t ∧ Nine t ∧ AgreementEndings.perfectSpec q

theorem finish_iff (t : Text) (p : Pada) (u : B018.Person) (n : B018.Vacana) (w : String) :
    let e := Agreement.make p u n
    w ∈ finish t p e ↔ Replacement t p e w := by
  cases p
  · simp only [finish,Replacement]
    split
    · next h =>
      rw [and_iff_right ((continued_iff t).mp h)]
      exact long_iff t u n w
    · next h => simp [mt (continued_iff t).mpr h]
  · simp only [finish,Replacement,List.mem_append,ordinary_iff,short_iff,or_assoc]

def derive (t : Text) (x : Event) : List (Pada × Agreement.Ending × String) :=
  (issue x.actor x.pronoun (series x)).flatMap fun z =>
    (finish t z.1 z.2).map fun w => (z.1,z.2,w)

def Reading (t : Text) (x : Event) (p : Pada) (e : Agreement.Ending) (w : String) :=
  Agreement.CertifiedChoice x.actor x.pronoun p e ∧ Licensed x p ∧ Replacement t p e w

-- connects: Panini.Certified.ItMarkers | Panini.Certified.AgreementEndings | sound_complete | Use the resulting series and tiṅ occurrence to address the validated ordered substitutions at liṭ.
-- connects: Panini.Certified.ItMarkers | Panini.Certified.ActiveChoice | sound_complete | An independent lexical or exchange obligation can close the spoken indication option for the same actor.
theorem sound_complete (t : Text) (x : Event) (p : Pada) (e : Agreement.Ending) (w : String) :
    (p,e,w) ∈ derive t x ↔ Reading t x p e w := by
  have core : (p,e,w) ∈ derive t x ↔
      (p,e) ∈ issue x.actor x.pronoun (series x) ∧ w ∈ finish t p e := by
    simp only [derive,List.mem_flatMap,List.mem_map,Prod.exists,Prod.mk.injEq]
    constructor
    · rintro ⟨_,_,h,_,g,rfl,rfl,rfl⟩
      exact ⟨h,g⟩
    · rintro ⟨h,g⟩
      exact ⟨p,e,h,w,g,rfl,rfl,rfl⟩
  rw [core,issue_iff,series_iff,Reading,and_assoc]
  apply and_congr_right
  intro h
  rw [((Agreement.controls ..).mp h).2]
  exact and_congr_right' (finish_iff ..)

/-! ## When can one actor actually receive both replacements?

At a fixed series, having a source occurrence is insufficient if a
required correspondence lacks its warrant. The middle dual of the
first triplet and all of the two remaining triplets need no table. -/

def Supplied (t : Text) (a : Personal.Agreement) : Pada → Prop
  | .parasmai => Continued t ∧ Nine t
  | .atmane => (a.person = .prathama ∧ a.number ≠ .dvi) → Two t

private theorem supplied_iff (t : Text) (a : Personal.Agreement) (p : Pada) :
    (∃ w, Replacement t p (Agreement.make p a.person a.number) w) ↔ Supplied t a p := by
  rcases a with ⟨u,n⟩
  cases p <;> cases u <;> cases n <;>
    simp [Replacement,Supplied,AgreementEndings.middleSpec,AgreementEndings.perfectSpec,
      AgreementEndings.Cell.index,AgreementEndings.Tit,AgreementEndings.series,cell,
      Personal.to62,Personal.person62,Personal.number62,Agreement.make]

def Available (t : Text) (x : Event) (p : Pada) :=
  ∃ e w, (p,e,w) ∈ derive t x

theorem available_iff (t : Text) {x : Event} {a : Personal.Agreement}
    (h : Personal.controller x.actor x.pronoun = some a) (p : Pada) :
    Available t x p ↔ Licensed x p ∧ Supplied t a p := by
  rw [← supplied_iff]
  constructor
  · rintro ⟨e,w,k⟩
    obtain ⟨c,v,r⟩ := (sound_complete ..).mp k
    obtain ⟨j,eq⟩ := (Agreement.controls ..).mp c
    rw [Option.some.inj (h.symm.trans j)]
    exact ⟨v,w,by rwa [eq] at r⟩
  · rintro ⟨v,w,r⟩
    exact ⟨Agreement.make p a.person a.number,w,(sound_complete ..).mpr
      ⟨(Agreement.controls ..).mpr ⟨h,rfl⟩,v,r⟩⟩

/-- An explicit word for this result restores the alternative precisely
outside independent obligations, provided both correspondences needed
at the actual slot can be established. -/
theorem coexist (t : Text) {x : Event} {a : Personal.Agreement}
    (h : Personal.controller x.actor x.pronoun = some a) :
    Available t x .parasmai ∧ Available t x .atmane ↔
      Optional x ∧ ¬ Reciprocal x ∧ ¬ Lexical x ∧ Continued t ∧ Nine t ∧
      ((a.person = .prathama ∧ a.number ≠ .dvi) → Two t) := by
  rw [available_iff t h,available_iff t h]
  simp only [Licensed,Supplied]
  constructor
  · rintro ⟨⟨nr,c,n⟩,m,g⟩
    exact ⟨m.resolve_left nr,fun r => nr (.inl r),fun l => nr (.inr (.inl l)),c,n,g⟩
  · rintro ⟨o,nr,nl,c,n,g⟩
    refine ⟨⟨?_,c,n⟩,.inr o,g⟩
    rintro (r|l|d)
    · exact nr r
    · exact nl l
    · exact d.2.2 o.2

/-! ## Contrasts at actual citations

The signs below witness the marked reading for testing. They are
sample loci only. The opening contrast follows the owner distinction
of 1.3.20, and the extra harm in the exchange contrast comes only
from a preverb as distinguished in Certified.ItMarkers at 1.3.15. -/

private def sign : Signs := [(B008.oral .i,.svarita)]

private def received : Text :=
  ⟨⟨sign,[("ta","eś"),("jha","irec")]⟩,
   ⟨sign,(B018.tingNames.toList.take 9).zip AgreementEndings.series⟩,sign,82⟩

private def forms (x : Event) (t : Text := received) :=
  (derive t x).map fun z => (z.2.1.citation,z.2.2)

private def swap : Event :=
  {base := .other,actor := ⟨1,3⟩,tasks := [(7,9),(9,7)],preverbSenses := [.harm]}

example :
    forms swap = [("jha","irec")] ∧
    forms {swap with tasks := [(7,9)]} = [("jhi","us")] ∧
    forms {swap with senses := [.harm]} = [("jhi","us")] ∧
    forms {swap with senses := [.hasaKind]} = [("jhi","us")] ∧
    forms {swap with linked := ["paraspara"]} = [("jhi","us")] ∧
    forms {swap with linked := ["anyonya"],senses := [.motion]} = [("jhi","us")] := by decide

private def buying : Event :=
  {base := .buy,facts := [(0,.principal 7 1),(0,.cue 7 1)]}

example :
    forms buying = [("tip","ṇal"),("ta","eś")] ∧
    forms {buying with facts := [(0,.principal 7 1),(2,.cue 7 1)]} = [("ta","eś")] ∧
    forms {buying with left := [.augment,.upasarga .pari]} = [("ta","eś")] ∧
    forms {buying with left := [.separateWord,.upasarga .pari]} =
      [("tip","ṇal"),("ta","eś")] ∧
    forms {swap with
      base := .buy,left := [.upasarga .vi],linked := ["itaretara"],senses := [.harm]} =
        [("jha","irec")] := by decide

private def opening : Event :=
  {base := .give,left := [.upasarga .aa,.upasarga .vi],act := .opening (.bodily 1)}

example :
    forms opening = [("tip","ṇal")] ∧
    forms {opening with actor := ⟨2,1⟩} = [("ta","eś")] ∧
    forms {opening with act := .opening .external} = [("tip","ṇal")] ∧
    forms {opening with act := .other} = [("ta","eś")] ∧
    forms {opening with facts := [(0,.principal 7 1)]} = [("ta","eś")] := by decide

private def crossed : Text := {received with middle := ⟨sign,[("ta","irec"),("jha","eś")]⟩}

example :
    forms buying crossed = [("tip","ṇal")] ∧
    forms swap crossed = [] ∧
    forms buying {received with last := 81} = [("ta","eś")] ∧
    forms buying {received with litSigns := []} = [("ta","eś")] ∧
    forms buying {received with active := {received.active with signs := []}} = [("ta","eś")] ∧
    forms buying {received with active := ⟨sign,received.active.rows.take 6⟩} = [("ta","eś")] := by
  decide

example :
    forms {buying with actor := ⟨1,2⟩} crossed = [("tas","atus"),("ātām","āte")] ∧
    forms {buying with pronoun := some ⟨.yusmad,1,.understood⟩} crossed =
      [("sip","thal"),("thās","se")] ∧
    forms {buying with pronoun := some ⟨.asmad,1,.understood⟩} =
      [("mip","ṇal"),("iṭ","e")] ∧
    forms {buying with actor := ⟨1,0⟩} = [] := by decide

end Panini.Whole.InheritedVoice
