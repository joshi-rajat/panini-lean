import Panini.Whole.WeakGrade
import Panini.Certified.LexicalChanges
import Panini.Certified.StemChanges
import Panini.Certified.ConsonantChoice
import Panini.Certified.Pause
import Panini.Certified.Sibilants

/-!
# The person left behind by deletion in the imperfect of cakās

Unprefixed cakās 'shine', ordinary agentive parasmaipada laṅ, śap selected,
no prohibition. One coreferential expression, either understood at pause
or immediately following the verb in saṃhitā. Here the nonpersonal
expression is specifically bhavān, the yuṣmad expression tvam. Both are
supplied nominatives. First person and nonsingular cells are outside the
fragment. The output is unaccented IAST, with the two words joined in
continuous speech. No derivation of the pronouns, Vedic options, additional
doubling or changes internal to the following word.

WeakGrade's address and ending proofs work independently of its yu and
ūrṇu grades. We reuse only that interface. Its remaining t or s now feeds
6.1.68. Although the resulting phonemes coincide, the old citation survives
and controls an exception to ordinary ru. LongFinal concerns nominal dhur.

Kāśikā 8.2.73 cites acakād bhavān. Nyāsa identifies adādi, laṅ, tip,
śap-luk and halṅyādi loss. Bālamanoramā gives acakāt and acakād at pause.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.73.htm
Kāśikā 8.2.74 lists acakāḥ tvam and acakāt tvam. Nyāsa explicitly carries
the visarga on to s before t. The isolated second-person set is predicted.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.74.htm
For the two successive losses see Kāśikā on itas ca and halṅyābbhyaḥ.
The cross-reference in Nyāsa calls the latter 6.1.66, here numbered 6.1.68.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.100.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
-/
namespace Panini.Whole.EndPerson

open Batch Grammar Certified
open WeakGrade (Address)
open B018 (Realization)

structure Input where
  actor : Personal.Party
  stem : B018.Stem
  speech : Realization
  group : RootChanges.Class := .adadi

def associate (q : Input) : Option B018.Associate :=
  some ⟨q.stem,q.actor.id,q.speech⟩

def address (r : WeakGrade.Row) : Address := ⟨.imperfect,⟨r,.one⟩⟩

def decodeRow : Personal.Agreement → Option WeakGrade.Row
  | ⟨.prathama,.eka⟩ => some .third
  | ⟨.madhyama,.eka⟩ => some .second
  | _ => none

theorem decode_iff (a : Personal.Agreement) (r : WeakGrade.Row) :
    decodeRow a = some r ↔ a = (address r).slot.origin := by
  rcases a with ⟨p,n⟩
  cases p <;> cases n <;> cases r <;> decide

def issue (q : Input) :=
  (Personal.controller q.actor (associate q)).bind decodeRow

def Issued (q : Input) (r : WeakGrade.Row) :=
  Agreement.CertifiedChoice q.actor (associate q) .parasmai (address r).slot.raw

theorem issue_iff (q : Input) (r : WeakGrade.Row) :
    issue q = some r ↔ Issued q r := by
  rw [Issued,Agreement.controls,and_iff_left (by rfl)]
  change _ ↔ Personal.controller _ _ = some (address r).slot.origin
  simp [issue,Option.bind_eq_some,decode_iff]

def controllerStem : WeakGrade.Row → B018.Stem
  | .third => .other
  | .second => .yusmad

theorem issued_iff (q : Input) (r : WeakGrade.Row) :
    Issued q r ↔ q.actor.count = 1 ∧ q.stem = controllerStem r := by
  rw [Issued,Agreement.controls,and_iff_left (by rfl),Personal.controller_iff]
  cases r <;> cases h : q.stem <;>
    simp [address,WeakGrade.Slot.raw,WeakGrade.Slot.person,WeakGrade.Slot.number,
      Agreement.make,Personal.CountFits,associate,B018.agree,h,controllerStem]

/-- Read the original citation before inspecting the *current* suffix.
The citation survives both deletions. -/
def history (r : WeakGrade.Row) : WordEndings.PersonEnding :=
  match (address r).slot.raw.citation with
  | "tip" => .tip
  | "sip" => .sip
  | _ => .other

def identity : WordEndings.PersonEnding → B126.Ending
  | .tip => .ti
  | .sip => .si
  | .other => .other

/-- The phone converter is only used on ti, si and their i-less residues. -/
def phones : B062.Sound → B126.Phone
  | .a => .p .a | .aa => .aa | .i => .p .i | .ii => .ii | .u => .p .u
  | .e => .p .e | .ai => .p .ai | .t => .p .t | .th => .p .th | .dh => .p .dh
  | .jh => .p .jh | .s => .p .s | .n => .p .n | .m => .p .m | .v => .p .v
  | .h => .p .h | .r => .p .r | .y => .p .y

def front : B126.Form := [.p .c,.p .a,.p .k,.aa]
def loss (r : WeakGrade.Row) (b : B062.Sounds) : LexicalChanges.LossSite :=
  let actual := b.map phones
  let e := identity (history r)
  let tail := B126.endingResidue (.p .s) .neither e actual
  ⟨front,.p .s,.neither,e,false,actual.headD (.p .a),actual.drop 1,
    front ++ [.p .s] ++ tail⟩

def site (r : WeakGrade.Row) := loss r (address r).body

/-- The shared root spelling in the SLP1 interface of 6.4.71. -/
def past : StemChanges.Past :=
  ⟨.lang,.other,'c',"akAs".toList,('a' :: "cakAs".toList,some 0)⟩

def bare := past.out.1.dropLast.map (fun c => if c = 'A' then 'ā' else c)

def ready (q : Input) (r : WeakGrade.Row) :=
  RootChanges.sapBy .luk ⟨q.group,.sap,.luk⟩ &&
  WeakGrade.validate (address r) (address r).body &&
  LexicalChanges.loss68 (site r) && StemChanges.addPast 'a' past

def launch (q : Input) := (issue q).filter (ready q)

def Prepared (q : Input) (r : WeakGrade.Row) :=
  Issued q r ∧ q.group = .adadi ∧ WeakGrade.Ending (address r) (address r).body ∧
  LexicalChanges.EndingLoss (site r) ∧ StemChanges.AddPast 'a' past

-- connects: Panini.Whole.WeakGrade | Panini.Certified.LexicalChanges | launch_iff | The approved secondary body supplies the actual singleton consonant and the citation supplies its identity at deletion.
-- connects: Panini.Whole.Agreement | Panini.Certified.RootChanges | launch_iff | Only a counted parasmaipada choice after adādi śap loss reaches the root edge.
theorem launch_iff (q : Input) (r : WeakGrade.Row) :
    launch q = some r ↔ Prepared q r := by
  simp only [launch,Option.filter_eq_some,Option.mem_def,issue_iff,ready,Prepared,
    Bool.and_eq_true,RootChanges.exactAd.iff_spec,RootChanges.adSpec,WeakGrade.validate_iff,
    LexicalChanges.exactEnding.iff_spec,StemChanges.exactPast.iff_spec,and_assoc,
    true_and]

def Controls (q : Input) (r : WeakGrade.Row) :=
  q.actor.count = 1 ∧ q.stem = controllerStem r ∧ q.group = .adadi

theorem prepared_iff (q : Input) (r : WeakGrade.Row) : Prepared q r ↔ Controls q r := by
  have lossOK : LexicalChanges.EndingLoss (site r) := by
    apply (LexicalChanges.exactEnding.iff_spec _).mp
    cases r <;> rfl
  have pastOK : StemChanges.AddPast 'a' past :=
    (StemChanges.exactPast.iff_spec _).mp rfl
  simp [Prepared,Controls,issued_iff,WeakGrade.ending_iff,lossOK,pastOK,and_assoc]

/-- Only a root exposed by loss counts as ending the pada at this point. -/
def exposed (e : LexicalChanges.LossSite) := e.out == e.left ++ [e.last]

theorem exposure (q : Input) (r : WeakGrade.Row) (h : launch q = some r) :
    exposed (site r) = true ∧
    ((address r).body = [.t] ∧ history r = .tip ∨
     (address r).body = [.s] ∧ history r = .sip) := by
  have e := (launch_iff q r).mp h
  exact ⟨beq_iff_eq.mpr e.2.2.2.1.2.2.2,by cases r <;> decide⟩

inductive Exit where | ru | d
  deriving DecidableEq

def exitSound : Exit → WordEndings.Final
  | .ru => .ru
  | .d => .plain .d

def boundary (r : WeakGrade.Row) (x : Exit) : WordEndings.Personal :=
  let e := site r
  ⟨{key := "cakās", sound := e.last.radical, pada := exposed e, out := exitSound x},
    history r,true⟩

def special (r : WeakGrade.Row) (x : Exit) :=
  WordEndings.third (boundary r x) || WordEndings.second .s (boundary r x)

def generic (r : WeakGrade.Row) : Pause.RuQuery :=
  ⟨bare,'s',exposed (site r),(bare,.ru)⟩

def candidates (r : WeakGrade.Row) := [Exit.ru,.d].filter (special r)
def choose (r : WeakGrade.Row) :=
  if (candidates r).isEmpty && Pause.ruRun (generic r) then [.ru] else candidates r

def Choice (r : WeakGrade.Row) (x : Exit) := x = .d ∨ (x = .ru ∧ r = .second)

theorem special_iff (r : WeakGrade.Row) (x : Exit) : special r x = true ↔ Choice r x := by
  rw [special,Bool.or_eq_true,WordEndings.exactThird.iff_spec,
    WordEndings.exactSecondS.iff_spec]
  unfold WordEndings.ThirdSpec WordEndings.SecondSpec Choice
  cases r <;> cases x <;> decide

theorem choose_iff (r : WeakGrade.Row) (x : Exit) : x ∈ choose r ↔ Choice r x := by
  have hd : Exit.d ∈ candidates r :=
    List.mem_filter.mpr ⟨by simp,(special_iff _ _).mpr (.inl rfl)⟩
  have hn : candidates r ≠ [] := List.ne_nil_of_mem hd
  have he : (candidates r).isEmpty = false := by
    cases h : candidates r with
    | nil => contradiction
    | cons => rfl
  rw [choose,he]
  simp only [Bool.false_and,Bool.false_eq_true,if_false,candidates,List.mem_filter,special_iff]
  exact and_iff_right (by cases x <;> simp)

-- connects: Panini.Certified.Pause | Panini.Certified.WordEndings | priority | General ru is available on both equal s edges but only historical sip admits it among the winners.
theorem priority (r : WeakGrade.Row) : Pause.Ru (generic r) ∧
    (Exit.ru ∈ choose r ↔ history r = .sip) ∧ Exit.d ∈ choose r := by
  refine ⟨(Pause.exactRu.iff_spec _).mp ?_,?_,(choose_iff _ _).mpr (.inl rfl)⟩
  · cases r <;> rfl
  · rw [choose_iff,Choice]
    cases r <;> decide

/-! Three contexts at the boundary. Before tvam the next phone after t is
v, which cannot trigger the following-śar exception of 8.3.35. -/

def breath (s : Realization) : Pause.VisargaQuery :=
  ⟨bare,.ru,if s = .spoken then .across B191.ta else .pause,bare ++ ['ḥ']⟩

def dental : Sibilants.Contact :=
  {Sibilants.propose .visarga (Sibilants.lit .t) (Sibilants.lit .s) with
    after := some (Sibilants.lit .v)}

def nextBh : ConsonantChoice.Contact :=
  {x := .d, right := [.bh,.a,.v,.a,.n], out := .d}
def nextT : ConsonantChoice.Contact :=
  {x := .d, right := [.t,.v,.a,.m], out := .t}

def endings (s : Realization) (r : WeakGrade.Row) (x : Exit) : List Char :=
  match s,r,x with
  | .understood,_,.d =>
    ['d','t'].filter fun z =>
      ConsonantChoice.pause {x := .d,out := if z = 'd' then .d else .t}
  | .spoken,.third,.d => if ConsonantChoice.beforeVoiced nextBh then ['d'] else []
  | .spoken,.second,.d => if ConsonantChoice.hardContact nextT then ['t'] else []
  | .understood,_,.ru => if Pause.visargaRun (breath s) then ['ḥ'] else []
  | .spoken,.second,.ru =>
    if Pause.visargaRun (breath s) && Sibilants.dental dental then ['s'] else []
  | .spoken,.third,.ru => []

def Heard (s : Realization) (r : WeakGrade.Row) (x : Exit) (z : Char) : Prop :=
  match x with
  | .d => (z = 'd' ∧ (s = .understood ∨ r = .third)) ∨
          (z = 't' ∧ (s = .understood ∨ r = .second))
  | .ru => (z = 'ḥ' ∧ s = .understood) ∨
           (z = 's' ∧ s = .spoken ∧ r = .second)

theorem breath_ok (s : Realization) : Pause.visargaRun (breath s) = true := by
  apply (Pause.exactVisarga.iff_spec _).mpr
  refine ⟨.inr rfl,?_,rfl⟩
  cases s
  · exact .inr (.inl ⟨B191.ta,rfl,.inl ⟨.dental,false,rfl⟩⟩)
  · exact .inl rfl

theorem dental_ok : Sibilants.dental dental = true := by
  apply (Sibilants.exactDental.iff_spec _).mpr
  exact ⟨⟨rfl,rfl,rfl⟩,⟨.t,rfl,by decide⟩,rfl⟩

theorem stop_ok : ConsonantChoice.beforeVoiced nextBh = true ∧
    ConsonantChoice.hardContact nextT = true ∧
    ConsonantChoice.pause {x := .d,out := .d} = true ∧
    ConsonantChoice.pause {x := .d,out := .t} = true := by
  rw [ConsonantChoice.exactBeforeVoiced.iff_spec, ConsonantChoice.exactHard.iff_spec,
    ConsonantChoice.exactPause.iff_spec, ConsonantChoice.exactPause.iff_spec]
  have car : ConsonantChoice.Car .d .t := (ConsonantChoice.car_iff _ _).mp rfl
  exact ⟨⟨⟨.bh,[.a,.v,.a,.n],rfl,by decide⟩,(ConsonantChoice.voice_iff _ _).mp rfl⟩,
    ⟨⟨.t,[.v,.a,.m],rfl,by decide⟩,car⟩,
    ⟨rfl,rfl,.t,car,.inl rfl⟩,⟨rfl,rfl,.t,car,.inr rfl⟩⟩

-- connects: Panini.Certified.Pause | Panini.Certified.Sibilants | endings_iff | The ru branch is audible as visarga at pause and continues to dental s before tvam.
theorem endings_iff (s : Realization) (r : WeakGrade.Row) (x : Exit) (z : Char) :
    z ∈ endings s r x ↔ Heard s r x z := by
  obtain ⟨bh,t,d0,t0⟩ := stop_ok
  cases s <;> cases r <;> cases x <;>
    simp [endings,Heard,breath_ok,dental_ok,bh,t,d0,t0,List.filter_cons]

def following : Realization → WeakGrade.Row → String
  | .understood,_ => ""
  | .spoken,.third => "bhavān"
  | .spoken,.second => "tvam"

def printWord (s : Realization) (r : WeakGrade.Row) (z : Char) :=
  String.mk (bare ++ [z]) ++ following s r

def run (q : Input) : List ((WeakGrade.Row × Exit) × String) :=
  (launch q).toList.flatMap fun r =>
    (choose r).flatMap fun x =>
      (endings q.speech r x).map fun z => ((r,x),printWord q.speech r z)

/-- The independent reading addresses the actor and original stem,
the alternative licensed by that stem, and the actual sound in context. -/
def Reading (q : Input) (t : WeakGrade.Row × Exit) (w : String) :=
  Controls q t.1 ∧ Choice t.1 t.2 ∧
  ∃ z, Heard q.speech t.1 t.2 z ∧
    w = "acakā" ++ String.singleton z ++ following q.speech t.1

theorem print_eq (s : Realization) (r : WeakGrade.Row) (z : Char) :
    printWord s r z = "acakā" ++ String.singleton z ++ following s r := by rfl

-- connects: Panini.Whole.WeakGrade | Panini.Certified.WordEndings | sound_complete | The counted and then elided suffix fixes precisely which personal exceptions can feed the pronounced boundary.
-- connects: Panini.Certified.WordEndings | Panini.Certified.ConsonantChoice | sound_complete | The d alternative undergoes distinct before-voiced, hard-contact and pause decisions.
theorem sound_complete (q : Input) (t : WeakGrade.Row × Exit) (w : String) :
    (t,w) ∈ run q ↔ Reading q t w := by
  rcases t with ⟨r,x⟩
  simp only [run,List.mem_flatMap,Option.mem_toList,Option.mem_def,List.mem_map,
    Prod.mk.injEq,launch_iff,prepared_iff,choose_iff,endings_iff,print_eq,Reading]
  constructor
  · rintro ⟨_,h,_,c,z,a,⟨rfl,rfl⟩,rfl⟩
    exact ⟨h,c,z,a,rfl⟩
  · rintro ⟨h,c,z,a,rfl⟩
    exact ⟨r,h,x,c,z,a,⟨rfl,rfl⟩,rfl⟩

def Domain (q : Input) := q.actor.count = 1 ∧ q.stem ≠ .asmad ∧ q.group = .adadi

theorem domain_iff (q : Input) : Domain q ↔ ∃ r, Controls q r := by
  constructor
  · rintro ⟨n,p,g⟩
    cases e : q.stem with
    | yusmad => exact ⟨.second,n,e,g⟩
    | other => exact ⟨.third,n,e,g⟩
    | asmad => contradiction
  · rintro ⟨r,n,p,g⟩
    exact ⟨n,by rw [p]; cases r <;> decide,g⟩

/-- Even the optional route admits a continuation whenever selected. -/
theorem continues (q : Input) (r : WeakGrade.Row) (x : Exit) (h : launch q = some r)
    (c : x ∈ choose r) : ∃ w, ((r,x),w) ∈ run q := by
  have k : ∃ z, Heard q.speech r x z := by
    rw [choose_iff,Choice] at c
    rcases c with rfl | ⟨rfl,rfl⟩
    · cases r
      · exact ⟨'d',.inl ⟨rfl,.inr rfl⟩⟩
      · exact ⟨'t',.inr ⟨rfl,.inr rfl⟩⟩
    · cases hs : q.speech
      · exact ⟨'s',.inr ⟨rfl,rfl,rfl⟩⟩
      · exact ⟨'ḥ',.inl ⟨rfl,rfl⟩⟩
  obtain ⟨z,a⟩ := k
  exact ⟨_,(sound_complete _ _ _).mpr
    ⟨(prepared_iff _ _).mp ((launch_iff _ _).mp h),(choose_iff _ _).mp c,z,a,rfl⟩⟩

theorem progress (q : Input) : Domain q ↔ ∃ t w, Reading q t w := by
  rw [domain_iff]
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨w,k⟩ := continues q r .d ((launch_iff _ _).mpr ((prepared_iff _ _).mpr h))
      (priority r).2.2
    exact ⟨_,w,(sound_complete _ _ _).mp k⟩
  · rintro ⟨t,_,h⟩
    exact ⟨t.1,h.1⟩

def grammar : Pass Input (WeakGrade.Row × Exit) String :=
  ⟨Domain,Reading,run,sound_complete,progress⟩

theorem words_iff (q : Input) (w : String) :
    w ∈ grammar.outputs q ↔ ∃ t, Reading q t w := grammar.realizes q w

/-- At pause a listener can recover the second person from visarga,
even though both histories leave the identical cakās after 6.1.68. -/
theorem recover (q : Input) (h : q.speech = .understood) :
    "acakāḥ" ∈ grammar.outputs q ↔ Domain q ∧ q.stem = .yusmad := by
  rw [words_iff]
  constructor
  · rintro ⟨⟨r,x⟩,k,c,z,a,u⟩
    have domain := (domain_iff _).mpr ⟨r,k⟩
    change Choice r x at c
    change Heard q.speech r x z at a
    rw [h] at a u
    rcases c with rfl | ⟨rfl,rfl⟩
    · rcases a with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact False.elim ((by decide : "acakāḥ" ≠ "acakād") u)
      · exact False.elim ((by decide : "acakāḥ" ≠ "acakāt") u)
    · exact ⟨domain,k.2.1⟩
  · rintro ⟨⟨n,_,g⟩,p⟩
    refine ⟨⟨.second,.ru⟩,⟨n,p,g⟩,.inr ⟨rfl,rfl⟩,'ḥ',.inl ⟨rfl,h⟩,?_⟩
    rw [h]
    rfl

/-- Finite passes over a single admitted slot and two possible substitutes.
Only d can split again, and only at pause. -/
theorem bounded (q : Input) : (run q).length ≤ 3 := by
  unfold run
  cases launch q with
  | none => simp
  | some r => cases r <;> cases q.speech <;> decide

def honor : Input := ⟨⟨4,1⟩,.other,.spoken,.adadi⟩
def you : Input := {honor with stem := .yusmad}

theorem cited :
    grammar.outputs honor = ["acakādbhavān"] ∧
    grammar.outputs you = ["acakāstvam","acakāttvam"] ∧
    grammar.outputs {honor with speech := .understood} = ["acakād","acakāt"] := by decide

theorem prediction :
    grammar.outputs {you with speech := .understood} = ["acakāḥ","acakād","acakāt"] := by
  decide

theorem controls :
    "acakāḥ" ∉ grammar.outputs {honor with speech := .understood} ∧
    "acakāḥtvam" ∉ grammar.outputs you ∧ "acakādtvam" ∉ grammar.outputs you ∧
    grammar.outputs {you with actor := ⟨4,2⟩} = [] ∧
    grammar.outputs {you with stem := .asmad} = [] ∧
    grammar.outputs {you with group := .other} = [] ∧
    LexicalChanges.loss68 (loss .second [.s,.i]) = false ∧
    LexicalChanges.loss68 (loss .third [.t,.i]) = false := by decide

end Panini.Whole.EndPerson
