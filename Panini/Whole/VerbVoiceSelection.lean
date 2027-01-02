import Panini.Whole.Agreement
import Panini.Certified.Voices
import Panini.Certified.RemainingVoices
import Panini.Certified.ActiveChoice

/-!
# Agentive voice selection at the two competing finite cells

The two searches below start with a complete analyzed frame. They share
the object projection (including silent objects), preverb chain, ordinary
agreement and the residue test. Both return the marked tiṅ occurrence,
before tense-specific replacements and phonology. Participant identity,
count, optional pronoun and the interpretation of each event are given.
A collective controller, including a group of speakers, has one party key.

For simple verbs compare 1.3.26–56 and 79 with the residue of 78. The
speech reports, when present, are exactly those of this event. Missing
reports supply no speech evidence. Read the option at 50 as reopening
the joint-utterance ground at 48 only. Distinct grounds such as a special
sense under 47 remain independent. At 43 the option is for bare kram
outside the obligatory senses. Anu and parā with kṛñ can override a
positive earlier result. Exclude independent grounds from other passages,
in particular marker and benefit grounds in the simple-verb comparison.

For a causative compare 67, 74, 77, 78 and 86–89. Take the input agent,
objects and preverbs before causation, the controlling party and benefit
at the causing event. Action identities are supplied separately from event
tokens. Rule 89 cancels only 87–88. Where the same-object promotion of
67 and a surviving direct active prescription coincide, the comparison
leaves the conflict unresolved and returns no cell. No priority for such
a mixed reading is assumed. Both searches are for genuine agents only.

Readings as in Certified.Voices, RemainingVoices and ActiveChoice.
Compare the scope of the options in Derivation.VoiceSense and of the
causative restrictions in Derivation.VoiceRestrictions. Kāśikā and Nyāsa
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.89.htm
-/

namespace Panini.Whole.VerbVoiceSelection
open Batch Grammar Certified
open B018 (Pada)
open RemainingVoices (Test Force Speech)

structure Frame where
  event : Nat
  actor : Personal.Party
  left : List Voices.Left := []
  args : List (Nat × Voices.Argument) := []

def objects (x : Frame) :=
  (x.args.filter fun t => t.2.event == x.event && t.2.role == .object).map Prod.fst

def ObjectAt (x : Frame) (i : Nat) :=
  ∃ a, (i,a) ∈ x.args ∧ a.event = x.event ∧ a.role = .object

theorem objects_iff (x : Frame) (i : Nat) : i ∈ objects x ↔ ObjectAt x i := by
  simp only [objects,List.mem_map,List.mem_filter,Prod.exists,Bool.and_eq_true,
    beq_iff_eq,ObjectAt]
  exact ⟨by rintro ⟨_,a,⟨h,t⟩,rfl⟩; exact ⟨a,h,t⟩,fun ⟨a,h,t⟩ => ⟨i,a,⟨h,t⟩,rfl⟩⟩

def Near (x : Frame) (w : B016.Word) :=
  ∃ n tail, x.left = List.replicate n .augment ++ .preverb w :: tail

theorem head_iff (x : Frame) (w : B016.Word) :
    (Voices.chain x.left).head? = some w ↔ Near x w := by
  unfold Near
  generalize x.left = ls
  constructor
  · induction ls with
    | nil => simp [Voices.chain]
    | cons l ls ih =>
      cases l with
      | augment =>
        intro h
        obtain ⟨n,t,e⟩ := ih h
        exact ⟨n+1,t,by rw [List.replicate_succ,e]; rfl⟩
      | preverb u =>
        intro h
        exact ⟨0,ls,by rw [show u = w from Option.some.inj h]; rfl⟩
      | _ => simp [Voices.chain]
  · rintro ⟨n,t,rfl⟩
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.cons_append,Voices.chain]; exact ih

/-! ## A residual decision at the controlled cells -/

def cell (a : Personal.Agreement) (p : Pada) :=
  (Agreement.make p a.person a.number).index

def test (a : Personal.Agreement) (p : Pada) (f : Force := .allow) : Test :=
  {member := .ting (cell a p),force := f}

theorem high (a : Personal.Agreement) : 9 ≤ (cell a .atmane).val := by
  rcases a with ⟨h,n⟩
  cases h <;> cases n <;> decide

theorem low (a : Personal.Agreement) : (cell a .parasmai).val < 9 := by
  rcases a with ⟨h,n⟩
  cases h <;> cases n <;> decide

theorem middle (a : Personal.Agreement) : RemainingVoices.acceptM (test a .atmane) :=
  ⟨rfl,rfl,.inl ⟨_,rfl,high a⟩⟩

theorem active (a : Personal.Agreement) : RemainingVoices.acceptP (test a .parasmai) :=
  ⟨rfl,rfl,.inl ⟨_,rfl,low a⟩⟩

def residue (e : Nat) (a : Personal.Agreement) (must : Bool) : RemainingVoices.Residual :=
  ⟨{occurrence := e,facts := [],grounds := if must then [⟨e,0,.atmane,[]⟩] else []},
    test a .parasmai⟩

theorem residue_iff (e : Nat) (a : Personal.Agreement) (must : Bool) :
    RemainingVoices.defaultRun (residue e a must) = true ↔ ¬must = true := by
  rw [RemainingVoices.exactResidual.iff_spec,RemainingVoices.defaultSpec,
    and_iff_left (show RemainingVoices.acceptP (residue e a must).test from active a)]
  cases must <;> simp [residue,RemainingVoices.valid]

def resolve (e : Nat) (a : Personal.Agreement) (must may direct : Bool) : List Pada :=
  if direct then [.parasmai]
  else if RemainingVoices.defaultRun (residue e a must) then
    if may then [.parasmai,.atmane] else [.parasmai]
  else [.atmane]

def Allowed (M O D : Prop) : Pada → Prop
  | .atmane => (M ∨ O) ∧ ¬D
  | .parasmai => ¬M ∨ D

theorem resolve_iff {M O D : Prop} {must may direct : Bool}
    (hm : must = true ↔ M) (ho : may = true ↔ O) (hd : direct = true ↔ D)
    (e : Nat) (a : Personal.Agreement) (p : Pada) :
    p ∈ resolve e a must may direct ↔ Allowed M O D p := by
  simp only [resolve,residue_iff,Allowed,← hm,← ho,← hd]
  cases must <;> cases may <;> cases direct <;> cases p <;> simp [Allowed]

def issue (x : Personal.Party) (pron : Option B018.Associate)
    (f : Personal.Agreement → List Pada) :=
  (Personal.controller x pron).toList.flatMap fun a =>
    (f a).map fun p => (p,Agreement.make p a.person a.number)

theorem issue_iff (x : Personal.Party) (pron : Option B018.Associate)
    (f : Personal.Agreement → List Pada) (p : Pada) (e : Agreement.Ending) :
    (p,e) ∈ issue x pron f ↔ Agreement.CertifiedChoice x pron p e ∧
      p ∈ f ⟨e.person,e.number⟩ := by
  simp only [issue,List.mem_flatMap,Option.mem_toList,List.mem_map,Prod.mk.injEq,
    Agreement.controls]
  constructor
  · rintro ⟨a,h,_,g,rfl,rfl⟩
    exact ⟨⟨h,rfl⟩,g⟩
  · rintro ⟨⟨h,k⟩,g⟩
    exact ⟨_,h,p,g,rfl,k.symm⟩

/-! ## Simple verbal base -/

structure Simple extends Frame where
  root : Voices.Root
  pron : Option B018.Associate := none
  conduct : Voices.Conduct := .ordinary
  luminaries : List Nat := []
  senses : List (Nat × Voices.Meaning) := []
  reports : Option (Speech × List Speech) := none

def probe (x : Simple) (a : Personal.Agreement) : Voices.Query :=
  {root := x.root,left := x.left,event := x.event,actor := x.actor.id,
   conduct := x.conduct,luminaries := x.luminaries,args := x.args.map Prod.snd,
   senses := x.senses,proposed := .ting (cell a .atmane)}

theorem transitive_iff (x : Simple) (a : Personal.Agreement) :
    Voices.Transitive (probe x a) ↔ ∃ i, ObjectAt x.toFrame i := by
  simp only [Voices.Transitive,Voices.Linked,probe,List.mem_map,Prod.exists,ObjectAt]
  constructor
  · rintro ⟨_,⟨⟨i,b,m,rfl⟩,e⟩,r⟩
    exact ⟨i,b,m,e,r⟩
  · rintro ⟨i,b,m,e,r⟩
    exact ⟨b,⟨⟨i,b,m,rfl⟩,e⟩,r⟩

section Core
open Voices

/-- At a bare base the three movement senses suffice. A prefixed
base must pass the additional restriction. -/
def moving (q : Query) :=
  if (chain q.left).isEmpty then run movements q else retain q

theorem moving_iff (x : Simple) (a : Personal.Agreement) :
    moving (probe x a) = true ↔ Retained (probe x a) := by
  unfold moving
  split
  · next h =>
    have no : ¬ ∃ w, Before (probe x a) w := by
      rintro ⟨w,k⟩
      have someHead := (head_iff x.toFrame w).mpr k
      have nil : chain x.left = [] := List.isEmpty_iff.mp h
      simp [nil] at someHead
    rw [exactMovement.iff_spec,Retained,and_iff_left (.inl no)]
  · exact exactRetention.iff_spec _

def independent (q : Query) :=
  run standing q || run heat q || run drawStrike q || run samGroup q ||
  run calls q || run challenge q || run doing q || run victory q ||
  run voiceChange q || run noObject q || run leading q || run internal q ||
  moving q || run sunrise q || run striding q || run start q ||
  run deny q || run know q || run recognize q || run speech q ||
  run avaGr q || run samGr q || run udCar q || run samCar q || run give q || run wed q

def Independent (q : Query) :=
  Upastha q ∨ Tap q ∨ AngPair q ∨ SamIntransitive q ∨ Calling q ∨ RivalCall q ∨
  SpecialDoing q ∨ Prevailing q ∨ SoundAsObject q ∨ ObjectlessDoing q ∨
  SpecialLeading q ∨ InAgent q ∨ Retained q ∨ LuminaryRising q ∨ FootMotion q ∨
  Inception q ∨ Disavowal q ∨ IntransitiveJna q ∨ TransitiveJna q ∨ SpecialSpeech q ∨
  AvaGiranam q ∨ Agreement q ∨ TransitiveCar q ∨ WithThird q ∨ RecipientThird q ∨
  TakingInMarriage q

theorem independent_iff (x : Simple) (a : Personal.Agreement) :
    independent (probe x a) = true ↔ Independent (probe x a) := by
  simp only [independent,Bool.or_eq_true,exactStanding.iff_spec,exactHeat.iff_spec,
    exactPair.iff_spec,exactSamGroup.iff_spec,exactCalls.iff_spec,exactChallenge.iff_spec,
    exactDoing.iff_spec,exactVictory.iff_spec,exactSound.iff_spec,exactNoObject.iff_spec,
    exactLeading.iff_spec,exactInternal.iff_spec,moving_iff,exactRising.iff_spec,
    exactStride.iff_spec,exactStart.iff_spec,exactDenial.iff_spec,exactKnow.iff_spec,
    exactRecognition.iff_spec,exactSpeech.iff_spec,exactAva.iff_spec,exactAgreement.iff_spec,
    exactUdCar.iff_spec,exactSamCar.iff_spec,exactGiving.iff_spec,exactMarriage.iff_spec,
    Independent,or_assoc]

end Core

/-! ## The scope of the speech option -/

abbrev Reports := Speech × List Speech

def debate (x : Simple) (a : Personal.Agreement) (p : Pada) (s : Reports) :
    RemainingVoices.Debate :=
  ⟨{root := if x.root = .vad then .vad else .other,
    test := test a p,preverbs := Voices.chain x.left,objects := objects x.toFrame},
    s.1,s.2⟩

def Human (s : Reports) := ∀ u ∈ s.1 :: s.2, u.human = true

def Together (s : Reports) :=
  Human s ∧ (∀ u ∈ s.1 :: s.2, u.time = s.1.time) ∧
    ∃ u ∈ s.1 :: s.2, u.speaker ≠ s.1.speaker

def Opposed (s : Reports) :=
  Together s ∧ ∃ u ∈ s.1 :: s.2, ∃ v ∈ s.1 :: s.2,
    u.speaker ≠ v.speaker ∧ u.claim = v.claim ∧ u.positive ≠ v.positive

def ReportsOf (x : Simple) (P : Reports → Prop) :=
  x.root = .vad ∧ ∃ s, x.reports = some s ∧ P s

def joint (x : Simple) (a : Personal.Agreement) :=
  x.reports.any fun s => RemainingVoices.speak (debate x a .atmane s)

def contrary (x : Simple) (a : Personal.Agreement) :=
  x.reports.any fun s => RemainingVoices.dispute (debate x a .parasmai s)

def echo (x : Simple) (a : Personal.Agreement) :=
  x.reports.any fun s => RemainingVoices.echo (debate x a .atmane s)

theorem joint_iff (x : Simple) (a : Personal.Agreement) :
    joint x a = true ↔ ReportsOf x Together := by
  cases h : x.reports <;>
    simp [joint,ReportsOf,h,RemainingVoices.exactChorus.iff_spec,
      RemainingVoices.speakSpec,debate,middle,RemainingVoices.Joint,RemainingVoices.Human,
      RemainingVoices.voices,Together,Human]

theorem contrary_iff (x : Simple) (a : Personal.Agreement) :
    contrary x a = true ↔ ReportsOf x Opposed := by
  cases h : x.reports <;>
    simp [contrary,ReportsOf,h,RemainingVoices.exactDispute.iff_spec,
      RemainingVoices.disputeSpec,debate,active,RemainingVoices.Joint,RemainingVoices.Human,
      RemainingVoices.voices,Opposed,Together,Human]

def Echo (x : Simple) (a : Personal.Agreement) :=
  ReportsOf x Human ∧ Near x.toFrame .anu ∧ ¬ Voices.Transitive (probe x a)

theorem echo_iff (x : Simple) (a : Personal.Agreement) :
    echo x a = true ↔ Echo x a := by
  have anu : (∃ rest, Voices.chain x.left = .anu :: rest) ↔ Near x.toFrame .anu := by
    rw [← head_iff]
    cases Voices.chain x.left <;> simp
  cases h : x.reports <;>
    simp [echo,Echo,ReportsOf,h,RemainingVoices.exactEcho.iff_spec,
      RemainingVoices.echoSpec,debate,middle,RemainingVoices.Human,RemainingVoices.voices,
      Human,anu,transitive_iff,objects_iff] <;>
    simp only [and_assoc,and_left_comm,and_comm]

/-! ## An active prescription after a positive middle test -/

def doing (x : Simple) (a : Personal.Agreement) : ActiveChoice.Query :=
  {stem := .plain (if x.root = .krDo then .kr else .other),
   actor := x.actor.id,event := x.event,candidate := .ting (cell a .parasmai),
   facts := (Voices.chain x.left).head?.toList.map fun w => (x.event,.preverb w)}

theorem doing_near (x : Simple) (a : Personal.Agreement) (w : B016.Word) :
    ActiveChoice.Before (doing x a) w ↔ Near x.toFrame w := by
  rw [← head_iff,ActiveChoice.Before]
  unfold doing ActiveChoice.ledger
  cases h : (Voices.chain x.left).head? with
  | none => simp [ActiveChoice.First]
  | some u =>
    have k : ActiveChoice.First [.preverb u] w ↔ u = w := by
      constructor
      · rintro ⟨l,r,e,_⟩
        cases l <;> simp at e
        exact e.1
      · rintro rfl
        exact ⟨[],[],rfl,by simp⟩
    simp [k]

def prohibit (x : Simple) (a : Personal.Agreement) :=
  ActiveChoice.active (ActiveChoice.prefixed .kr [.anu,.para]) (doing x a)

def Override (x : Simple) :=
  x.root = .krDo ∧ (Near x.toFrame .anu ∨ Near x.toFrame .para)

theorem prohibit_iff (x : Simple) (a : Personal.Agreement) :
    prohibit x a = true ↔ Override x := by
  have h : ActiveChoice.Active (doing x a) := ⟨rfl,.inl ⟨_,rfl,low a⟩⟩
  rw [prohibit,ActiveChoice.exactDoing.iff_spec,ActiveChoice.Doing,
    doing_near,doing_near,and_iff_left h]
  simp [doing,Override]

def required (x : Simple) (a : Personal.Agreement) :=
  independent (probe x a) || echo x a || (joint x a && !contrary x a)

def Required (x : Simple) (a : Personal.Agreement) :=
  Independent (probe x a) ∨ Echo x a ∨ (ReportsOf x Together ∧ ¬ ReportsOf x Opposed)

def Optional (x : Simple) (a : Personal.Agreement) :=
  Voices.OpenKram (probe x a) ∨ ReportsOf x Opposed

def series (x : Simple) (a : Personal.Agreement) :=
  resolve x.event a (required x a) (Voices.permit (probe x a) || contrary x a)
    (prohibit x a)

theorem series_iff (x : Simple) (a : Personal.Agreement) (p : Pada) :
    p ∈ series x a ↔ Allowed (Required x a) (Optional x a) (Override x) p := by
  apply resolve_iff _ _ (prohibit_iff x a)
  · simp only [required,Bool.or_eq_true,independent_iff,echo_iff,Bool.and_eq_true,
      joint_iff,Bool.not_eq_true',← Bool.not_eq_true,contrary_iff,Required,or_assoc]
  · rw [Bool.or_eq_true,Voices.exactOptions.iff_spec,Voices.OptionalKram,
      and_iff_left (Or.inl ⟨_,rfl⟩),contrary_iff,Optional]

def simple (x : Simple) := issue x.actor x.pron (series x)

def SimpleReading (x : Simple) (p : Pada) (e : Agreement.Ending) :=
  let a : Personal.Agreement := ⟨e.person,e.number⟩
  Agreement.CertifiedChoice x.actor x.pron p e ∧
    Allowed (Required x a) (Optional x a) (Override x) p

-- connects: Panini.Certified.Voices | Panini.Certified.RemainingVoices | simple_iff | Joint speech and the anu construction share one event and its objects with the independent middle grounds before the residual active test.
-- connects: Panini.Certified.ActiveChoice | Panini.Whole.Agreement | simple_iff | The active exception for anu and parā with kṛñ replaces even a required middle at the actual person and number.
theorem simple_iff (x : Simple) (p : Pada) (e : Agreement.Ending) :
    (p,e) ∈ simple x ↔ SimpleReading x p e := by
  rw [simple,issue_iff,series_iff]
  rfl

/-! ## Causatives on an analyzed input frame -/

structure Cause extends Frame where
  root : RemainingVoices.Root
  prior : RemainingVoices.Layer := .simple
  sense : RemainingVoices.Sense := .other
  sentient : List Nat := []
  originalAction : Nat
  causedAction : Nat
  target : Nat
  causingEvent : Nat
  causer : Personal.Party
  pron : Option B018.Associate := none
  benefits : List (Nat × ActiveChoice.Fact) := []

def input (x : Cause) (a : Personal.Agreement) (p : Pada) (f : Force := .allow) :
    RemainingVoices.Causal :=
  {verb := {root := x.root,test := test a p f,layer := .causalNic,
            preverbs := Voices.chain x.left},
   inputLayer := x.prior,inputObjects := objects x.toFrame,inputAgent := x.actor.id,
   sentient := x.sentient,sense := x.sense}

def transfer (x : Cause) (a : Personal.Agreement) : RemainingVoices.Promotion :=
  ⟨input x a .atmane,x.originalAction,x.causedAction,x.target,x.causer.id⟩

def Promotion (x : Cause) :=
  x.prior ≠ .causalNic ∧ x.prior ≠ .otherNic ∧ x.originalAction = x.causedAction ∧
    x.sense ≠ .adhyana ∧ ObjectAt x.toFrame x.target ∧ x.target = x.causer.id

theorem transfer_iff (x : Cause) (a : Personal.Agreement) :
    RemainingVoices.promotes (transfer x a) = true ↔ Promotion x := by
  have m : RemainingVoices.middle (test a .atmane) := (middle a).2.2
  rw [RemainingVoices.exactPromotion.iff_spec]
  simp [RemainingVoices.promotionSpec,transfer,input,objects_iff,m,Promotion,
    (middle a).1,(middle a).2.1]

def Eight (x : Cause) :=
  x.prior = .simple ∧ (x.root = .budh ∨ x.root = .yudh ∨ x.root = .nas ∨
    x.root = .jan ∨ x.root = .iNg ∨ x.root = .pru ∨ x.root = .dru ∨ x.root = .sruFlow)

def Semantic (x : Cause) :=
  (x.sense = .ingestion ∨ x.sense = .vibration) ∧ ¬(x.prior = .simple ∧ x.root = .ad)

def Role (x : Cause) :=
  x.prior ≠ .causalNic ∧ (∀ i, ¬ObjectAt x.toFrame i) ∧ x.actor.id ∈ x.sentient

def Protected (x : Cause) :=
  x.prior = .simple ∧
    (x.root = .paDrink ∨ x.root = .dam ∨ x.root = .ruc ∨ x.root = .nrt ∨
     x.root = .vad ∨ x.root = .vasDwell ∨ x.root = .dhet ∨
     ((x.root = .yam ∨ x.root = .yas) ∧ Near x.toFrame .aang) ∨
     (x.root = .muh ∧ Near x.toFrame .pari))

theorem promote_not_role (x : Cause) (h : Promotion x) : ¬Role x :=
  fun r => r.2.1 x.target h.2.2.2.2.1

theorem eight_iff (x : Cause) (a : Personal.Agreement) :
    RemainingVoices.listed (input x a .parasmai) = true ↔ Eight x := by
  rw [RemainingVoices.exactEight.iff_spec]
  simp only [RemainingVoices.listedSpec,input,active,true_and,and_true,Eight]

theorem semantic_iff (x : Cause) (a : Personal.Agreement) (f : Force) :
    RemainingVoices.SemanticCause (input x a .parasmai f) ↔ Semantic x := by
  simp only [RemainingVoices.SemanticCause,input,Semantic,true_and]

theorem role_iff (x : Cause) (a : Personal.Agreement) (f : Force) :
    RemainingVoices.RoleCause (input x a .parasmai f) ↔ Role x := by
  simp only [RemainingVoices.RoleCause,input,Role,true_and,objects_iff]

def restrictions (x : Cause) (a : Personal.Agreement) :=
  let q := input x a .parasmai
  RemainingVoices.semantic q || RemainingVoices.byRole q

theorem restrictions_iff (x : Cause) (a : Personal.Agreement) :
    restrictions x a = true ↔ Semantic x ∨ Role x := by
  have p : RemainingVoices.acceptP (input x a .parasmai).verb.test := active a
  simp only [restrictions,Bool.or_eq_true,RemainingVoices.exactSemantic.iff_spec,
    RemainingVoices.exactRole.iff_spec,RemainingVoices.semanticSpec,RemainingVoices.roleSpec,
    semantic_iff,role_iff,p,and_true]

def veto (x : Cause) (a : Personal.Agreement) :=
  RemainingVoices.exceptions (input x a .parasmai .cancel)

theorem veto_iff (x : Cause) (a : Personal.Agreement) :
    veto x a = true ↔ (Semantic x ∨ Role x) ∧ Protected x := by
  have v : RemainingVoices.vetoP (input x a .parasmai .cancel).verb.test :=
    ⟨rfl,rfl,.inl ⟨_,rfl,low a⟩⟩
  have near (w : B016.Word) : (∃ t, Voices.chain x.left = w :: t) ↔ Near x.toFrame w := by
    rw [← head_iff]
    cases Voices.chain x.left <;> simp
  rw [veto,RemainingVoices.exactExceptions.iff_spec,RemainingVoices.exceptionSpec,
    semantic_iff,role_iff,and_iff_left v]
  simp only [RemainingVoices.restricted,input,near,Protected]

def direct (x : Cause) (a : Personal.Agreement) :=
  RemainingVoices.listed (input x a .parasmai) || (restrictions x a && !veto x a)

def Direct (x : Cause) := Eight x ∨ ((Semantic x ∨ Role x) ∧ ¬Protected x)

theorem direct_iff (x : Cause) (a : Personal.Agreement) :
    direct x a = true ↔ Direct x := by
  simp only [direct,Bool.or_eq_true,eight_iff,Bool.and_eq_true,restrictions_iff,
    Bool.not_eq_true',← Bool.not_eq_true,veto_iff,Direct]
  by_cases h : Semantic x ∨ Role x <;> simp [h]

def fruit (x : Cause) (a : Personal.Agreement) : ActiveChoice.Query :=
  {stem := .nic .other,actor := x.causer.id,event := x.causingEvent,
   facts := x.benefits,candidate := .ting (cell a .atmane)}

def Benefits (x : Cause) :=
  ∃ i, (x.causingEvent,ActiveChoice.Fact.principal i x.causer.id) ∈ x.benefits

def Heard (x : Cause) :=
  ∃ i, (x.causingEvent,ActiveChoice.Fact.principal i x.causer.id) ∈ x.benefits ∧
       (x.causingEvent,ActiveChoice.Fact.cue i x.causer.id) ∈ x.benefits

theorem fruit_iff (x : Cause) (a : Personal.Agreement) :
    ActiveChoice.benefitMiddle ActiveChoice.hasNic (fruit x a) = true ↔
      Benefits x ∧ ¬Heard x := by
  have m : ActiveChoice.Middle (fruit x a) := ⟨rfl,.inl ⟨_,rfl,high a⟩⟩
  have n : ActiveChoice.NicBase (fruit x a) := ⟨_,rfl⟩
  rw [ActiveChoice.exactNic.iff_spec,ActiveChoice.ForActor,and_iff_right n,and_iff_left m]
  rfl

theorem cue_iff (x : Cause) (a : Personal.Agreement) :
    ActiveChoice.both ActiveChoice.explicitWord (fruit x a) = true ↔ Heard x := by
  have m : ActiveChoice.Middle (fruit x a) := ⟨rfl,.inl ⟨_,rfl,high a⟩⟩
  have n : ActiveChoice.NicBase (fruit x a) := ⟨_,rfl⟩
  rw [ActiveChoice.exactWord.iff_spec,ActiveChoice.Explicit]
  simp only [n,m,true_or,or_true,true_and,and_true]
  rfl

def causativeSeries (x : Cause) (a : Personal.Agreement) :=
  let promoted := RemainingVoices.promotes (transfer x a)
  let forced := direct x a
  if promoted && forced then []
  else resolve x.causingEvent a
    (promoted || ActiveChoice.benefitMiddle ActiveChoice.hasNic (fruit x a))
    (ActiveChoice.both ActiveChoice.explicitWord (fruit x a)) forced

def Eligible (x : Cause) := ¬(Promotion x ∧ Direct x)

def CausalChoice (x : Cause) (p : Pada) :=
  Eligible x ∧ Allowed (Promotion x ∨ (Benefits x ∧ ¬Heard x)) (Heard x) (Direct x) p

theorem causativeSeries_iff (x : Cause) (a : Personal.Agreement) (p : Pada) :
    p ∈ causativeSeries x a ↔ CausalChoice x p := by
  have ready : (RemainingVoices.promotes (transfer x a) && direct x a) = true ↔
      Promotion x ∧ Direct x := by rw [Bool.and_eq_true,transfer_iff,direct_iff]
  unfold causativeSeries CausalChoice Eligible
  dsimp only
  split
  · next h => simp [ready.mp h]
  · next h =>
    rw [and_iff_right (mt ready.mpr h)]
    apply resolve_iff _ (cue_iff x a) (direct_iff x a)
    rw [Bool.or_eq_true,transfer_iff,fruit_iff]

def causative (x : Cause) := issue x.causer x.pron (causativeSeries x)

-- connects: Panini.Certified.RemainingVoices | Panini.Certified.ActiveChoice | causative_iff | Only the surviving direct active prescriptions displace the causer's principal benefit and its overt cue.
theorem causative_iff (x : Cause) (p : Pada) (e : Agreement.Ending) :
    (p,e) ∈ causative x ↔ Agreement.CertifiedChoice x.causer x.pron p e ∧ CausalChoice x p := by
  rw [causative,issue_iff,causativeSeries_iff]

/-! ## What can still block an alternative? -/

/-- The two signs of a claim do not independently cancel any other
middle grounds or remove the object check on anu. -/
theorem dispute_options (x : Simple) (a : Personal.Agreement) (h : ReportsOf x Opposed) :
    (.parasmai ∈ series x a ∧ .atmane ∈ series x a) ↔
      ¬Independent (probe x a) ∧ ¬Echo x a := by
  have n : ¬Override x := by simp [Override,h.1]
  simp only [series_iff,Allowed,Required,Optional,h,n,not_true,not_false_eq_true,
    or_true,and_false,or_false,true_and,and_true,not_or]

/-- The direct active grant from the original frame alone cannot
conflict with promotion. The latter witnesses a prior object. -/
theorem conflict (x : Cause) :
    ¬Eligible x ↔ Promotion x ∧ (Eight x ∨ (Semantic x ∧ ¬Protected x)) := by
  by_cases h : Promotion x
  · simp only [Eligible,Classical.not_not,Direct,promote_not_role x h,or_false]
  · simp [Eligible,h]

theorem resolve_progress (e : Nat) (a : Personal.Agreement) (m o d : Bool) :
    resolve e a m o d ≠ [] := by
  unfold resolve
  split
  · simp
  · split
    · split <;> simp
    · simp

theorem issue_progress (x : Personal.Party) (pron : Option B018.Associate)
    (f : Personal.Agreement → List Pada) {P : Prop} (h : ∀ a, f a ≠ [] ↔ P) :
    issue x pron f ≠ [] ↔ x.count ≠ 0 ∧ P := by
  have count := Personal.controller_missing x pron
  unfold issue
  simp only [Ne,← count]
  cases c : Personal.controller x pron with
  | none => simp
  | some a => simp [← h a]

theorem simple_progress (x : Simple) : simple x ≠ [] ↔ x.actor.count ≠ 0 := by
  rw [simple,issue_progress _ _ _ (P := True),and_true]
  intro a
  exact iff_true_intro (resolve_progress _ _ _ _ _)

theorem cause_progress (x : Cause) :
    causative x ≠ [] ↔ x.causer.count ≠ 0 ∧ Eligible x := by
  apply issue_progress
  intro a
  unfold causativeSeries Eligible
  dsimp only
  split
  · next h =>
    rw [Bool.and_eq_true,transfer_iff,direct_iff] at h
    simp [h]
  · next h =>
    simp only [Bool.and_eq_true,transfer_iff,direct_iff] at h
    exact iff_of_true (resolve_progress _ _ _ _ _) h

/-! ## Checks at the returned occurrences -/

private def paths (x : Simple) := (simple x).map (fun t => t.2.index.val)

private def sample (r : Voices.Root) (ls : List Voices.Left := []) : Simple :=
  {root := r,event := 0,actor := ⟨1,1⟩,left := ls}

private def object (e : Nat := 0) : Nat × Voices.Argument :=
  (2,{event := e,role := .object})

private def act (w : B016.Word) := sample .krDo [.augment,.preverb w]

theorem doing_contrasts :
    paths {act .anu with senses := [(0,.hostileDisclosure)]} = [0] ∧
    paths {act .upa with senses := [(0,.hostileDisclosure)]} = [9] ∧
    paths {act .adhi with senses := [(0,.avoidDefeat)]} = [9] ∧
    paths {act .vi with args := [object 7]} = [9] ∧
    paths {act .vi with args := [object 0,(3,{role := .means,kind := .sound})]} = [0] ∧
    paths {act .vi with args := [(2,{role := .object,kind := .sound})]} = [9] := by decide

theorem prefix_contrasts :
    paths (sample .vidKnow [.preverb .sam]) = [9] ∧
    paths (sample .vidFind [.preverb .sam]) = [0] ∧
    paths (sample .kram) = [0,9] ∧
    paths {sample .kram with senses := [(0,.enthusiasm)]} = [9] ∧
    paths {sample .kram [.preverb .sam] with senses := [(0,.enthusiasm)]} = [0] := by decide

private def know (w : B016.Word) : Simple :=
  {sample .jna [.preverb w] with args := [object 0]}

theorem knowledge_contrasts :
    paths {know .apa with senses := [(0,.deny)]} = [9] ∧
    paths {know .apa with senses := [(0,.deny)],left := [.particle .apa]} = [0] ∧
    paths (know .prati) = [9] ∧
    paths {know .prati with senses := [(0,.longingMemory)]} = [0] ∧
    paths {know .prati with senses := [(0,.longingMemory)],args := []} = [9] := by decide

private def pair (time : Nat) (yes : Bool) : Simple :=
  {sample .vad with actor := ⟨7,2⟩,reports := some (⟨1,true,4,8,true⟩,[⟨2,true,time,8,yes⟩])}

private def solo : Simple :=
  {sample .vad [.preverb .anu] with reports := some (⟨1,true,4,8,true⟩,[])}

theorem speech_contrasts :
    paths (pair 4 true) = [10] ∧ paths (pair 4 false) = [1,10] ∧
    paths (pair 5 false) = [1] ∧
    paths {pair 4 false with senses := [(0,.soothe)]} = [10] ∧
    paths solo = [9] ∧ paths {solo with args := [object 0]} = [0] := by decide

private def third (r : Voices.Root) : Simple :=
  {sample r [.preverb .pra,.preverb .sam] with
   conduct := .asista, args := [(2,{role := .recipient,form := .third})]}

theorem argument_contrasts :
    paths (sample .grTud [.preverb .ava]) = [9] ∧
    paths (sample .grKry [.preverb .ava]) = [0] ∧
    paths {sample .grTud [.preverb .sam] with senses := [(0,.assent)]} = [9] ∧
    paths {sample .car [.preverb .ut] with args := [object 0]} = [9] ∧
    paths (third .car) = [9] ∧ paths (third .daGive) = [9] ∧
    paths {third .daGive with conduct := .ordinary} = [0] ∧
    paths {sample .yam [.preverb .upa] with senses := [(0,.marry 2)]} = [0] ∧
    paths {sample .yam [.preverb .upa] with senses := [(0,.marry 1)]} = [9] := by decide

private def effect (x : Cause) := (causative x).map (fun t => t.2.index.val)

private def instigate (r : RemainingVoices.Root) : Cause :=
  {root := r,event := 0,actor := ⟨1,1⟩,originalAction := 5,causedAction := 5,
   target := 2,causingEvent := 9,causer := ⟨2,2⟩,benefits := [(9,.principal 6 2)]}

theorem causal_contrasts :
    effect (instigate .other) = [10] ∧
    effect {instigate .other with benefits := [(9,.principal 6 1)]} = [1] ∧
    effect {instigate .other with benefits := [(9,.principal 6 2),(9,.cue 6 2)]} = [1,10] ∧
    effect (instigate .sruFlow) = [1] ∧ effect (instigate .sru) = [10] ∧
    effect {instigate .other with sense := .ingestion} = [1] ∧
    effect {instigate .ad with sense := .ingestion} = [10] ∧
    effect {instigate .paDrink with sense := .ingestion} = [10] := by decide

private def animate (w : B016.Word) : Cause :=
  {instigate .yam with sentient := [1],left := [.augment,.preverb w]}

theorem veto_contrasts :
    effect (animate .aang) = [10] ∧ effect (animate .upa) = [1] ∧
    effect {animate .aang with benefits := []} = [1] ∧
    effect {animate .aang with prior := .otherNic} = [1] ∧
    effect {animate .upa with prior := .causalNic} = [10] := by decide

private def promoted : Cause :=
  {instigate .other with args := [object 0],benefits := [],sentient := [1]}

theorem transfer_contrasts :
    effect promoted = [10] ∧ effect {promoted with causedAction := 6} = [1] ∧
    effect {promoted with sense := .adhyana} = [1] ∧
    effect {promoted with prior := .otherNic} = [1] ∧
    effect {promoted with root := .budh} = [] ∧
    effect {promoted with causer := ⟨2,0⟩} = [] := by decide

end Panini.Whole.VerbVoiceSelection
