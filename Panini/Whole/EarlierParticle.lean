import Panini.Whole.Pass
import Panini.Whole.Agreement
import Panini.Whole.AoristStem
import Panini.Whole.PastContext
import Panini.Derivation.ContextAgreement
import Panini.Certified.Absolutives
import Panini.Certified.RootChanges
import Panini.Certified.EchoVowels

/-!
# Answering a question about one's earlier speech

Kāśikā on 3.2.110,120–121. The second dialogue at 120 gives
*nanu bravīmi bhoḥ*. The counterexample there lacks a preceding question.
The options at 121 illustrate kṛ. Applying them here to brū, including
the first-person *avocam*, is a prediction. Only the isolated verb is
returned. Neither the particle nor bhoḥ is joined to it.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/

Take ordinary agentive parasmaipada of unprefixed adādi brū, one
speaker, regular numerical agreement with spoken or understood asmad.
No honorific plural, middle, special voice, prohibition, other particles,
accent or external sandhi. All temporal alternatives must start today
and be over now. This narrower domain avoids independently licensed
laṅ and liṭ. It is not a same-day condition on 120 itself. Turn keys,
addresses, topics, particle scope, dates and the intended answer link
are supplied. A preceding question counts only if these records match.
A failed link leaves an ordinary past assertion within this domain.

NearPast treats questions about gam. PastSpeech gives answers with kṛ.
ContextAgreement supplies the adjacent first-person brū derivation,
assuming laṭ. Here exception or default determines whether that very
entry survives. AoristFormation starts with vac and tip. Here the
substitution of vac and the change of mip are both consequences.

Kāśikā on the present of brū and on the prospective suffix class.
The i of cli serves pronunciation. Its marker is c.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.93.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.43.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.114.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.53.htm

Kāśikā at 3.1.52 expressly includes vac substituted for brūñ.
Bālamanoramā at 7.4.20 explains insertion within vac followed by guṇa.
The secondary am has internal short a before it, so 6.1.97 takes
precedence over homogeneous lengthening.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.52.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.20.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.101.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.97.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.71.htm
-/

namespace Panini.Whole.EarlierParticle
open Batch Certified Grammar
open Derivation

inductive Particle where
  | nanu | na | nu | neutral
  deriving DecidableEq

def cue : Particle → Tense.Cue
  | .nanu => .nanu
  | .na => .na
  | .nu => .nu
  | .neutral => .other 0

structure Question where
  turn : Nat
  addressed : Nat
  topic : Nat
  stamp : Nat

structure Input where
  root : RootChanges.Root := .bru
  event : Nat
  time : Tense.Calendar
  speaker : Nat
  actor : Personal.Party
  pronoun : B018.Realization := .understood
  particle : Particle
  target : Nat
  respondsTo : Option Nat
  questions : List Question

def Answer (x : Input) :=
  ∃ q ∈ x.questions, x.respondsTo = some q.turn ∧ q.addressed = x.speaker ∧
    q.topic = x.event ∧ q.stamp < x.time.now

def Mandatory (x : Input) := Answer x ∧ x.target = x.event ∧ x.particle = .nanu

def Optional (x : Input) :=
  Answer x ∧ x.target = x.event ∧ (x.particle = .na ∨ x.particle = .nu)

theorem incompatible {x : Input} (h : Optional x) : ¬ Mandatory x := by
  rintro ⟨_,_,k⟩
  simp [Optional,k] at h

def LocalDay (x : Input) := ∀ s ∈ Tense.times x.time, x.time.dawn ≤ s.start

def Frame (x : Input) := x.root = .bru ∧ x.speaker = x.actor.id ∧
  x.actor.count = 1 ∧ LocalDay x

def Domain (x : Input) := Frame x ∧ Tense.Past x.time

def mip := Agreement.make .parasmai .uttama .eka

def ready (x : Input) :=
  x.root == .bru &&
  B018.agree x.actor.id (some ⟨.asmad,x.speaker,x.pronoun⟩) == .uttama &&
  Agreement.counted x.actor.count .parasmai mip &&
  (Tense.times x.time).all fun s => decide (x.time.dawn ≤ s.start)

theorem ready_iff (x : Input) : ready x = true ↔ Frame x := by
  by_cases h : x.speaker = x.actor.id <;>
    simp [ready,mip,Agreement.count_iff,Personal.CountFits,B018.agree,h,Frame,
      LocalDay,List.all_eq_true,and_assoc]

def topics (x : Input) := x.questions.filterMap fun q =>
  if x.respondsTo == some q.turn && q.addressed == x.speaker then
    some (q.topic,q.stamp) else none

def scene (x : Input) (s : Tense.Sign) : Tense.Scene :=
  {time := x.time, result := .give s, event := x.event, root := .other 363,
   words := [(x.target,cue x.particle)], answersTo := topics x}

theorem reply_iff (x : Input) (s : Tense.Sign) :
    Tense.Reply (scene x s) ↔ Answer x := by
  simp only [Tense.Reply,scene,topics,List.mem_filterMap,Answer]
  constructor
  · rintro ⟨t,⟨q,hq,h⟩,before⟩
    split at h
    · rename_i eq
      obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp eq
      obtain ⟨c,d⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨q,hq,beq_iff_eq.mp a,beq_iff_eq.mp b,c,d.symm ▸ before⟩
    · contradiction
  · rintro ⟨q,hq,a,b,c,d⟩
    exact ⟨q.stamp,⟨q,hq,by simp [a,b,c]⟩,d⟩

inductive Mode where
  | present | aorist
  deriving DecidableEq

def sign : Mode → Tense.Sign
  | .present => .lat
  | .aorist => .lun

def Allows (x : Input) : Mode → Prop
  | .present => Mandatory x ∨ Optional x
  | .aorist => ¬ Mandatory x

/-- Test each proposed effect at the winning instruction. In particular
the default cannot add a second history to the optional reply. -/
def offer (x : Input) (m : Mode) :=
  ready x &&
    if Tense.nanu (scene x .lat) then m == .present
    else if Tense.naNu (scene x .lat) then Tense.naNu (scene x (sign m))
    else Tense.aorist (scene x (sign m)).toBase

theorem nanu_iff (x : Input) :
    Tense.nanu (scene x .lat) = true ↔ Mandatory x ∧ Tense.Past x.time := by
  rw [Tense.exactNanu.iff_spec,Tense.AnswerLaw,reply_iff]
  cases h : x.particle <;> simp [Tense.Word,scene,Mandatory,h,cue,and_assoc,eq_comm]

theorem variant_iff (x : Input) (m : Mode) :
    Tense.naNu (scene x (sign m)) = true ↔ Optional x ∧ Tense.Past x.time := by
  rw [Tense.exactNaNu.iff_spec,Tense.VariantAnswer,reply_iff]
  cases m <;> cases h : x.particle <;>
    simp [Tense.Word,scene,Optional,h,cue,sign,and_assoc,eq_comm]

-- connects: Panini.Certified.Tense | Panini.Whole.Agreement | offer_iff | A matched past reply can retain the primary mip of the single speaker despite the ordinary luṅ licence.
theorem offer_iff (x : Input) (m : Mode) :
    offer x m = true ↔ Domain x ∧ Allows x m := by
  have opt : Tense.naNu (scene x .lat) = true ↔ Optional x ∧ Tense.Past x.time :=
    variant_iff x .present
  rw [offer,Bool.and_eq_true,ready_iff]
  split
  · rename_i h
    obtain ⟨n,p⟩ := (nanu_iff x).mp h
    cases m <;> simp [Allows,Domain,p,n]
  · rename_i hn
    rw [nanu_iff] at hn
    split
    · rename_i h
      obtain ⟨v,p⟩ := opt.mp h
      rw [variant_iff]
      cases m <;> simp [Allows,Domain,p,v,incompatible v]
    · rename_i hv
      rw [opt] at hv
      rw [Tense.exactPast.iff_spec,Tense.AoristLaw]
      by_cases p : Tense.Past x.time
      · have n : ¬ Mandatory x := fun h => hn ⟨h,p⟩
        have v : ¬ Optional x := fun h => hv ⟨h,p⟩
        cases m <;> simp [scene,sign,Allows,Domain,p,n,v]
      · simp [scene,Domain,p]

def start : Pass Input Agreement.Ending Mode where
  accepts := Domain
  allows x e m := e = mip ∧ Domain x ∧ Allows x m
  run x := ([Mode.present,.aorist].filter (offer x)).map (mip,·)
  checked := by
    intro x e m
    simp only [List.mem_map,List.mem_filter,Prod.mk.injEq,offer_iff]
    constructor
    · rintro ⟨_,⟨_,h⟩,rfl,rfl⟩
      exact ⟨rfl,h⟩
    · rintro ⟨rfl,h⟩
      exact ⟨m,⟨by cases m <;> simp,h⟩,rfl,rfl⟩
  progress := by
    intro x
    constructor
    · intro h
      by_cases n : Mandatory x
      · exact ⟨mip,.present,rfl,h,.inl n⟩
      · exact ⟨mip,.aorist,rfl,h,n⟩
    · rintro ⟨_,_,_,d,_⟩
      exact d

/-! The intended stem sign is cli for luṅ, śap before adādi loss in
laṭ. Its class controls the root. The personal ending itself has no
part in this distinction. -/

def intended (m : Mode) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,
   markers := if m = .aorist then ['c'] else ['ś','p'],out := [.ardhadhatuka]}

def replace (m : Mode) :=
  RootChanges.bru
    {root := .bru,first := if m = .aorist then .lung else .other,
     edit := .vac,ardha := Absolutives.assigns (intended m) .ardhadhatuka}

-- connects: Panini.Certified.Absolutives | Panini.Certified.RootChanges | replace_iff | Only the planned cli supplies the ārdhadhātuka context that changes brū to vac.
theorem replace_iff (m : Mode) : replace m = true ↔ m = .aorist := by
  rw [replace,RootChanges.exactBru.iff_spec,RootChanges.bruSpec]
  have cls := Absolutives.exactRemainder.iff_spec (intended m)
  change Absolutives.assigns (intended m) .ardhadhatuka = true ↔ _ at cls
  simp only [cls]
  cases m <;> simp [Absolutives.RemainderSpec,intended]

def vacant (m : Mode) : PastStems.Input :=
  {root := if replace m then .lex "vac.fromBrūñ" else .lex "brū.speak",
   form := if replace m then .vocalized [.c "v"] .a ["c"]
           else .vocalized [.c "b",.c "r"] .longU [],
   current := none, gana := .ad,
   next := if m = .aorist then .lung .para .first .sg else .other "laṭ"}

def inserted (m : Mode) :=
  PastStems.run PastStems.cli (PastStems.trial (vacant m) .cli)

def placed (m : Mode) :=
  AoristStem.install (vacant m) (PastStems.trial (vacant m) .cli).out

def general (m : Mode) := PastStems.run PastStems.sic (PastStems.trial (placed m) .sic)

def special (m : Mode) :=
  PastStems.run PastStems.throwSpeak (PastStems.trial (placed m) .an)

/-- Resolve the competition on the same cli, before applying any
consequences of sic. None records no surviving aorist sign. -/
def winner (m : Mode) : Option PastStems.Marker :=
  if inserted m && general m then
    if special m then some .an else some .sic
  else none

theorem inserted_iff (m : Mode) : inserted m = true ↔ m = .aorist := by
  have g : PastStems.Gives (PastStems.trial (vacant m) .cli) .cli :=
    (PastStems.shape_iff _ _ _ _ _).mp rfl
  rw [inserted,PastStems.exactCli.iff_spec,PastStems.Cli,and_iff_left g]
  cases m <;> simp [PastStems.Lung,PastStems.trial,vacant]

theorem general_iff (m : Mode) : general m = true ↔ m = .aorist := by
  have g : PastStems.Gives (PastStems.trial (placed m) .sic) .sic :=
    (PastStems.shape_iff _ _ _ _ _).mp rfl
  rw [general,PastStems.exactSic.iff_spec,PastStems.Sic,and_iff_left g]
  change (PastStems.Lung (vacant m) ∧ some PastStems.Marker.cli = some .cli) ↔ _
  cases m <;> simp [PastStems.Lung,vacant]

theorem special_iff (m : Mode) : special m = true ↔ m = .aorist := by
  have g : PastStems.Gives (PastStems.trial (placed m) .an) .an :=
    (PastStems.shape_iff _ _ _ _ _).mp rfl
  rw [special,PastStems.exactThrowSpeak.iff_spec,PastStems.ThrowSpeak,
    and_iff_left g,PastStems.AgentCli,PastStems.Replacing]
  have src : (PastStems.trial (placed m) .an).x.root = (vacant m).root := rfl
  rw [src]
  cases m <;>
    simp [PastStems.Lung,PastStems.Agent,PastStems.trial,placed,AoristStem.install,
      PastStems.execute,PastStems.shape,vacant,replace_iff]

-- connects: Panini.Certified.RootChanges | Panini.Certified.PastStems | priority | Vac from brū admits the lexical aṅ even though the newly filled slot also admits general sic.
theorem priority (m : Mode) :
    winner m = if m = .aorist then some .an else none := by
  simp only [winner,Bool.and_eq_true,inserted_iff,general_iff,special_iff]
  cases m <;> simp

def contact (m : Mode) : EchoVowels.Input :=
  {root := if replace m then .vac else .other,
   stem := if replace m then EchoVowels.vacStem else ⟨["b","r"],.uu,[]⟩,
   suffix := if winner m == some .an then "aṅ" else ""}

def augmented (m : Mode) :=
  EchoVowels.atAng .vac EchoVowels.vacStem (.afterVowel "u") (contact m)

-- connects: Panini.Certified.PastStems | Panini.Certified.EchoVowels | augmented_iff | Recover the inner u of the substituted root precisely on the path where aṅ defeated sic.
theorem augmented_iff (m : Mode) (w : List String) :
    w ∈ augmented m ↔ m = .aorist ∧ w = ["v","a","u","c"] := by
  rw [augmented,← CompoundGender.check_iff _ ⟨contact m,w⟩,EchoVowels.exactUm.iff_spec]
  cases m <;> simp [EchoVowels.Applies,contact,priority,replace_iff]

def cell (m : Mode) : AgreementEndings.Cell :=
  ⟨if m = .aorist then .lung else .lat,.para,.uttama,.sg⟩

def secondary (m : Mode) :=
  AgreementEndings.sharedRun .four ⟨cell m,[.a,.m]⟩

theorem secondary_iff (m : Mode) : secondary m = true ↔ m = .aorist := by
  rw [secondary,AgreementEndings.exactSecondaryFour.iff_spec]
  cases m <;> simp [AgreementEndings.sharedSpec,AgreementEndings.inheritance,cell]

/-! The two distinct contacts are the a + inserted u of the root,
then a of aṅ + a of secondary am. Markers have been stripped. -/
open Sandhi (basic)

def nucleus : Sandhi.Window := ⟨basic .a,basic .u,true,[basic .o]⟩

def rightEdge : Sandhi.Context := {w := ⟨basic .a,basic .a,true,[basic .a]⟩}

def phones (span : List Sandhi.Letter) : List B126.Phone :=
  span.filterMap fun letter =>
    match letter with
    | .ordinary p => some p
    | _ => none

def host : PastContext.Site :=
  ⟨.aorist,⟨.p .v,phones nucleus.out ++ [.p .c] ++ phones rightEdge.w.out ++ [.p .m]⟩,false⟩

def assemble (m : Mode) (xs : List String) :=
  if xs == ["v","a","u","c"] && secondary m &&
      Sandhi.basicGuna nucleus && Sandhi.internal rightEdge then
    (PastContext.edit host).toList.map fun mark =>
      String.mk ((PastContext.raw host.host mark).1.map PastContext.code)
  else []

-- connects: Panini.Certified.Sandhi | Panini.Whole.PastContext | assembled | The contraction within vac and the short thematic junction provide the consonant-initial host for aṭ.
theorem assembled : assemble .aorist ["v","a","u","c"] = ["avocam"] := by
  have g : Sandhi.basicGuna nucleus = true :=
    (Sandhi.exactGuna.iff_spec _).mpr ⟨rfl,rfl,⟨.u,rfl,by decide⟩⟩
  have i : Sandhi.internal rightEdge = true :=
    (Sandhi.exactInternal.iff_spec _).mpr ⟨rfl,rfl,rfl,.inl rfl,rfl⟩
  rw [assemble,g,i,(secondary_iff _).mpr rfl,PastContext.edit_eq]
  rfl

def forms (m : Mode) : List (RootChanges.Edit × String) :=
  if replace m then
    ((augmented m).flatMap (assemble m)).map (.vac,·)
  else (ContextAgreement.bru .singular).map (.keep,·)

def Realizes : Mode → RootChanges.Edit → String → Prop
  | .present,e,w => e = .keep ∧ w = "bravīmi"
  | .aorist,e,w => e = .vac ∧ w = "avocam"

-- connects: Panini.Derivation.ContextAgreement | Panini.Certified.EchoVowels | forms_iff | The same first-person input either retains the īṭ path or acquires root-internal u and secondary am.
theorem forms_iff (m : Mode) (e : RootChanges.Edit) (w : String) :
    (e,w) ∈ forms m ↔ Realizes m e w := by
  cases m
  · simp [forms,replace_iff,ContextAgreement.bru_forms.2.1,Realizes]
  · simp [forms,replace_iff,List.mem_map,List.mem_flatMap,augmented_iff,assembled,
      Realizes]
    exact and_congr eq_comm eq_comm

def finish : Pass Mode RootChanges.Edit String where
  accepts _ := True
  allows := Realizes
  run := forms
  checked := forms_iff
  progress := by
    intro m
    refine iff_of_true trivial ?_
    cases m
    · exact ⟨.keep,"bravīmi",rfl,rfl⟩
    · exact ⟨.vac,"avocam",rfl,rfl⟩

def grammar := start.chain finish (fun _ _ _ _ => trivial)

theorem continues {x : Input} {e : Agreement.Ending} {m : Mode}
    (h : (e,m) ∈ start.run x) : ∃ r w, ((e,m,r),w) ∈ grammar.run x :=
  start.continues finish (fun _ _ _ _ => trivial) h

theorem path_iff (x : Input) (e : Agreement.Ending) (m : Mode)
    (r : RootChanges.Edit) (w : String) :
    ((e,m,r),w) ∈ grammar.run x ↔
      (e = mip ∧ Domain x ∧ Allows x m) ∧ Realizes m r w :=
  grammar.checked x (e,m,r) w

def Reading (x : Input) (w : String) := Domain x ∧
  ((w = "bravīmi" ∧ (Mandatory x ∨ Optional x)) ∨ (w = "avocam" ∧ ¬ Mandatory x))

-- connects: Panini.Certified.Tense | Panini.Certified.RootChanges | surface_iff | The scope of the answer controls which of two different root histories a past speaker can actually pronounce.
theorem surface_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Reading x w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨_,m,_⟩,⟨_,d,h⟩,r⟩
    cases m
    · exact ⟨d,.inl ⟨r.2,h⟩⟩
    · exact ⟨d,.inr ⟨r.2,h⟩⟩
  · rintro ⟨d,⟨w,h⟩ | ⟨w,h⟩⟩
    · exact ⟨(mip,.present,.keep),⟨rfl,d,h⟩,rfl,w⟩
    · exact ⟨(mip,.aorist,.vac),⟨rfl,d,h⟩,rfl,w⟩

theorem contrast (x : Input) :
    ("bravīmi" ∈ grammar.outputs x ∧ "avocam" ∈ grammar.outputs x) ↔
      Domain x ∧ Optional x := by
  rw [surface_iff,surface_iff,Reading,Reading]
  constructor
  · rintro ⟨⟨d,h⟩,⟨_,k⟩⟩
    rcases k with ⟨bad,_⟩ | ⟨_,n⟩
    · contradiction
    rcases h with ⟨_,m|v⟩ | ⟨bad,_⟩
    · exact (n m).elim
    · exact ⟨d,v⟩
    · contradiction
  · rintro ⟨d,h⟩
    exact ⟨⟨d,.inl ⟨rfl,.inr h⟩⟩,d,.inr ⟨rfl,incompatible h⟩⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  constructor
  · intro h
    by_cases n : Mandatory x
    · exact ⟨"bravīmi",(surface_iff ..).mpr ⟨h,.inl ⟨rfl,.inl n⟩⟩⟩
    · exact ⟨"avocam",(surface_iff ..).mpr ⟨h,.inr ⟨rfl,n⟩⟩⟩
  · rintro ⟨w,h⟩
    exact ((surface_iff ..).mp h).1

/-- Both passes are finite. The only unbounded inputs are traversed
by structural list operations. There are exactly two mode trials and
at most one realization per trial. -/
theorem bound (x : Input) : (grammar.outputs x).length ≤ 2 := by
  rw [grammar,Pass.outputs_chain]
  change ((([Mode.present,.aorist].filter (offer x)).map (mip,·)).map Prod.snd |>.flatMap
    finish.outputs).length ≤ 2
  cases p : offer x .present <;> cases a : offer x .aorist <;>
    simp [List.filter,p,a] <;> decide

def sample (particle : Particle) : Input :=
  {event := 7,time := ⟨20,10,15,⟨12,some 3⟩,[]⟩,speaker := 3,actor := ⟨3,1⟩,
   particle := particle,target := 7,respondsTo := some 31,questions := [⟨31,3,7,19⟩]}

theorem witness : grammar.outputs (sample .nanu) = ["bravīmi"] ∧
    grammar.outputs (sample .na) = ["bravīmi","avocam"] ∧
    grammar.outputs (sample .nu) = ["bravīmi","avocam"] ∧
    grammar.outputs (sample .neutral) = ["avocam"] := by decide

theorem controls :
    grammar.outputs {sample .nanu with target := 8} = ["avocam"] ∧
    grammar.outputs {sample .nanu with respondsTo := none} = ["avocam"] ∧
    grammar.outputs {sample .nanu with questions := [⟨31,4,7,19⟩]} = ["avocam"] ∧
    grammar.outputs {sample .nu with questions := [⟨31,3,8,19⟩,⟨32,3,7,19⟩]} = ["avocam"] ∧
    grammar.outputs {sample .nanu with questions := [⟨31,3,7,20⟩]} = ["avocam"] ∧
    grammar.outputs {sample .nanu with time.more := [⟨14,none⟩]} = [] ∧
    grammar.outputs {sample .na with time.more := [⟨5,some 1⟩]} = [] ∧
    grammar.outputs {sample .nanu with actor := ⟨4,1⟩} = [] ∧
    grammar.outputs {sample .nanu with actor := ⟨3,2⟩} = [] ∧
    grammar.outputs {sample .na with root := .other} = [] := by decide

end Panini.Whole.EarlierParticle
