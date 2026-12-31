import Panini.Whole.Retention
import Panini.Whole.Nominal
import Panini.Certified.CaseCompounds
import Panini.Certified.CaseAssignment
import Panini.Certified.Relations
import Panini.Certified.ActionNouns
import Panini.Certified.ClassMarkers

/-!
# The locative in a compound with bandha

The Kāśikā on 2.1.41 (siddhaśuṣkapakvabandhaiś ca) gives cakrabandha.
On 6.3.13 it gives both cakre-bandha and cakra-bandha in the ghañ
analysis. On 6.3.19 it gives
a distinct pacādi ac analysis for the bare form. We follow the Kāśikā
and Nyāsa in allowing the ghañ choice in a tatpuruṣa. The Tattvabodhinī
under 6.3.13 reports another view. Numbering here follows the project
and Kāśikā headings, including where the site's navigation is offset.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.134.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.36.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm

Input is an analysed event of unprefixed bandh, without role promotion,
competing special cases, naming, negation or special lexical inflection.
The dependent is an ordinary masculine or neuter short-a stem. The
intended reading of the head and the agent lexicon are supplied, never
the affix. We restrict the two grants to this lexical bandha, taking its
stem spelling and masculine nominative singular analysis as given.
No general phonology of kṛt stems or exhaustive affix competition.

Results are the two pieces before external contact or pause. In particular
the free head has -as, the dual locative -ayos. Neither the free phrase
nor the compounds have been put through external sandhi. A compound is
returned before adding its new outer inflection. No bahuvrīhi, other
locative heads, 6.3.14 usage inference or independent aluk ground.
-/
namespace Panini.Whole.KeptCase

open Batch Certified
open B063 (Count Case sup)
open Nominal (Affixed BaseOf Numbered)
open ActionNouns (Meaning)

structure Input where
  scene : B015.Scene
  event : Nat
  participant : Nat
  marks : List CaseAssignment.Expression := []
  leftUnit : Nat
  rightUnit : Nat
  stem : String
  gender : Grammar.Paradigm.Gender
  count : Nat
  meaning : Meaning
  lexicon : List ClassMarkers.Entry := []
  facts : List ClassMarkers.Feature := []

inductive Origin where
  | ghan | ac
  deriving DecidableEq, Repr

def Origin.label : Origin → String
  | .ghan => "ghañ"
  | .ac => "ac"

def root : ClassMarkers.Host := ⟨"bandh",[]⟩

def asAction (x : Input) :=
  ActionNouns.action ⟨{key := root.root, sounds := root.root, meaning := x.meaning},
    ⟨[],root.root,.ghan⟩⟩

def asAgent (x : Input) :=
  ClassMarkers.run ClassMarkers.agentAffix
    ⟨root,⟨x.meaning == .participant .agent false,x.facts,x.lexicon⟩,root,"ac"⟩

def select (x : Input) : Option Origin :=
  if asAction x then some .ghan else if asAgent x then some .ac else none

def AgentUse (x : Input) :=
  x.meaning = .participant .agent false ∧
    ∃ fs, ClassMarkers.Entry.mk .paci root fs ∈ x.lexicon ∧ ∀ f ∈ fs, f ∈ x.facts

def Motivated (x : Input) : Origin → Prop
  | .ghan => x.meaning = .action
  | .ac => AgentUse x

theorem action_iff (x : Input) : asAction x = true ↔ x.meaning = .action := by
  simp [asAction,ActionNouns.exactAction.iff_spec,ActionNouns.Event,ActionNouns.Gives,
    ActionNouns.Result]

theorem agent_iff (x : Input) : asAgent x = true ↔ AgentUse x := by
  simp [asAgent,ClassMarkers.exactAgentAffix.iff_spec,ClassMarkers.AgentAffix,
    ClassMarkers.same,ClassMarkers.answer,ClassMarkers.EntryOf,AgentUse]

-- connects: Panini.Certified.ActionNouns | Panini.Certified.ClassMarkers | select_iff | Resolve the two bandha analyses by meaning and the requirements of the actual agent entry.
theorem select_iff (x : Input) (j : Origin) :
    select x = some j ↔ Motivated x j := by
  unfold select
  by_cases a : x.meaning = .action
  · cases j <;> simp [action_iff,a,Motivated,AgentUse]
  · cases j <;> simp [action_iff,a,agent_iff,Motivated]

def argument (x : Input) : CaseAssignment.Argument :=
  ⟨⟨x.event,x.participant,.locus⟩,x.marks⟩

def request (x : Input) : Nominal.Request := ⟨x.stem,x.gender,.loc,x.count⟩

def attached (x : Input) (b : String) (n : Count) : Affixed :=
  Nominal.attachAt (request x) b n

def assign (x : Input) (a : Affixed) :=
  Relations.locus ⟨x.scene,x.participant,[.adhikarana]⟩ &&
    CaseAssignment.locative ⟨⟨.other,.argument (argument x)⟩,a.num,a.cas,a.suffix⟩

def Locus (x : Input) :=
  (∃ bearer, (Relations.Principal x.scene bearer ∨ bearer ∈ x.scene.objects) ∧
    (bearer,x.participant) ∈ x.scene.locations) ∧
  x.participant ∈ x.scene.participants ∧ CaseAssignment.Unexpressed (argument x)

-- connects: Panini.Certified.Relations | Panini.Certified.CaseAssignment | assign_iff | Require support through an agent or object and an unexpressed relation at that occurrence before admitting the actual numbered locative citation.
theorem assign_iff (x : Input) (a : Affixed) :
    assign x a = true ↔ Locus x ∧ a.cas = .loc ∧ (.loc,a.num) ∈ B063.readSup a.suffix := by
  simp [assign,Relations.exactSupport.iff_spec,Relations.locusSpec,Relations.Support,
    Relations.Receives,CaseAssignment.exactLocative.iff_spec,CaseAssignment.locativeSpec,
    CaseAssignment.Distance,CaseAssignment.Locus,CaseAssignment.Reads,Locus,argument,and_assoc]

def convert : Case → B020.Case
  | .nom => .nom | .acc => .acc | .instr => .ins | .dat => .dat
  | .abl => .abl | .gen => .gen | .loc => .loc

def pair (x : Input) (a : Affixed) (r : CaseCompounds.Result) : CaseCompounds.Query :=
  { left := {key := x.stem, unitId := x.leftUnit, vibhakti := convert a.cas,
             object := x.participant, ground := 0}
    right := {key := "bandha", unitId := x.rightUnit, vibhakti := .nom,
              object := x.event, ground := 1}
    result := r }

def form (x : Input) (a : Affixed) (r : CaseCompounds.Result) :=
  CaseCompounds.run .locative CaseCompounds.fixedLoc (pair x a r)

theorem form_iff (x : Input) (a : Affixed) (r : CaseCompounds.Result) :
    form x a r = true ↔ x.leftUnit = x.rightUnit ∧ a.cas = .loc ∧
      (r = .tatpurusa .left .right ∨ r = .separate) := by
  have h : convert a.cas = .loc ↔ a.cas = .loc := by cases a.cas <;> decide
  rw [form,CaseCompounds.exactFixed.iff_spec]
  constructor
  · rintro ⟨i,j,ne,u,c,_,w⟩
    cases i <;> cases j <;>
      simp [pair,CaseCompounds.Query.get,CaseCompounds.InFrame,h] at ne u c w
    exact ⟨u,c,w⟩
  · rintro ⟨u,c,w⟩
    refine ⟨.left,.right,by decide,u,h.mpr c,.inr (.inr (.inr ⟨rfl,rfl⟩)),?_⟩
    simp [pair,w]

/-- Only a successful formation can lead to a compound site. Both
forms of the 2.1.11 option will be revisited on this same pair. -/
def prepare (x : Input) : Option (Origin × Affixed) :=
  (select x).bind fun j =>
    (Nominal.produce (request x)).bind fun p =>
      if assign x p.2 && form x p.2 (.tatpurusa .left .right) then some (j,p.2) else none

def Ground (x : Input) := Locus x ∧ x.leftUnit = x.rightUnit

def Ready (x : Input) (j : Origin) (b : String) (n : Count) :=
  Ground x ∧ Motivated x j ∧ BaseOf x.stem b ∧ Numbered x.count n

theorem recognizes (x : Input) (b : String) (n : Count) :
    (assign x (attached x b n) && form x (attached x b n) (.tatpurusa .left .right)) =
      true ↔ Ground x := by
  simp [assign_iff,form_iff,Ground,attached,Nominal.attachAt,request,B063.readSupIff]

-- connects: Panini.Whole.Attachment | Panini.Certified.CaseCompounds | prepare_iff | The case carried by the actual short-a attachment supplies the subordinate of 2.1.41, with the independently selected head analysis.
theorem prepare_iff (x : Input) (j : Origin) (a : Affixed) :
    prepare x = some (j,a) ↔ ∃ b n, Ready x j b n ∧ a = attached x b n := by
  simp only [prepare,Option.bind_eq_some,select_iff,Nominal.selected,Option.map_eq_some']
  constructor
  · rintro ⟨k,h,p,⟨b,hb,n,hn,rfl⟩,v⟩
    change (if assign x (attached x b n) && form x (attached x b n)
      (.tatpurusa .left .right) then some (k,attached x b n) else none) = some (j,a) at v
    split at v
    · rename_i e
      cases v
      exact ⟨b,n,⟨(recognizes ..).mp e,h,(Nominal.parse_iff ..).mp hb,
        (Nominal.column ..).mp hn⟩,rfl⟩
    · contradiction
  · rintro ⟨b,n,⟨e,h,hb,hn⟩,rfl⟩
    refine ⟨j,h,_,⟨b,(Nominal.parse_iff ..).mpr hb,n,(Nominal.column ..).mpr hn,rfl⟩,?_⟩
    exact if_pos ((recognizes ..).mpr e)

def site (x : Input) (j : Origin) : CaseRetention.Frame :=
  {left := {key := x.stem},
   right := {key := "bandha",root := some root.root, affix := j.label,suffixSegment := "a"}}

def query (x : Input) (j : Origin) (a : Affixed) (z : Option String) :
    CaseRetention.Query := ⟨site x j,a.cas,a.num,z⟩

def protectedCase (x : Input) (j : Origin) (a : Affixed) :=
  Retention.heading 13 &&
    CaseRetention.locative CaseRetention.bond .optional (query x j a (some a.suffix))

def veto (x : Input) (j : Origin) (a : Affixed) :=
  Retention.heading 19 &&
    CaseRetention.run .loc CaseRetention.prohibited .remove (query x j a none)

theorem eligible {x : Input} {b : String} (h : BaseOf x.stem b) (j : Origin) :
    CaseRetention.Suitable (site x j).left :=
  ⟨'a',⟨b.data,h.1⟩,.inl rfl⟩

theorem protected_iff {x : Input} {b : String} (h : BaseOf x.stem b)
    (n : Count) (j : Origin) :
    protectedCase x j (attached x b n) = true ↔ j = .ghan := by
  have e := eligible h j
  have retained : CaseRetention.Retained
      (query x j (attached x b n) (some (sup .loc n))) :=
    ⟨_,rfl,(B063.readSupIff ..).mpr rfl⟩
  have loc : CaseRetention.Locative (query x j (attached x b n) (some (sup .loc n))) :=
    ⟨⟨rfl,_,rfl⟩,e⟩
  change (Retention.heading 13 && CaseRetention.locative CaseRetention.bond
    .optional (query x j (attached x b n) (some (sup .loc n)))) = true ↔ _
  simp only [Bool.and_eq_true,Retention.scope,CaseRetention.exactBond.iff_spec,
    CaseRetention.Bond,CaseRetention.EitherForm,retained,loc]
  change (_ ∧ True ∧ "bandha" = "bandha" ∧ j.label = "ghañ" ∧ (True ∨ _)) ↔ _
  cases j <;> simp [Origin.label]

theorem veto_iff {x : Input} {b : String} (h : BaseOf x.stem b)
    (n : Count) (j : Origin) :
    veto x j (attached x b n) = true ↔ j = .ac := by
  have e := eligible h j
  have d : CaseRetention.Domain (site x j) := ⟨rfl,_,rfl⟩
  simp only [veto,Bool.and_eq_true,Retention.scope,CaseRetention.exactProhibition.iff_spec,
    CaseRetention.Prohibition,query,CaseRetention.Deleted,d,e]
  cases j <;> simp [site,Origin.label,root,attached,Nominal.attachAt,request]

-- connects: Panini.Whole.Retention | Panini.Certified.CaseRetention | priority | At an admitted bandha site the 6.3.19 veto and the special 6.3.13 permission are disjoint and exhaustive.
theorem priority {x : Input} {b : String} (h : BaseOf x.stem b)
    (n : Count) (j : Origin) :
    veto x j (attached x b n) = !protectedCase x j (attached x b n) := by
  rw [Bool.eq_iff_iff,Bool.not_eq_true',← Bool.not_eq_true,veto_iff h,protected_iff h]
  cases j <;> decide

/-- Both prospective luk operations consult containment. The head is
the fixed nominative singular, even if the locus is dual or plural. -/
def deletion (n : Count) (c : RootChanges.Container) :=
  RootChanges.internalLuk ⟨.sup .seventh (Retention.number n),c,.luk⟩ &&
    RootChanges.internalLuk ⟨.sup .first .sg,c,.luk⟩

theorem deletion_iff (n : Count) (c : RootChanges.Container) :
    deletion n c = true ↔ c = .dhatu ∨ c = .pratipadika := by
  simp [deletion,RootChanges.exactInternal.iff_spec,RootChanges.internalSpec]

structure Trace where
  origin : Origin
  number : Count
  incoming : String
  left : Option String
  right : Option String
  deriving DecidableEq, Repr

abbrev Pieces := String × String
abbrev Result := Trace × Pieces

def bare (x : Input) (j : Origin) (a : Affixed) : Result :=
  (⟨j,a.num,a.suffix,none,none⟩,x.stem,"bandha")

def retain (j : Origin) (a : Affixed) : List Result :=
  (Nominal.compute false a).map fun (_,t) =>
    (⟨j,a.num,a.suffix,some a.suffix,none⟩,t.base ++ t.text,"bandha")

def head : Affixed := ⟨"bandh",.masc,.nom,.sg,sup .nom .sg⟩

def apart (j : Origin) (a : Affixed) : List Result :=
  (Nominal.compute false a).flatMap fun (_,l) =>
    (Nominal.compute false head).map fun (_,r) =>
      (⟨j,a.num,a.suffix,some a.suffix,some head.suffix⟩,l.base ++ l.text,r.base ++ r.text)

/-- A prohibition blocks only retention. A free pair must keep both
endings. Only a surviving internal locative enters the vowel edits. -/
def finish (x : Input) (j : Origin) (a : Affixed) : List Result :=
  (if deletion a.num .pratipadika then
     [bare x j a] ++
       (if veto x j a then [] else if protectedCase x j a then retain j a else [])
   else []) ++
  (if form x a .separate && !deletion a.num .external then apart j a else [])

def run (x : Input) : List Result :=
  match prepare x with
  | some (j,a) => finish x j a
  | none => []

def tail : Count → String
  | .sg => "e" | .du => "ayos" | .pl => "eṣu"

def Evidence (x : Input) (j : Origin) (b : String) (n : Count) (z : String)
    (t : Trace) (w : Pieces) :=
  (t = ⟨j,n,z,none,none⟩ ∧ w = (x.stem,"bandha")) ∨
  (j = .ghan ∧ t = ⟨j,n,z,some z,none⟩ ∧ w = (b ++ tail n,"bandha")) ∨
  (t = ⟨j,n,z,some z,some "su"⟩ ∧ w = (b ++ tail n,"bandhas"))

def Reading (x : Input) (t : Trace) (w : Pieces) :=
  ∃ j b n z, Ready x j b n ∧ (.loc,n) ∈ B063.readSup z ∧ Evidence x j b n z t w

def Domain (x : Input) :=
  Ground x ∧ (x.meaning = .action ∨ AgentUse x) ∧
    (∃ b, BaseOf x.stem b) ∧ 0 < x.count

theorem endings (x : Input) (n : Count) :
    Nominal.underlying x.gender .loc n = tail n := by cases n <;> rfl

theorem retained_word (x : Input) (j : Origin) (b : String) (n : Count) :
    retain j (attached x b n) =
      [(⟨j,n,sup .loc n,some (sup .loc n),none⟩,b ++ tail n,"bandha")] := by
  rw [retain,Nominal.computed]
  simp [attached,Nominal.attachAt,request,endings]

theorem free_words (x : Input) (j : Origin) (b : String) (n : Count) :
    apart j (attached x b n) =
      [(⟨j,n,sup .loc n,some (sup .loc n),some "su"⟩,b ++ tail n,"bandhas")] := by
  rw [apart,Nominal.computed]
  simp [attached,Nominal.attachAt,request,endings,Nominal.computed,head]
  exact ⟨rfl,rfl⟩

-- connects: Panini.Certified.RootChanges | Panini.Whole.Resolution | finish_eq | Only retained endings enter nominal resolution, leaving two distinct compound stems for the action and a separate free pair for either reading.
theorem finish_eq {x : Input} {j : Origin} {b : String} {n : Count}
    (r : Ready x j b n) :
    finish x j (attached x b n) =
      [bare x j (attached x b n)] ++
      (if j = .ghan then
        [(⟨j,n,sup .loc n,some (sup .loc n),none⟩,b ++ tail n,"bandha")] else []) ++
      [(⟨j,n,sup .loc n,some (sup .loc n),some "su"⟩,b ++ tail n,"bandhas")] := by
  have sep : form x (attached x b n) .separate = true :=
    (form_iff ..).mpr ⟨r.1.2,rfl,.inr rfl⟩
  have outside : deletion (attached x b n).num .external = false :=
    Bool.eq_false_iff.mpr (by simp [deletion_iff])
  have inside : deletion (attached x b n).num .pratipadika = true :=
    (deletion_iff ..).mpr (.inr rfl)
  have v := veto_iff r.2.2.1 n j
  have k := protected_iff r.2.2.1 n j
  simp only [finish,sep,inside,outside,v,k,retained_word,free_words]
  cases j <;> simp

theorem finish_iff {x : Input} {j : Origin} {b : String} {n : Count}
    (r : Ready x j b n) (t : Trace) (w : Pieces) :
    (t,w) ∈ finish x j (attached x b n) ↔ Evidence x j b n (sup .loc n) t w := by
  rw [finish_eq r]
  cases j <;> simp [Evidence,bare,attached,Nominal.attachAt,request,or_assoc]

-- connects: Panini.Certified.CaseCompounds | Panini.Certified.CaseRetention | run_iff | On the same two tokens recover exactly the role, case, head provenance and surviving slots behind every free or compounded spelling.
theorem run_iff (x : Input) (t : Trace) (w : Pieces) :
    (t,w) ∈ run x ↔ Reading x t w := by
  constructor
  · unfold run
    cases e : prepare x with
    | none => simp
    | some p =>
      obtain ⟨j,a⟩ := p
      obtain ⟨b,n,r,rfl⟩ := (prepare_iff ..).mp e
      exact fun m => ⟨j,b,n,_,r,(B063.readSupIff ..).mpr rfl,(finish_iff r ..).mp m⟩
  · rintro ⟨j,b,n,z,r,m,wit⟩
    obtain rfl := (B063.readSupIff ..).mp m
    have h := (prepare_iff x j (attached x b n)).mpr ⟨b,n,r,rfl⟩
    rw [run,h]
    exact (finish_iff r ..).mpr wit

theorem admitted (x : Input) : Domain x ↔ ∃ j b n, Ready x j b n := by
  constructor
  · rintro ⟨g,m,⟨b,h⟩,p⟩
    obtain ⟨n,k⟩ : ∃ n, Numbered x.count n := by
      by_cases a : x.count = 1
      · exact ⟨.sg,a⟩
      by_cases d : x.count = 2
      · exact ⟨.du,d⟩
      exact ⟨.pl,show 3 ≤ x.count by omega⟩
    rcases m with a|a
    · exact ⟨.ghan,b,n,g,a,h,k⟩
    · exact ⟨.ac,b,n,g,a,h,k⟩
  · rintro ⟨j,b,n,g,m,h,k⟩
    refine ⟨g,?_,⟨b,h⟩,?_⟩
    · cases j
      · exact .inl m
      · exact .inr m
    · cases n <;> simp only [Numbered] at k <;> omega

/-- Every admitted analysis has a completed compound even if
the retention alternative is prohibited. -/
theorem progress (x : Input) :
    Domain x ↔ ∃ t, (t,x.stem,"bandha") ∈ run x ∧ t.left = none ∧ t.right = none := by
  rw [admitted]
  constructor
  · rintro ⟨j,b,n,r⟩
    exact ⟨⟨j,n,sup .loc n,none,none⟩,
      (run_iff ..).mpr ⟨j,b,n,_,r,(B063.readSupIff ..).mpr rfl,.inl ⟨rfl,rfl⟩⟩,rfl,rfl⟩
  · rintro ⟨t,h,_⟩
    obtain ⟨j,b,n,_,r,_⟩ := (run_iff ..).mp h
    exact ⟨j,b,n,r⟩

def grammar : Pass Input Trace Pieces where
  accepts := Domain
  allows := Reading
  run := run
  checked := run_iff
  progress x := by
    constructor
    · intro h
      obtain ⟨t,m,_⟩ := (progress x).mp h
      exact ⟨t,_,(run_iff ..).mp m⟩
    · rintro ⟨_,_,j,b,n,_,r,_⟩
      exact (admitted x).mpr ⟨j,b,n,r⟩

/-- There is no recursive rescheduling. The finite lexical, event and
expression scans choose at most one attachment. At most two compound
paths and one free path follow. -/
theorem bound (x : Input) : (run x).length ≤ 3 ∧ (run x).Nodup := by
  unfold run
  cases h : prepare x with
  | none => simp
  | some p =>
    obtain ⟨j,a⟩ := p
    obtain ⟨b,n,r,rfl⟩ := (prepare_iff ..).mp h
    change (finish x j (attached x b n)).length ≤ 3 ∧ (finish x j (attached x b n)).Nodup
    rw [finish_eq r]
    cases j <;> simp [bare,attached,Nominal.attachAt,request]

/-- Reading a visible internal locative back recovers action meaning
even though the bare compound itself cannot disambiguate the two. -/
theorem kept_iff (x : Input) :
    (∃ t w, (t,w) ∈ run x ∧ t.left = some t.incoming ∧ t.right = none) ↔
      Domain x ∧ x.meaning = .action := by
  constructor
  · rintro ⟨t,w,m,hl,hr⟩
    obtain ⟨j,b,n,z,r,_,e⟩ := (run_iff ..).mp m
    refine ⟨(admitted x).mpr ⟨j,b,n,r⟩,?_⟩
    rcases e with ⟨rfl,_⟩|⟨rfl,_,_⟩|⟨rfl,_⟩
    · contradiction
    · exact r.2.1
    · contradiction
  · rintro ⟨d,m⟩
    obtain ⟨_,b,n,r⟩ := (admitted x).mp d
    have g : Ready x .ghan b n := ⟨r.1,m,r.2.2⟩
    exact ⟨⟨.ghan,n,sup .loc n,some (sup .loc n),none⟩, (b ++ tail n,"bandha"),
      (run_iff ..).mpr ⟨.ghan,b,n,_,g,(B063.readSupIff ..).mpr rfl,
        .inr (.inl ⟨rfl,rfl,rfl⟩)⟩,rfl,rfl⟩

def wheel : Input :=
  { scene := {participants := [1,2], controls := [(1,2)], locations := [(1,2)]}
    event := 7, participant := 2, leftUnit := 8, rightUnit := 8
    stem := "cakra", gender := .neuter, count := 1, meaning := .action
    lexicon := [⟨.paci,root,[]⟩] }

def binder : Input := {wheel with meaning := .participant .agent false}

theorem wheel_pair :
    grammar.outputs wheel =
      [("cakra","bandha"),("cakre","bandha"),("cakre","bandhas")] ∧
    grammar.outputs binder = [("cakra","bandha"),("cakre","bandhas")] := by decide +kernel

theorem controls :
    grammar.outputs {binder with lexicon := []} = [] ∧
    grammar.outputs {wheel with rightUnit := 9} = [] ∧
    grammar.outputs {wheel with marks := [⟨⟨7,2,.locus⟩,some .krt⟩]} = [] ∧
    grammar.outputs {wheel with scene := {wheel.scene with locations := [(2,1)]}} = [] ∧
    grammar.outputs {wheel with count := 0} = [] ∧
    grammar.outputs {wheel with count := 2, marks := [⟨⟨7,1,.locus⟩,some .krt⟩]} =
      [("cakra","bandha"),("cakrayos","bandha"),("cakrayos","bandhas")] ∧
    grammar.outputs {wheel with count := 4} =
      [("cakra","bandha"),("cakreṣu","bandha"),("cakreṣu","bandhas")] := by decide +kernel

end Panini.Whole.KeptCase
