import Panini.Whole.ObjectsFromEvents
import Panini.Whole.DutyStem
import Panini.Certified.FutureActions
import Panini.Certified.VerbAlternation
import Panini.Certified.RootGrades

/-!
# What can be wiped and what must be wiped

One unprefixed mṛj in purification, a distinct intended patient, and
ordinary transitive object kṛtyas with the residue ya. A scene describes
this occurrence alone. Ranked intentions belong to each participant.
The modal records may concern other actors or events. For one actor and
event they represent alternative intended readings, with repetitions
immaterial. We compare just ability and necessity, excluding debt,
agentive forms, liṅ, other suffixes, compounds, accent and inflection.
Absence of evidence rejects only this projection. Output is an IAST stem.

Derivation.Krtya and KyapSelection give the ordinary pari-mṛj pair.
Whole.StopChange takes an obligation list for vañc. Here the ordinary
kṛtya licenses in FutureActions are *computed* from an object analysis
and a competition. The modal grant then controls whether the final j of
the strengthened base survives. We do not use a stored ṇyat stem.

Kāśikā 1.4.49 and 3.4.70 on a foremost aim and the transitive reading
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.70.htm

Kāśikā 3.1.94,110,113,124. The comparison disregards indicatory sounds.
113 is prāptavibhāṣā. The Kāśikā illustrates pari, while the Laghu gives
unprefixed mṛjyaḥ under 113 and mārgyaḥ under 7.2.114.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.110.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.124.htm

Kāśikā 3.3.170–172 construes necessity and ability semantically.
Bālamanoramā on 7.2.114 gives priority to vṛddhi over guṇa. Compare
7.3.86 on light upadhā and 7.3.52,65 on the change of the final.
At 65 the examples have avaśya. We follow the reading of a necessity
sense and derive the inner stem alone. The distributions by meaning,
especially mārjya with j, are predictions of the combined rules.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.52.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
-/

namespace Panini.Whole.CleanYa

open Batch Certified Derivation

inductive Mode where
  | ability | necessity
  deriving DecidableEq

structure Input where
  scene : B015.Scene
  actor : Nat
  patient : Nat
  aims : Nat → Relations.Scale
  event : Nat
  claims : List (Nat × Nat × Mode)

def Patient (x : Input) :=
  x.actor ≠ x.patient ∧ x.patient ∈ x.scene.participants ∧
  Relations.Principal x.scene x.actor ∧ 0 < x.aims x.actor x.patient ∧
  ∀ p ∈ x.scene.participants, x.aims x.actor p ≤ x.aims x.actor x.patient

def Has (x : Input) (m : Mode) := (x.event,x.actor,m) ∈ x.claims
def Domain (x : Input) := Patient x ∧ ∃ m, Has x m

/-- No reference effects for incidental objects are supplied here. -/
def event (x : Input) : ObjectsFromEvents.Action :=
  {scene := x.scene, target := x.patient, token := x.event,
   grounds := .effects .other x.actor x.aims [] []}

def root (x : Input) : KrtFormation.Input :=
  {key := "mṛj", sounds := [.c "m",.rv,.c "j"],
   transitive := x.actor != x.patient && ObjectsFromEvents.offered (event x)}

theorem patient_iff (x : Input) : (root x).transitive = true ↔ Patient x := by
  simp [root,ObjectsFromEvents.offered_iff,ObjectsFromEvents.Supported,
    ObjectsFromEvents.Mimics,event,Patient]

inductive Ending where
  | kyap | nyat
  deriving DecidableEq

def key : Ending → B037.Affix
  | .kyap => .kyap
  | .nyat => .nyat

def citation (a : Ending) := Krtya.taught (key a)
def name (a : Ending) := Markers.spell (citation a)
def parts (a : Ending) :=
  (B008.analyse (.affix false false) (citation a)).map DutyStem.block

def proposal (x : Input) (a : Ending) : KrtFormation.Query :=
  ⟨root x,KrtFormation.assemble (root x) .object (name a)⟩

private theorem regular (x : Input) (a : Ending) :
    KrtFormation.Regular (proposal x a) (name a) ↔ Patient x := by
  simp [KrtFormation.Regular,KrtFormation.Parses,proposal,KrtFormation.assemble,
    patient_iff,show (root x).preverbs = [] from rfl,show (root x).companion = none from rfl]

def narrow (x : Input) := KrtFormation.run KrtFormation.shortR (proposal x .kyap)
def broad (x : Input) := KrtFormation.run KrtFormation.basicNyat (proposal x .nyat)
def optional (x : Input) :=
  KrtFormation.run (KrtFormation.optionalKyap ["mṛj"]) (proposal x .nyat)

theorem narrow_iff (x : Input) : narrow x = true ↔ Patient x := by
  rw [narrow,KrtFormation.exactShortR.iff_spec,KrtFormation.ShortR]
  exact ⟨fun h => (regular x .kyap).mp h.2.2.2,fun h =>
    ⟨⟨[.c "m"],.c "j",rfl⟩,show "mṛj" ≠ "kṛp" from by decide,
      show "mṛj" ≠ "cṛtī" from by decide,(regular x .kyap).mpr h⟩⟩

theorem broad_iff (x : Input) : broad x = true ↔ Patient x := by
  rw [broad,KrtFormation.exactBasicNyat.iff_spec]
  exact ⟨fun h => (regular x .nyat).mp h.2,fun h =>
    ⟨.inr (.inr ⟨"j",[.c "m",.rv],rfl⟩),(regular x .nyat).mpr h⟩⟩

theorem optional_iff (x : Input) : optional x = true ↔ Patient x := by
  rw [optional,KrtFormation.exactWipe.iff_spec]
  constructor
  · rintro ⟨_,h | h⟩
    · have e := (KrtFormation.regular_iff _ _ _ _).mpr h
      have last := congrArg (fun w : KrtFormation.Output => w.chain.getLast?) e
      exact absurd (show some (KrtFormation.Element.affix "ṇyat") =
        some (.affix "kyap") from last) (by decide)
    · exact (regular x .nyat).mp h
  · exact fun h => ⟨rfl,.inr ((regular x .nyat).mpr h)⟩

/-! Compare normalized domains on the consonant-final part of 124.
The common facts at this site are established by the two positive
tests. The extra fact includes the exceptions for kṛp and cṛtī. -/

def hal := AffixCompetition.Fact.rootClass "consonant final"
def short := AffixCompetition.Fact.rootClass "short ṛ upadhā outside kṛp and cṛtī"

def rule (a : Ending) : AffixCompetition.Prescription :=
  let n := if a = .kyap then 110 else 124
  let facts := if a = .kyap then [hal,short] else [hal]
  ⟨⟨⟨name a,⟨3,1,n⟩,false⟩,parts a,.direct⟩,[facts]⟩

def site : AffixCompetition.Site := ⟨[],.verbal "mṛj",[hal,short]⟩

def wins (a : Ending) :=
  AffixCompetition.resolve ⟨.withParibhasas,site,rule .kyap,rule .nyat,
    AffixCompetition.adjoin site (rule a).suffix⟩

theorem wins_iff (a : Ending) : wins a = true ↔ a = .kyap := by
  have c := (AffixCompetition.conflict_iff site (rule .kyap) (rule .nyat)).mp rfl
  have no : ¬AffixCompetition.Freedom .withParibhasas (rule .kyap).suffix
      (rule .nyat).suffix := by
    intro h
    have f := (AffixCompetition.relax_iff _ _ _).mpr h
    exact Bool.false_ne_true f
  rw [wins,AffixCompetition.generalOrSpecific _ _ _ _ _ c,
    or_iff_left (fun h => no h.1),AffixCompetition.bears_iff]
  cases a <;> decide

def initial (x : Input) (a : Ending) := narrow x && broad x && wins a

-- connects: Panini.Certified.KrtFormation | Panini.Certified.AffixCompetition | priority | The stronger upadhā rule excludes the homophonous ṇyat proposal before the independent option.
theorem priority (x : Input) (a : Ending) :
    initial x a = true ↔ Patient x ∧ a = .kyap := by
  simp [initial,narrow_iff,broad_iff,wins_iff]

/-- Declining the prior kyap permits only an independently proposed
alternative. It cannot create a kṛtya object without a patient. -/
def offered (x : Input) (a : Ending) :=
  initial x a || (a == .nyat && initial x .kyap && optional x)

theorem offered_iff (x : Input) (a : Ending) : offered x a = true ↔ Patient x := by
  cases a <;> simp [offered,priority,optional_iff]

/-! The ordinary license list for this token is generated upstream.
Read modes for this event only. The modal rule checks the actor. -/

def host (x : Input) : FutureActions.Host := ⟨(root x).key,x.event⟩

def normal (x : Input) :=
  ([Ending.kyap,.nyat].filter (offered x)).map fun a =>
    FutureActions.License.mk (host x) .krtyaObject (name a)

def quality : Mode → FutureActions.Property
  | .ability => .able
  | .necessity => .necessarilyActs

def evidence (x : Input) :=
  (x.claims.filter fun p => p.1 == x.event).map fun p => (p.2.1,quality p.2.2)

theorem evidence_iff (x : Input) (v : FutureActions.Property) :
    (x.actor,v) ∈ evidence x ↔ ∃ m, Has x m ∧ quality m = v := by
  simp only [evidence,List.mem_map,List.mem_filter,beq_iff_eq,Prod.exists,Prod.mk.injEq]
  exact ⟨by rintro ⟨_,_,m,⟨h,rfl⟩,rfl,e⟩; exact ⟨m,h,e⟩,
    fun ⟨m,h,e⟩ => ⟨_,_,m,⟨h,rfl⟩,rfl,e⟩⟩

def query (x : Input) (a : Ending) : FutureActions.Query FutureActions.Request :=
  let req : FutureActions.Request :=
    {mode := .other,time := {now := 0,dawn := 0,lastToday := 0,initial := {first := 0}},
     actor := x.actor,qualities := evidence x,normal := normal x}
  ⟨host x,req,⟨host x,.grant (name a)⟩⟩

-- connects: Panini.Whole.ObjectsFromEvents | Panini.Certified.KrtFormation | prior_iff | The target's position among the actor's aims determines whether the proposed ya enters the ordinary licenses.
theorem prior_iff (x : Input) (a : Ending) :
    FutureActions.Krtya (query x a) ↔ Patient x := by
  constructor
  · rintro ⟨_,_,h,_,_⟩
    obtain ⟨b,hb,_⟩ := List.mem_map.mp (show _ ∈ normal x from h)
    exact (offered_iff x b).mp (List.mem_filter.mp hb).2
  · intro h
    have all : a ∈ [Ending.kyap,.nyat] := by cases a <;> simp
    exact ⟨.krtyaObject,name a,
      List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨all,(offered_iff x a).mpr h⟩,rfl⟩,
      .inr (.inl rfl),rfl⟩

structure Path where
  mode : Mode
  ending : Ending
  deriving DecidableEq

def grant (x : Input) (p : Path) :=
  match p.mode with
  | .ability => FutureActions.check FutureActions.capable (query x p.ending)
  | .necessity => FutureActions.check FutureActions.debtKrtya (query x p.ending)

private theorem sourced (x : Input) (m : Mode) :
    (x.actor,quality m) ∈ evidence x ↔ Has x m := by
  rw [evidence_iff]
  have inj (u : Mode) : quality u = quality m ↔ u = m := by
    cases u <;> cases m <;> decide
  simp [inj]

-- connects: Panini.Certified.KrtFormation | Panini.Certified.FutureActions | grant_iff | The restored marked alternatives belong to the very predicate for which the actor's ability or necessity is recorded.
theorem grant_iff (x : Input) (p : Path) :
    grant x p = true ↔ Patient x ∧ Has x p.mode := by
  have fixed (a : Ending) : FutureActions.fixed (query x a) := rfl
  rcases p with ⟨m,a⟩
  cases m with
  | ability =>
    change FutureActions.check FutureActions.capable (query x a) = true ↔ _
    rw [FutureActions.exactCapable.iff_spec,FutureActions.Capable,
      and_iff_right (fixed a),prior_iff]
    have ne : (query x a).proposed.op ≠ .grant "liṅ" := by
      change FutureActions.Act.grant (name a) ≠ .grant "liṅ"
      cases a <;> decide
    rw [or_iff_right ne]
    exact (and_congr (sourced x .ability) Iff.rfl).trans and_comm
  | necessity =>
    change FutureActions.check FutureActions.debtKrtya (query x a) = true ↔ _
    rw [FutureActions.exactDebtKrtya.iff_spec,FutureActions.DebtKrtya,
      and_iff_right (fixed a),prior_iff,FutureActions.Committed]
    have noDebt : (x.actor,FutureActions.Property.inDebt) ∉ evidence x := by
      rw [evidence_iff]
      rintro ⟨m,_,h⟩
      cases m <;> cases h
    change (((x.actor,quality .necessity) ∈ evidence x ∨
      (x.actor,FutureActions.Property.inDebt) ∈ evidence x) ∧ Patient x) ↔ _
    rw [or_iff_left noDebt,sourced]
    exact and_comm

def paths : List Path :=
  [⟨.ability,.kyap⟩,⟨.ability,.nyat⟩,⟨.necessity,.kyap⟩,⟨.necessity,.nyat⟩]

def issue : Pass Input KrtFormation.Output Path where
  accepts := Domain
  allows x y p := (Patient x ∧ Has x p.mode) ∧ y = (proposal x p.ending).y
  run x := (paths.filter (grant x)).map fun p => ((proposal x p.ending).y,p)
  checked x y p := by
    have all : p ∈ paths := by rcases p with ⟨m,a⟩; cases m <;> cases a <;> decide
    simp only [List.mem_map,List.mem_filter,Prod.mk.injEq,grant_iff]
    exact ⟨by rintro ⟨_,⟨_,h⟩,rfl,rfl⟩; exact ⟨h,rfl⟩,
      fun ⟨h,e⟩ => ⟨p,⟨all,h⟩,e.symm,rfl⟩⟩
  progress x := by
    constructor
    · rintro ⟨h,m,t⟩
      exact ⟨_,⟨m,.kyap⟩,⟨h,t⟩,rfl⟩
    · rintro ⟨_,p,⟨h,t⟩,_⟩
      exact ⟨h,p.mode,t⟩

/-! Retain the removed sounds of the same instruction used in competition.
The t marker has no corresponding grade mark. With y initial, neither
suffix permits the vowel-initial exception to the kit block. -/

def affix (a : Ending) := Krtya.analysed .mrj (key a)
def residue (a : Ending) := String.join (Krtya.tokens (affix a).body)

theorem erased (a : Ending) :
    Markers.spell (AffixCompetition.retained (parts a)) = residue a ∧
    residue a = "ya" ∧
    (affix a).markers = (if a = .kyap then [.k,.p] else [.«ṇ»,.t]) := by
  have h := (Krtya.marker_exact .mrj (key a)).2.2.2.2.2
  refine ⟨?_,?_,?_⟩
  · cases a <;> rfl
  · rw [residue,affix,(Krtya.marker_exact .mrj (key a)).2.2.1]
    rfl
  · cases a <;> exact h

def suffix (a : Ending) : VerbAlternation.Suffix :=
  {cls := .ardha,text := (residue a).toList,
   marks := (affix a).markers.filterMap fun
    | .k => some .k | .p => some .p | .«ṇ» => some .nn | _ => none}

theorem free_iff (a : Ending) : VerbAlternation.Free (suffix a) ↔ a = .nyat := by
  rw [← VerbAlternation.free_iff]
  cases a <;> decide

def strongSite (a : Ending) : VerbAlternation.Boundary :=
  {word := String.mk (Krtya.code .mrj),a := suffix a,
   out := ['m'] ++ VerbAlternation.vrddhi 'f' ++ ['j']}

def weakSite (a : Ending) : VerbAlternation.Site :=
  {left := ['m'],trial := 'f',right := ['j'],a := suffix a,
   out := ['m'] ++ B175.guna 'f' ++ ['j']}

theorem strong_iff (a : Ending) :
    VerbAlternation.cleanRun (strongSite a) = true ↔ a = .nyat := by
  rw [VerbAlternation.exactClean.iff_spec,VerbAlternation.Clean]
  have no : ¬ VerbAlternation.Starts B175.vowels (strongSite a).a := by
    rw [← VerbAlternation.starts_iff]
    cases a <;> decide
  constructor
  · rintro ⟨_,_,⟨h,_⟩ | ⟨_,h,_⟩⟩
    · exact (free_iff a).mp h
    · exact absurd h no
  · exact fun h => ⟨rfl,.inr rfl,.inl ⟨(free_iff a).mpr h,rfl⟩⟩

theorem weak_iff (a : Ending) :
    VerbAlternation.internalRun (weakSite a) = true ↔ a = .nyat := by
  rw [VerbAlternation.exactInternal.iff_spec,VerbAlternation.Internal]
  have light : VerbAlternation.Light (weakSite a) :=
    ⟨.inr (.inr (.inl rfl)),⟨'j',by decide,rfl⟩⟩
  have edit : VerbAlternation.Graded (weakSite a) :=
    ⟨['a','r'],.inr (.inr (.inl ⟨.inl rfl,rfl⟩)),rfl⟩
  exact ⟨fun h => (free_iff a).mp h.1,
    fun h => ⟨(free_iff a).mpr h,.inl light,edit⟩⟩

inductive Grade where
  | zero | guna | vrddhi
  deriving DecidableEq

def grade (a : Ending) : Grade :=
  if VerbAlternation.cleanRun (strongSite a) then .vrddhi
  else if VerbAlternation.internalRun (weakSite a) then .guna else .zero

theorem grade_eq (a : Ending) :
    grade a = if a = .nyat then .vrddhi else .zero := by
  simp only [grade,strong_iff,weak_iff]
  split <;> simp_all

def raised (a : Ending) : Grade → List Char
  | .zero => Krtya.code .mrj
  | .guna => (weakSite a).out
  | .vrddhi => (strongSite a).out

theorem coda (a : Ending) (g : Grade) :
    (raised a g).getLast?.getD ' ' = 'j' := by cases g <;> rfl

def identityOf (a : Ending) : RootGrades.Suffix :=
  if (affix a).markers == [.«ṇ»,.t] && residue a == "ya" then .nyat else .other

theorem identity_eq (a : Ending) :
    identityOf a = if a = .nyat then .nyat else .other := by
  rw [identityOf,(erased a).2.1,(erased a).2.2]
  cases a <;> rfl

def edge (a : Ending) (g : Grade) (last : Char) : RootGrades.Edge :=
  let left := (raised a g).dropLast
  ⟨left,(raised a g).getLast?.getD ' ',identityOf a,left ++ [last]⟩

def veto (p : Path) (g : Grade) :=
  RootGrades.necessaryRun (edge p.ending g 'j',p.mode == .necessity)

theorem veto_iff (p : Path) (g : Grade) :
    veto p g = true ↔ p.mode = .necessity ∧ p.ending = .nyat := by
  rw [veto,RootGrades.exactNecessary.iff_spec]
  have id : (edge p.ending g 'j').suffix = .nyat ↔ p.ending = .nyat := by
    change identityOf p.ending = .nyat ↔ _
    rw [identity_eq]
    cases p.ending <;> simp
  refine ⟨fun h => ⟨beq_iff_eq.mp h.1,id.mp h.2.1⟩,
    fun ⟨m,a⟩ => ⟨beq_iff_eq.mpr m,id.mpr a,?_⟩⟩
  unfold edge
  rw [coda]
  exact ⟨.inr rfl,rfl⟩

theorem velar_iff (a : Ending) (g : Grade) :
    RootGrades.velarRun (edge a g 'g') = true ↔ a = .nyat := by
  rw [RootGrades.exactVelar.iff_spec]
  cases a <;> simp [RootGrades.Velar,RootGrades.Trigger,edge,coda,identity_eq]

def change (p : Path) (g : Grade) :=
  if veto p g then false else RootGrades.velarRun (edge p.ending g 'g')

theorem change_iff (p : Path) (g : Grade) :
    change p g = true ↔ p.ending = .nyat ∧ p.mode = .ability := by
  rcases p with ⟨m,a⟩
  cases m <;> cases a <;> simp [change,veto_iff,velar_iff]

structure Edits where
  vowel : Grade
  velar : Bool
  deriving DecidableEq

def resolve (p : Path) : Edits :=
  let g := grade p.ending
  ⟨g,change p g⟩

def Effect (p : Path) (d : Edits) :=
  d.vowel = (if p.ending = .nyat then .vrddhi else .zero) ∧
  (d.velar = true ↔ p.ending = .nyat ∧ p.mode = .ability)

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.RootGrades | edits_iff | Only ṇyat reaches the stronger grade and only its non-necessary reading carries that input through j to g.
theorem edits_iff (p : Path) (d : Edits) : d = resolve p ↔ Effect p d := by
  rcases d with ⟨g,v⟩
  simp only [resolve,Edits.mk.injEq,Effect,grade_eq,← change_iff p
    (if p.ending = .nyat then .vrddhi else .zero)]
  exact and_congr Iff.rfl Bool.eq_iff_iff

def printStem (p : Path) (d : Edits) :=
  let stem := if d.velar then (edge p.ending d.vowel 'g').result
    else raised p.ending d.vowel
  String.mk (stem.map fun c => if c = 'f' then 'ṛ' else if c = 'A' then 'ā' else c) ++
    residue p.ending

def sound (p : Path) :=
  if p.ending = .kyap then "mṛjya"
  else if p.mode = .necessity then "mārjya" else "mārgya"

theorem sound_eq (p : Path) : printStem p (resolve p) = sound p := by
  have e := (edits_iff p _).mp rfl
  rcases h : resolve p with ⟨g,v⟩
  rw [h] at e
  obtain ⟨r,s⟩ := e
  change g = _ at r
  change v = true ↔ _ at s
  subst g
  rcases p with ⟨m,a⟩
  cases m <;> cases a <;> cases v <;> simp at s <;> rfl

def realize : Pass Path Edits String where
  accepts _ := True
  allows p d w := Effect p d ∧ w = sound p
  run p := [(resolve p,printStem p (resolve p))]
  checked p d w := by rw [List.mem_singleton,Prod.mk.injEq,edits_iff,sound_eq]
  progress p := ⟨fun _ => ⟨_,_,(edits_iff p _).mp rfl,rfl⟩,fun _ => trivial⟩

def grammar := issue.chain realize (fun _ _ _ _ => trivial)

theorem trace_iff (x : Input) (y : KrtFormation.Output) (p : Path) (d : Edits) (w : String) :
    ((y,p,d),w) ∈ grammar.run x ↔
      ((Patient x ∧ Has x p.mode) ∧ y = (proposal x p.ending).y) ∧
      Effect p d ∧ w = sound p :=
  grammar.checked x (y,p,d) w

theorem continued {x : Input} {y : KrtFormation.Output} {p : Path}
    (h : (y,p) ∈ issue.run x) : ∃ d w, ((y,p,d),w) ∈ grammar.run x :=
  issue.continues realize (fun _ _ _ _ => trivial) h

theorem progress (x : Input) : Domain x ↔ ∃ t w, (t,w) ∈ grammar.run x := by
  simp only [grammar.checked]
  exact grammar.progress x

/-- The two modal readings are independent evidence. Each may license
the same short form, whereas either strengthened spelling disambiguates. -/
def Reading (x : Input) (w : String) :=
  Patient x ∧ ((Has x .ability ∧ (w = "mṛjya" ∨ w = "mārgya")) ∨
    (Has x .necessity ∧ (w = "mṛjya" ∨ w = "mārjya")))

-- connects: Panini.Certified.KrtFormation | Panini.Certified.VerbAlternation | complete | The optional alternative restored at mṛj replaces provisional guṇa by vṛddhi, while ordinary kyap leaves ṛ.
-- connects: Panini.Certified.FutureActions | Panini.Certified.RootGrades | complete | The same actor and event must support necessity to prevent j from changing on the ṇyat branch.
theorem complete (x : Input) (w : String) : w ∈ grammar.outputs x ↔ Reading x w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨_,⟨m,a⟩,_⟩,⟨⟨h,t⟩,_⟩,_,rfl⟩
    refine ⟨h,?_⟩
    cases m
    · exact .inl ⟨t,by cases a; exact .inl rfl; exact .inr rfl⟩
    · exact .inr ⟨t,by cases a; exact .inl rfl; exact .inr rfl⟩
  · have add (m : Mode) (a : Ending) (h : Patient x) (t : Has x m) :
        ∃ u, grammar.allows x u (sound ⟨m,a⟩) :=
      ⟨((proposal x a).y,⟨m,a⟩,resolve ⟨m,a⟩),⟨⟨h,t⟩,rfl⟩,
        (edits_iff ⟨m,a⟩ _).mp rfl,rfl⟩
    rintro ⟨h,⟨t,rfl|rfl⟩|⟨t,rfl|rfl⟩⟩
    · exact add .ability .kyap h t
    · exact add .ability .nyat h t
    · exact add .necessity .kyap h t
    · exact add .necessity .nyat h t

/-- The number of evidence records is unbounded but finite. Two
acyclic passes, with a singleton continuation per retained path. -/
theorem bound (x : Input) : (grammar.outputs x).length ≤ 4 := by
  rw [grammar,Pass.outputs_chain]
  have b (l : List Path) : (l.flatMap realize.outputs).length = l.length := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 1 + l.length = l.length + 1
      exact Nat.add_comm _ _
  rw [b,Pass.outputs,List.length_map]
  change ((paths.filter (grant x)).map _).length ≤ 4
  rw [List.length_map]
  exact List.length_filter_le _ _

theorem ambiguity (x : Input) :
    ("mṛjya" ∈ grammar.outputs x ↔ Domain x) ∧
    ("mārgya" ∈ grammar.outputs x ↔ Patient x ∧ Has x .ability) ∧
    ("mārjya" ∈ grammar.outputs x ↔ Patient x ∧ Has x .necessity) := by
  have alts : (∃ m, Has x m) ↔ Has x .ability ∨ Has x .necessity := by
    constructor
    · rintro ⟨m,h⟩
      cases m
      · exact .inl h
      · exact .inr h
    · exact fun h => h.elim (fun t => ⟨_,t⟩) (fun t => ⟨_,t⟩)
  simp [complete,Reading,Domain,alts]

def exampleInput (ms : List (Nat × Nat × Mode)) : Input :=
  {scene := {participants := [1,2,3],controls := [(1,2),(1,3)]},
   actor := 1,patient := 2,event := 8,claims := ms,
   aims := fun i j => if i = 1 ∧ j = 2 then 3 else 1}

def can := exampleInput [(8,1,.ability),(7,1,.necessity)]
def must := exampleInput [(8,1,.necessity),(8,3,.ability)]
def both := exampleInput [(8,1,.ability),(8,1,.necessity),(8,1,.necessity)]

theorem examples :
    initial can .nyat = false ∧ offered can .nyat = true ∧
    grammar.outputs can = ["mṛjya","mārgya"] ∧
    grammar.outputs must = ["mṛjya","mārjya"] ∧
    grammar.outputs both = ["mṛjya","mārgya","mṛjya","mārjya"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs (exampleInput [(7,1,.ability),(8,2,.necessity)]) = [] ∧
    grammar.outputs {must with patient := 3} = [] ∧
    grammar.outputs {can with aims := fun _ _ => 0} = [] ∧
    "mārgya" ∉ grammar.outputs must ∧ "mārjya" ∉ grammar.outputs can ∧
    "margya" ∉ grammar.outputs both ∧ "mṛgya" ∉ grammar.outputs both := by
  rw [examples.2.2.1,examples.2.2.2.1,examples.2.2.2.2]
  exact ⟨rfl,rfl,rfl,by decide,by decide,by decide,by decide⟩

end Panini.Whole.CleanYa
