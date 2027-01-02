import Panini.Whole.Agreement
import Panini.Certified.ActiveChoice
import Panini.Certified.RemainingVoices
import Panini.Certified.Tense
import Panini.Certified.ItMarkers

/-!
# Agent, result recipient and the finite substitute

A supplied analysis identifies a current dhātu, its it history, the
construction, a counted actor and at most one pronoun associate.
As in `Certified.ActiveChoice`, each semantic fact belongs to an event.
Preverb facts are nearest first and objects include silent ones.
The actor used in the test of principal benefit is also the controller
of ordinary finite agreement.

We compare ordinary present and witnessed past in the absence of
further tense prescriptions. The date contrast luṅ versus laṅ matters
to the whole dyutādi block. The series comparison includes 1.3.12,
64–66, 68–85 and 90–91. The input is taken outside other independent
grounds, in particular promotion under 67, other causative exceptions
under 86–89 and earlier rules for intransitives. For the yam and jñā
contrasts use ordinary transitive readings as in `Batch.B012`. The
marker history belongs to the current stem, including a derived stem
where applicable. No reconstruction of markings from the lexical key
is attempted. Tests on arbitrary records concern this comparison, with
no claim that every combination is a possible lexical analysis.

A word cue gives the local 77 option without releasing an independent
middle obligation. The later active prescriptions override even that
obligation. Only intransitive upa-ram reopens 84. The output is a
marked tiṅ citation at its actual lakāra, before further replacement,
marker loss, or stem operations.

Readings and examples follow the local notes at the corresponding
rules in `Certified.ActiveChoice`, `Certified.RemainingVoices`,
`Certified.Tense` and `Whole.Agreement`. See the Kāśikā at
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.78.htm
-/

namespace Panini.Whole.ParticipantVoice
open Batch Grammar Certified ActiveChoice
open B018 (Pada)

structure Event where
  stem : Stem
  time : Tense.Calendar
  use : Use := .agent
  actor : Personal.Party := ⟨1,1⟩
  pronoun : Option B018.Associate := none
  token : Nat := 0
  facts : List (Nat × Fact) := []
  history : List B008.Piece := []

inductive Origin where
  | present | imperfect | aorist
  deriving DecidableEq

def Origin.mode : Origin → AgreementEndings.Mode
  | .present => .lat
  | .imperfect => .lang
  | .aorist => .lung

def chooseTime (c : Tense.Calendar) : Option Origin :=
  if Tense.aorist {time := c,result := .give .lun} then
    if Tense.imperfect {time := c,result := .give .lan} then some .imperfect
    else some .aorist
  else if Tense.ongoing {time := c,result := .give .lat} then some .present
  else none

def Dated (c : Tense.Calendar) : Origin → Prop
  | .present => Tense.Present c
  | .imperfect => Tense.Earlier c
  | .aorist => Tense.Past c ∧ ¬ Tense.Earlier c

theorem dated (c : Tense.Calendar) (l : Origin) : chooseTime c = some l ↔ Dated c l := by
  have incompatible : Tense.Past c → ¬ Tense.Present c := by
    intro past now
    obtain ⟨f,e,h⟩ := past c.first (List.mem_cons_self)
    exact (Nat.not_le_of_gt h) ((now _ List.mem_cons_self).2 f e)
  classical
  simp only [chooseTime,Tense.exactPast.iff_spec,Tense.exactEarlier.iff_spec,
    Tense.exactPresent.iff_spec,Tense.AoristLaw,Tense.ImperfectLaw,Tense.OngoingLaw,and_true]
  by_cases p : Tense.Past c
  · cases l <;> by_cases e : Tense.Earlier c <;> simp [p,e,incompatible p,Dated]
  · have e : ¬ Tense.Earlier c := fun h => p h.1
    cases l <;> by_cases n : Tense.Present c <;> simp [p,e,n,Dated]

def tag : B008.Piece → ActiveChoice.Marker
  | .marker (.c (.stop .palatal .nasal)) => .nya
  | .marker (.v _ .svarita _) => .svarita
  | _ => .other

def frame (x : Event) : Query :=
  {stem := x.stem,use := x.use,actor := x.actor.id,event := x.token,
   facts := x.facts,marks := x.history.map tag}

def request (x : Event) (l : Origin) (a : Personal.Agreement) (p : Pada) : Query :=
  {frame x with
    next := if l = .aorist then .lung else .other
    candidate := .ting (Agreement.make p a.person a.number).index}

theorem middle_slot (x : Event) (l : Origin) (a : Personal.Agreement)
    (h : x.use = .agent) : Middle (request x l a .atmane) := by
  refine ⟨h,.inl ⟨_,rfl,?_⟩⟩
  rcases a with ⟨u,v⟩
  change 9 ≤ (B018.selectTing .atmane u v).val
  cases u <;> cases v <;> decide

theorem active_slot (x : Event) (l : Origin) (a : Personal.Agreement)
    (h : x.use = .agent) : Active (request x l a .parasmai) := by
  refine ⟨h,.inl ⟨_,rfl,?_⟩⟩
  rcases a with ⟨u,v⟩
  change (B018.selectTing .parasmai u v).val < 9
  cases u <;> cases v <;> decide

/-! ## Obligatory middle grounds -/

def inherent (x : Event) := ItMarkers.inherent ⟨x.history,.series,.atmanepada⟩

def Inherent (x : Event) :=
  B008.Piece.marker (.c (.stop .velar .nasal)) ∈ x.history ∨
    ∃ v n, B008.Piece.marker (.v v .anudatta n) ∈ x.history

theorem inherent_iff (x : Event) : inherent x = true ↔ Inherent x := by
  rw [inherent,ItMarkers.exactInherent.iff_spec,ItMarkers.inherentSpec]
  exact and_iff_left (.inl ⟨rfl,rfl⟩)

def lexical (q : Query) : List (Nat × Bool) :=
  [(64,middle harness q),(65,middle whet q),(66,middle useBhuj q),
   (68,middle response q),(69,middle deceit q),(70,middle affect q),(71,middle repeatWrong q)]

def Independent (q : Query) :=
  (q.stem = .plain .yuj ∧ (Before q .pra ∨ Before q .upa) ∧
    ¬ Has q (.sense .employRitualVessels)) ∨
  (q.stem = .plain .ksnu ∧ Before q .sam) ∨
  (q.stem = .plain .bhujRudh ∧ ¬ Has q (.sense .protect)) ∨
  (q.stem = .nic .bhi ∧ Has q (.response .fear q.actor)) ∨
  (q.stem = .nic .smi ∧ Has q (.response .wonder q.actor)) ∨
  ((q.stem = .nic .grdh ∨ q.stem = .nic .vanc) ∧ Has q (.sense .deceive)) ∨
  ((q.stem = .nic .liDiv ∨ q.stem = .nic .liKry) ∧
    (Has q (.sense .honour) ∨ Has q (.sense .humble) ∨ Has q (.sense .deceive))) ∨
  (q.stem = .nic .kr ∧ Has q .mithya ∧
    ∃ i, Has q (.occasion i) ∧ ∃ j, Has q (.occasion j) ∧ i ≠ j)

theorem lexical_iff (q : Query) (m : Middle q) : (lexical q).any Prod.snd = true ↔ Independent q := by
  simp only [lexical,List.any_cons,List.any_nil,Bool.false_eq_true,or_false,Bool.or_eq_true,exactHarness.iff_spec,exactWhet.iff_spec,
    exactBhuj.iff_spec,exactResponse.iff_spec,exactDeceit.iff_spec,exactLi.iff_spec,
    exactRepetition.iff_spec,Harnessing,Sharpening,NonProtective,FromCauser,
    Deception,ThreeLi,WrongAgain,Independent,m,and_true,or_assoc]

def verbal (q : Query) : List (Nat × Bool) :=
  [(72,benefitMiddle marked q),(73,benefitMiddle apaVad q),(74,benefitMiddle hasNic q),
   (75,benefitMiddle control q),(76,benefitMiddle unprefixed q)]

def Eligible (q : Query) :=
  MarkedBase q ∨ ApaVad q ∨ NicBase q ∨ Control q ∨ Bare q

theorem verbal_iff (q : Query) (m : Middle q) :
    (verbal q).any Prod.snd = true ↔ Eligible q ∧ VerbEvidence q := by
  simp only [verbal,List.any_cons,List.any_nil,Bool.false_eq_true,or_false,Bool.or_eq_true,exactMarked.iff_spec,exactApa.iff_spec,
    exactNic.iff_spec,exactYam.iff_spec,exactJna.iff_spec,ForActor,m,and_true,
    Eligible,← or_and_right,or_assoc]

theorem cue_iff (q : Query) (m : Middle q) :
    both explicitWord q = true ↔ Eligible q ∧ WordEvidence q := by
  simp only [exactWord.iff_spec,Explicit,m,or_true,and_true,Eligible]

def Required (x : Event) :=
  Inherent x ∨ Independent (frame x) ∨ (Eligible (frame x) ∧ VerbEvidence (frame x))

def Spoken (x : Event) := Eligible (frame x) ∧ WordEvidence (frame x)

/-! Each already established obligation becomes a separate ground at the
current occurrence. Nothing further is needed to support it. The 77
option is considered on its own branch, outside this list. -/

def tests (x : Event) (l : Origin) (a : Personal.Agreement) :=
  let q := request x l a .atmane
  (12,inherent x) :: (lexical q ++ verbal q)

def record (id : Nat) (xs : List (Nat × Bool)) : RemainingVoices.Record :=
  { occurrence := id, facts := []
    grounds := (xs.filter Prod.snd).map fun row => ⟨id,row.1,.atmane,[]⟩ }

def residue (x : Event) (l : Origin) (a : Personal.Agreement) : RemainingVoices.Residual :=
  ⟨record x.token (tests x l a),{member := (request x l a .parasmai).candidate}⟩

theorem tests_iff (x : Event) (l : Origin) (a : Personal.Agreement) (h : x.use = .agent) :
    (tests x l a).any Prod.snd = true ↔ Required x := by
  have m := middle_slot x l a h
  simp only [tests,List.any_cons,List.any_append,Bool.or_eq_true,inherent_iff,
    lexical_iff _ m,verbal_iff _ m]
  rfl

open RemainingVoices (valid) in
private theorem empty_record (id : Nat) (xs : List (Nat × Bool)) :
    (∀ g, valid (record id xs) g → ∃ e ∈ g.needs, e ∉ (record id xs).facts) ↔
    ¬ xs.any Prod.snd = true := by
  simp only [List.any_eq_true,record,valid,List.mem_map,List.mem_filter]
  constructor
  · rintro h ⟨r,i,y⟩
    have := h ⟨id,r.1,.atmane,[]⟩ ⟨⟨r,⟨i,y⟩,rfl⟩,rfl,rfl,by simp⟩
    simp at this
  · rintro h g ⟨⟨r,⟨i,y⟩,_⟩,_⟩
    exact (h ⟨r,i,y⟩).elim

-- connects: Panini.Certified.ActiveChoice | Panini.Certified.RemainingVoices | default_iff | Retain every independently established ground when testing the residue at the corresponding active slot.
theorem default_iff (x : Event) (l : Origin) (a : Personal.Agreement) (h : x.use = .agent) :
    RemainingVoices.defaultRun (residue x l a) = true ↔ ¬ Required x := by
  have p : RemainingVoices.acceptP (residue x l a).test :=
    ⟨rfl,rfl,(active_slot x l a h).2⟩
  rw [RemainingVoices.exactResidual.iff_spec,RemainingVoices.defaultSpec,and_iff_left p]
  exact (empty_record x.token (tests x l a)).trans (not_congr (tests_iff x l a h))

/-! ## Overrides, reopening, and the time-sensitive option -/

def insist (q : Query) :=
  active (prefixed .kr [.anu,.para]) q || active (prefixed .ksip [.abhi,.prati,.ati]) q ||
  active (prefixed .vah [.pra]) q || active (prefixed .mrs [.pari]) q ||
  active fixedRam q || active upaRam q

def Forced (q : Query) :=
  (q.stem = .plain .kr ∧ (Before q .anu ∨ Before q .para)) ∨
  (q.stem = .plain .ksip ∧ (Before q .abhi ∨ Before q .prati ∨ Before q .ati)) ∨
  (q.stem = .plain .vah ∧ Before q .pra) ∨
  (q.stem = .plain .mrs ∧ Before q .pari) ∨
  (q.stem = .plain .ram ∧ (Before q .vi ∨ Before q .aang ∨ Before q .pari)) ∨
  (q.stem = .plain .ram ∧ Before q .upa)

theorem insist_iff (q : Query) (p : Active q) : insist q = true ↔ Forced q := by
  simp only [insist,Bool.or_eq_true,exactDoing.iff_spec,exactThrow.iff_spec,
    exactCarry.iff_spec,exactEndure.iff_spec,exactRam.iff_spec,exactUpa.iff_spec,
    Doing,Throwing,Carrying,Endurance,FixedRam,UpaRam,p,and_true,Forced,or_assoc]

def free (q : Query) := both reopen q || both nominal q || both aorist q

def Alternative (x : Event) (l : Origin) :=
  (x.stem = .plain .ram ∧ Before (frame x) .upa ∧
    ∀ n, (x.token,Fact.object n) ∉ x.facts) ∨
  x.stem = .kyas ∨ ((∃ d, x.stem = .plain (.group d)) ∧ l = .aorist)

theorem free_iff (x : Event) (l : Origin) (a : Personal.Agreement) (h : x.use = .agent) :
    free (request x l a .atmane) = true ↔ Alternative x l := by
  simp only [free,Bool.or_eq_true,exactReopen.iff_spec,exactNominal.iff_spec,
    exactAorist.iff_spec,IntransitiveRam,NominalOption,AoristOption,
    middle_slot x l a h,or_true,and_true,or_assoc]
  cases l <;> simp [request,Alternative,frame,Has,Before,ledger]

def series (x : Event) (l : Origin) (a : Personal.Agreement) : List Pada :=
  let m := request x l a .atmane
  if x.use ≠ .agent then []
  else if free m then [.parasmai,.atmane]
  else if insist (request x l a .parasmai) then [.parasmai]
  else if RemainingVoices.defaultRun (residue x l a) then
    if both explicitWord m then [.parasmai,.atmane] else [.parasmai]
  else [.atmane]

def Licensed (x : Event) (l : Origin) (p : Pada) :=
  x.use = .agent ∧
    (Alternative x l ∨
     (p = .parasmai ∧ (Forced (frame x) ∨ ¬ Required x)) ∨
     (p = .atmane ∧ ¬ Forced (frame x) ∧ (Required x ∨ Spoken x)))

theorem series_iff (x : Event) (l : Origin) (a : Personal.Agreement) (p : Pada) :
    p ∈ series x l a ↔ Licensed x l p := by
  classical
  by_cases h : x.use = .agent
  · have hard : insist (request x l a .parasmai) = true ↔ Forced (frame x) :=
      insist_iff _ (active_slot x l a h)
    have cue : both explicitWord (request x l a .atmane) = true ↔ Spoken x :=
      cue_iff _ (middle_slot x l a h)
    simp only [series,h,ne_eq,not_true_eq_false,if_false,free_iff x l a h,hard,
      default_iff x l a h,cue,Licensed,true_and]
    cases p <;> by_cases f : Alternative x l <;> by_cases b : Forced (frame x) <;>
      by_cases r : Required x <;> by_cases s : Spoken x <;> simp [f,b,r,s]
  · simp [series,Licensed,h]

/-! ## From both probes to a single marked occurrence

The date selects the lakāra in the assignment as well as the right
environment of the series tests. Only the person and number shared by
the two probes are passed to the licensed series. -/

def cell (l : Origin) (p : Pada) (a : Personal.Agreement) : AgreementEndings.Cell :=
  ⟨l.mode,Personal.to62 p,Personal.person62 a.person,Personal.number62 a.number⟩

def supply (l : Origin) (p : Pada) (a : Personal.Agreement) : List Agreement.Ending :=
  (AgreementEndings.assign (cell l p a)).map fun c =>
    {Agreement.make p a.person a.number with citation := c}

def Assigned (l : Origin) (p : Pada) (e : Agreement.Ending) :=
  AgreementEndings.assignment ⟨cell l p ⟨e.person,e.number⟩,e.citation⟩

theorem supply_iff (l : Origin) (p : Pada) (a : Personal.Agreement) (e : Agreement.Ending) :
    e ∈ supply l p a ↔ e = Agreement.make p a.person a.number ∧ Assigned l p e := by
  have c (s : String) : s ∈ AgreementEndings.assign (cell l p a) ↔
      AgreementEndings.assignment ⟨cell l p a,s⟩ := by
    have t := AgreementEndings.exactTing.iff_spec ⟨cell l p a,s⟩
    rw [AgreementEndings.test_iff] at t
    exact t
  have body : AgreementEndings.assign (cell l p a) =
      [(Agreement.make p a.person a.number).citation] := by
    rcases a with ⟨u,n⟩
    cases l <;> cases p <;> cases u <;> cases n <;> rfl
  simp only [supply,List.mem_map,c]
  constructor
  · rintro ⟨s,h,rfl⟩
    have eq := (c s).mpr h
    rw [body,List.mem_singleton] at eq
    refine ⟨?_,h⟩
    rw [eq]
  · rintro ⟨rfl,h⟩
    exact ⟨_,h,rfl⟩

def derive (x : Event) : List (Origin × Agreement.Ending) :=
  (chooseTime x.time).toList.flatMap fun l =>
    (Personal.controller x.actor x.pronoun).toList.flatMap fun a =>
      (series x l a).flatMap fun p =>
        (supply l p a).map (Prod.mk l)

def Reading (x : Event) (l : Origin) (e : Agreement.Ending) :=
  Dated x.time l ∧ ∃ p, Licensed x l p ∧
    Agreement.CertifiedChoice x.actor x.pronoun p e ∧ Assigned l p e

-- connects: Panini.Certified.ActiveChoice | Panini.Certified.Tense | sound_complete | Derive the luṅ environment of the two-series dyutādi option from the same date that determines the finite origin.
-- connects: Panini.Certified.ActiveChoice | Panini.Whole.Agreement | sound_complete | Resolve competing series at the counted slot and test verbal benefit and pronoun reference against the very same actor.
theorem sound_complete (x : Event) (l : Origin) (e : Agreement.Ending) :
    (l,e) ∈ derive x ↔ Reading x l e := by
  simp only [derive,List.mem_flatMap,Option.mem_toList,Option.mem_def,dated,
    List.mem_map,Prod.mk.injEq,series_iff,supply_iff,Reading,Agreement.controls]
  constructor
  · rintro ⟨_,t,⟨u,n⟩,a,p,h,_,⟨rfl,c⟩,rfl,rfl⟩
    exact ⟨t,p,h,⟨a,rfl⟩,c⟩
  · rintro ⟨t,p,h,⟨a,eq⟩,c⟩
    exact ⟨l,t,_,a,p,h,e,⟨eq,c⟩,rfl,rfl⟩

private theorem assigned_make (l : Origin) (p : Pada) (a : Personal.Agreement) :
    Assigned l p (Agreement.make p a.person a.number) := by
  apply (AgreementEndings.exactTing.iff_spec _).mp
  rcases a with ⟨u,n⟩
  cases l <;> cases p <;> cases u <;> cases n <;> rfl

private theorem of_slot {x : Event} {l : Origin} {a : Personal.Agreement} {p : Pada}
    (t : Dated x.time l) (h : Personal.controller x.actor x.pronoun = some a)
    (v : Licensed x l p) :
    (l,Agreement.make p a.person a.number) ∈ derive x := by
  exact (sound_complete ..).mpr
    ⟨t,p,v,(Agreement.controls ..).mpr ⟨h,rfl⟩,assigned_make l p a⟩

def Domain (x : Event) :=
  x.use = .agent ∧ x.actor.count ≠ 0 ∧ (Tense.Present x.time ∨ Tense.Past x.time)

theorem progress (x : Event) : (∃ l e, (l,e) ∈ derive x) ↔ Domain x := by
  constructor
  · rintro ⟨l,e,out⟩
    obtain ⟨t,p,v,a,_⟩ := (sound_complete ..).mp out
    have h := ((Agreement.controls ..).mp a).1
    refine ⟨v.1,?_,?_⟩
    · intro z
      rw [(Personal.controller_missing ..).mpr z] at h
      contradiction
    · cases l with
      | present => exact .inl t
      | imperfect => exact .inr t.1
      | aorist => exact .inr t.1
  · rintro ⟨agent,n,time⟩
    obtain ⟨l,t⟩ : ∃ l, Dated x.time l := by
      rcases time with now | past
      · exact ⟨.present,now⟩
      by_cases e : Tense.Earlier x.time
      · exact ⟨.imperfect,e⟩
      · exact ⟨.aorist,past,e⟩
    obtain ⟨p,v⟩ : ∃ p, Licensed x l p := by
      by_cases f : Forced (frame x)
      · exact ⟨.parasmai,agent,.inr (.inl ⟨rfl,.inl f⟩)⟩
      by_cases r : Required x
      · exact ⟨.atmane,agent,.inr (.inr ⟨rfl,f,.inl r⟩)⟩
      · exact ⟨.parasmai,agent,.inr (.inl ⟨rfl,.inr r⟩)⟩
    cases h : Personal.controller x.actor x.pronoun with
    | none => exact (n ((Personal.controller_missing ..).mp h)).elim
    | some a => exact ⟨_,_,of_slot t h v⟩

/-- The occurrence itself identifies the series. -/
private theorem identify (p : Pada) (u : B018.Person) (n : B018.Vacana) :
    B018.padaAt (Agreement.make p u n).index = p := by
  cases p <;> cases u <;> cases n <;> rfl

theorem at_slot {x : Event} {l : Origin} {a : Personal.Agreement}
    (t : Dated x.time l) (h : Personal.controller x.actor x.pronoun = some a)
    (p : Pada) :
    (l,Agreement.make p a.person a.number) ∈ derive x ↔ Licensed x l p := by
  refine ⟨fun out => ?_,of_slot t h⟩
  obtain ⟨_,r,v,c,_⟩ := (sound_complete ..).mp out
  have e := ((Agreement.controls ..).mp c).2
  have pr := congrArg (fun z : Agreement.Ending => B018.padaAt z.index) e
  simp only [identify] at pr
  exact pr.symm ▸ v

/-- Precisely when can one counted slot supply two distinct endings?
A word expressing the benefit suffices only if both kinds of
independent obligation are absent. -/
theorem coexist {x : Event} {l : Origin} {a : Personal.Agreement}
    (t : Dated x.time l) (h : Personal.controller x.actor x.pronoun = some a) :
    (l,Agreement.make .parasmai a.person a.number) ∈ derive x ∧
    (l,Agreement.make .atmane a.person a.number) ∈ derive x ↔
    x.use = .agent ∧ (Alternative x l ∨
      (Spoken x ∧ ¬ Required x ∧ ¬ Forced (frame x))) := by
  rw [at_slot t h,at_slot t h]
  by_cases b : Alternative x l
  · simp [Licensed,b]
  by_cases r : Required x <;> by_cases f : Forced (frame x) <;> simp [Licensed,b,r,f]

theorem common_agreement {x : Event} {l k : Origin} {e f : Agreement.Ending}
    (u : (l,e) ∈ derive x) (v : (k,f) ∈ derive x) :
    l = k ∧ e.person = f.person ∧ e.number = f.number ∧
    (e = f ↔ B018.padaAt e.index = B018.padaAt f.index) := by
  obtain ⟨t,p,_,ep,_⟩ := (sound_complete ..).mp u
  obtain ⟨s,r,_,fr,_⟩ := (sound_complete ..).mp v
  obtain ⟨a,b⟩ := (Agreement.controls ..).mp ep
  obtain ⟨c,d⟩ := (Agreement.controls ..).mp fr
  have time := Option.some.inj (((dated ..).mpr t).symm.trans ((dated ..).mpr s))
  have seat := Option.some.inj (a.symm.trans c)
  have h : e.person = f.person := congrArg Personal.Agreement.person seat
  have n : e.number = f.number := congrArg Personal.Agreement.number seat
  refine ⟨time,h,n,fun eq => by rw [eq],?_⟩
  intro z
  rw [b,d,identify,identify] at z
  rw [b,d,z,h,n]

/-! ## Contrasts

These use the lexical and semantic contrasts in the corresponding
`Certified.ActiveChoice` witnesses. The history examples isolate the
it feature relevant to the contest, as in the background assumptions
for ram and dyutādi of `Batch.B012`. -/

private def current : Tense.Calendar := ⟨40,30,20,⟨33,none⟩,[]⟩
private def today : Tense.Calendar := ⟨40,30,20,⟨33,some 1⟩,[]⟩
private def earlier : Tense.Calendar := ⟨40,30,20,⟨22,some 1⟩,[]⟩

private def now (s : Stem) (fs : List Fact) : Event :=
  {stem := s,time := current,facts := fs.map fun f => (0,f)}

private def names (x : Event) := (derive x).map fun z => z.2.citation

private def directed : List Fact := [.principal 3 1,.cue 3 1]

example :
    names (now (.plain .yuj) [.preverb .pra]) = ["ta"] ∧
    names (now (.plain .yuj) [.preverb .upa,.sense .employRitualVessels]) = ["tip"] ∧
    names (now (.plain .ksnu) [.object 4,.preverb .sam]) = ["ta"] ∧
    names (now (.plain .ksnu) [.particle .sam]) = ["tip"] := by decide

/-- A matching cue does not release the independent obligation. -/
example :
    names (now (.nic .grdh) (.sense .deceive :: directed)) = ["ta"] ∧
    names (now (.nic .grdh) directed) = ["tip","ta"] ∧
    names (now (.nic .liKry) [.sense .honour]) = ["ta"] ∧
    names (now (.nic .liDiv) [.sense .humble]) = ["ta"] ∧
    names (now (.plain .liKry) [.sense .honour]) = ["tip"] := by decide

example :
    names (now (.plain .vad) [.preverb .apa,.principal 3 1,.cue 4 1]) = ["ta"] ∧
    names (now (.plain .vad) (.preverb .apa :: directed)) = ["tip","ta"] ∧
    names (now (.plain .yam) [.preverb .ut,.object 2,.principal 3 1]) = ["ta"] ∧
    names (now (.plain .yam) [.preverb .ut,.object 2,.principal 3 1,.sense .text]) =
      ["tip"] ∧
    names (now (.plain .jna) [.object 4,.principal 3 1]) = ["ta"] ∧
    names (now (.plain .jna) [.object 4,.principal 3 1,.preverb .pra]) = ["tip"] := by decide

private def selfUse (r : Root) (w : B016.Word) : Event :=
  {now (.plain r) [.preverb w,.principal 3 1] with
    history := [.marker (.v .a .svarita true)]}

example :
    names {selfUse .kr .anu with history := [.marker (.c (.stop .palatal .nasal))]} =
      ["tip"] ∧
    names (selfUse .ksip .prati) = ["tip"] ∧
    names {selfUse .ksip .prati with use := .karmaKartari} = [] ∧
    names (selfUse .vah .pra) = ["tip"] ∧
    names (selfUse .vah .pari) = ["ta"] ∧
    names (selfUse .mrs .pari) = ["tip"] := by decide

private def low : List B008.Piece := [.marker (.v .u .anudatta true)]

private def rest : Event :=
  {stem := .plain .ram,time := current,actor := ⟨2,2⟩,
   pronoun := some ⟨.yusmad,2,.understood⟩,history := low,
   facts := [(0,.preverb .upa),(4,.object 8)]}

/-- An object of another action does not close 85. In both series
the understood addressee controls the second-person dual. -/
example :
    names rest = ["thas","āthām"] ∧
    names {rest with facts := (0,.object 8) :: rest.facts} = ["thas"] ∧
    names {rest with facts := [(0,.preverb .vi)]} = ["thas"] ∧
    names {rest with facts := [(0,.preverb .abhi)]} = ["āthām"] ∧
    names {rest with actor := ⟨2,0⟩} = [] := by decide

private def shine (c : Tense.Calendar) : Event :=
  {stem := .plain (.group .dyut),time := c,history := low}

example :
    names (shine current) = ["ta"] ∧
    names (shine earlier) = ["ta"] ∧
    names (shine today) = ["tip","ta"] ∧
    names (shine {earlier with more := [today.first]}) = ["tip","ta"] ∧
    names (shine {today with first := ⟨42,none⟩}) = [] ∧
    names {shine today with stem := .nic (.group .dyut),history := []} = ["tip"] := by decide

end Panini.Whole.ParticipantVoice
