import Panini.Certified.RootFormation
import Panini.Certified.RootChanges
import Panini.Certified.ActiveChoice
import Panini.Certified.RemainingVoices
import Panini.Certified.AgreementEndings
import Panini.Whole.Pass

/-!
# Which verb carries the perfect ending?

This pass starts from an analysed, unprefixed primary root in ordinary
agentive use. The desired lakāra and third-person number come from outside.
It covers day (giving, going or protecting), ās (sitting), uṣ (burning),
vid (knowing), jāgṛ (waking), hrī (shame), bhṛ (bearing or nourishing)
and hu (offering or eating). The other vid is a homonym control. Silence
on that lexeme says nothing about its independently formed simple liṭ.

Lexical voice classes are supplied by the lexicon. In particular the
juhotyādi bhṛ is ḍubhṛñ. `fruits` is the complete list of pairs of
event and recipient for the principal result, without any upapada
indicating the beneficiary. No separate voice grants or overrides,
passive, Vedic variants, derivative stems or intervening words.

Output keeps the ām host (including a protected i or ślu-like copy),
the one finite bearer, the effective pada and the replacement citation.
It stops before marker loss, perfect stem phonology, accent and junction.
This connects the loss of the original liṭ and the voice of the new
bearer, outside the scope of PerfectBase, PerfectGrade and ThalIt.

* Kāśikā 3.1.37–40 on the lexical senses, options and copies
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
* Nyāsa on luk and the three immediately following auxiliaries, including as
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.40.htm
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
* Dhātupāṭha, especially 3.6, and Kāśikā on 1.3.63, 72, 77–78.
  Only kṛ inherits the host's middle. The other two take the residual active.
  https://thevyasa.in/dhatupatha/
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.63.htm
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
* Kāśikā 3.4.79, 81–82 distinguishes the middle dual from ta and jha
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
-/

namespace Panini.Whole.PerfectAux

open Certified RootFormation
open Batch.B062 (Number Pada)

inductive Lexeme where
  | day | sit | burn | know | wake | shame | bear | offer | find
  deriving DecidableEq

def Lexeme.base : Lexeme → Complex
  | .day => plainRoot "day"
  | .sit => plainRoot "ās"
  | .burn => plainRoot "uṣ"
  | .know | .find => plainRoot "vid"
  | .wake => plainRoot "jāgṛ"
  | .shame => plainRoot "hrī"
  | .bear => plainRoot "bhṛ"
  | .offer => plainRoot "hu"

def Lexeme.key : Lexeme → PerfectEntry
  | .day => .day | .sit => .asSeat | .burn => .usBurn
  | .know => .vidKnow | .wake => .jagrWake | .shame => .hriShame
  | .bear => .bhrBear | .offer => .huOffer | .find => .other

structure Input where
  word : Lexeme
  number : Number
  mode : L := .lit
  event : Nat := 0
  agent : Nat := 1
  fruits : List (Nat × Nat) := []

def Domain (i : Input) := i.mode = .lit ∧ i.word ≠ .find

def host (i : Input) : Perfect :=
  {frame := ⟨i.word.base, true, i.mode⟩, entry := i.word.key}

def routes (i : Input) :=
  namedAm (host i) ++ optionalAm (host i) ++ copiedAm (host i)

/-- Independent lexical restrictions on the ordinary and ām analyses. -/
def CanKeep (w : Lexeme) := w ≠ .day ∧ w ≠ .sit

def Copy (w : Lexeme) : Option String :=
  match w with
  | .shame => some "ji" | .bear => some "bi" | .offer => some "ju"
  | _ => none

def Am (w : Lexeme) :=
  PerfectRoute.periphrastic w.base (decide (w = .know)) (Copy w)

def Route (i : Input) (r : PerfectRoute) : Prop :=
  Domain i ∧ ((CanKeep i.word ∧ r = .ordinary i.word.base) ∨ r = Am i.word)

theorem routes_iff (i : Input) (r : PerfectRoute) :
    r ∈ routes i ↔ Route i r := by
  have link (f : Perfect → List PerfectRoute) :
      r ∈ f (host i) ↔ RootFormation.run f ⟨host i,r⟩ = true :=
    (run_iff f ⟨host i,r⟩).symm
  rw [routes,List.mem_append,List.mem_append,link,link,link,
    exactNamedAm.iff_spec,exactOptionalAm.iff_spec,exactCopiedAm.iff_spec]
  cases h : i.word <;>
    simp [namedSpec,optionalSpec,copiedSpec,PerfectContext,Verbal,host,
      Route,Domain,h,Lexeme.key,CanKeep,Am,Copy]

inductive Bearer where
  | main | kr | bhu | asti
  deriving DecidableEq

def seam (r : PerfectRoute) : RootChanges.Boundary :=
  let left := match r with
    | .ordinary _ => RootChanges.Host.other
    | .periphrastic .. => .verbalAm
  ⟨left,false,.la,.luk⟩

def readAux : List Piece → Option Bearer
  | [.base _, .verb "kṛ", .ending .lit] => some .kr
  | [.base _, .verb "bhū", .ending .lit] => some .bhu
  | [.base _, .verb "as", .ending .lit] => some .asti
  | _ => none

def seats (r : PerfectRoute) :=
  if RootChanges.afterAm (seam r) then
    (RootFormation.complete ⟨r,.lit⟩).filterMap readAux
  else [.main]

def Seat (r : PerfectRoute) (b : Bearer) : Prop :=
  match r with
  | .ordinary _ => b = .main
  | .periphrastic .. => b = .kr ∨ b = .bhu ∨ b = .asti

-- connects: Panini.Certified.RootChanges | Panini.Certified.RootFormation | seats_iff | Loss of liṭ after verbal ām requires an adjacent auxiliary with its own liṭ. The simple branch keeps the main root as sole bearer.
theorem seats_iff (r : PerfectRoute) (b : Bearer) :
    b ∈ seats r ↔ Seat r b := by
  have pieces (ps : List Piece) :
      ps ∈ RootFormation.complete ⟨r,.lit⟩ ↔ completeSpec ⟨⟨r,.lit⟩,ps⟩ :=
    (run_iff RootFormation.complete ⟨⟨r,.lit⟩,ps⟩).symm.trans
      (RootFormation.exactAuxiliary.iff_spec _)
  have lost := RootChanges.exactAm.iff_spec (seam r)
  unfold seats
  cases r with
  | ordinary =>
    rw [if_neg (mt lost.mp (by simp [RootChanges.amSpec,seam]))]
    simp [Seat]
  | periphrastic w g c =>
    rw [if_pos (lost.mpr ⟨rfl,rfl,rfl⟩)]
    simp only [List.mem_filterMap,pieces,completeSpec,Seat]
    constructor
    · rintro ⟨ps,⟨_,_,a,ha,rfl⟩,h⟩
      rcases ha with rfl | rfl | rfl
      · exact .inl (Option.some.inj h).symm
      · exact .inr (.inl (Option.some.inj h).symm)
      · exact .inr (.inr (Option.some.inj h).symm)
    · have k : ∃ y z t, PerfectRoute.periphrastic w g c = .periphrastic y z t :=
        ⟨w,g,c,rfl⟩
      rintro (rfl | rfl | rfl)
      · exact ⟨_,⟨trivial,k,"kṛ",.inl rfl,rfl⟩,rfl⟩
      · exact ⟨_,⟨trivial,k,"bhū",.inr (.inl rfl),rfl⟩,rfl⟩
      · exact ⟨_,⟨trivial,k,"as",.inr (.inr rfl),rfl⟩,rfl⟩

def placements (i : Input) :=
  (routes i).flatMap fun r => (seats r).map fun b => (r,b)

theorem placements_iff (i : Input) (r : PerfectRoute) (b : Bearer) :
    (r,b) ∈ placements i ↔ Route i r ∧ Seat r b := by
  simp [placements,routes_iff,seats_iff]

/-- A principal result has the same identifier on each report. The event
and recipient still have to coincide with those of this predication. -/
def benefit (i : Input) : ActiveChoice.Query :=
  {stem := .plain .other, event := i.event, actor := i.agent,
   facts := i.fruits.map fun e => (e.1,.principal 0 e.2),
   marks := if i.word = .bear then [.nya] else []}

def gain (i : Input) :=
  ActiveChoice.benefitMiddle ActiveChoice.marked (benefit i)

theorem gain_iff (i : Input) : gain i = true ↔
    i.word = .bear ∧ (i.event,i.agent) ∈ i.fruits := by
  have noCue : ¬ActiveChoice.WordEvidence (benefit i) := by
    rintro ⟨_,_,h⟩
    simp [ActiveChoice.Has,benefit] at h
  have receipt :
      (∃ x, ActiveChoice.Has (benefit i) (.principal x (benefit i).actor)) ↔
      (i.event,i.agent) ∈ i.fruits := by
    simp [ActiveChoice.Has,benefit]
    constructor
    · rintro ⟨_,_,_,h,rfl,rfl,rfl⟩
      exact h
    · exact fun h => ⟨0,i.event,i.agent,h,rfl,rfl,rfl⟩
  have series : ActiveChoice.Middle (benefit i) :=
    ⟨rfl,.inl ⟨9,rfl,by decide⟩⟩
  rw [gain,ActiveChoice.exactMarked.iff_spec,ActiveChoice.ForActor,
    ActiveChoice.VerbEvidence,receipt]
  by_cases h : i.word = .bear <;>
    simp only [noCue,series,not_false_eq_true,and_true] <;>
    simp [ActiveChoice.MarkedBase,benefit,h]

def HostMiddle (i : Input) :=
  i.word = .day ∨ i.word = .sit ∨
    (i.word = .bear ∧ (i.event,i.agent) ∈ i.fruits)

def ledger (i : Input) : RemainingVoices.Record :=
  {occurrence := i.event,
   facts := if gain i then [.semantic i.agent] else [],
   grounds := match i.word with
     | .day | .sit => [⟨i.event,12,.atmane,[]⟩]
     | .bear => [⟨i.event,72,.atmane,[.semantic i.agent]⟩]
     | _ => []}

theorem ledger_iff (i : Input) :
    RemainingVoices.hasMiddle (ledger i) ↔ HostMiddle i := by
  cases h : i.word <;>
    simp [RemainingVoices.hasMiddle,RemainingVoices.valid,RemainingVoices.supported,
      ledger,gain_iff,HostMiddle,h,and_assoc]

def dependency (i : Input) (b : Bearer) : RemainingVoices.Auxiliary :=
  let root := match b with
    | .main => RemainingVoices.Root.other
    | .kr => .kr | .bhu => .bhu | .asti => .asBeing
  ⟨ledger i,.beforeAm,true,{root := root,test := {member := .ting 9}}⟩

def effective (i : Input) (b : Bearer) : RemainingVoices.Record :=
  if b = .main then ledger i else
  {occurrence := i.event, facts := [],
   grounds := if RemainingVoices.auxiliaryRun (dependency i b)
    then [⟨i.event,63,.atmane,[]⟩] else []}

def Inherits (i : Input) (b : Bearer) :=
  (b = .main ∨ b = .kr) ∧ HostMiddle i

-- connects: Panini.Certified.ActiveChoice | Panini.Certified.RemainingVoices | inherits_iff | The principal recipient of bhṛ licenses a middle ground on that host, which can reach kṛ, but cannot reach auxiliary bhū or as.
theorem inherits_iff (i : Input) (b : Bearer) :
    RemainingVoices.hasMiddle (effective i b) ↔ Inherits i b := by
  have inherited :
      RemainingVoices.auxiliaryRun (dependency i b) = true ↔ b = .kr ∧ HostMiddle i := by
    rw [RemainingVoices.exactAuxiliary.iff_spec]
    cases b <;>
      simp [RemainingVoices.auxiliarySpec,dependency,ledger_iff,RemainingVoices.acceptM,
        RemainingVoices.vetoM,RemainingVoices.middle] <;> intro <;> decide
  by_cases h : b = .main
  · simp [effective,h,Inherits,ledger_iff]
  · simp only [effective,if_neg h,Inherits,h,false_or,← inherited]
    cases e : RemainingVoices.auxiliaryRun (dependency i b) <;>
      simp [RemainingVoices.hasMiddle,RemainingVoices.valid,RemainingVoices.supported,
        and_assoc]

def voice (i : Input) (b : Bearer) : Pada :=
  if RemainingVoices.defaultRun ⟨effective i b,{member := .ting 0}⟩
  then .para else .atma

def Voice (i : Input) (b : Bearer) (p : Pada) :=
  (p = .atma ∧ Inherits i b) ∨ (p = .para ∧ ¬Inherits i b)

theorem voice_iff (i : Input) (b : Bearer) (p : Pada) :
    p = voice i b ↔ Voice i b p := by
  have residual : RemainingVoices.defaultRun ⟨effective i b,{member := .ting 0}⟩ = true ↔
      ¬Inherits i b := by
    rw [RemainingVoices.exactResidual.iff_spec,← inherits_iff]
    simp [RemainingVoices.defaultSpec,RemainingVoices.acceptP,RemainingVoices.active,
      RemainingVoices.hasMiddle,RemainingVoices.supported]
  by_cases h : Inherits i b <;> simp [voice,residual,Voice,h]

def position (n : Number) (p : Pada) : AgreementEndings.Cell :=
  ⟨.lit,p,.prathama,n⟩

def ending (n : Number) (p : Pada) : String :=
  match p with
  | .para => (Batch.B061.perfectActive (position n .para).slot).citation
  | .atma => (AgreementEndings.middle (position n .atma)).2

def Fits (n : Number) (p : Pada) (s : String) : Prop :=
  match p with
  | .para => AgreementEndings.series[(position n .para).index]? = some s
  | .atma => (n = .sg ∧ s = "eś") ∨ (n = .pl ∧ s = "irec") ∨ (n = .du ∧ s = "āte")

open AgreementEndings in
theorem ending_iff (n : Number) (p : Pada) (s : String) :
    s = ending n p ↔ Fits n p s := by
  cases p with
  | para =>
    have h : s = ending n .para ↔ test perfect ⟨position n .para,s⟩ = true := by
      simp [ending,test_iff,perfect,position]
    rw [h,exactPerfectActive.iff_spec]
    simp [perfectSpec,position,Fits]
  | atma =>
    have h : s = ending n .atma ↔
        middleRun .perfect ⟨position n .atma,s⟩ = true ∨
        middleRun .ti ⟨position n .atma,s⟩ = true := by
      have tag : (middle (position n .atma)).1 = .perfect ∨
          (middle (position n .atma)).1 = .ti := by cases n <;> decide
      generalize he : middle (position n .atma) = z at tag
      rcases z with ⟨t,y⟩
      simp only [ending,middleRun,he,beq_iff_eq,Prod.mk.injEq]
      change t = .perfect ∨ t = .ti at tag
      rcases tag with rfl | rfl <;> simp [position,Mode.marker] <;> exact eq_comm
    rw [h,exactPerfectMiddle.iff_spec,exactTi.iff_spec]
    cases n <;> simp [Fits,middleSpec,position,Tit] <;> rfl

abbrev Trace := PerfectRoute × Bearer × Pada

def realize (i : Input) (rb : PerfectRoute × Bearer) : Trace × String :=
  let p := voice i rb.2
  ((rb.1,rb.2,p),ending i.number p)

def run (i : Input) := (placements i).map (realize i)

def Reading (i : Input) (t : Trace) (s : String) :=
  Route i t.1 ∧ Seat t.1 t.2.1 ∧ Voice i t.2.1 t.2.2 ∧ Fits i.number t.2.2 s

-- connects: Panini.Certified.RemainingVoices | Panini.Certified.AgreementEndings | exact | The bearer selected after luk takes the ending of its effective series and number. Only the middle dual survives the two whole-ending replacements.
theorem exact (i : Input) (t : Trace) (s : String) :
    (t,s) ∈ run i ↔ Reading i t s := by
  rcases t with ⟨r,b,p⟩
  simp only [run,List.mem_map,Prod.exists,placements_iff,realize,Prod.mk.injEq,
    Reading,← voice_iff,← ending_iff]
  constructor
  · rintro ⟨_,_,⟨hr,hb⟩,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨hr,hb,rfl,rfl⟩
  · rintro ⟨hr,hb,rfl,rfl⟩
    exact ⟨r,b,⟨hr,hb⟩,⟨rfl,rfl,rfl⟩,rfl⟩

/-- Recover semantic evidence from an actual ending on the ām branch.
Neither a middle on another auxiliary nor a result at a different
event can witness this reading. -/
theorem bear_middle (i : Input) (hw : i.word = .bear) (b : Bearer) (s : String) :
    ((Am .bear,b,.atma),s) ∈ run i ↔
      i.mode = .lit ∧ b = .kr ∧ (i.event,i.agent) ∈ i.fruits ∧ Fits i.number .atma s := by
  rw [exact]
  cases b <;> simp [Reading,Route,Domain,hw,Seat,Voice,Inherits,HostMiddle,Am,and_assoc]

theorem unique_ending {i : Input} {r : PerfectRoute} {b : Bearer} {p q : Pada}
    {s t : String} (first : ((r,b,p),s) ∈ run i) (second : ((r,b,q),t) ∈ run i) :
    p = q ∧ s = t := by
  simp only [exact,Reading,← voice_iff,← ending_iff] at first second
  rw [first.2.2.2,second.2.2.2,first.2.2.1,second.2.2.1]
  exact ⟨rfl,rfl⟩

theorem continues (i : Input) (r : PerfectRoute) (h : r ∈ routes i) :
    ∃ b p s, ((r,b,p),s) ∈ run i := by
  have k : ∃ b, Seat r b := by
    cases r with
    | ordinary => exact ⟨.main,rfl⟩
    | periphrastic => exact ⟨.kr,.inl rfl⟩
  obtain ⟨b,hb⟩ := k
  exact ⟨b,voice i b,ending i.number (voice i b),
    List.mem_map.mpr ⟨(r,b),(placements_iff ..).mpr ⟨(routes_iff ..).mp h,hb⟩,rfl⟩⟩

theorem progress (i : Input) : Domain i ↔ ∃ t s, Reading i t s := by
  constructor
  · intro h
    obtain ⟨b,p,s,k⟩ := continues i (Am i.word) ((routes_iff ..).mpr ⟨h,.inr rfl⟩)
    exact ⟨_,_,(exact ..).mp k⟩
  · rintro ⟨_,_,h⟩
    exact h.1.1

def pass : Pass Input Trace String := ⟨Domain,Reading,run,exact,progress⟩

theorem productive (i : Input) : Domain i ↔ run i ≠ [] := pass.productive i

/-- A fixed sequence of total finite list operations. The receipt scan
is over the input list. It never multiplies the number of readings. -/
theorem count (i : Input) :
    (run i).length = if i.mode = .lit ∧ i.word ≠ .find then
      if i.word = .day ∨ i.word = .sit then 3 else 4
    else 0 := by
  by_cases h : i.mode = .lit ∧ i.word ≠ .find
  · rw [if_pos h]
    rcases i with ⟨w,n,l,e,a,f⟩
    change l = .lit ∧ w ≠ .find at h
    obtain ⟨rfl,hw⟩ := h
    simp only [run,List.length_map]
    cases w <;> first | contradiction | rfl
  · rw [if_neg h]
    by_cases z : run i = []
    · rw [z]
      rfl
    · exact (h ((productive i).mpr z)).elim

theorem bounded (i : Input) : (run i).length ≤ 4 := by
  rw [count]
  split
  · split <;> decide
  · decide

theorem examples :
    run {word := .sit,number := .du} =
      [((Am .sit,.kr,.atma),"āte"),((Am .sit,.bhu,.para),"atus"),
       ((Am .sit,.asti,.para),"atus")] ∧
    ((.ordinary (plainRoot "vid"),.main,.para),"ṇal") ∈ run {word := .know,number := .sg} ∧
    ((.periphrastic (plainRoot "vid") true none,.kr,.para),"ṇal") ∈
      run {word := .know,number := .sg} := by decide

theorem beneficiary :
    let i : Input := {word := .bear,number := .pl,fruits := [(0,1)]}
    let r := PerfectRoute.periphrastic (plainRoot "bhṛ") false (some "bi")
    ((.ordinary (plainRoot "bhṛ"),.main,.atma),"irec") ∈ run i ∧
    ((r,.kr,.atma),"irec") ∈ run i ∧ ((r,.bhu,.para),"us") ∈ run i ∧
    ((r,.kr,.para),"us") ∈ run {i with event := 2} ∧
    ((r,.kr,.atma),"irec") ∉ run {i with agent := 2} := by decide

theorem controls :
    run {word := .find,number := .sg} = [] ∧
    run {word := .know,number := .sg,mode := .lot} = [] ∧
    ((.ordinary (plainRoot "ās"),.main,.atma),"eś") ∉ run {word := .sit,number := .sg} ∧
    ((Am .sit,.asti,.atma),"eś") ∉ run {word := .sit,number := .sg} ∧
    ((Am .offer,.main,.para),"ṇal") ∉ run {word := .offer,number := .sg} ∧
    ((.periphrastic (plainRoot "hu") false (some "ji"),.kr,.para),"ṇal") ∉
      run {word := .offer,number := .sg} := by
  exact ⟨rfl,rfl,by decide,by decide,by decide,by decide⟩

end Panini.Whole.PerfectAux
