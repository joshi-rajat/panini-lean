import Panini.Whole.GatiLyap
import Panini.Whole.KrtRole
import Panini.Certified.Relations
import Panini.Certified.Tense
import Panini.Certified.FurtherPitch
import Panini.Certified.FinalAccent

/-!
# Reading the accent and both case rows of prakṛta and sukṛta together

One chosen independent participant and one distinct foremost intended
object of a transitive kṛñ in its ordinary making sense. The calendar
dates the phase under discussion, possibly just the first instant.
The query is for its past kta formation. The two adjacent members are
the non-substantial lexeme pra or su and the derivative kṛta. Inputs
give the semantic links, competing praise reading, finite occurrences,
participants, control edges and each person's ranking for this action.
We assume the isolated lexical pitches of these monosyllabic preverbs
and the segmental shape kṛta. Output is primary pitch per vowel of the
stem and the two ordinary case rows before inflection. No additional
expression, other case triggers, proper names, comparison, outer
compounding, multiple prefixes, other kṛt formations, recitational
pitch or inference of the speaker's intent from a string.

* [Kāśikā and Nyāsa on 6.2.49](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.49.htm)
  connect 2.2.18 to the immediate gati and expressly contrast agentive
  prakṛtaḥ with object-denoting prakṛtaḥ.
* [Kāśikā on 3.4.71](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.71.htm)
  preserves the object alternative for a past initial stage.
* [Puṣpā Kāśikā 6.2.49, 144–145](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/)
  gives the two successive exceptions. Immediate object kta overrides
  final pitch, then gati su overrides retention in sukṛtam. The praise
  use classified as karmapravacanīya falls outside this gati grammar.
  Compare [2.2.18](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.18.htm).
-/

namespace Panini.Whole.GatiTone
open Batch Certified Grammar
open B063 (Case Count)
open Absolutives (Denoted)
open CompoundPitch (Pitch)

inductive Particle where
  | pra | su
  deriving DecidableEq

def Particle.key : Particle → String
  | .pra => "pra"
  | .su => "su"

structure Input where
  first : Nat
  event : Nat
  particle : Particle
  praise : Bool := false
  links : List Nat
  finite : List Nat := []
  scene : B015.Scene
  priority : Nat → Relations.Scale
  actor : Nat
  patient : Nat
  time : Tense.Calendar
  phase : Absolutives.Phase
  actors : Count := .sg
  patients : Count := .sg

/-- Reuse just the designation and pair interface of GatiLyap. Neither
its two-action requirement nor its absolutive is used. -/
def pair (x : Input) : GatiLyap.Input :=
  { word := {item := .lexeme x.particle.key, related := x.links,
              sense := .performance x.praise 0}
    root := .doKrn, first := x.first, head := x.event, finite := x.finite
    agent := x.actor, mainAgent := x.actor
    phase := x.time.first.start, mainPhase := x.time.now }

def site (x : Input) := GatiLyap.site (pair x)
def reading (x : Input) := Gati.decode (site x) true

def Attached (x : Input) :=
  x.first ≠ x.event ∧ x.first ∉ x.finite ∧ x.event ∉ x.finite ∧
  x.event ∈ x.links ∧ (x.particle = .su → x.praise = false)

def attach (x : Input) :=
  Gati.checked (site x) x.first true && reading x == .preverb &&
  Coordination.particleRun ⟨GatiLyap.particle (pair x) (reading x),GatiLyap.join (pair x)⟩

theorem preverb (x : Input) :
    Gati.Legal (site x) .preverb ↔
      x.event ∈ x.links ∧ (x.particle = .su → x.praise = false) := by
  cases hp : x.particle <;> cases hb : x.praise <;>
    simp [Gati.Legal,Gati.Prior,Gati.Named,Gati.Both,Gati.Linked,Stack.KP,
      Stack.Choice,Stack.Basis,Stack.Member,Stack.context,Stack.key,B017.candidates,
      site,GatiLyap.site,GatiLyap.span,pair,hp,hb,Gati.token,Gati.key,Particle.key,B015.pradi]
  · intro _ p eq
    cases p <;> simp_all
  · intro h _
    exact (h .su rfl).1 rfl

theorem ordinary (x : Input) : GatiLyap.Ordinary (pair x) := by
  cases h : x.particle <;>
    simp [GatiLyap.Ordinary,GatiLyap.name,pair,h,Particle.key,Gati.spelling]

theorem attach_iff (x : Input) : attach x = true ↔ Attached x := by
  simp only [attach,Bool.and_eq_true,beq_iff_eq,Gati.checked_iff]
  constructor
  · rintro ⟨⟨g,e⟩,j⟩
    have h := (Gati.resolves _ _ g).1
    change Gati.Legal (site x) (reading x) at h
    have k := ((GatiLyap.plan_iff h (ordinary x) _).mp j).1
    rw [e] at h
    exact ⟨k.1,k.2.1,k.2.2,(preverb x).mp h⟩
  · rintro ⟨n,a,b,h⟩
    have p := (preverb x).mpr h
    have e : Gati.Eligible (site x) true ∧ reading x = .preverb :=
      Gati.recovers _ _ p
    refine ⟨e,?_⟩
    rw [e.2]
    exact (GatiLyap.plan_iff p (ordinary x) _).mpr ⟨⟨n,a,b⟩,rfl,rfl⟩

def gati (x : Input) := (Gati.labels (reading x)).contains .gati

theorem resolved {x : Input} (h : Attached x) : gati x = true := by
  have p := (preverb x).mpr h.2.2.2
  have e : reading x = .preverb := (Gati.recovers _ _ p).2
  rw [gati,e]
  rfl

def intent (x : Input) : Relations.Aim :=
  ⟨⟨x.scene,x.patient,[.karman]⟩,x.actor,x.priority⟩

def Participants (x : Input) :=
  x.actor ≠ x.patient ∧ Relations.Principal x.scene x.actor ∧
    x.patient ∈ x.scene.participants ∧ x.priority x.actor x.patient ≠ 0 ∧
    ∀ y ∈ x.scene.participants, x.priority x.actor y ≤ x.priority x.actor x.patient

def Domain (x : Input) := Attached x ∧ Participants x ∧ Tense.Past x.time

def eligible (x : Input) :=
  attach x &&
  (x.actor != x.patient && Relations.agentRun ⟨x.scene,x.actor,[.kartr]⟩ &&
    Relations.wanted (intent x)) &&
  Tense.nistha {time := x.time, result := .give .kta, root := .krn}

-- connects: Panini.Whole.GatiLyap | Panini.Certified.Relations | admission | The gati compound and the independent agent's goal must concern the same kṛ event before past kta can enter the pass.
theorem admission (x : Input) : eligible x = true ↔ Domain x := by
  simp [eligible,attach_iff,Relations.exactAgent.iff_spec,Relations.exactGoal.iff_spec,
    Relations.agentSpec,Relations.wantedSpec,Relations.Maximal,intent,
    Tense.exactNistha.iff_spec,Tense.NisthaLaw,Domain,Participants,and_assoc]

/-- The participant and preverb slots refer to the occurrences checked
above. KrtRole resolves denotation and projects its expression history. -/
def frame (x : Input) : KrtRole.Frame :=
  { family := .kta .past, verb := {key := .krny,pre := [x.particle.key]}
    stem := x.particle.key ++ "kṛta", valency := .objectIntended
    event := x.event, actor := x.actor, patient := x.patient
    phase := x.phase, ending := ['t','a'] }

def Meaning (x : Input) (d : Denoted) :=
  d = .object ∨ (d = .agent ∧ x.phase = .beginning)

theorem readings (x : Input) (d : Denoted) :
    d ∈ KrtRole.roles (frame x) ↔ Meaning x d := by
  rw [KrtRole.roles_iff]
  simp [KrtRole.Meaning,KrtRole.Reading,KrtRole.Passive,KrtRole.AgentKta,
    KrtRole.PlaceKta,frame,Meaning]

def casesAt (x : Input) (d : Denoted) (s : KrtRole.Seat) :=
  KrtRole.select (frame x) d s (Roles.nominalCount
    (if s = .actor then x.actors else x.patients))

def assigned (d : Denoted) : KrtRole.Seat → Case
  | .actor => if d = .agent then .nom else .instr
  | .patient => if d = .object then .nom else .acc

theorem case_iff {x : Input} {d : Denoted} (h : Meaning x d)
    (s : KrtRole.Seat) (c : Case) : c ∈ casesAt x d s ↔ c = assigned d s := by
  rw [casesAt,KrtRole.select_iff]
  rcases h with rfl|⟨rfl,_⟩ <;> cases s <;>
    simp [KrtRole.Row,KrtRole.Genitive,KrtRole.Gerundive,KrtRole.Restored,
      KrtRole.OpenHead,KrtRole.Free,KrtRole.Seat.denotes,frame,
      CaseAssignment.Unexpressed,KrtRole.slot,Arguments.row,assigned]

/-- Every licensed role produces a row. Hence taking the first row
loses no reading, even at a syncretic number. -/
theorem first_case {x : Input} {d : Denoted} (h : Meaning x d) (s : KrtRole.Seat) :
    (casesAt x d s).head? = some (assigned d s) := by
  have u := case_iff h s
  cases e : casesAt x d s with
  | nil =>
    have k := (u _).mpr rfl
    rw [e] at k
    contradiction
  | cons a as =>
    have k := (u a).mp (by rw [e]; simp)
    simp [k]

/-! ## The two competing contour analyses use the same designated occurrence. -/

def retained : List Pitch := [.high,.low,.low]
def terminal : List Pitch := [.low,.low,.high]

def left (x : Input) (d : Denoted) : FurtherPitch.Derivation :=
  { focus := ⟨x.particle.key,⟨.high,.low⟩,[]⟩
    verbId := x.event, gatiOf := if gati x then some x.event else none
    root := "kṛ", affix := some ⟨"kta","ta",['k']⟩
    meaning := if d = .object then .object else .agent
    derivative := ⟨"kṛta",⟨.low,.low⟩,[⟨.high,.high⟩]⟩
    tones := retained }

def right (x : Input) : FinalAccent.Query :=
  { b := { left := ⟨x.particle.key,{lexical := .high},[]⟩
           right := ⟨"kṛta",{lexical := .low},[{lexical := .high}]⟩
           kind := .tatpurusa, gati := gati x, rightAffix := some .kta }
    tones := [.low,.low,.high] }

def keep (x : Input) (d : Denoted) :=
  FurtherPitch.applyGati FurtherPitch.passiveGati false (left x d)

def general (x : Input) := FinalAccent.run .rightLast FinalAccent.eight (right x)
def overrideSu (x : Input) := FinalAccent.run .rightLast FinalAccent.specialKta (right x)

-- connects: Panini.Certified.FurtherPitch | Panini.Certified.FinalAccent | conflict | A real attached token activates the general final accent, the object-specific exception and the narrower su counterexception on the same vowels.
theorem conflict {x : Input} (h : Attached x) (d : Denoted) :
    general x = true ∧ (keep x d = true ↔ d = .object) ∧
      (overrideSu x = true ↔ x.particle = .su) := by
  have g := resolved h
  constructor
  · rw [general,FinalAccent.exactEight.iff_spec]
    exact ⟨⟨⟨rfl,.inl g⟩,.inr (.inr (.inr (.inl rfl)))⟩,
      (FinalAccent.pattern_iff ..).mpr rfl⟩
  constructor
  · rw [keep,FurtherPitch.exactPassiveGati.iff_spec,FurtherPitch.PassiveGati,
      FurtherPitch.voice_iff]
    have eq : (left x d).tones = FurtherPitch.voices (left x d) false := rfl
    rw [and_iff_left eq]
    by_cases z : d = .object <;>
      simp [FurtherPitch.Accompanying,FurtherPitch.Entered,left,g,z]
  · rw [overrideSu,FinalAccent.exactComparison.iff_spec,FinalAccent.Assign,
      FinalAccent.pattern_iff]
    have eq : (right x).tones = FinalAccent.score (right x).b .rightLast := rfl
    rw [and_iff_left eq]
    cases p : x.particle <;> simp [right,FinalAccent.Connected,g,p,Particle.key]

def pitch (x : Input) (d : Denoted) : Option (List Pitch) :=
  if overrideSu x then some terminal
  else if keep x d then some retained
  else if general x then some terminal
  else none

theorem priority {x : Input} (h : Attached x) (d : Denoted) :
    pitch x d = some (if x.particle = .pra ∧ d = .object then retained else terminal) := by
  obtain ⟨a,b,c⟩ := conflict h d
  simp only [pitch,a,b,c]
  cases p : x.particle <;> by_cases k : d = .object <;> simp [k]

/-! ## A single search over denotations

The same value d enters both case queries and the retention test.
Finite list scans in the scene, designation, calendar and row tests
are total. The only outer search filters the eight kṛt roles and
attempts one emission for each survivor. In this fragment at most
two survive.
-/

structure Answer where
  actor : Case
  patient : Case
  contour : List Pitch
  deriving DecidableEq

def emit (x : Input) (d : Denoted) : Option (Denoted × Answer) := do
  let a ← (casesAt x d .actor).head?
  let b ← (casesAt x d .patient).head?
  let ps ← pitch x d
  pure (d,⟨a,b,ps⟩)

def run (x : Input) :=
  if eligible x then (KrtRole.roles (frame x)).filterMap (emit x) else []

/-- A criterion expressed directly in terms of phase, case rows and
pitch positions, independently of the resolution procedure. -/
def Result (x : Input) (d : Denoted) (y : Answer) :=
  (d = .object ∧
    ((x.particle = .pra ∧ y = ⟨.instr,.nom,[.high,.low,.low]⟩) ∨
     (x.particle = .su ∧ y = ⟨.instr,.nom,[.low,.low,.high]⟩))) ∨
  (d = .agent ∧ x.phase = .beginning ∧ y = ⟨.nom,.acc,[.low,.low,.high]⟩)

def Evidence (x : Input) (d : Denoted) (y : Answer) := Domain x ∧ Result x d y

theorem emission {x : Input} {d : Denoted} (g : Attached x) (m : Meaning x d)
    (e : Denoted) (y : Answer) :
    emit x d = some (e,y) ↔ d = e ∧ Result x d y := by
  rw [emit,first_case m,first_case m,priority g]
  rcases m with rfl|⟨rfl,f⟩ <;> cases k : x.particle <;>
    simp [Result,assigned,k,retained,terminal,eq_comm (a := y)] <;> exact fun _ _ => f

-- connects: Panini.Whole.KrtRole | Panini.Certified.FurtherPitch | exact_run | For the same past kta, resolve the two dependent cases and compound accent together, rejecting every crossed reading.
theorem exact_run (x : Input) (d : Denoted) (y : Answer) :
    (d,y) ∈ run x ↔ Evidence x d y := by
  simp only [run,List.mem_ite_nil_right,admission,List.mem_filterMap,readings,Evidence]
  constructor
  · rintro ⟨h,k,m,t⟩
    obtain ⟨rfl,r⟩ := (emission h.1 m _ _).mp t
    exact ⟨h,r⟩
  · rintro ⟨h,r⟩
    have m : Meaning x d := by
      rcases r with ⟨e,_⟩|⟨e,f,_⟩
      · exact .inl e
      · exact .inr ⟨e,f⟩
    exact ⟨h,d,m,(emission h.1 m _ _).mpr ⟨rfl,r⟩⟩

def witness (x : Input) : Answer :=
  ⟨.instr,.nom,if x.particle = .pra then retained else terminal⟩

theorem progress {x : Input} (h : Domain x) :
    (Denoted.object,witness x) ∈ run x := by
  refine (exact_run ..).mpr ⟨h,.inl ⟨rfl,?_⟩⟩
  cases k : x.particle <;> simp [witness,k,retained,terminal]

def grammar : Pass Input Denoted Answer where
  accepts := Domain
  allows := Evidence
  run := run
  checked := exact_run
  progress _ := ⟨fun h => ⟨_,_,(exact_run ..).mp (progress h)⟩,fun ⟨_,_,h⟩ => h.1⟩

/-- Forgetting the dependent cases can obscure the denotation. The
counterexception is exactly where both readings can have one contour
in this grammar, provided the initial stage is the one construed. -/
theorem shared_pitch (x : Input) (ps : List Pitch) :
    (∃ a b, (.object,⟨a,b,ps⟩) ∈ run x) ∧
    (∃ a b, (.agent,⟨a,b,ps⟩) ∈ run x) ↔
    Domain x ∧ x.particle = .su ∧ x.phase = .beginning ∧ ps = terminal := by
  constructor
  · rintro ⟨⟨a,b,o⟩,⟨c,d,g⟩⟩
    obtain ⟨ok,r⟩ := (exact_run ..).mp o
    obtain ⟨_,s⟩ := (exact_run ..).mp g
    rcases s with ⟨n,_⟩|⟨_,f,e⟩
    · contradiction
    have t : ps = terminal := congrArg Answer.contour e
    refine ⟨ok,?_,f,t⟩
    rcases r with ⟨_,⟨_,e'⟩|⟨p,_⟩⟩|⟨n,_⟩
    · have bad : terminal = retained := t.symm.trans (congrArg Answer.contour e')
      exact False.elim ((by decide : terminal ≠ retained) bad)
    · exact p
    · contradiction
  · rintro ⟨h,p,f,rfl⟩
    exact ⟨⟨.instr,.nom,(exact_run ..).mpr ⟨h,.inl ⟨rfl,.inr ⟨p,rfl⟩⟩⟩⟩,
      ⟨.nom,.acc,(exact_run ..).mpr ⟨h,.inr ⟨rfl,f,rfl⟩⟩⟩⟩

theorem bound (x : Input) : (run x).length ≤ 2 := by
  unfold run
  split
  · refine Nat.le_trans (List.length_filterMap_le _ _) ?_
    cases h : x.phase <;>
      simp [KrtRole.roles,KrtRole.inventory,List.filter_cons,KrtRole.proposal,
        KrtRole.Reading,KrtRole.Passive,KrtRole.AgentKta,KrtRole.PlaceKta,frame,h]
  · simp

def sample (p : Particle) : Input :=
  { first := 8, event := 9, particle := p, links := [9]
    scene := ⟨[1,2],[(1,2)],[],[]⟩
    priority := fun a b => if a = 1 ∧ b = 2 then 3 else 0
    actor := 1, patient := 2, time := ⟨10,6,5,⟨3,some 1⟩,[]⟩
    phase := .beginning }

theorem examples :
    run (sample .pra) =
      [(.agent,⟨.nom,.acc,terminal⟩),(.object,⟨.instr,.nom,retained⟩)] ∧
    run {sample .pra with phase := .other} = [(.object,⟨.instr,.nom,retained⟩)] ∧
    run {sample .su with phase := .other} = [(.object,⟨.instr,.nom,terminal⟩)] := by
  decide +kernel

theorem controls :
    (.agent,⟨.nom,.acc,retained⟩) ∉ run (sample .pra) ∧
    (.object,⟨.nom,.acc,retained⟩) ∉ run (sample .pra) ∧
    run {sample .su with praise := true} = [] ∧
    run {sample .pra with links := [10]} = [] ∧
    run {sample .pra with finite := [9]} = [] ∧
    run {sample .pra with actor := 2, patient := 1} = [] ∧
    run {sample .pra with priority := fun _ _ => 0} = [] ∧
    run {sample .pra with time := ⟨10,6,5,⟨3,some 1⟩,[⟨9,some 1⟩]⟩} = [] := by
  decide +kernel

end Panini.Whole.GatiTone
