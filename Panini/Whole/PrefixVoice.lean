import Panini.Whole.Pass
import Panini.Whole.Agreement
import Panini.Certified.ItMarkers
import Panini.Certified.Voices
import Panini.Certified.RemainingVoices
import Panini.Certified.Tense
import Panini.Certified.AgreementEndings
import Panini.Derivation.VerbalStem

/-!
# From a preverb and event to a present ending

Simple agentive viś, ji, krīḍ, sthā and tap, in ordinary present uses
with a short thematic a. The output starts at that vowel, so e.g. the
two singular tails of upa-tiṣṭh- are *ate* and *ati*. We also retain the
marked tiṅ and the intermediate ending before contact. The theme and
lexical analysis are given. No stem derivation, preverb sandhi, accent,
word-final changes, coordination or reading of unanalyzed text.

Assume a complete semantic analysis, including implicit objects. The
left context is nearest first. Only verbal augments are transparent.
This is a closed competition among 1.3.17, 19, 21–27 and the residue
of 1.3.78. Exclude reciprocal, derived and Vedic uses, additional
grants and withdrawals, in particular the supplements for ā-sthā,
upa-sthā (devapūjā etc., lipsā) and tap with one's own body part.

Kāśikā on the ni / pra and preverb / unrelated word contrasts,
the sam restriction to non-kūjana, and the independent sthā grounds
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.17.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.19.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.22.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.23.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.24.htm
Kāśikā and Nyāsa on the mantra as instrument, objectlessness and residue
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.25.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.26.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.27.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.78.htm
For 3.4.78–80 and the thematic boundary follow AgreementEndings
and VerbalStem respectively.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
-/

namespace Panini.Whole.PrefixVoice
open Batch Certified Grammar Derivation
open B018 (Pada)

structure Input where
  root : B009.Root
  party : Personal.Party
  time : Tense.Calendar
  associate : Option B018.Associate := none
  event : Nat := 0
  left : List B009.Left := []
  meaning : ItMarkers.Interpretation := .other
  activity : ItMarkers.Activity := .state
  direction : ItMarkers.Direction := .noDisplacement
  arguments : List (Nat × B009.Argument) := []

def Domain (x : Input) :=
  (x.root = .vish ∨ x.root = .ji ∨ x.root = .krid ∨ x.root = .stha ∨ x.root = .tap) ∧
  Tense.Present x.time

def admit (x : Input) :=
  decide (x.root ∈ [B009.Root.vish,.ji,.krid,.stha,.tap]) &&
  Tense.ongoing {time := x.time, result := .give .lat}

theorem admit_iff (x : Input) : admit x = true ↔ Domain x := by
  simp [admit, Domain, Tense.exactPresent.iff_spec, Tense.OngoingLaw]

def Near (x : Input) (u : B009.Preverb) :=
  ∃ n tail, x.left = List.replicate n .augment ++ .upasarga u :: tail

def HasObject (x : Input) :=
  ∃ obj, (x.event, B009.Argument.karman obj) ∈ x.arguments

def Mantra (x : Input) :=
  (x.event, B009.Argument.karana .mantra) ∈ x.arguments

/-- Semantic alternatives at the original event, before any query about
the inflection. Both clauses for upa-sthā can hold at once. -/
def RequiresMiddle (x : Input) :=
  (x.root = .vish ∧ Near x .ni) ∨
  (x.root = .ji ∧ (Near x .vi ∨ Near x .para)) ∨
  (x.root = .krid ∧ (Near x .aa ∨ Near x .anu ∨ Near x .pari ∨
    (Near x .sam ∧ x.meaning ≠ .noise))) ∨
  (x.root = .stha ∧
    ((Near x .sam ∨ Near x .ava ∨ Near x .pra ∨ Near x .vi) ∨
     (x.meaning = .revealIntent ∨ x.meaning = .arbiter) ∨
     (Near x .ud ∧ x.activity = .intentionalExertion ∧ x.direction ≠ .upward) ∨
     (Near x .upa ∧ (Mantra x ∨ ¬HasObject x)))) ∨
  (x.root = .tap ∧ (Near x .ud ∨ Near x .vi) ∧ ¬HasObject x)

def lexical (x : Input) (a : Personal.Agreement) : ItMarkers.Verb :=
  let slot := Personal.grantSlot a
  {root := x.root, left := x.left, meaning := x.meaning, activity := x.activity,
   direction := x.direction, ask := ⟨.finite slot,.tang (B009.ending slot)⟩,
   arguments := (x.arguments.filter fun u => u.1 == x.event).map Prod.snd}

theorem lexical_mantra (x : Input) (a : Personal.Agreement) :
    B009.Argument.karana .mantra ∈ (lexical x a).arguments ↔ Mantra x := by
  simp only [lexical, List.mem_map, List.mem_filter, beq_iff_eq, Mantra]
  constructor
  · rintro ⟨⟨e,b⟩,⟨m,h⟩,k⟩
    change e = x.event at h
    change b = _ at k
    subst e b
    exact m
  · exact fun m => ⟨_,⟨m,rfl⟩,rfl⟩

def asWord : B009.Preverb → B016.Word
  | .ni => .ni | .pari => .pari | .vi => .vi | .ava => .ava
  | .para => .para | .aa => .aang | .anu => .anu | .sam => .sam
  | .pra => .pra | .ud => .ut | .upa => .upa | .other => .other

def asRoot : B009.Root → Voices.Root
  | .stha => .stha | .tap => .tap | _ => .other

def asArgument (u : Nat × B009.Argument) : Voices.Argument :=
  {event := u.1, role := match u.2 with
    | .karman _ => .object | .karana _ => .means | .other _ => .other}

/-- Only the nearest preverb matters to the two intransitive rules.
Keep the complete tagged list of arguments for their event test. -/
def valency (x : Input) (a : Personal.Agreement) : Voices.Query :=
  {root := asRoot x.root, event := x.event, actor := x.party.id,
   left := (B009.preverb x.left).toList.map fun p => .preverb (asWord p),
   args := x.arguments.map asArgument,
   proposed := .ting (Agreement.make .atmane a.person a.number).index}

theorem valency_object (x : Input) (a : Personal.Agreement) :
    Voices.Transitive (valency x a) ↔ HasObject x := by
  simp only [Voices.Transitive, Voices.Linked, valency, List.mem_map, HasObject]
  constructor
  · rintro ⟨_,⟨⟨⟨e,b⟩,m,rfl⟩,h⟩,k⟩
    change e = x.event at h
    subst e
    cases b with
    | karman obj => exact ⟨obj,m⟩
    | _ => contradiction
  · rintro ⟨obj,h⟩
    exact ⟨_,⟨⟨_,h,rfl⟩,rfl⟩,rfl⟩

theorem valency_near (x : Input) (a : Personal.Agreement) (u : B009.Preverb) :
    Voices.Before (valency x a) (asWord u) ↔ Near x u := by
  have inj (p : B009.Preverb) : asWord p = asWord u ↔ p = u := by
    cases p <;> cases u <;> decide
  rw [Near, ← B009.preverb_iff]
  unfold Voices.Before
  simp only [valency]
  cases B009.preverb x.left with
  | none =>
    constructor
    · rintro ⟨n,t,h⟩
      cases n <;> simp [List.replicate_succ] at h
    · simp
  | some p =>
    constructor
    · rintro ⟨n,t,h⟩
      cases n with
      | zero =>
        simp at h
        exact congrArg some ((inj p).mp h.1)
      | succ n => simp [List.replicate_succ] at h
    · intro h
      cases Option.some.inj h
      exact ⟨0,[],rfl⟩

def grant (x : Input) (a : Personal.Agreement) :=
  let l := lexical x a
  let v := valency x a
  ItMarkers.enter l || ItMarkers.conquer l || ItMarkers.play l ||
    ItMarkers.stand l || ItMarkers.disclose l || ItMarkers.exert l ||
    ItMarkers.worship l || Voices.run Voices.standing v || Voices.run Voices.heat v

-- connects: Panini.Certified.ItMarkers | Panini.Certified.Voices | grant_iff | The instrument and object tests read one event. Either sufficient upa-sthā ground licenses the same controller's finite middle member.
theorem grant_iff (x : Input) (a : Personal.Agreement) :
    grant x a = true ↔ RequiresMiddle x := by
  have m : ItMarkers.middle (lexical x a).ask :=
    .inr ⟨B009.ending (Personal.grantSlot a),
      congrArg ItMarkers.Target.finite ((B009.ending_iff _ _).mp rfl).symm,rfl⟩
  have g : Voices.Grant (valency x a) := by
    refine ⟨rfl,.inl ⟨(Agreement.make .atmane a.person a.number).index,rfl,?_⟩⟩
    rcases a with ⟨h,n⟩
    cases h <;> cases n <;> decide
  have s : (valency x a).root = .stha ↔ x.root = .stha := by
    change asRoot x.root = _ ↔ _
    cases x.root <;> decide
  have t : (valency x a).root = .tap ↔ x.root = .tap := by
    change asRoot x.root = _ ↔ _
    cases x.root <;> decide
  have u : Voices.Before (valency x a) .upa ↔ Near x .upa := valency_near x a .upa
  have d : Voices.Before (valency x a) .ut ↔ Near x .ud := valency_near x a .ud
  have v : Voices.Before (valency x a) .vi ↔ Near x .vi := valency_near x a .vi
  simp only [grant, Bool.or_eq_true, ItMarkers.exactEnter.iff_spec,
    ItMarkers.exactConquer.iff_spec, ItMarkers.exactPlay.iff_spec,
    ItMarkers.exactStand.iff_spec, ItMarkers.exactDisclose.iff_spec,
    ItMarkers.exactExert.iff_spec, ItMarkers.exactInstrument.iff_spec,
    Voices.exactStanding.iff_spec, Voices.exactHeat.iff_spec, ItMarkers.enterSpec,
    ItMarkers.conquerSpec, ItMarkers.playSpec, ItMarkers.standSpec, ItMarkers.discloseSpec,
    ItMarkers.exertSpec, ItMarkers.worshipSpec, ItMarkers.lexicalSpec,
    Voices.Upastha, Voices.Tap, m, g, s, t, u, d, v, valency_object, lexical_mantra,
    true_and, and_true]
  simp only [RequiresMiddle, ItMarkers.precedes, lexical, Near, true_and,
    and_or_left, or_assoc]

/-- Once all the middle grounds have been tested, their union is enough
for the residue. The competing proposal uses the same person and number. -/
def residue (x : Input) (a : Personal.Agreement) : RemainingVoices.Residual :=
  ⟨{occurrence := x.event, facts := [],
    grounds := if grant x a then [⟨x.event,0,.atmane,[]⟩] else []},
   {member := .ting (Agreement.make .parasmai a.person a.number).index}⟩

theorem residual_iff (x : Input) (a : Personal.Agreement) :
    RemainingVoices.defaultRun (residue x a) = true ↔ ¬RequiresMiddle x := by
  have p : RemainingVoices.acceptP (residue x a).test := by
    refine ⟨rfl,rfl,.inl ⟨(Agreement.make .parasmai a.person a.number).index,rfl,?_⟩⟩
    rcases a with ⟨h,n⟩
    cases h <;> cases n <;> decide
  rw [RemainingVoices.exactResidual.iff_spec, RemainingVoices.defaultSpec,
    and_iff_left p, ← grant_iff x a]
  cases h : grant x a <;> simp [RemainingVoices.valid, residue, h]

def choose (x : Input) (a : Personal.Agreement) : Pada :=
  if RemainingVoices.defaultRun (residue x a) then .parasmai else .atmane

def Licensed (x : Input) : Pada → Prop
  | .parasmai => ¬RequiresMiddle x
  | .atmane => RequiresMiddle x

theorem choose_iff (x : Input) (a : Personal.Agreement) (p : Pada) :
    choose x a = p ↔ Licensed x p := by
  unfold choose
  by_cases h : RequiresMiddle x <;> cases p <;> simp [residual_iff, Licensed, h]

/-! ## Material at the actual tiṅ slot -/

def Intermediate (a : Personal.Agreement) (p : Pada) (s : String) : Prop :=
  match p with
  | .parasmai => s = Personal.spell
      (B062.raw .para (Personal.person62 a.person) (Personal.number62 a.number))
  | .atmane => AgreementEndings.middleSpec .ti ⟨Origin.cell a .atmane,s⟩ ∨
      AgreementEndings.middleSpec .thas ⟨Origin.cell a .atmane,s⟩

open AgreementEndings in
theorem intermediate_iff (a : Personal.Agreement) (p : Pada) (s : String) :
    Intermediate a p s ↔ s = (Personal.realize .lat a p).ending := by
  cases p with
  | parasmai =>
    rcases a with ⟨h,n⟩
    cases h <;> cases n <;> rfl
  | atmane =>
    rw [Intermediate, ← exactTi.iff_spec, ← exactThas.iff_spec]
    change (true && true && (middle (Origin.cell a .atmane) == (Middle.ti,s))) = true ∨
      (true && true && (middle (Origin.cell a .atmane) == (Middle.thas,s))) = true ↔ _
    have eq : middle (Origin.cell a .atmane) =
        (.ti,(Personal.realize .lat a .atmane).ending) ∨
        middle (Origin.cell a .atmane) =
        (.thas,(Personal.realize .lat a .atmane).ending) := by
      rcases a with ⟨h,n⟩
      cases h <;> cases n <;> first | exact .inl rfl | exact .inr rfl
    rcases eq with e | e <;> rw [e] <;>
      simp only [Bool.true_and, beq_iff_eq, Prod.mk.injEq, reduceCtorEq,
        false_and, true_and, false_or, or_false] <;> exact eq_comm

structure Trace where
  series : Pada
  marked : Agreement.Ending
  beforeContact : String
  deriving DecidableEq, Repr

def realize (x : Input) (a : Personal.Agreement) : Trace × String :=
  let p := choose x a
  let e := Agreement.make p a.person a.number
  let suffix := Personal.realize .lat ⟨e.person,e.number⟩ p
  (⟨p,e,suffix.ending⟩, VerbalStem.boundary suffix)

def run (x : Input) : List (Trace × String) :=
  if admit x then (Personal.controller x.party x.associate).toList.map (realize x)
  else []

/-- The independent comparison uses agreement on the actual marked
occurrence, the segmented raw ending or the two replacement laws, and
the thematic triplet for the same coordinates. -/
def Allows (x : Input) (t : Trace) (w : String) :=
  let a : Personal.Agreement := ⟨t.marked.person,t.marked.number⟩
  Domain x ∧ Licensed x t.series ∧
  Agreement.CertifiedChoice x.party x.associate t.series t.marked ∧
  Intermediate a t.series t.beforeContact ∧ w = VerbalStem.expected .lat a t.series

-- connects: Panini.Whole.Agreement | Panini.Derivation.VerbalStem | run_iff | The selected voice changes the marked occurrence and the audible ending at the short thematic vowel for the same controller.
theorem run_iff (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Allows x t w := by
  simp only [run, Allows, Agreement.controls, intermediate_iff]
  split
  · rename_i h
    rw [and_iff_right ((admit_iff _).mp h)]
    simp only [List.mem_map, Option.mem_toList]
    constructor
    · rintro ⟨⟨p,n⟩,c,e⟩
      cases e
      exact ⟨(choose_iff x ⟨p,n⟩ _).mp rfl,⟨c,rfl⟩,rfl,
        (VerbalStem.boundary_grid .lat ⟨p,n⟩ (choose x ⟨p,n⟩)).2.2⟩
    · rcases t with ⟨p,e,s⟩
      intro h'
      obtain ⟨l,⟨c,k⟩,b,f⟩ := h'
      let a : Personal.Agreement := ⟨e.person,e.number⟩
      refine ⟨a,c,?_⟩
      have chosen := (choose_iff x a p).mpr l
      have eq : Agreement.make p a.person a.number = e := k.symm
      change s = (Personal.realize .lat a p).ending at b
      change w = VerbalStem.expected .lat a p at f
      simp only [realize, chosen, eq]
      exact Prod.ext (by rw [b]) ((VerbalStem.boundary_grid .lat a p).2.2.trans f.symm)
  · rename_i h
    simp [mt (admit_iff x).mpr h]

def Valid (x : Input) := Domain x ∧ x.party.count ≠ 0

/-- One fixed sequence of finite list scans and a single optional slot.
The boundary algorithm recurses on finite ending data. No backtracking
or fuel is needed, even with repeated evidence and overlapping grants. -/
theorem length (x : Input) :
    (run x).length ≤ 1 ∧ ((run x).length = 1 ↔ Valid x) := by
  unfold run
  by_cases h : admit x = true
  · have d := (admit_iff _).mp h
    simp only [h, if_true, Valid, d, true_and, Ne, ← Personal.controller_missing x.party x.associate]
    cases Personal.controller x.party x.associate <;> simp
  · simp [h, Valid, mt (admit_iff x).mpr h]

theorem progress (x : Input) : Valid x ↔ ∃ t w, Allows x t w := by
  rw [← (length x).2]
  simp only [← run_iff]
  have b := (length x).1
  cases h : run x with
  | nil => simp
  | cons z zs =>
    rcases z with ⟨t,w⟩
    constructor
    · exact fun _ => ⟨t,w,by simp⟩
    · intro _
      rw [h] at b
      simp only [List.length_cons] at b ⊢
      omega

def grammar : Pass Input Trace String where
  accepts := Valid
  allows := Allows
  run := run
  checked := run_iff
  progress := progress

theorem endings_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ t, Allows x t w := grammar.realizes x w

/-- Changing the grounds while holding the controller fixed changes
the observable thematic tail in every cell of the present paradigm. -/
theorem distinguish (x y : Input) (a : Personal.Agreement)
    (h : RequiresMiddle x) (k : ¬RequiresMiddle y) :
    (realize x a).2 ≠ (realize y a).2 := by
  change VerbalStem.boundary (Personal.realize .lat a (choose x a)) ≠
    VerbalStem.boundary (Personal.realize .lat a (choose y a))
  rw [(choose_iff x a .atmane).mpr h, (choose_iff y a .parasmai).mpr k,
    (VerbalStem.boundary_grid .lat a .atmane).2.2,
    (VerbalStem.boundary_grid .lat a .parasmai).2.2]
  rcases a with ⟨p,n⟩
  cases p <;> cases n <;> decide

/-! ## Worked paths and controls -/

def attend : Input :=
  {root := .stha, left := [.upasarga .upa], party := ⟨5,1⟩,
   time := ⟨10,6,4,⟨8,none⟩,[]⟩, event := 2, arguments := [(2,.karman .other)]}

def hymn : Input := {attend with arguments := (2,.karana .mantra) :: attend.arguments}

theorem witness :
    Allows hymn ⟨.atmane,Agreement.make .atmane .prathama .eka,"te"⟩ "ate" :=
  (run_iff ..).mp (by decide)

theorem event_controls :
    grammar.outputs attend = ["ati"] ∧
    grammar.outputs hymn = ["ate"] ∧
    grammar.outputs {attend with arguments := (3,.karana .mantra) :: attend.arguments} =
      ["ati"] ∧
    grammar.outputs {attend with arguments := [(2,.karman .mantra)]} = ["ati"] ∧
    grammar.outputs {attend with arguments := [(3,.karman .other)]} = ["ate"] ∧
    grammar.outputs {attend with arguments := [(2,.karana .mantra)]} = ["ate"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def effort : Input :=
  {attend with
   left := [.upasarga .ud], arguments := [], activity := .intentionalExertion,
   associate := some ⟨.yusmad,5,.understood⟩}

theorem qualification_controls :
    (run effort).map (fun z => (z.1.marked.citation,z.1.beforeContact,z.2)) =
      [("thās","se","ase")] ∧
    grammar.outputs {effort with direction := .upward} = ["asi"] ∧
    grammar.outputs {effort with activity := .spontaneous} = ["asi"] ∧
    grammar.outputs {effort with left := [], meaning := .arbiter} = ["ase"] ∧
    grammar.outputs {effort with left := [.upasarga .pra], party := ⟨5,2⟩} = ["ethe"] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def play : Input :=
  {attend with root := .krid, left := [.upasarga .sam], arguments := [], party := ⟨5,3⟩}

theorem lexical_controls :
    grammar.outputs play = ["ante"] ∧
    grammar.outputs {play with meaning := .noise} = ["anti"] ∧
    grammar.outputs {play with left := [.karmapravacaniya .anu]} = ["anti"] ∧
    grammar.outputs {play with left := [.upasarga .anu]} = ["ante"] ∧
    grammar.outputs {play with root := .ji, left := [.upasarga .vi]} = ["ante"] ∧
    grammar.outputs {play with root := .vish, left := [.upasarga .vi]} = ["anti"] ∧
    grammar.outputs {play with root := .vish, left := [.upasarga .ni]} = ["ante"] ∧
    grammar.outputs {play with root := .tap, left := [.upasarga .vi]} = ["ante"] ∧
    grammar.outputs {attend with root := .tap, left := [.upasarga .vi],party := ⟨5,3⟩} =
      ["anti"] := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem rejection_controls :
    run {hymn with party := ⟨5,0⟩} = [] ∧
    run {hymn with root := .other} = [] ∧
    run {hymn with time := {hymn.time with first := ⟨8,some 1⟩}} = [] :=
  ⟨rfl,rfl,rfl⟩

end Panini.Whole.PrefixVoice
