import Panini.Certified.RootDoubling
import Panini.Certified.Sandhi
import Panini.Whole.ObjectsFromEvents
import Panini.Whole.IntenseBase
import Panini.Whole.PrefixVoice
import Panini.Whole.NityaFinite

/-!
# The bearer of a feeling and the personal ending of the verb

Denominative.experience_exact starts with a role and two identities, and
stops at third singular for sukha and duḥkha. Here the nominal is an
inner participant. Its object status is established from an actual
ranking or a parallel result, even for something unwelcome. In the
observer example of the Nyāsa the attendant may cause someone's pleasure
and know of it. Only a bearer link on the very object experienced by
the agent can support the denominative. This is different from the
outer dependent of worship in NounVerbWitness.

Kāśikā 3.1.18 lists the eleven entries, continues karman, supplies
sukhāyate and duḥkhāyate and contrasts the attendant. See also Nyāsa
there on āśraya and nimittakāraṇa. Object criteria are the foremost
goal and the similarly connected unintended participant of 1.4.49–50.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.50.htm

Kāśikā and Nyāsa on the full sanādi complex and the two sukhādi
examples for lengthening. The ṅ that is absent from the audible ya
matters for 1.3.12 and thereby for the residue at 1.3.78.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.25.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.78.htm

At the ya + śap seam, Bālamanoramā on 6.1.97 treats pararūpa as
an exception to ordinary contraction. For middle endings see Kāśikā
3.4.78–80, especially the whole thās replacement in pacase.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.97.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/

Scope is the synthetic option, ordinary unprefixed kartari laṭ with
regular śap supplied, all nine cells. The input is one analysed event,
a short-a nominal split at the final vowel after internal sup loss,
the indicated lexeme in its feeling sense, and one counted party,
possibly with a pronoun. Parallel results must concern the same event
type. No parsing, independent analytic phrase, competing voice grounds,
accent or external junction. Other lexical and personal combinations
are predictions under these assumptions.
-/

namespace Panini.Whole.ChangeVerb

open Batch Certified Grammar Derivation
open B008 (Phone oral)
open B018 (Pada)

inductive Tie where
  | perceives | bears | causes
  deriving DecidableEq

/-- Links are indexed by participant, relation and object. -/
structure Input where
  body : String
  scene : B015.Scene
  party : Personal.Party
  target : Nat
  links : List (Nat × Tie × Nat)
  rank : Nat → Relations.Scale
  results : List (Nat × Nat) := []
  parallels : List Relations.Reference := []
  pronoun : Option B018.Associate := none

def word (i : Input) := i.body ++ "a"

def Listed (w : String) :=
  w = "sukha" ∨ w = "duḥkha" ∨ w = "tṛpta" ∨ w = "gahana" ∨ w = "kṛcchra" ∨
  w = "asra" ∨ w = "alīka" ∨ w = "pratīpa" ∨ w = "karuṇa" ∨ w = "kṛpaṇa" ∨ w = "soḍha"

def Experienced (i : Input) :=
  Listed (word i) ∧ (i.party.id,.perceives,i.target) ∈ i.links ∧
    (i.party.id,.bears,i.target) ∈ i.links

inductive Route where
  | intended | incidental
  deriving DecidableEq

def Ground (i : Input) : Route → Prop
  | .intended => 0 < i.rank i.party.id i.target ∧
      ∀ y ∈ i.scene.participants, i.rank i.party.id y ≤ i.rank i.party.id i.target
  | .incidental => i.rank i.party.id i.target = 0 ∧
      ObjectsFromEvents.Mimics i.target i.results i.parallels

def Object (i : Input) :=
  i.target ∈ i.scene.participants ∧ Relations.Principal i.scene i.party.id ∧
    (Ground i .intended ∨ Ground i .incidental)

def event (i : Input) : ObjectsFromEvents.Action :=
  {scene := i.scene, target := i.target,
   grounds := .effects .other i.party.id i.rank i.results i.parallels}

theorem object_iff (i : Input) :
    ObjectsFromEvents.offered (event i) = true ↔ Object i :=
  ObjectsFromEvents.offered_iff _

def route (i : Input) : Route :=
  if i.rank i.party.id i.target == 0 then .incidental else .intended

theorem route_iff (i : Input) (h : Object i) (r : Route) :
    route i = r ↔ Ground i r := by
  rcases h.2.2 with h | h
  · have nz := Nat.ne_of_gt h.1
    cases r with
    | intended => exact iff_of_true (by simp [route,nz]) h
    | incidental => simp [route,nz,Ground]
  · cases r <;> simp [route,h.1,h.2,Ground]

def reading (i : Input) (holder : Nat) : RootFormation.Scene :=
  {word := word i, subject := i.party.id, owner := holder,
   role := if ObjectsFromEvents.offered (event i) then .object else .other,
   action := if i.links.contains (i.party.id,.perceives,i.target) then .experience else .other}

def offers (i : Input) (s : RootFormation.Step) :=
  i.links.any fun link =>
    link.2 == (.bears,i.target) &&
    RootFormation.run RootFormation.experience ⟨reading i link.1,s⟩

-- connects: Panini.Whole.ObjectsFromEvents | Panini.Certified.RootFormation | offers_iff | Objecthood and the actual bearer are checked for one perception, including the unwanted-object route.
theorem offers_iff (i : Input) (s : RootFormation.Step) :
    offers i s = true ↔ Object i ∧ Experienced i ∧ RootFormation.OptionOf (word i) .kyan s := by
  have role (o) : (reading i o).role = .object ↔ Object i := by
    simp [reading,object_iff]
  have action (o) : (reading i o).action = .experience ↔
      (i.party.id,.perceives,i.target) ∈ i.links := by
    simp [reading]
  simp only [offers,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    RootFormation.exactFeeling.iff_spec,RootFormation.experienceSpec,role,action]
  constructor
  · rintro ⟨⟨n,t⟩,m,e,obj,l,p,b,a⟩
    change t = _ at e
    change i.party.id = n at b
    subst t n
    exact ⟨obj,⟨l,p,m⟩,a⟩
  · rintro ⟨obj,⟨l,p,b⟩,a⟩
    exact ⟨_,b,rfl,obj,l,p,rfl,a⟩

def formed (i : Input) (s : RootFormation.Step) :=
  let w := IntenseBase.attach s
  offers i s && RootFormation.run RootFormation.giveStatus ⟨w,.dhatu w⟩

/-- Even a licensed analytic option cannot carry the dhātu designation. -/
theorem formed_iff (i : Input) (s : RootFormation.Step) :
    formed i s = true ↔ Object i ∧ Experienced i ∧ s = .add (word i) .kyan := by
  simp only [formed,Bool.and_eq_true,offers_iff,RootFormation.exactRoot.iff_spec,
    RootFormation.stateSpec,RootFormation.OptionOf,and_true]
  constructor
  · rintro ⟨⟨obj,e,h|rfl⟩,d⟩
    · exact ⟨obj,e,h⟩
    · have no := (RootFormation.final_iff _).mpr d
      contradiction
  · rintro ⟨obj,e,rfl⟩
    exact ⟨⟨obj,e,.inl rfl⟩,[],.kyan,rfl⟩

/-! The two readings of the same marker log. -/

def taught : List Phone :=
  [.c (.stop .velar .voiceless),.c .y,oral .a,.c (.stop .velar .nasal)]

def history := Markers.parse (.affix false false) taught

def ask (l : Markers.Log) : ItMarkers.RootSelection :=
  ⟨l.map Markers.Event.piece,⟨.series,.atmanepada⟩⟩

theorem marker :
    Markers.source history = taught ∧
    ItMarkers.inherent (ask history) = true ∧
    ItMarkers.deletionSpec ⟨(ask history).markers.map ItMarkers.block,
      Markers.audible history⟩ ∧
    Markers.audible history = [.c .y,oral .a] := by
  have h : ItMarkers.inherent (ask history) = true :=
    (ItMarkers.exactInherent.iff_spec _).mpr
      ⟨.inl (by decide),.inl ⟨rfl,rfl⟩⟩
  exact ⟨(Markers.accounting _ _).1,h,
    (ItMarkers.exactDeletion.iff_spec _).mp (ItMarkers.inherentErasure _ h),rfl⟩

/-- Project only the marker and body alphabet of kyaṅ. The left
context of the final vowel is preserved verbatim in 'front'. -/
def terminal (l : Markers.Log) : RootDoubling.Terminal :=
  let marks := (Markers.deleted l).filterMap fun
    | .c (.stop .velar .voiceless) => some Sound.k
    | .c (.stop .velar .nasal) => some Sound.«ṅ»
    | _ => none
  let body := (Markers.audible l).filterMap fun
    | .c .y => some (B126.Phone.p .y)
    | .v .a _ _ => some (B126.Phone.p .a)
    | _ => none
  ⟨[.p .a],⟨.other,marks,body⟩,false,Markers.spell (Markers.source l),[.aa]⟩

-- connects: Panini.Derivation.Markers | Panini.Certified.RootDoubling | lengthens | The audible y and a deleted k or ṅ jointly license the nominal vowel change.
theorem lengthens : RootDoubling.yLength (terminal history) = true := by
  apply (RootDoubling.exactY.iff_spec _).mpr
  refine ⟨?_,by decide,rfl,.inl (by decide),[],.p .a,.aa,rfl,.inr (.inl ⟨rfl,rfl⟩),rfl⟩
  simp [terminal,marker.2.2.2]

def readA : Option Phone → Sandhi.Letter
  | some (.v .a _ _) => Sandhi.basic .a
  | _ => .accessory

def seam (l : Markers.Log) : Sandhi.Context :=
  {w := ⟨readA (Markers.audible l).getLast?,
    readA (Markers.audible Nitya.theme).head?,true,[Sandhi.basic .a]⟩}

def longer (l : Markers.Log) : Sandhi.Window :=
  {(seam l).w with out := [Sandhi.aa]}

def contact (l : Markers.Log) : Option String :=
  if Sandhi.internal (seam l) then some "a"
  else if Sandhi.homogeneous (longer l) then some "ā"
  else none

theorem priority :
    Sandhi.homogeneous (longer history) = true ∧
    Sandhi.internal (seam history) = true ∧ contact history = some "a" := by
  have long : Sandhi.homogeneous (longer history) = true :=
    (Sandhi.exactHomogeneous.iff_spec _).mpr
      ⟨rfl,Sandhi.aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩
  have short : Sandhi.internal (seam history) = true :=
    (Sandhi.exactInternal.iff_spec _).mpr ⟨rfl,rfl,rfl,.inl rfl,rfl⟩
  exact ⟨long,short,by rw [contact,if_pos short]⟩

def front (b : String) (l : Markers.Log) :=
  (b ++ if RootDoubling.yLength (terminal l) then "ā" else "a") ++
    Markers.spell (Markers.audible l).dropLast

theorem front_eq (b : String) : front b history = b ++ "āy" := by
  rw [front,if_pos lengthens,marker.2.2.2,String.append_assoc]
  rfl

def residue (l : Markers.Log) : RemainingVoices.Residual :=
  ⟨{occurrence := 0, facts := [],
    grounds := if ItMarkers.inherent (ask l) then [⟨0,12,.atmane,[]⟩] else []},
    {member := .ting 0}⟩

def voice (l : Markers.Log) : Pada :=
  if RemainingVoices.defaultRun (residue l) then .parasmai else .atmane

-- connects: Panini.Certified.ItMarkers | Panini.Certified.RemainingVoices | blocked | Removing ṅ from the audible string leaves a live ground for the middle, blocking parasmaipada.
theorem blocked : voice history = .atmane := by
  have h : ¬RemainingVoices.defaultRun (residue history) = true := by
    rw [RemainingVoices.exactResidual.iff_spec]
    intro k
    have live : RemainingVoices.valid (residue history).analysis ⟨0,12,.atmane,[]⟩ := by
      simp [RemainingVoices.valid,residue,marker.2.1]
    obtain ⟨_,m,_⟩ := k.1 _ live
    exact List.not_mem_nil m
  exact if_neg h

/-- Diagnostic loss of history. Reusing just the audible portion as a
record would give the wrong voice and leave the nominal vowel short. -/
theorem lost_evidence :
    let bare := (Markers.audible history).map Markers.Event.plain
    Markers.audible bare = Markers.audible history ∧ voice bare = .parasmai ∧
      RootDoubling.yLength (terminal bare) = false := by
  exact ⟨rfl,rfl,rfl⟩

/-! A successful first pass supplies the material to the left of
the thematic short a and its series. The second consumes precisely
that vowel in the ending operation. -/

structure Seed where
  left : String
  series : Pada
  actor : Personal.Party
  associate : Option B018.Associate

def Valid (i : Input) := Object i ∧ Experienced i ∧ i.party.count ≠ 0

def ready (i : Input) :=
  formed i (.add (word i) .kyan) && contact history == some "a" && i.party.count != 0

theorem ready_iff (i : Input) : ready i = true ↔ Valid i := by
  simp [ready,formed_iff,priority.2.2,Valid,and_assoc]

def prepare (i : Input) : List (Route × Seed) :=
  if ready i then [(route i,⟨front i.body history,voice history,i.party,i.pronoun⟩)] else []

def basis (i : Input) : Seed := ⟨i.body ++ "āy",.atmane,i.party,i.pronoun⟩

def Prepared (i : Input) (r : Route) (f : Seed) :=
  Valid i ∧ Ground i r ∧ f = basis i

-- connects: Panini.Certified.RootFormation | Panini.Certified.RootDoubling | prepare_iff | The particular perception licenses the full kyaṅ complex and changes the nominal vowel before the newly audible y.
-- connects: Panini.Certified.Sandhi | Panini.Certified.RemainingVoices | prepare_iff | The internal a contact and the retained middle ground supply a short thematic seed in just one series.
theorem prepare_iff (i : Input) (r : Route) (f : Seed) :
    (r,f) ∈ prepare i ↔ Prepared i r f := by
  unfold prepare
  split
  · rename_i h
    have v := (ready_iff i).mp h
    simp only [List.mem_singleton,Prod.mk.injEq,front_eq,blocked,Prepared,v,true_and,
      ← route_iff i v.1,basis]
    exact and_congr eq_comm Iff.rfl
  · rename_i h
    simp [Prepared,mt (ready_iff i).mpr h]

def selection : Pass Input Route Seed where
  accepts := Valid
  allows := Prepared
  run := prepare
  checked := prepare_iff
  progress i := by
    constructor
    · intro h
      exact ⟨route i,basis i,h,(route_iff i h.1 _).mp rfl,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

def cell (t : PrefixVoice.Trace) : Personal.Agreement :=
  ⟨t.marked.person,t.marked.number⟩

def spell (f : Seed) (a : Personal.Agreement) : PrefixVoice.Trace × String :=
  let material := Personal.realize .lat a f.series
  (⟨f.series,Agreement.make f.series a.person a.number,material.ending⟩,
    f.left ++ VerbalStem.boundary material)

def finish (f : Seed) :=
  (Personal.controller f.actor f.associate).toList.map (spell f)

def Finite (f : Seed) (t : PrefixVoice.Trace) (w : String) :=
  t.series = f.series ∧ Agreement.CertifiedChoice f.actor f.associate f.series t.marked ∧
    PrefixVoice.Intermediate (cell t) f.series t.beforeContact ∧
    w = f.left ++ VerbalStem.expected .lat (cell t) f.series

-- connects: Panini.Whole.Agreement | Panini.Whole.PrefixVoice | finish_iff | A counted subject determines the actual tiṅ occurrence and hence whether the whole thās replacement applies.
theorem finish_iff (f : Seed) (t : PrefixVoice.Trace) (w : String) :
    (t,w) ∈ finish f ↔ Finite f t w := by
  simp only [finish,List.mem_map,Option.mem_toList,Finite,Agreement.controls,
    PrefixVoice.intermediate_iff]
  constructor
  · rintro ⟨⟨p,n⟩,ok,h⟩
    cases h
    exact ⟨rfl,⟨ok,rfl⟩,rfl,
      congrArg (f.left ++ ·) (VerbalStem.boundary_grid .lat ⟨p,n⟩ f.series).2.2⟩
  · rcases t with ⟨p,m,s⟩
    rintro ⟨e,⟨ok,h⟩,mid,last⟩
    change p = f.series at e
    subst p
    let a : Personal.Agreement := ⟨m.person,m.number⟩
    have raw : Agreement.make f.series a.person a.number = m := h.symm
    change s = (Personal.realize .lat a f.series).ending at mid
    change w = f.left ++ VerbalStem.expected .lat a f.series at last
    refine ⟨a,ok,?_⟩
    simp only [spell,raw,mid,last,(VerbalStem.boundary_grid .lat a f.series).2.2]

def inflect : Pass Seed PrefixVoice.Trace String where
  accepts f := f.actor.count ≠ 0
  allows := Finite
  run := finish
  checked := finish_iff
  progress f := by
    simp only [← finish_iff,finish,Ne,← Personal.controller_missing f.actor f.associate]
    cases Personal.controller f.actor f.associate with
    | none => simp
    | some a =>
      exact iff_of_true (by simp) ⟨(spell f a).1,(spell f a).2,by simp⟩

theorem safe : selection.Feeds inflect := by
  rintro i _ f ⟨v,_,rfl⟩
  exact v.2.2

def grammar := selection.chain inflect safe

-- connects: Panini.Whole.ObjectsFromEvents | Panini.Whole.Agreement | trace_iff | The principal from the object test remains the controller of the very ending appended to the changed noun.
theorem trace_iff (i : Input) (r : Route) (f : Seed) (t : PrefixVoice.Trace) (w : String) :
    ((r,f,t),w) ∈ grammar.run i ↔ Prepared i r f ∧ Finite f t w :=
  grammar.checked _ _ _

theorem continues {i : Input} {r : Route} {f : Seed} (h : (r,f) ∈ prepare i) :
    ∃ t w, ((r,f,t),w) ∈ grammar.run i :=
  selection.continues inflect safe h

theorem progress (i : Input) : Valid i ↔ ∃ r f t w, ((r,f,t),w) ∈ grammar.run i := by
  rw [show Valid i = grammar.accepts i from rfl,grammar.progress]
  simp only [← grammar.checked,Prod.exists]

theorem surfaces (i : Input) (h : Valid i) :
    grammar.outputs i = inflect.outputs (basis i) := by
  rw [grammar,Pass.outputs_chain]
  change ((prepare i).map Prod.snd).flatMap inflect.outputs = _
  simp [prepare,(ready_iff i).mpr h,front_eq,blocked,basis]

def Reading (i : Input) (a : Personal.Agreement) :=
  a.person = B018.agree i.party.id i.pronoun ∧ Personal.CountFits i.party.count a.number

/-- The output law mentions only event evidence, reference and count,
and the independent thematic triplets. It requires no successful
intermediate analysis as input. -/
def Surface (i : Input) (w : String) :=
  Valid i ∧ ∃ a, Reading i a ∧ w = (i.body ++ "āy") ++ VerbalStem.expected .lat a .atmane

-- connects: Panini.Certified.RootFormation | Panini.Derivation.VerbalStem | words_iff | Extend a licensed self-experience to every thematic agreement cell, including the dual contacts and the whole second singular replacement.
theorem words_iff (i : Input) (w : String) :
    w ∈ grammar.outputs i ↔ Surface i w := by
  by_cases h : Valid i
  · rw [surfaces i h,Surface,and_iff_right h]
    change w ∈ (finish (basis i)).map Prod.snd ↔ _
    simp only [finish,List.map_map,List.mem_map,Function.comp_apply,Option.mem_toList]
    constructor
    · rintro ⟨⟨p,n⟩,c,rfl⟩
      exact ⟨⟨p,n⟩,(Personal.controller_iff _ _ _ _).mp c,
        congrArg ((i.body ++ "āy") ++ ·) (VerbalStem.boundary_grid .lat ⟨p,n⟩ .atmane).2.2⟩
    · rintro ⟨⟨p,n⟩,r,rfl⟩
      exact ⟨⟨p,n⟩,(Personal.controller_iff _ _ _ _).mpr r,
        congrArg ((i.body ++ "āy") ++ ·) (VerbalStem.boundary_grid .lat ⟨p,n⟩ .atmane).2.2⟩
  · rw [Pass.realizes]
    constructor
    · rintro ⟨⟨r,f,t⟩,a,_⟩
      exact (h a.1).elim
    · exact fun z => (h z.1).elim

/-- Two distinct object histories can be neutralized in all nine cells. -/
theorem converge (i j : Input) (hi : Valid i) (hj : Valid j)
    (b : i.body = j.body) (p : i.party = j.party) (a : i.pronoun = j.pronoun) :
    grammar.outputs i = grammar.outputs j := by
  rw [surfaces i hi,surfaces j hj]
  simp [basis,b,p,a]

/-- Only scans of finite evidence and a fixed number of passes.
Duplicate bearer links produce no duplicate finite branches. -/
theorem bound (i : Input) : (grammar.run i).length ≤ 1 := by
  change ((prepare i).flatMap fun z =>
    (finish z.2).map fun u => ((z.1,z.2,u.1),u.2)).length ≤ 1
  unfold prepare
  split
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map,finish]
    cases Personal.controller i.party i.pronoun <;> simp
  · simp

def joy : Input :=
  {body := "sukh",scene := ⟨[1,2,3],[(1,2)],[],[]⟩,party := ⟨1,1⟩,target := 2,
   links := [(1,.perceives,2),(1,.bears,2)],
   rank := fun _ t => if t = 2 then 2 else 1}

def incidental : Input :=
  {joy with rank := fun _ _ => 0,results := [(2,4)],parallels := [⟨[7],fun _ => 1,[(7,4)]⟩]}

def attendant : Input :=
  {joy with links := [(1,.causes,2),(1,.perceives,2),(3,.bears,2),(1,.bears,3)]}

theorem attested :
    grammar.outputs joy = ["sukhāyate"] ∧
    grammar.outputs {incidental with body := "duḥkh"} = ["duḥkhāyate"] ∧
    grammar.outputs attendant = [] := by
  exact ⟨rfl,rfl,rfl⟩

theorem merger :
    (grammar.run joy).map (fun z => z.1.1) = [.intended] ∧
    (grammar.run incidental).map (fun z => z.1.1) = [.incidental] ∧
    grammar.outputs joy = grammar.outputs incidental := by
  exact ⟨rfl,rfl,rfl⟩

theorem predictions :
    grammar.outputs {joy with pronoun := some ⟨.yusmad,1,.understood⟩} = ["sukhāyase"] ∧
    grammar.outputs {joy with party := ⟨1,2⟩} = ["sukhāyete"] ∧
    grammar.outputs {joy with
      body := "tṛpt",party := ⟨1,3⟩,pronoun := some ⟨.asmad,1,.spoken⟩} = ["tṛptāyāmahe"] ∧
    grammar.outputs {joy with pronoun := some ⟨.yusmad,3,.spoken⟩} = ["sukhāyate"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {incidental with results := [(2,5)]} = [] ∧
    grammar.outputs {joy with rank := fun _ y => y} = [] ∧
    grammar.outputs {joy with links := [(1,.bears,2),(1,.perceives,3)]} = [] ∧
    grammar.outputs {joy with party := ⟨1,0⟩} = [] ∧
    grammar.outputs {joy with body := "harṣ"} = [] ∧
    formed joy .analytic = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.ChangeVerb
