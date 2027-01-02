import Panini.Whole.TripContinuous
import Panini.Whole.FordJoined

/-!
# One possessor in a journey and a sighting

The two inputs are continuous spellings. TripContinuous recovers an
ī-final subject even before a doubled p. FordContact may recover the
same subject from a glide, a doubled t and glide, or a short i in
hiatus. Require one Gomati claim with the same lexical base, bearer,
observation list and case analysis in both derivations. The bearer and
the number of eating or drinking episodes are unknown.

We use the positive matup readings of Whole.GomatiMarks and GomatiWord,
the action and copying conventions of Whole.TripContinuous, and the
name contrast of Whole.FordJoined. In particular the school parameter
governs the trip contacts. The sighting uses FordContact's union of
recitations and the short-a object restriction. The name policy concerns
3.3.120 for the object alone.

The observation list, name analyses, sighting calendar, object party
and register are supplied. No ordering between the two sentences'
events is inferred. The trip replay chooses a schedule of its own.
We show that the choice of bearer can be made without changing any of
the trip times, including those in a repeated block. We use a singular
third-person agent without an associated pronoun for that reconstruction.
This is an inverse problem in the two controlled grammars.
-/

namespace Panini.Whole.TripFord
open Batch Certified Grammar
open Gomati (Item)
open Bhuj (Block Episode Main)

structure Input where
  trip : String
  sight : String
  school : B200.Doubling
  vedic : Bool := false
  records : List (String × Nat × Possess.Sense)
  source : B106.Vibhakti := .nom
  target : B106.Vibhakti := .gen
  names : List ToolRivals.Input
  event : Nat
  calendar : Tense.Calendar
  patient : Personal.Party

def claim (q : Input) (i : Item) (u : Nat) : Gomati.Claim :=
  ⟨i,u,q.records,q.source,q.target⟩

def seeing (q : Input) (a : Gomati.Claim) : FordSight.Event :=
  ⟨q.event,q.calendar,a,⟨a.bearer,1⟩,q.patient⟩

/-- The two relations share the actual claim carried by the trip.
The sighting time is independent of the episode count. -/
def Joint (q : Input) (b : Bool) (i : Item) (u n : Nat) (x : Trip.Request) :=
  TripContinuous.Witness q.school q.trip q.vedic n x ∧
  x.lead.owner = claim q i u ∧
  FordJoined.Reading b q.names (seeing q x.lead.owner) q.sight

/-! ## Reassigning an entire history -/

def move (u : Nat) (e : Episode) : Episode := {e with who := u}

def block (u : Nat) (k : Block) : Block :=
  {k with head := move u k.head,tail := k.tail.map (move u)}

def motion (u : Nat) (m : Main) : Main :=
  {m with party := ⟨u,1⟩,associate := none}

def assign (a : Gomati.Claim) (x : Trip.Request) : Trip.Request :=
  let first := {x.lead.first with agent := a.bearer, mainAgent := a.bearer}
  let owner := {x.lead with owner := a, first, last := motion a.bearer x.lead.last}
  ⟨owner,x.blocks.map (block a.bearer)⟩

theorem going (u : Nat) (m : Main) (h : Bhuj.Going m) :
    Bhuj.Going (motion u m) := by
  obtain ⟨l,t,f,r,_⟩ := h
  refine ⟨l,t,f,r,(Agreement.controls ..).mpr ?_⟩
  exact ⟨rfl,rfl⟩

theorem carrier (a : Gomati.Claim) (x : Trip.Request) (p : Gomati.Holds a)
    (h : Carrier.Eligible x.lead) : Carrier.Eligible (assign a x).lead := by
  obtain ⟨_,d,_,root,name,_,t,g,v⟩ := h
  obtain ⟨o,k,l,w⟩ := (GatiLyap.domain_iff _).mp g
  exact ⟨p,d,rfl,root,name,rfl,t,
    (GatiLyap.domain_iff _).mpr ⟨o,k,⟨rfl,l.2⟩,w⟩,going _ _ v⟩

theorem linked (u : Nat) (e : Episode) (xs : List Episode) (h : Bhuj.Linked e xs) :
    Bhuj.Linked (move u e) (xs.map (move u)) := by
  induction xs generalizing e with
  | nil => trivial
  | cons f xs ih => exact ⟨h.1,ih f h.2⟩

theorem episodes (u : Nat) (k : Block) :
    Bhuj.events (block u k) = (Bhuj.events k).map (move u) := rfl

theorem eligible (u : Nat) (m : Main) (k : Block) (h : Bhuj.Eligible m k) :
    Bhuj.Eligible (motion u m) (block u k) := by
  obtain ⟨a,⟨l,g⟩,⟨t,f⟩,v,c,y⟩ := h
  refine ⟨a,⟨linked _ _ _ l,?_⟩,⟨t,?_⟩,?_,c,y⟩
  · rw [episodes]
    intro e r
    obtain ⟨z,j,rfl⟩ := List.mem_map.mp r
    exact ⟨(g z j).1,rfl,(g z j).2.2⟩
  · intro p e r
    have s : Bhuj.Frequent k := by
      simpa only [Bhuj.Frequent,episodes,List.length_map] using p
    rw [episodes] at r
    obtain ⟨z,j,rfl⟩ := List.mem_map.mp r
    exact f s z j
  · intro e r
    rw [episodes] at r
    obtain ⟨z,j,rfl⟩ := List.mem_map.mp r
    exact ⟨rfl,(v z j).2⟩

theorem accepts (u : Nat) (m : Main) (ks : List Block) (h : Bhuj.Accepts m ks) :
    Bhuj.Accepts (motion u m) (ks.map (block u)) := by
  refine ⟨going u m h.1,?_⟩
  intro k r
  obtain ⟨z,j,rfl⟩ := List.mem_map.mp r
  exact eligible u m z (h.2 z j)

theorem projected (u : Nat) (ks : List Block) :
    (ks.map (block u)).map Group.part = ks.map Group.part := by
  simp [List.map_map,Function.comp_def,Group.part,block,move]

def timeline (x : Trip.Request) :=
  (x.lead.first.phase,x.lead.first.mainPhase,x.lead.last.whenHere,x.lead.last.now,
    x.blocks.map fun k => (Bhuj.events k).map fun e => (e.act,e.first,e.last))

theorem preserved (a : Gomati.Claim) (x : Trip.Request) :
    timeline (assign a x) = timeline x := by
  simp [timeline,assign,motion,List.map_map,Function.comp_def,episodes,move]

/-- The clipped outline preserves the suffix choices, while the
unclipped list preserves the exact number of events. -/
theorem transfer {q : Input} {x : Trip.Request} {n : Nat} (a : Gomati.Claim)
    (h : TripContinuous.Witness q.school q.trip q.vedic n x)
    (g : Gomati.Holds a) (e : x.lead.owner.item = a.item) :
    TripContinuous.Witness q.school q.trip q.vedic n (assign a x) := by
  obtain ⟨v,p,t⟩ := h
  rw [Pass.realizes] at p
  change ∃ z, TripContinuous.Derives q.school x z q.trip at p
  obtain ⟨z,k,f,s,d,j,w⟩ := p
  have old := Bhuj.safe ((Bhuj.normal ..).mp d).1
  have fresh := accepts a.bearer _ _ old
  have same : Loose.outline x.blocks = Loose.outline (assign a x).blocks := by
    simp only [Loose.outline,assign,projected]
  refine ⟨v,?_,?_⟩
  · rw [Pass.realizes]
    rw [e] at j w
    exact ⟨z,carrier a x g k,f,s,Loose.transfer same fresh d,j,w⟩
  · change (Group.heard (x.blocks.map (block a.bearer))).length = n
    rw [Group.forget fresh,projected,← Group.forget old,t]

/-! ## The first text determines a lexical item, even when the
unobserved number of episodes is not determined. -/

def item (q : Input) := (TripContinuous.splitText q.trip).1
def counts (q : Input) := TripContinuous.range q.school q.trip q.vedic

theorem identity {q : Input} {x : Trip.Request} {n : Nat}
    (h : TripContinuous.Witness q.school q.trip q.vedic n x) :
    item q = x.lead.owner.item := by
  obtain ⟨_,p,_⟩ := h
  rw [Pass.realizes] at p
  change ∃ z, TripContinuous.Derives q.school x z q.trip at p
  obtain ⟨_,_,_,_,_,j,w⟩ := p
  rw [item,w,TripContinuous.parts j]

/-- Realizability under any proposed bearer reduces to one range and
the lexical identity, provided there is evidence for that bearer. -/
theorem realize (q : Input) (b : Bool) (i : Item) (u n : Nat) :
    (∃ x, Joint q b i u n x) ↔
      item q = i ∧ (counts q).contains n = true ∧
        FordJoined.Reading b q.names (seeing q (claim q i u)) q.sight := by
  constructor
  · rintro ⟨x,h,e,f⟩
    rw [e] at f
    have l := identity (q := q) h
    rw [e] at l
    exact ⟨l,(TripContinuous.counts ..).mpr ⟨x,h⟩,f⟩
  · rintro ⟨eq,t,f⟩
    obtain ⟨x,h⟩ := (TripContinuous.counts ..).mp t
    have g : Gomati.Holds (claim q i u) := f.1.2.2.2.2.1
    have k := (identity (q := q) h).symm.trans eq
    exact ⟨assign (claim q i u) x,transfer (q := q) _ h g k,rfl,f⟩

/-! ## Reading both observations

One scan of the sighting recovers an item and the object base.
The base receives its final a for comparison with the candidate names.
Only the first sentence contributes the count range. -/

def naming (q : Input) (b : Bool) (i : Item) : Bool :=
  (FordContact.read q.sight).any fun z =>
    z.1 == i && (FordScene.stems b q.names).contains (z.2 ++ "a")

theorem naming_iff (q : Input) (b : Bool) (i : Item) :
    naming q b i = true ↔ ∃ p, FordContact.read q.sight = some (i,p) ∧
      p ++ "a" ∈ FordScene.stems b q.names := by
  cases e : FordContact.read q.sight with
  | none => simp [naming,e]
  | some z =>
    obtain ⟨j,p⟩ := z
    simp [naming,e,and_assoc]

def current (q : Input) :=
  q.patient.count == 1 && Tense.ongoing {time := q.calendar,result := .give .lat}

theorem current_iff (q : Input) :
    current q = true ↔ q.patient.count = 1 ∧ Tense.Present q.calendar := by
  simp [current,Tense.exactPresent.iff_spec,Tense.OngoingLaw]

/-- Two individuals may both be described by gomatī. Keep both when
the evidence supports both, but never identify the agent with the object. -/
def bearers (q : Input) (i : Item) : List Nat :=
  (Unknown.unique (q.records.map fun r => r.2.1)).filter fun u =>
    u != q.patient.id && !(Gomati.words (claim q i u)).isEmpty

theorem bearers_iff (q : Input) (i : Item) (u : Nat) :
    u ∈ bearers q i ↔ u ≠ q.patient.id ∧ Gomati.Holds (claim q i u) := by
  simp only [bearers,List.mem_filter,Unknown.mem_unique,List.mem_map,
    Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    (Gomati.erasure _).2]
  refine and_iff_right_of_imp ?_
  intro h
  exact ⟨(i.text,u,.ordinary),h.2.2.2,rfl⟩

theorem seen (q : Input) (b : Bool) (i : Item) (u : Nat) :
    FordJoined.Reading b q.names (seeing q (claim q i u)) q.sight ↔
      current q = true ∧ naming q b i = true ∧ u ∈ bearers q i := by
  rw [← FordJoined.exact,FordJoined.recovered,current_iff,naming_iff,bearers_iff]
  unfold FordJoined.Recover FordSight.Good
  simp only [seeing,claim,true_and]
  exact ⟨fun ⟨⟨d,k,h,t⟩,l⟩ => ⟨⟨k,t⟩,l,d,h⟩,
    fun ⟨⟨k,t⟩,l,d,h⟩ => ⟨⟨d,k,h,t⟩,l⟩⟩

structure Report where
  lexical : Item
  agent : Nat
  episodes : Loose.Range
  deriving DecidableEq

def read (q : Input) (b : Bool) : List Report :=
  let i := item q
  let r := counts q
  if current q && naming q b i && r != .empty then
    (bearers q i).map fun u => ⟨i,u,r⟩
  else []

theorem reports (q : Input) (b : Bool) (i : Item) (u : Nat) (r : Loose.Range) :
    ⟨i,u,r⟩ ∈ read q b ↔ item q = i ∧ counts q = r ∧ r ≠ .empty ∧
      FordJoined.Reading b q.names (seeing q (claim q i u)) q.sight := by
  simp only [read,List.mem_ite_nil_right,Bool.and_eq_true,bne_iff_ne,List.mem_map,
    Report.mk.injEq,seen]
  constructor
  · rintro ⟨⟨⟨t,a⟩,d⟩,z,h,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,d,t,a,h⟩
  · rintro ⟨rfl,rfl,d,t,a,h⟩
    exact ⟨⟨⟨t,a⟩,d⟩,u,h,rfl,rfl,rfl⟩

theorem distinct (q : Input) (b : Bool) : ((read q b).map Report.agent).Nodup := by
  simp only [read]
  split
  · simp only [List.map_map,Function.comp_def,List.map_id_fun']
    exact (Unknown.nodup _).filter _
  · simp

def supports (q : Input) (b : Bool) (i : Item) (u n : Nat) :=
  (read q b).any fun r => r.lexical == i && r.agent == u && r.episodes.contains n

-- connects: Panini.Whole.TripContinuous | Panini.Whole.FordJoined | complete | The item recovered at the trip contact must also license the sighting with the same evidence and a bearer distinct from the patient.
theorem complete (q : Input) (b : Bool) (i : Item) (u n : Nat) :
    supports q b i u n = true ↔ ∃ x, Joint q b i u n x := by
  rw [realize]
  simp only [supports,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨j,z,r⟩,h,⟨rfl,rfl⟩,a⟩
    obtain ⟨k,rfl,_,g⟩ := (reports ..).mp h
    exact ⟨k,a,g⟩
  · rintro ⟨h,a,g⟩
    have ne : counts q ≠ .empty := by
      intro e
      rw [e] at a
      contradiction
    exact ⟨⟨i,u,counts q⟩,(reports ..).mpr ⟨h,rfl,ne,g⟩,⟨rfl,rfl⟩,a⟩

/-- If the joined subjects disagree, no choice of names, bearer or
episode history can repair the mismatch. -/
theorem mismatch (q : Input) (b : Bool) {j : Item} {p : String}
    (h : FordContact.read q.sight = some (j,p)) (e : j ≠ item q) :
    read q b = [] := by
  simp [read,naming,h,e]

/-! ## Construct a pair only for the requested count and bearer -/

def replay (q : Input) (b : Bool) (u n : Nat) : Option (Trip.Request × FordSight.Event) :=
  if supports q b (item q) u n then
    (TripContinuous.replay q.school q.trip q.vedic n).map fun x =>
      let a := claim q (item q) u
      (assign a x,seeing q a)
  else none

-- connects: Panini.Whole.TripContinuous | Panini.Whole.LooseTransfer | sound | Reassign the reconstructed episodes to the possessor of the sighting while preserving the trip schedule and count.
theorem sound {q : Input} {b : Bool} {u n : Nat} {x : Trip.Request} {e : FordSight.Event}
    (h : replay q b u n = some (x,e)) :
    Joint q b (item q) u n x ∧ e = seeing q x.lead.owner ∧
    ∃ original, TripContinuous.replay q.school q.trip q.vedic n = some original ∧
      timeline x = timeline original := by
  rw [replay] at h
  split at h
  · rename_i p
    obtain ⟨y,a,k⟩ := Option.map_eq_some.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    obtain ⟨_,_,s⟩ := (realize ..).mp ((complete ..).mp p)
    have j := TripContinuous.sound a
    exact ⟨⟨transfer (q := q) _ j s.1.2.2.2.2.1 (identity (q := q) j).symm,
      rfl,s⟩,rfl,y,a,preserved ..⟩
  · contradiction

theorem replay_iff (q : Input) (b : Bool) (u n : Nat) :
    (replay q b u n).isSome = true ↔ ∃ i x, Joint q b i u n x := by
  constructor
  · intro h
    obtain ⟨⟨x,e⟩,k⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,x,(sound k).1⟩
  · rintro ⟨i,x,j⟩
    have a := (realize ..).mp ⟨x,j⟩
    have p := (complete ..).mpr ⟨x,j⟩
    have v := (TripContinuous.complete q.school q.trip q.vedic n).mpr ⟨x,j.1⟩
    obtain ⟨y,k⟩ := Option.isSome_iff_exists.mp v
    rw [replay,a.1,if_pos p,k]
    rfl

/-- Every eating or drinking episode is attributed to the sighting
agent, even inside a run longer than the two audible copies. -/
theorem shared {q : Input} {b : Bool} {i : Item} {u n : Nat} {x : Trip.Request}
    (h : Joint q b i u n x) :
    x.lead.first.agent = u ∧ x.lead.last.party.id = u ∧
    (seeing q x.lead.owner).agent.id = u ∧ q.patient.id ≠ u ∧
    Tense.Present q.calendar ∧
    ∀ k ∈ x.blocks, ∀ f ∈ Bhuj.events k,
      f.who = u ∧ f.last < x.lead.last.whenHere.start := by
  obtain ⟨⟨_,p,_⟩,c,g⟩ := h
  rw [Pass.realizes] at p
  change ∃ z, TripContinuous.Derives q.school x z q.trip at p
  obtain ⟨_,l,_,_,a,_⟩ := p
  have e : x.lead.owner.bearer = u := by rw [c]; rfl
  have t := l.2.2.1.symm.trans e
  have j : x.lead.owner.bearer ≠ q.patient.id := g.1.1
  refine ⟨(Carrier.same _ l).1.trans e,t,e,(e ▸ j : u ≠ q.patient.id).symm,
    g.1.2.2.2.2.2,?_⟩
  intro k m f r
  obtain ⟨z,v⟩ := (Bhuj.safe ((Bhuj.normal ..).mp a).1).2 k m |>.2.2.2.1 f r
  exact ⟨z.trans t,v⟩

/-! ## What can the disputed naming provision add?

A change of naming policy can add every admissible trip count for this
bearer, or none of them. The conventional name conceals the difference.
A duplicate evidence record never adds a second bearer. -/

-- connects: Panini.Whole.FordJoined | Panini.Whole.TripContinuous | extra_iff | The naming difference is observable exactly for a common bearer at each supported action count, with the trip subject fixed by the first text.
theorem extra_iff (q : Input) (i : Item) (u n : Nat) :
    (supports q true i u n = true ∧ supports q false i u n = false) ↔
      item q = i ∧ (counts q).contains n = true ∧
      (FordSight.Good (seeing q (claim q i u)) ∧ FordScene.Visible q.names) ∧
      FordContact.Surface i q.sight := by
  rw [← Bool.not_eq_true,complete,complete,realize,realize]
  have step := FordJoined.extra_iff q.names (seeing q (claim q i u)) q.sight
  rw [FordJoined.exact,FordJoined.exact] at step
  constructor
  · rintro ⟨⟨l,k,h⟩,z⟩
    exact ⟨l,k,step.mp ⟨h,fun r => z ⟨l,k,r⟩⟩⟩
  · rintro ⟨l,k,g,s⟩
    obtain ⟨h,d⟩ := step.mpr ⟨g,s⟩
    exact ⟨⟨l,k,h⟩,fun t => d t.2.2⟩

/-! ## Controls

Use the repeated bhojam example of TripContinuous, two of the
FordContact junctions and the lexical contrasts of FordScene.
Bearer 7 of the original replay is the patient here, so the canonical
trip without reassignment cannot supply a common admissible actor. -/

private def crossing : Input :=
  {trip := "gomatīpprakṛtyabhojaṃbhojav̐vrajati",
   sight := "gomattyavatārampaśyati",school := .unrestricted,
   records := [("go",4,.ordinary),("go",4,.ordinary),("go",5,.ordinary),
     ("go",7,.ordinary),("vṛkṣa",4,.ordinary),("go",9,.affection)],
   names := [FordScene.river],event := 8,calendar := (PresentGrade.sample .see).time,
   patient := ⟨7,1⟩}

private def two : List Report := [⟨.cow,5,.fromN 2⟩,⟨.cow,4,.fromN 2⟩]

theorem observations :
    read crossing true = two ∧ read crossing false = [] ∧
    read {crossing with names := [FordScene.river,FordScene.conventional]} false = two ∧
    read {crossing with sight := "gomatiavatāraṃpaśyati"} true = two := by
  decide +kernel

theorem incompatible :
    read {crossing with sight := "vṛkṣavatiavastāraṃpaśyati",names := [FordScene.other]} true = [] ∧
    read {crossing with records := [("go",7,.ordinary),("go",4,.affection)]} true = [] ∧
    read {crossing with school := .sakalya} true = [] ∧
    read {crossing with target := .nom} true = [] ∧
    read {crossing with calendar := ⟨3,0,0,⟨4,none⟩,[]⟩} true = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def tree : Input :=
  {crossing with
   trip := "vṛkṣavatīprakṛtvāvrajati",
   sight := "vṛkṣavatiavastāraṃpaśyati",names := [FordScene.other],school := .teachers}

theorem register :
    read tree false = [] ∧
    read {tree with vedic := true} false = [⟨.tree,4,.single 0⟩] ∧
    read {tree with vedic := true,trip := "vṛkṣavatīprakṛtvāvvrajati"} false = [] := by
  exact ⟨rfl,rfl,rfl⟩

private def extract (p : Trip.Request × FordSight.Event) :=
  (p.1.lead.first.agent,p.2.agent.id,p.1.lead.last.whenHere.start,
    p.1.blocks.flatMap fun k => (Bhuj.events k).map Bhuj.Episode.who)

theorem histories :
    (replay crossing true 4 1).isSome = false ∧
    (replay crossing true 7 2).isSome = false ∧
    (replay crossing true 4 2).map extract = some (4,4,3,[4,4]) ∧
    (replay crossing true 5 5).map extract = some (5,5,6,[5,5,5,5,5]) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Panini.Whole.TripFord
