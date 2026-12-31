import Panini.Whole.BhujExamples
import Panini.Whole.TinSentence
import Panini.Certified.RootFormation

/-!
# From prior actions to the accent of vrajati

One unprefixed laṭ predicate, one or more earlier bhuj/pā blocks, and
a shared, analysed left context in utterance order. The clause may
await a continuation. No words of that continuation, vocatives, hidden
words, additional finite words, praise or special Vedic readings occur
in the accent frame. A pāda boundary at the target can be specified.

The same analysis of a particle yat supplies the yad upapada to every
modifier and its yoga to the finite predicate. Nominals are outside
that upapada relation. Their lexical constituents, including pronominal
yad, are supplied independently of their spelling. Other inputs include
the participial homonym yat, the remaining eight particles of 8.1.30,
and non-praising aho. The output gives the joined *action sequence* and
the finite vowel tier before recitation changes. It does not spell or
join the introductory context or derive the phonetics of svarita.

Kāśikā on 3.4.21–23, including the open yad ayam bhuktvā vrajati ...
and repeated eating and drinking before motion
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
Kāśikā on 8.1.17–18, 28, 30 (yoga and the participial homonym),
41, 54 and 66 (intervening words allowed, no yāthākāmya supplement)
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
Kāśikā on the pit exception 3.1.4
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/

We use the precise lexicon, voice assumptions, contact variants and
episode analysis of Whole.Bhuj. Constructed combinations test the
interface. They are not a claim of attestation or of free combination
in natural discourse.
-/

namespace Panini.Whole.YadAccent
open Batch Certified Derivation SentenceAccent
open B183 (Contour nighata)

/-! ## Intrinsic vowel tier of the actual finite form -/

/-- Here śap and tip leave only single-letter segments. -/
def affix (l : Markers.Log) : RootFormation.Accent :=
  ⟨(Markers.audible l).flatMap fun
      | .c c => (Markers.letter c).data.map B032.Sound.consonant
      | .v v _ _ => (Markers.vowel v).data.map B032.Sound.vowel,
    false,(Markers.deleted l).contains Nitya.pa⟩

def affixTones (l : Markers.Log) : Contour :=
  (RootFormation.lower (affix l)).flatten.filterMap fun
    | (_,some .anudatta) => some .anudatta
    | (_,some .udatta) => some .udatta
    | _ => none

def intrinsic : Contour :=
  ((Markers.audible Bhuj.goLog).filterMap fun
    | .v _ .udatta _ => some B183.Tone.udatta
    | .v _ .anudatta _ => some .anudatta
    | .v _ .svarita _ => some .svarita
    | _ => none) ++ affixTones Nitya.theme ++ affixTones Bhuj.ending.suffixLog

def target := Bhuj.motion ++ Markers.spell (Markers.audible Nitya.theme) ++ Bhuj.ending.text

theorem formation :
    Bhuj.Finite target ∧ target = "vrajati" ∧
    RootFormation.lowReading ⟨affix Nitya.theme,[(.vowel 'a',some .anudatta)]⟩ ∧
    RootFormation.lowReading ⟨affix Bhuj.ending.suffixLog,
      [(.consonant 't',none),(.vowel 'i',some .anudatta)]⟩ ∧
    intrinsic = [.udatta,.anudatta,.anudatta] ∧
    intrinsic.length = B132.nuclei target :=
  ⟨Bhuj.finite.2,rfl,(RootFormation.exactLow.iff_spec _).mp rfl,
    (RootFormation.exactLow.iff_spec _).mp rfl,rfl,rfl⟩

/-! ## The shared context and the upstream veto -/

inductive Particle where
  | yat | yadi | hanta | kuvit | net | cet | conditionalCa | kaccit | yatra
  deriving DecidableEq

def key : Particle → String
  | .yat => "yat"
  | .yadi => "yadi"
  | .hanta => "hanta"
  | .kuvit => "kuvit"
  | .net => "net"
  | .cet => "cet"
  | .conditionalCa => "caṇ"
  | .kaccit => "kaccit"
  | .yatra => "yatra"

inductive Token where
  | particle (p : Particle) (link : Link)
  | aho (link : Link)
  | nominal (citation : String) (members : List String)
  | participle
  deriving DecidableEq

def word : Token → Word
  | .particle p l => {key := key p,kind := .nipata,link := l}
  | .aho l => {key := "aho",kind := .nipata,link := l}
  | .nominal s ms => {key := s,kind := .sup,yadMember := ms.contains "yad"}
  | .participle => {key := "yat",kind := .sup,link := .direct}

def governed : Token → Option (String × Nonfinite.Scope)
  | .particle .yat _ => some ("yad",.other)
  | _ => none

structure Context where
  front : List Token := []
  awaiting : List Nat := []
  opening : Opening := .internal

structure Action where
  head : Bhuj.Episode
  tail : List Bhuj.Episode := []
  tones : Contour

def attach (x : Context) (a : Action) : Bhuj.Block :=
  {head := a.head,tail := a.tail,tones := a.tones,
   context := x.front.filterMap governed,awaiting := x.awaiting}

structure Input where
  main : Bhuj.Main
  context : Context
  first : Action
  more : List Action := []

def scene (i : Input) : Bhuj.Scene :=
  ⟨i.main, (i.first :: i.more).map (attach i.context)⟩

def Yat (x : Context) := ∃ l, Token.particle .yat l ∈ x.front

theorem upapada (x : Context) (a : Action) :
    (∃ t ∈ (attach x a).context, t.1 = "yad") ↔ Yat x := by
  constructor
  · rintro ⟨t,h,_⟩
    obtain ⟨u,m,k⟩ := List.mem_filterMap.mp h
    cases u with
    | particle p l => cases p <;> first | contradiction | exact ⟨l,m⟩
    | _ => contradiction
  · rintro ⟨l,h⟩
    exact ⟨_,List.mem_filterMap.mpr ⟨_,h,rfl⟩,rfl⟩

/-- The same dependency test vetoes both competing affixes. -/
theorem veto (x : Context) (m : Bhuj.Main) (a : Action) (s : Bhuj.Suffix) :
    Bhuj.blocked m (attach x a) s = true ↔
      Yat x ∧ x.awaiting = [] ∧ Bhuj.GoodPair m (attach x a) ∧
      Bhuj.Compatible (attach x a) s := by
  rw [Bhuj.refuses,upapada]
  rfl

def Admissible (i : Input) :=
  Bhuj.Going i.main ∧ (Yat i.context → i.context.awaiting ≠ []) ∧
  ∀ a ∈ i.first :: i.more,
    Bhuj.entry a.head.act ∈ Bhuj.row i.main.book a.head.act ∧
    Bhuj.Coherent (attach i.context a) ∧ Bhuj.ModeOK (attach i.context a) ∧
    Bhuj.Before i.main (attach i.context a)

theorem accepts (i : Input) :
    Bhuj.Accepts i.main (scene i).blocks ↔ Admissible i := by
  constructor
  · rintro ⟨m,h⟩
    have k (a : Action) (u : a ∈ i.first :: i.more) :=
      h (attach i.context a) (List.mem_map_of_mem u)
    refine ⟨m,fun y => (k i.first (.head _)).2.2.2.2.2 ((upapada ..).mpr y),?_⟩
    intro a ha
    obtain ⟨e,c,d,b,_⟩ := k a ha
    exact ⟨e,c,d,b⟩
  · rintro ⟨m,y,h⟩
    refine ⟨m,?_⟩
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    obtain ⟨e,c,d,t⟩ := h a ha
    refine ⟨e,c,d,t,?_,fun k => y ((upapada ..).mp k)⟩
    intro z hz
    obtain ⟨u,_,k⟩ := List.mem_filterMap.mp hz
    cases u with
    | particle p l =>
      cases p <;> try contradiction
      cases k
      decide
    | _ => contradiction

/-! ## Recover the effective preceding padas for every branch

Take the number of positions from the actual contact alternatives,
but carry the lexical word at each position, before its m changes.
The relation below independently asks for one or two copies according
to the event evidence.
-/

def segment (b : Bhuj.Block) (e : Bhuj.Next) (c : Bhuj.Choice) :=
  (Bhuj.sounded b e c).map fun _ => Bhuj.text b.head.act (Bhuj.suffix c)

def keys : List Bhuj.Block → List Bhuj.Choice → List String
  | b :: bs,c :: cs => segment b (Bhuj.next bs) c ++ keys bs cs
  | _,_ => []

def Copy (b : Bhuj.Block) (c : Bhuj.Choice) (part : List String) :=
  ∃ w, Bhuj.Realizes b.head.act (Bhuj.suffix c) w ∧
      ((Bhuj.Frequent b ∧ part = [w,w]) ∨ (¬ Bhuj.Frequent b ∧ part = [w]))

def History : List Bhuj.Block → List Bhuj.Choice → List String → Prop
  | [],[],ks => ks = []
  | b :: bs,c :: cs,ks =>
      ∃ part tail, Copy b c part ∧ History bs cs tail ∧ ks = part ++ tail
  | _,_,_ => False

theorem copied (b : Bhuj.Block) (e : Bhuj.Next) (c : Bhuj.Choice)
    (h : c ∈ Bhuj.menus (Bhuj.frequent b)) (part : List String) :
    Copy b c part ↔ part = segment b e c := by
  simp only [Copy,← Bhuj.forms_iff,(Bhuj.forms ..).1,Option.some.injEq,
    ← Bhuj.repeated_iff,exists_eq_left]
  cases c with
  | gerund => cases z : Bhuj.frequent b <;> simp [segment,Bhuj.sounded,Bhuj.say,z]
  | nasal u v =>
    have a : Bhuj.Frequent b := ((Bhuj.menu ..).mp h).resolve_left (by intro k; contradiction)
    simp [segment,Bhuj.sounded,Bhuj.say,(Bhuj.repeated_iff b).mpr a]

theorem history {m : Bhuj.Main} {bs : List Bhuj.Block} {cs : List Bhuj.Choice}
    (h : Bhuj.Authorized m bs cs) (ks : List String) :
    History bs cs ks ↔ ks = keys bs cs := by
  induction bs generalizing cs ks with
  | nil => cases cs <;> first | contradiction | rfl
  | cons b bs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [Bhuj.Authorized] at h
      simp only [History,copied b (Bhuj.next bs) c h.2.1,ih h.2.2,keys]
      exact ⟨by rintro ⟨_,_,rfl,rfl,p⟩; exact p,fun p => ⟨_,_,rfl,rfl,p⟩⟩

theorem before_target {i : Input} {cs : List Bhuj.Choice} {w : String}
    (h : Bhuj.Derives i.main (scene i).blocks cs w) :
    keys (scene i).blocks cs ≠ [] := by
  have a := ((Bhuj.normal ..).mp h).1
  cases cs with
  | nil => exact False.elim (show False from a)
  | cons c cs =>
    change keys (attach i.context i.first :: _) (c :: cs) ≠ []
    rw [keys]
    cases c with
    | gerund =>
      cases z : Bhuj.frequent (attach i.context i.first) <;>
        simp [segment,Bhuj.sounded,Bhuj.say,z]
    | nasal => simp [segment,Bhuj.sounded,Bhuj.say]

def verb (m : Bhuj.Main) : Word :=
  {key := target,kind := .tin,motion := true,expressed := [.agent m.party.id]}

def earlierWord (s : String) : Word := {key := s}

def left (x : Context) (ks : List String) :=
  ks.reverse.map earlierWord ++ x.front.reverse.map word

def prior (w : Word) : Calls.Prior := ⟨⟨w,0,[]⟩,.internal⟩

def sentence (m : Bhuj.Main) (x : Context) (ks : List String) : Tin.Input :=
  ⟨verb m,intrinsic,{prior := (left x ks).map prior,opening := x.opening}⟩

def frame (m : Bhuj.Main) (x : Context) (ks : List String) : Frame :=
  {head := verb m,left := left x ks,opening := x.opening}

theorem effective (m : Bhuj.Main) (x : Context) (ks : List String) :
    Tin.actual (sentence m x ks) = frame m x ks := by
  have noCalls (ws : List Word) (h : ∀ w ∈ ws, w.vocative = false) :
      Calls.bare (ws.map prior) = ws := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      have a : Calls.internal (prior w) = false := by
        simp [Calls.internal,prior,h w (.head _)]
      rw [List.map_cons,Calls.bare,if_neg (by simp [a]),ih (fun u l => h u (.tail _ l))]
      rfl
  have silent : ∀ w ∈ left x ks, w.vocative = false := by
    intro w h
    rcases List.mem_append.mp h with g|g
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
      rfl
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp g
      cases u <;> rfl
  unfold Tin.actual
  rw [show (sentence m x ks).context.prior = (left x ks).map prior from rfl,noCalls _ silent]
  rfl

theorem candidate_iff (m : Bhuj.Main) (x : Context) (ks : List String) (h : ks ≠ []) :
    Candidate (frame m x ks) ↔ x.opening = .internal := by
  have z : ks.reverse ≠ [] := by simpa
  constructor
  · exact fun k => k.1
  · intro a
    refine ⟨a,rfl,?_⟩
    change ∃ w ws, left x ks = w :: ws ∧ w.kind ≠ .tin
    unfold left
    cases e : ks.reverse with
    | nil => contradiction
    | cons s l => exact ⟨_,_,rfl,by intro k; contradiction⟩

def Direct (x : Context) := ∃ p, Token.particle p .direct ∈ x.front
def Relative (x : Context) :=
  ∃ s ms, Token.nominal s ms ∈ x.front ∧ "yad" ∈ ms

theorem direct_iff (m : Bhuj.Main) (x : Context) (ks : List String) (P : Word → Prop) :
    Linked (frame m x ks) P ↔ ∃ t ∈ x.front, (word t).link = .direct ∧ P (word t) := by
  simp only [Linked,Nearby,frame,left,List.mem_append,List.mem_map,List.mem_reverse,
    List.not_mem_nil,or_false]
  constructor
  · rintro ⟨_,(⟨_,_,rfl⟩|⟨t,a,rfl⟩),l,b⟩
    · contradiction
    · exact ⟨t,a,l,b⟩
  · rintro ⟨u,a,l,b⟩
    exact ⟨_,.inr ⟨u,a,rfl⟩,l,b⟩

theorem nine_iff (m : Bhuj.Main) (x : Context) (ks : List String) :
    Linked (frame m x ks) Nine ↔ Direct x := by
  rw [direct_iff]
  constructor
  · rintro ⟨t,h,l,k⟩
    cases t with
    | particle p r =>
      change r = .direct at l
      exact ⟨p,l ▸ h⟩
    | aho r => simp [Nine,word] at k
    | _ => simp [Nine,word] at k
  · rintro ⟨p,h⟩
    refine ⟨_,h,rfl,?_⟩
    cases p <;> simp [word,key,Nine]

theorem aho_iff (m : Bhuj.Main) (x : Context) (ks : List String) :
    (Linked (frame m x ks) fun w => w.key = "aho" ∧ w.sense ≠ .praise) ↔
      Token.aho .direct ∈ x.front := by
  rw [direct_iff]
  constructor
  · rintro ⟨t,h,l,b,_⟩
    cases t with
    | particle p r => cases p <;> simp [word,key] at b
    | aho r =>
      change r = .direct at l
      exact l ▸ h
    | nominal => contradiction
    | participle => contradiction
  · intro h
    exact ⟨_,h,rfl,rfl,by decide⟩

theorem relative_iff (x : Context) (ks : List String) :
    (∃ w ∈ left x ks, w.yadMember = true) ↔ Relative x := by
  simp only [left,List.mem_append,List.mem_map,List.mem_reverse]
  constructor
  · rintro ⟨_,(⟨_,_,rfl⟩|⟨t,h,rfl⟩),b⟩
    · contradiction
    · cases t with
      | nominal s ms => exact ⟨s,ms,h,List.contains_iff_mem.mp b⟩
      | _ => contradiction
  · rintro ⟨s,ms,h,b⟩
    exact ⟨_,.inr ⟨_,h,rfl⟩,List.contains_iff_mem.mpr b⟩

/-! ## Elimination of all other grounds in the existing finite-word pass

The restrictions here are proved from the lexical embedding. The
caller need not certify the absence of competing rules.
-/

structure Neutral (w : Word) : Prop where
  sense : w.sense = .other
  kim : w.kimSource = .other
  degree : ¬ Degree w
  jatu : w.key ≠ "jātu"
  long : ¬ LongAho w

theorem neutral (m : Bhuj.Main) (x : Context) (ks : List String)
    (w : Word) (h : w ∈ (frame m x ks).left) (l : w.link = .direct) : Neutral w := by
  rcases List.mem_append.mp h with a|a
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
    contradiction
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp a
    cases t with
    | particle p z =>
      change z = .direct at l
      subst z
      cases p <;> exact ⟨rfl,rfl,by unfold Degree; decide,by decide,by unfold LongAho; decide⟩
    | aho z =>
      change z = .direct at l
      subst z
      exact ⟨rfl,rfl,by unfold Degree; decide,by decide,by unfold LongAho; decide⟩
    | nominal => contradiction
    | participle => exact ⟨rfl,rfl,by unfold Degree; decide,by decide,by unfold LongAho; decide⟩

theorem witness {m : Bhuj.Main} {x : Context} {ks : List String} {P : Word → Prop}
    (a : Linked (frame m x ks) P) : ∃ w, Neutral w ∧ P w := by
  obtain ⟨w,h,d,k⟩ := a
  exact ⟨w,neutral m x ks w (h.resolve_right (by simp [frame])) d,k⟩

theorem noSense {m : Bhuj.Main} {x : Context} {ks : List String} {k : String} {s : Sense}
    (a : Expresses (frame m x ks) k s) : s = .other := by
  obtain ⟨_,n,_,h⟩ := witness a
  exact h.symm.trans n.sense

theorem early {m : Bhuj.Main} {x : Context} {ks : List String} {g : Tin.Ground} {p : Contour}
    (h : Tin.Available g (frame m x ks) p) :
    (g = .nine ∧ Direct x) ∨ (g = .remainder ∧ Token.aho .direct ∈ x.front) := by
  obtain ⟨a,b,c,_⟩ := h
  have live := (Tin.exhaustive g (frame m x ks) p).mpr ⟨a,b,c⟩
  unfold Tin.appeals at live
  rw [show Tin.earlier (frame m x ks) = frame m x ks from rfl,ite_self] at live
  obtain ⟨u,e⟩ := live
  have atLeft := neutral m x ks
  cases g with
  | nine => exact .inl ⟨rfl,(nine_iff ..).mp e.2.1⟩
  | remainder => exact .inr ⟨rfl,(aho_iff ..).mp e.2.1⟩
  | future => have z := e.2.1; contradiction
  | retort | assent | hi | exclamation | haste | permission =>
    have z := noSense e.2.1
    contradiction
  | question =>
    obtain ⟨w,n,_,s⟩ := witness e.2.1
    simp [n.sense] at s
  | measure =>
    obtain ⟨w,n,j⟩ := witness e.2.1
    exact (n.degree j).elim
  | contact =>
    obtain ⟨w,ws,r,d,j,_⟩ := e.2.1
    exact ((atLeft w (by rw [r]; simp) d).degree j).elim
  | prefixGap =>
    obtain ⟨v,vs,r,_,pre,w,rest,o,_,_,d,j,_⟩ := e.2.1
    exact ((atLeft w (by rw [r,o]; simp) d).degree j).elim
  | commend =>
    obtain ⟨w,n,s,_⟩ := witness e.2.1
    simp [n.sense] at s
  | overtKim =>
    have z := noSense e.2.2.1
    contradiction
  | silentKim =>
    obtain ⟨w,o,_⟩ := e.2.2.2.1
    exact (List.not_mem_nil o).elim
  | jatu =>
    obtain ⟨r,w,a,b,d⟩ := e.2.1
    exact ((atLeft w (by rw [a]; simp) d).jatu b).elim
  | kimCit =>
    obtain ⟨w,c,r,a,d,b,_⟩ := e.2.1
    have n := atLeft w (by rw [a]; simp) d
    simp [n.kim] at b
  | aho =>
    obtain ⟨w,r,j⟩ := e.2.1
    exact ((atLeft w (by rw [r]; simp) j.1).long j).elim
  | ahoGap =>
    obtain ⟨r,w,a,j,_⟩ := e.2.1
    exact ((atLeft w (by rw [a]; simp) j.1).long j).elim
  | consequence | command | qualified => have z := e.2.1.1; contradiction
  | exhortation => have z := e.2.2.1; contradiction

theorem late {m : Bhuj.Main} {x : Context} {ks : List String} {g : Tin.Late} {p : Contour}
    (h : Tin.LateLive g {} (frame m x ks) p) : g = .relative ∧ Relative x := by
  obtain ⟨u,e⟩ := h
  cases g with
  | relative => exact ⟨rfl,(relative_iff ..).mp e.2.1⟩
  | continuation | following =>
    obtain ⟨_,_,eq,_⟩ := e.2.2.1
    contradiction
  | coordinate => exact (e.2.1 rfl).elim
  | rebuke =>
    obtain ⟨w,n,_,_,b⟩ := witness e.2.1
    simp [n.sense] at b
  | allocation =>
    obtain ⟨w,n,_,_,b⟩ := witness e.2.1
    simp [n.sense] at b
  | onlyEva =>
    obtain ⟨w,n,_,_,b⟩ := witness e.2.1.1
    simp [n.sense] at b
  | absentParticle =>
    obtain ⟨w,j,_⟩ := e.2.1
    exact (List.not_mem_nil j).elim
  | vedicPair | contrast => have z := e.2.1; contradiction

def Ground (x : Context) (r : Tin.Cause) : Prop :=
  (r = .prior .nine ∧ Direct x) ∨
  (r = .prior .remainder ∧ Token.aho .direct ∈ x.front) ∨
  (r = .finalRule .relative ∧ Relative x)

/-- An exact description of the surviving grounds, including cases
where the same verb has both mandatory and optional protections. -/
theorem causes (m : Bhuj.Main) (x : Context) (ks : List String) (a : ks ≠ [])
    (p : Contour) (r : Tin.Cause) :
    Tin.Holds {} (frame m x ks) p r ↔ x.opening = .internal ∧ Ground x r := by
  constructor
  · intro h
    refine ⟨(candidate_iff m x ks a).mp (Tin.applicable h),?_⟩
    cases r with
    | prior g =>
      rcases early h with ⟨rfl,j⟩|⟨rfl,j⟩
      · exact .inl ⟨rfl,j⟩
      · exact .inr (.inl ⟨rfl,j⟩)
    | post i b => have z := h.2.1; contradiction
    | finalRule g =>
      obtain ⟨rfl,j⟩ := late h
      exact .inr (.inr ⟨rfl,j⟩)
  · rintro ⟨u,(⟨rfl,j⟩|⟨rfl,j⟩|⟨rfl,j⟩)⟩
    · apply (Tin.undisturbed .nine _ _ ?_).mpr
      · exact ⟨p,(candidate_iff m x ks a).mpr u,(nine_iff ..).mpr j,rfl⟩
      · intro s o f z b
        cases o
        obtain ⟨v,_,_,k,_⟩ := b
        obtain ⟨_,_,rfl⟩ := (show ∃ i < (surrounding (Tin.earlier (frame m x ks))).length,
          f = Tin.focus (Tin.earlier (frame m x ks)) i from z)
        contradiction
    · apply (Tin.undisturbed .remainder _ _ (by intro s z; cases z)).mpr
      exact ⟨p,(candidate_iff m x ks a).mpr u,(aho_iff ..).mpr j,.inl rfl⟩
    · exact ⟨p,(candidate_iff m x ks a).mpr u,(relative_iff ..).mpr j,rfl⟩

/-! ## Resolve once, independently of the number and spelling of modifiers -/

def Strong (x : Context) := Direct x ∨ Relative x
def Optional (x : Context) := Token.aho .direct ∈ x.front

theorem protections (m : Bhuj.Main) (x : Context) (ks : List String) (a : ks ≠ [])
    (p : Contour) :
    (Tin.Required {} (frame m x ks) p ↔ x.opening = .internal ∧ Strong x) ∧
    (Tin.Protected {} (frame m x ks) p ↔
      x.opening = .internal ∧ (Strong x ∨ Optional x)) := by
  simp only [Tin.Required,Tin.Protected,causes m x ks a,Ground,Strong,Optional]
  constructor
  · constructor
    · rintro ⟨r,⟨o,(⟨rfl,d⟩|⟨rfl,_⟩|⟨rfl,y⟩)⟩,k⟩
      · exact ⟨o,.inl d⟩
      · contradiction
      · exact ⟨o,.inr y⟩
    · rintro ⟨o,(d|y)⟩
      · exact ⟨_,⟨o,.inl ⟨rfl,d⟩⟩,rfl⟩
      · exact ⟨_,⟨o,.inr (.inr ⟨rfl,y⟩)⟩,rfl⟩
  · constructor
    · rintro ⟨r,⟨o,(⟨rfl,d⟩|⟨rfl,b⟩|⟨rfl,y⟩)⟩,_⟩
      · exact ⟨o,.inl (.inl d)⟩
      · exact ⟨o,.inr b⟩
      · exact ⟨o,.inl (.inr y)⟩
    · rintro ⟨o,((d|y)|b)⟩
      · exact ⟨_,⟨o,.inl ⟨rfl,d⟩⟩,by decide⟩
      · exact ⟨_,⟨o,.inr (.inr ⟨rfl,y⟩)⟩,by decide⟩
      · exact ⟨_,⟨o,.inr (.inl ⟨rfl,b⟩)⟩,by decide⟩

def Licensed (x : Context) : Bool → Prop
  | true => x.opening ≠ .internal ∨ Strong x ∨ Optional x
  | false => x.opening = .internal ∧ ¬ Strong x

def cue : Token → Bool
  | .particle _ l => l == .direct
  | .nominal _ ms => ms.contains "yad"
  | _ => false

def picks (x : Context) :=
  if x.opening != .internal || x.front.any cue then [true]
  else if x.front.contains (.aho .direct) then [true,false] else [false]

theorem detected (x : Context) : x.front.any cue = true ↔ Strong x := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t,h,b⟩
    cases t with
    | particle p l =>
      have e : l = .direct := beq_iff_eq.mp b
      exact .inl ⟨p,e ▸ h⟩
    | nominal s ms => exact .inr ⟨s,ms,h,List.contains_iff_mem.mp b⟩
    | _ => contradiction
  · rintro (⟨p,h⟩|⟨s,ms,h,b⟩)
    · exact ⟨_,h,rfl⟩
    · exact ⟨_,h,List.contains_iff_mem.mpr b⟩

theorem pick_iff (x : Context) (b : Bool) : b ∈ picks x ↔ Licensed x b := by
  have e : (x.opening != .internal || x.front.any cue) = true ↔
      x.opening ≠ .internal ∨ Strong x := by
    rw [Bool.or_eq_true,bne_iff_ne,detected]
  unfold picks
  split
  · rename_i h
    rcases e.mp h with k|k
    · cases b <;> simp [Licensed,k]
    · cases b <;> simp [Licensed,k]
  · rename_i h
    have z := mt e.mpr h
    have op : x.opening = .internal := Decidable.byContradiction (fun k => z (.inl k))
    have ns : ¬ Strong x := fun k => z (.inr k)
    split
    · rename_i a
      have q : Optional x := List.contains_iff_mem.mp a
      cases b <;> simp [Licensed,op,ns,q]
    · rename_i a
      have q : ¬ Optional x := mt List.contains_iff_mem.mpr a
      cases b <;> simp [Licensed,op,ns,q]

theorem local_iff (m : Bhuj.Main) (x : Context) (ks : List String) (a : ks ≠ [])
    (b : Bool) (p : Contour) :
    Tin.Derives (sentence m x ks) b p ↔ Licensed x b ∧ p = Tin.pitch intrinsic b := by
  have v : Tin.Valid (sentence m x ks) := ⟨rfl,rfl⟩
  rw [Tin.Derives,and_iff_right v,Tin.visibility v,effective]
  change p = Tin.pitch intrinsic b ∧ Tin.Allowed {} (frame m x ks) intrinsic b ↔ _
  obtain ⟨r,s⟩ := protections m x ks a intrinsic
  cases b <;> rw [Tin.Allowed,and_comm] <;>
    by_cases h : x.opening = .internal <;> simp [Licensed,candidate_iff m x ks a,r,s,h]

/-! ## Connected generator and independent proof relation -/

abbrev Path := List Bhuj.Choice × Bool
abbrev Output := String × Contour

/-- Keep the exact earlier-action path and the keep/lower decision.
The evidence reconstructs a grammatical history before 8.1.28, and
checks the full finite-word relation, including vocative visibility. -/
def Derives (i : Input) (t : Path) (o : Output) :=
  Bhuj.Derives i.main (scene i).blocks t.1 o.1 ∧
  ∃ ks, History (scene i).blocks t.1 ks ∧ Tin.Derives (sentence i.main i.context ks) t.2 o.2

def run (i : Input) : List (Path × Output) :=
  let modes := picks i.context
  (Bhuj.run (scene i)).flatMap fun z =>
    modes.map fun b => ((z.1,b),(z.2,Tin.pitch intrinsic b))

theorem characterize (i : Input) (t : Path) (o : Output) :
    Derives i t o ↔ Bhuj.Derives i.main (scene i).blocks t.1 o.1 ∧
      Licensed i.context t.2 ∧ o.2 = Tin.pitch intrinsic t.2 := by
  unfold Derives
  apply and_congr_right
  intro a
  have h := ((Bhuj.normal ..).mp a).1
  simp only [history h,exists_eq_left]
  exact local_iff _ _ _ (before_target a) _ _

/-- Soundness and completeness for all inputs, including rejection. -/
theorem exact (i : Input) (t : Path) (o : Output) :
    (t,o) ∈ run i ↔ Derives i t o := by
  rcases t with ⟨cs,b⟩
  rcases o with ⟨w,p⟩
  simp only [run,List.mem_flatMap,List.mem_map,Prod.exists,Prod.mk.injEq,
    Bhuj.exact,pick_iff,characterize]
  constructor
  · rintro ⟨_,_,h,_,l,⟨⟨rfl,rfl⟩,rfl,rfl⟩⟩
    exact ⟨h,l,rfl⟩
  · rintro ⟨h,l,rfl⟩
    exact ⟨cs,w,h,b,l,⟨rfl,rfl⟩,rfl,rfl⟩

theorem progress (i : Input) : Admissible i ↔ ∃ t o, Derives i t o := by
  rw [← accepts]
  constructor
  · intro a
    obtain ⟨cs,w,h⟩ := (Bhuj.grammar.progress (scene i)).mp a
    have q : picks i.context ≠ [] := by unfold picks; split; simp; split <;> simp
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ q
    exact ⟨(cs,b),(w,_),(characterize ..).mpr ⟨h,(pick_iff ..).mp hb,rfl⟩⟩
  · rintro ⟨t,o,h⟩
    exact (Bhuj.grammar.progress (scene i)).mpr ⟨t.1,o.1,h.1⟩

def grammar : Pass Input Path Output where
  accepts := Admissible
  allows := Derives
  run := run
  checked := exact
  progress := progress

/-- All lists are finite. Bhuj.paths recurses on strictly shorter
block tails, picks scans the supplied prefix once for mandatory
protection and at most once for aho. There is no search for an accent
fixpoint or fuel parameter. -/
theorem bound (i : Input) :
    (run i).length = Bhuj.count (scene i) * (picks i.context).length ∧
    (run i).length ≤ Bhuj.count (scene i) * 2 := by
  have n : (Bhuj.run (scene i)).length = Bhuj.count (scene i) := by
    have q := (Bhuj.number (scene i)).2
    rw [Pass.outputs,List.length_map] at q
    exact q
  have e (l : List (List Bhuj.Choice × String)) :
      (l.flatMap fun z => (picks i.context).map fun b =>
        ((z.1,b),(z.2,Tin.pitch intrinsic b))).length = l.length * (picks i.context).length := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  have u : (run i).length = Bhuj.count (scene i) * (picks i.context).length :=
    (e _).trans (by rw [n])
  refine ⟨u,?_⟩
  rw [u]
  apply Nat.mul_le_mul_left
  unfold picks
  split
  · decide
  · split <;> decide

/-- No self-contained yat analysis can be rescued by an accent
exception, even on a repeated block with five formal choices. -/
theorem closed (i : Input) (a : Yat i.context) (b : i.context.awaiting = []) :
    run i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨t,o⟩ h
  exact ((progress i).mpr ⟨t,o,(exact ..).mp h⟩).2.1 a b

/-- The bearer of this pitch is the final finite word of each licensed
text, even after a nasal alternative at its left boundary. -/
theorem bearer {i : Input} {t : Path} {o : Output} (h : Derives i t o) :
    Bhuj.Finite target ∧ (∃ pre : String, o.1 = pre ++ target) ∧
      o.2.length = B132.nuclei target := by
  have suffixOf (bs : List Bhuj.Block) (cs : List Bhuj.Choice) (w : String)
      (a : Bhuj.Derives i.main bs cs w) : ∃ pre : String, w = pre ++ target := by
    induction bs generalizing cs w with
    | nil =>
      cases cs with
      | nil => exact ⟨"",((Bhuj.normal ..).mp a).2⟩
      | cons => contradiction
    | cons b bs ih =>
      cases cs with
      | nil => contradiction
      | cons c cs =>
        obtain ⟨tail,e,ys,k,_,_,rfl⟩ := a
        obtain ⟨pre,rfl⟩ := ih cs tail k
        exact ⟨String.join ys ++ pre,(String.append_assoc ..).symm⟩
  refine ⟨formation.1,suffixOf _ _ _ h.1,?_⟩
  rw [((characterize ..).mp h).2.2]
  cases t.2 <;> rfl

/-- The tier distinguishes retention from lowering because the root
has a high vowel. Recover that decision and the nasal choices without
enumerating all texts of a long action sequence. -/
def read (i : Input) (o : Output) : Option Path :=
  let b := o.2 == intrinsic
  if b ∈ picks i.context ∧ o.2 = Tin.pitch intrinsic b then
    (Bhuj.read (scene i) o.1).map (·,b)
  else none

theorem reader (i : Input) (t : Path) (o : Output) :
    read i o = some t ↔ Derives i t o := by
  rcases t with ⟨cs,b⟩
  rcases o with ⟨w,p⟩
  rw [characterize]
  change read i (w,p) = some (cs,b) ↔
    Bhuj.Derives i.main (scene i).blocks cs w ∧ Licensed i.context b ∧
    p = Tin.pitch intrinsic b
  have flag (u : Bool) : (Tin.pitch intrinsic u == intrinsic) = u := by cases u <;> rfl
  simp only [read]
  constructor
  · split
    · rename_i test
      intro k
      obtain ⟨d,v,r⟩ := Option.map_eq_some.mp k
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
      exact ⟨(Bhuj.exact ..).mp ((Bhuj.reader ..).mp v),(pick_iff ..).mp test.1,test.2⟩
    · intro h
      contradiction
  · rintro ⟨k,l,rfl⟩
    rw [flag,if_pos ⟨(pick_iff ..).mpr l,rfl⟩,(Bhuj.reader ..).mpr ((Bhuj.exact ..).mpr k)]
    rfl

/-! ## Worked contrasts -/

def meal (x : Context) : Input :=
  {main := Bhuj.journey 2,context := x,
   first := {head := Bhuj.episode .eat 0,tones := [.udatta,.anudatta]}}

def openYat : Context :=
  {front := [.particle .yat .direct,.nominal "ayam" ["idam"]],awaiting := [1]}

def high : Output := ("bhuktvāvrajati",[.udatta,.anudatta,.anudatta])
def low : Output := ("bhuktvāvrajati",[.anudatta,.anudatta,.anudatta])

theorem examples :
    grammar.outputs (meal {}) = [low] ∧
    grammar.outputs (meal openYat) = [high] ∧
    grammar.outputs (meal {openYat with awaiting := []}) = [] ∧
    grammar.outputs (meal {front := [.nominal "yaḥ" ["yad"]]}) = [high] ∧
    grammar.outputs (meal {front := [.participle]}) = [low] ∧
    grammar.outputs (meal {front := [.particle .yadi .mediated]}) = [low] ∧
    grammar.outputs (meal {front := [.particle .yadi .direct]}) = [high] ∧
    grammar.outputs (meal {front := [.aho .direct]}) = [high,low] ∧
    grammar.outputs (meal {front := [.aho .direct,.nominal "yaḥ" ["yad"]]}) = [high] ∧
    grammar.outputs (meal {opening := .sloka}) = [high] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def repeated (x : Context) : Input :=
  {meal x with first := {head := Bhuj.episode .drink 0,tail := [Bhuj.episode .drink 1],
                         tones := [.udatta,.anudatta]}}

theorem readings :
    read (meal {}) high = none ∧ read (meal openYat) low = none ∧
    read (meal openYat) ("bhuktvāvrajati",[.udatta,.anudatta]) = none ∧
    read (meal openYat) ("bhuktvāvrajanti",intrinsic) = none ∧
    (run (repeated {front := [.aho .direct]})).length = 10 ∧
    read (repeated openYat) ("pāyaṃpāyaṃvrajati",intrinsic) =
      some ([.nasal false false],true) ∧
    run (repeated {openYat with awaiting := []}) = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.YadAccent
