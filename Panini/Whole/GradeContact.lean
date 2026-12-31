import Panini.Certified.VowelJunctions
import Panini.Certified.ConsonantChoice
import Panini.Whole.EchoPair
import Panini.Grammar.Visarga

/-!
# One imitation or two utterances before iti?

The transcription of paṭatpaṭat does not decide how much of its ending
is absorbed.  Check an alleged first utterance and the designation of
the second (8.1.2).  In its absence the imitation can itself be a long
unit.  The cut before iti (6.1.98–99) determines whether there is an
a+i contact for guṇa (6.1.87) or a surviving final t for jaś (8.2.39).

Sources by wording, using the Kāśikā with Nyāsa on the two analyses and
the Bālamanoramā's explicit descriptions of the two continuations.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.98.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.99.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.39.htm

The input supplies the noise reading, segmentation, provenance of any
doubling and the pada boundary before the particle.  We check the sounds
of iti, a consonant before -at and the anekāc condition on the actual
unit.  The alphabet is the unaccented Sound table.  The interior of the
imitation and the inter-copy junction stay fixed.  There is no inference
of the semantic grounds for 8.1.4, no ḍāc, and no default treatment for
ordinary words outside the imitative construction.  The result concerns
the last junction only.  No rule for eti is used.
-/

namespace Panini.Whole.GradeContact
open Certified
open Sandhi (basic)
open ConsonantChoice (Vowel)

abbrev Word := List Sound
abbrev Prior := Repetition.Origin × Word

structure Input where
  front : Word
  lastCore : Sound
  penult : Sound
  final : Sound
  indistinct : Bool
  prior : Option Prior
  particle : Word
  joined : Bool

def Input.core (q : Input) := q.front ++ [q.lastCore]
def Input.word (q : Input) := q.core ++ [q.penult,q.final]

def capture (w : Word) : Repetition.Form :=
  {key := "anukaraṇa", front := w.map Grammar.Visarga.iast}

def linked (p : Prior) (w : Word) :=
  p.2 == w && Repetition.mark
    ⟨p.1,[capture p.2,capture w],(Echo.pair (capture w)).occurrences⟩

theorem linked_iff (p : Prior) (w : Word) :
    linked p w = true ↔ p = (.whole,w) := by
  obtain ⟨k,u⟩ := p
  by_cases e : u = w
  · subst u
    simp [linked,Repetition.exactMark.iff_spec,Repetition.MarkSpec,Echo.pair]
  · simp [linked,e]

def Frame (q : Input) :=
  q.indistinct = true ∧ q.particle = [.i,.t,.i] ∧ ¬ Vowel q.lastCore

def Shape (q : Input) :=
  q.joined = true ∧ q.penult = .a ∧ q.final = .t ∧ ∃ x ∈ q.core, Vowel x

def Domain (q : Input) :=
  Frame q ∧ Shape q ∧ (q.prior = none ∨ q.prior = some (.whole,q.word))

def frame (q : Input) :=
  q.indistinct && q.particle == [.i,.t,.i] && !ConsonantChoice.vowel q.lastCore

theorem frame_iff (q : Input) : frame q = true ↔ Frame q := by
  simp [frame,Frame,← Bool.not_eq_true,ConsonantChoice.vowel_iff,and_assoc]

/-! The second pass can see only the remaining material.  It receives
neither the choice of analysis nor the original word. -/
inductive Rim where
  | empty
  | one (x : Sound)
  | two (x stop : Sound)
  deriving DecidableEq

structure Edge where
  stem : Word
  rim : Rim
  deriving DecidableEq

def Rim.sounds : Rim → Word
  | .empty => []
  | .one x => [x]
  | .two x stop => [x,stop]

def Edge.tape (e : Edge) := e.stem ++ e.rim.sounds ++ [.i,.t,.i]

def single (q : Input) : Edge := ⟨q.core,.empty⟩
def intact (q : Input) : Edge := ⟨q.word ++ q.core,.two q.penult q.final⟩
def short (q : Input) : Edge := ⟨q.word ++ q.core,.one q.penult⟩

def site (q : Input) (k : VowelJunctions.Noise) (e : Edge) : VowelJunctions.Echo :=
  ⟨k,q.core.map basic,basic q.penult,basic q.final,.iti,q.joined,e.tape.map basic⟩

private theorem vowels (x : Sound) : Sandhi.Ac (basic x) ↔ Vowel x := by
  cases x <;> simp [Sandhi.Ac,Vowel,basic,Sandhi.aa,Sandhi.ii,Sandhi.uu,Sandhi.rr]

private theorem shape_iff (q : Input) (k : VowelJunctions.Noise) (e : Edge) :
    VowelJunctions.Multivocal (site q k e) ↔ Shape q := by
  have mem : (∃ z ∈ q.core.map basic, Sandhi.Ac z) ↔ ∃ x ∈ q.core, Vowel x := by
    constructor
    · rintro ⟨z,m,h⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      exact ⟨x,hx,(vowels x).mp h⟩
    · rintro ⟨x,m,h⟩
      exact ⟨basic x,List.mem_map_of_mem m,(vowels x).mpr h⟩
  simp only [VowelJunctions.Multivocal,site,mem,Shape]
  simp [basic]

def direct (q : Input) (e : Edge) :=
  VowelJunctions.imitate (site q .singleImitation e)

def double (q : Input) (e : Edge) :=
  VowelJunctions.repeatIti (site q .repeatedImitation e)

theorem direct_iff (q : Input) : direct q (single q) = true ↔ Shape q := by
  rw [direct,VowelJunctions.exactEcho.iff_spec,VowelJunctions.SimpleEcho,shape_iff]
  simp [site,single,Edge.tape,Rim.sounds,VowelJunctions.iti]

theorem double_iff (q : Input) (e : Edge) (h : e = intact q ∨ e = short q) :
    double q e = true ↔ Shape q := by
  rw [double,VowelJunctions.exactRepeatIti.iff_spec,VowelJunctions.RepeatedIti,shape_iff]
  refine ⟨fun a => a.2.2.1,fun a => ⟨rfl,rfl,a,?_⟩⟩
  rcases h with rfl | rfl
  · left
    simp [site,intact,Edge.tape,Rim.sounds,VowelJunctions.Echo.word,
      VowelJunctions.iti,Input.word,List.append_assoc]
  · right
    simp [site,short,Edge.tape,Rim.sounds,VowelJunctions.Echo.word,
      VowelJunctions.iti,Input.word,List.append_assoc,a.2.1]

def cuts (q : Input) : List Edge :=
  if frame q then
    match q.prior with
    | none => [single q].filter (direct q)
    | some p => if linked p q.word then [intact q,short q].filter (double q) else []
  else []

def Cut (q : Input) (e : Edge) :=
  Frame q ∧ Shape q ∧
    ((q.prior = none ∧ e = single q) ∨
      (q.prior = some (.whole,q.word) ∧ (e = intact q ∨ e = short q)))

-- connects: Panini.Certified.Repetition | Panini.Certified.VowelJunctions | cut_iff | Only the actual second member of a whole-expression pair may retain part or all of -at before iti.
theorem cut_iff (q : Input) (e : Edge) : e ∈ cuts q ↔ Cut q e := by
  unfold cuts Cut
  split
  · rename_i ok
    rw [and_iff_right ((frame_iff q).mp ok)]
    cases h : q.prior with
    | none =>
      simp
      constructor
      · rintro ⟨rfl,d⟩
        exact ⟨(direct_iff q).mp d,rfl⟩
      · rintro ⟨a,rfl⟩
        exact ⟨rfl,(direct_iff q).mpr a⟩
    | some p =>
      by_cases a : p = (.whole,q.word)
      · simp [linked_iff,a]
        exact ⟨fun ⟨m,b⟩ => ⟨(double_iff _ _ m).mp b,m⟩,
          fun ⟨b,m⟩ => ⟨m,(double_iff _ _ m).mpr b⟩⟩
      · simp [linked_iff,a]
  · rename_i bad
    simp [show ¬ Frame q from mt (frame_iff q).mpr bad]

def initial : Pass Input Unit Edge where
  accepts := Domain
  allows q _ e := Cut q e
  run q := (cuts q).map fun e => ((),e)
  checked := by
    rintro q ⟨⟩ e
    simp [cut_iff]
  progress := by
    intro q
    constructor
    · rintro ⟨a,b,h|h⟩
      · exact ⟨(),single q,a,b,.inl ⟨h,rfl⟩⟩
      · exact ⟨(),intact q,a,b,.inr ⟨h,.inl rfl⟩⟩
    · rintro ⟨_,_,a,b,⟨h,_⟩|⟨h,_⟩⟩
      · exact ⟨a,b,.inl h⟩
      · exact ⟨a,b,.inr h⟩

/-! Only the one-sound residue can undergo guṇa. In the two-sound
case the second sound must be voiced at the pada edge, with the
complete particle still present. -/

def grade (x : Sound) :=
  Sandhi.basicGuna ⟨basic x,basic .i,true,[basic .e]⟩

theorem grade_iff (x : Sound) : grade x = true ↔ x = .a := by
  rw [grade,Sandhi.exactGuna.iff_spec]
  constructor
  · intro h
    exact Option.some.inj (show some x = some Sound.a from h.2.1)
  · rintro rfl
    exact ⟨rfl,rfl,.i,rfl,by decide⟩

def voices (stop : Sound) :=
  (ConsonantChoice.voice stop).toList.filter fun z =>
    ConsonantChoice.finalVoiced {x := stop, right := [.i,.t,.i], padaEnd := true, out := z}

theorem voices_iff (stop z : Sound) : z ∈ voices stop ↔ ConsonantChoice.Voice stop z := by
  rw [voices,List.mem_filter,Option.mem_toList,ConsonantChoice.exactFinalVoiced.iff_spec]
  change ConsonantChoice.voice stop = some z ∧ (true = true ∧ ConsonantChoice.Voice stop z) ↔ _
  simp [ConsonantChoice.voice_iff]

def finish (e : Edge) : List Word :=
  match e.rim with
  | .empty => [e.stem ++ [.i,.t,.i]]
  | .one x => if grade x then [e.stem ++ [.e,.t,.i]] else []
  | .two x stop => (voices stop).map fun z => e.stem ++ [x,z,.i,.t,.i]

def Ready (e : Edge) : Prop :=
  match e.rim with
  | .empty => True
  | .one x => x = .a
  | .two _ stop => ∃ z, ConsonantChoice.Voice stop z

def Realized (e : Edge) (o : Word) : Prop :=
  match e.rim with
  | .empty => o = e.stem ++ [.i,.t,.i]
  | .one x => x = .a ∧ o = e.stem ++ [.e,.t,.i]
  | .two x stop => ∃ z, ConsonantChoice.Voice stop z ∧ o = e.stem ++ [x,z,.i,.t,.i]

theorem finish_iff (e : Edge) (o : Word) : o ∈ finish e ↔ Realized e o := by
  cases h : e.rim with
  | empty => simp [finish,Realized,h]
  | one x => by_cases g : x = .a <;> simp [finish,Realized,h,grade_iff,g]
  | two x stop => simp [finish,Realized,h,voices_iff,eq_comm (b := o)]

def terminal : Pass Edge Unit Word where
  accepts := Ready
  allows e _ o := Realized e o
  run e := (finish e).map fun o => ((),o)
  checked := by
    rintro e ⟨⟩ o
    simp [finish_iff]
  progress := by
    intro e
    cases h : e.rim with
    | empty => simp [Ready,Realized,h]
    | one x => simp [Ready,Realized,h]
    | two x stop =>
      simp only [Ready,Realized,h]
      exact ⟨fun ⟨z,v⟩ => ⟨(),_,z,v,rfl⟩,fun ⟨_,_,z,v,_⟩ => ⟨z,v⟩⟩

private theorem dental (z : Sound) : ConsonantChoice.Voice .t z ↔ z = .d := by
  rw [← ConsonantChoice.voice_iff,show ConsonantChoice.voice .t = some .d from rfl]
  simp [eq_comm]

theorem safe : initial.Feeds terminal := by
  intro q _ e h
  change Cut q e at h
  change Ready e
  obtain ⟨_,⟨_,a,t,_⟩,⟨_,rfl⟩|⟨_,rfl|rfl⟩⟩ := h
  · trivial
  · change ∃ z, ConsonantChoice.Voice q.final z
    exact ⟨.d,by rw [t,dental]⟩
  · exact a

def grammar := initial.chain terminal safe
def run (q : Input) := grammar.outputs q

theorem through (q : Input) (o : Word) :
    o ∈ run q ↔ ∃ e, Cut q e ∧ Realized e o := by
  rw [run,grammar,Pass.outputs_chain,List.mem_flatMap]
  simp [Pass.realizes,initial,terminal]

/-- The specification has only the source analysis and the final
phones. There is no enumeration of proposed cuts in this criterion. -/
def Surface (q : Input) (o : Word) :=
  Frame q ∧ Shape q ∧
  ((q.prior = none ∧ o = q.core ++ [.i,.t,.i]) ∨
    (q.prior = some (.whole,q.word) ∧
      (o = q.word ++ q.core ++ [.a,.d,.i,.t,.i] ∨
       o = q.word ++ q.core ++ [.e,.t,.i])))

-- connects: Panini.Certified.VowelJunctions | Panini.Certified.Sandhi | complete | The partial absorption of final t exposes the actual a of the second utterance to guṇa before i of iti.
-- connects: Panini.Certified.VowelJunctions | Panini.Certified.ConsonantChoice | complete | When t remains, it occupies the final position and becomes d without a vowel merger.
theorem complete (q : Input) (o : Word) : o ∈ run q ↔ Surface q o := by
  rw [through]
  constructor
  · rintro ⟨e,⟨f,s,h⟩,r⟩
    refine ⟨f,s,?_⟩
    rcases h with ⟨h,rfl⟩|⟨h,rfl|rfl⟩
    · exact .inl ⟨h,r⟩
    · refine .inr ⟨h,.inl ?_⟩
      simpa [Realized,intact,s.2.1,s.2.2.1,dental] using r
    · exact .inr ⟨h,.inr r.2⟩
  · rintro ⟨f,s,⟨h,rfl⟩|⟨h,rfl|rfl⟩⟩
    · exact ⟨single q,⟨f,s,.inl ⟨h,rfl⟩⟩,rfl⟩
    · refine ⟨intact q,⟨f,s,.inr ⟨h,.inl rfl⟩⟩,?_⟩
      simp [Realized,intact,s.2.1,s.2.2.1,dental]
    · exact ⟨short q,⟨f,s,.inr ⟨h,.inr rfl⟩⟩,s.2.1,rfl⟩

theorem progress (q : Input) : Domain q ↔ ∃ o, o ∈ run q := by
  constructor
  · rintro ⟨f,s,h|h⟩
    · exact ⟨_,(complete ..).mpr ⟨f,s,.inl ⟨h,rfl⟩⟩⟩
    · exact ⟨_,(complete ..).mpr ⟨f,s,.inr ⟨h,.inr rfl⟩⟩⟩
  · rintro ⟨o,m⟩
    obtain ⟨f,s,⟨h,_⟩|⟨h,_⟩⟩ := (complete ..).mp m
    · exact ⟨f,s,.inl h⟩
    · exact ⟨f,s,.inr h⟩

/-! There are two fixed passes. Each uses finite list and option
operations, without recursive search. At most two cuts survive, and
each has at most one continuation. -/
theorem cuts_bound (q : Input) : (cuts q).length ≤ 2 := by
  unfold cuts
  split
  · split
    · exact Nat.le_trans (List.length_filter_le ..) (show 1 ≤ 2 by decide)
    · split
      · exact List.length_filter_le ..
      · decide
  · decide

theorem finish_bound (e : Edge) : (finish e).length ≤ 1 := by
  cases h : e.rim with
  | empty => simp [finish,h]
  | one x => simp only [finish,h]; split <;> simp
  | two x stop =>
    simp only [finish,h,List.length_map,voices]
    refine Nat.le_trans (List.length_filter_le ..) ?_
    cases ConsonantChoice.voice stop <;> simp

theorem bound (q : Input) : (run q).length ≤ 2 := by
  have le (es : List Edge) : (es.flatMap finish).length ≤ es.length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have := finish_bound e
      omega
  have a : initial.outputs q = cuts q := by simp [Pass.outputs,initial,Function.comp_def]
  have b : terminal.outputs = finish := by
    funext e
    simp [Pass.outputs,terminal,Function.comp_def]
  rw [run,grammar,Pass.outputs_chain,a,b]
  exact Nat.le_trans (le _) (cuts_bound q)

/-- Treat the two copies of the repeated noise as a single imitation
of the whole event. The auditory input before sandhi stays identical. -/
def asOne (q : Input) : Input :=
  {q with front := q.word ++ q.front, prior := none}

def raw (q : Input) := (q.prior.map Prod.snd).getD [] ++ q.word ++ q.particle

theorem contrast (q : Input) (p : q.prior = some (.whole,q.word)) :
    raw q = raw (asOne q) ∧
    (Domain q → Domain (asOne q)) ∧
    ∀ o ∈ run q, o ∉ run (asOne q) := by
  have core : (asOne q).core = q.word ++ q.core := by
    simp [asOne,Input.core,List.append_assoc]
  refine ⟨?_,?_,?_⟩
  · simp [raw,p,Input.word,core,show (asOne q).prior = none from rfl,
      show (asOne q).penult = q.penult from rfl,show (asOne q).final = q.final from rfl,
      show (asOne q).particle = q.particle from rfl,List.append_assoc]
  · rintro ⟨f,⟨c,a,t,x,m,v⟩,_⟩
    exact ⟨f,⟨c,a,t,x,by rw [core]; exact List.mem_append_right _ m,v⟩,.inl rfl⟩
  · intro o h g
    have pair := ((complete ..).mp h).2.2
    have lone := ((complete ..).mp g).2.2
    simp only [p,Option.some_ne_none,false_and,false_or,true_and] at pair
    simp [show (asOne q).prior = none from rfl,core] at lone
    rw [lone] at pair
    simp at pair

def exampleUnit : Input :=
  ⟨[.p,.a],.«ṭ»,.a,.t,true,none,[.i,.t,.i],true⟩

def repeated : Input := {exampleUnit with prior := some (.whole,exampleUnit.word)}
def spell (w : Word) := String.join (w.map Grammar.Visarga.iast)

theorem patat :
    (run exampleUnit).map spell = ["paṭiti"] ∧
    (run repeated).map spell = ["paṭatpaṭaditi","paṭatpaṭeti"] ∧
    (run (asOne repeated)).map spell = ["paṭatpaṭiti"] ∧
    "paṭatpaṭiti" ∉ (run repeated).map spell := by decide

theorem rejected :
    run {repeated with prior := some (.independent,exampleUnit.word)} = [] ∧
    run {repeated with prior := some (.whole,[.gh,.a,.«ṭ»,.a,.t])} = [] ∧
    run {repeated with joined := false} = [] ∧
    run {exampleUnit with indistinct := false} = [] ∧
    run {exampleUnit with front := [.«ś»],lastCore := .r} = [] ∧
    run {exampleUnit with particle := [.i,.v,.a]} = [] ∧
    run {exampleUnit with final := .d} = [] := by decide

end Panini.Whole.GradeContact
