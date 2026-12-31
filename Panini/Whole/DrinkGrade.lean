import Panini.Whole.PresentGrade
import Panini.Whole.TimeWord
import Panini.Whole.NearGlide
import Panini.Whole.RuGrammar

/-!
# A finite drink verb followed by a deictic adverb

All nine ordinary active present slots of unprefixed pā 'drink'. Supply
PresentGrade's lexical, controller, time and agent analysis. The second
word denotes place with etad or present time with idam. Study the
short-a-initial members of those two ordinary locative families. The
place source is B109 because TimeWord excludes etad. On the temporal
side etarhi and idānīm are also licensed but lie outside this contact.

The left input is the complete pre-pause finite word. Its final i, a or
as determines the operation. In particular the s of the dual cannot be
recovered by treating a pausal ḥ as a vowel. This differs from the
pausal third persons of Sight and from Bhuj's nonfinite modifier.
The input is two independent padas in saṃhitā, without pluta,
pragṛhya, sit or compulsory compounding. No Vedic protections. Use the
named access and u priority of Ru.chosen. Report unaccented strings,
without spaces or avagraha, after these junctions and before any
optional consonant doubling. No general adverb selection, clause syntax,
resolution of pronoun reference, or attestation claim for the examples.

Kāśikā on 7.3.78 (piba), 5.3.5 and 10 (atra), 5.3.17 (adhunā),
6.1.77 and 127 (the two treatments of final i before atra), 6.1.101
(short a with a), 8.2.66, 6.1.113 and 109 (as before short a).
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.127.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.109.htm
-/

namespace Panini.Whole.DrinkGrade

open Batch Grammar Certified Derivation
open B126 (Form Phone)

inductive Cue where
  | place | time
  deriving DecidableEq

def today : TimeWord.Request := ⟨.idam,.ordinary,.time .loc .today⟩

def adverbs : Cue → List String
  | .place => B109.forms .etad (.place .ordinary)
  | .time => TimeWord.grammar.outputs today

/-- Only the phonemes in the two right remainders are needed. -/
def decode : List Char → Option Form
  | [] => some []
  | 't' :: cs => (decode cs).map (.p .t :: ·)
  | 'r' :: cs => (decode cs).map (.p .r :: ·)
  | 'a' :: cs => (decode cs).map (.p .a :: ·)
  | 'd' :: 'h' :: cs => (decode cs).map (.p .dh :: ·)
  | 'u' :: cs => (decode cs).map (.p .u :: ·)
  | 'n' :: cs => (decode cs).map (.p .n :: ·)
  | 'ā' :: cs => (decode cs).map (.aa :: ·)
  | _ => none

def afterA (w : String) : Option Form :=
  match w.toList with
  | 'a' :: cs => decode cs
  | _ => none

def right (c : Cue) := (adverbs c).filterMap afterA

def rest : Cue → Form
  | .place => [.p .t,.p .r,.p .a]
  | .time => [.p .dh,.p .u,.p .n,.aa]

def tail : Cue → String
  | .place => "tra"
  | .time => "dhunā"

theorem time_forms :
    TimeWord.grammar.outputs today = ["etarhi","adhunā","idānīm"] := by decide

-- connects: Panini.Whole.TimeWord | Panini.Batch.B109 | source | Filter the spatial and temporal derivations by the initial vowel and recover the exact right remainder of each.
theorem source (c : Cue) :
    right c = [rest c] ∧ Ru.spell (rest c) = tail c ∧
    ∀ w ∈ adverbs c, w.toList.head? = some 'a' ↔ w = "a" ++ tail c := by
  cases c
  · rw [right,adverbs,(B109.etadOutputs .ordinary).2.1]
    exact ⟨rfl,rfl,by simp; rfl⟩
  · rw [right,adverbs,time_forms]
    exact ⟨rfl,rfl,by simp; decide⟩

theorem temporal_scope (w : String) :
    ((∃ e s, TimeWord.Derives today e s w) ∧ w.toList.head? = some 'a') ↔
      w = "adhunā" := by
  rw [← TimeWord.complete,time_forms]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨rfl|rfl|rfl,h⟩ <;> first | rfl | contradiction
  · rintro rfl
    exact ⟨.inr (.inl rfl),rfl⟩

inductive Edge where
  | high | low | finalS
  deriving DecidableEq

/-- Split the actual string, with no view of its grammatical slot. -/
def cut (w : String) : Option (String × Edge) :=
  match w.toList.reverse with
  | 's' :: 'a' :: cs => some (String.mk cs.reverse,.finalS)
  | 'i' :: cs => some (String.mk cs.reverse,.high)
  | 'a' :: cs => some (String.mk cs.reverse,.low)
  | _ => none

theorem pause_obstruction (b : String) : cut (b ++ "aḥ") = none := by
  change cut (b ++ String.mk ['a','ḥ']) = none
  simp [cut,String.data_append]

structure Site where
  body : String
  edge : Edge
  more : Form
  deriving DecidableEq

structure Input where
  verb : PresentGrade.Request
  cue : Cue
  connected : Bool := true

def Gate (x : Input) := x.verb.reading = .drink ∧ x.connected = true

instance (x : Input) : Decidable (Gate x) := by unfold Gate; infer_instance

def Domain (x : Input) := Gate x ∧ PresentGrade.Domain x.verb

def prepare (x : Input) : List Site :=
  if Gate x then
    ((PresentGrade.run x.verb).filterMap cut).flatMap fun p =>
      (right x.cue).map fun r => ⟨p.1,p.2,r⟩
  else []

/-- Independent description by the agreement grid, before external junction. -/
def Agrees (x : Input) (a : Personal.Agreement) :=
  a.person = B018.agree x.verb.party.id x.verb.associate ∧
  Personal.CountFits x.verb.party.count a.number

theorem agrees_iff (x : Input) (a : Personal.Agreement) :
    PresentGrade.Chosen x.verb a ↔ Agrees x a := by
  cases a
  rw [PresentGrade.chosen_iff,Personal.controller_iff]
  rfl

def front (a : Personal.Agreement) : String :=
  match a.person,a.number with
  | .prathama,.bahu => "pibant"
  | .prathama,_ => "pibat"
  | .madhyama,.eka => "pibas"
  | .madhyama,_ => "pibath"
  | .uttama,.dvi => "pibāv"
  | .uttama,_ => "pibām"

def contact (a : Personal.Agreement) : Edge :=
  match a.person,a.number with
  | _,.dvi | .uttama,.bahu => .finalS
  | .madhyama,.bahu => .low
  | _,_ => .high

def plan (c : Cue) (a : Personal.Agreement) : Site :=
  ⟨front a,contact a,rest c⟩

def word (a : Personal.Agreement) :=
  PresentGrade.stem .drink ++ VerbalStem.expected .lat a .parasmai

theorem columns (a : Personal.Agreement) :
    cut (word a) = some (front a,contact a) := by
  rcases a with ⟨p,n⟩
  cases p <;> cases n <;> rfl

theorem finite_iff (x : Input) (h : Gate x) (w : String) :
    w ∈ PresentGrade.run x.verb ↔
      PresentGrade.Frame x.verb ∧ ∃ a, Agrees x a ∧ w = word a := by
  simp only [PresentGrade.surface_iff,PresentGrade.Surface,h.1,agrees_iff,word]

def Prepared (x : Input) (s : Site) :=
  Gate x ∧ PresentGrade.Frame x.verb ∧ ∃ a, Agrees x a ∧ s = plan x.cue a

-- connects: Panini.Whole.PresentGrade | Panini.Whole.TimeWord | prepared_iff | Read the actual inflected left edge and deictic right tail before passing either to external sandhi.
theorem prepared_iff (x : Input) (s : Site) :
    s ∈ prepare x ↔ Prepared x s := by
  by_cases h : Gate x
  · simp only [prepare,if_pos h,(source x.cue).1,List.map_cons,List.map_nil,
      List.mem_flatMap,List.mem_filterMap,List.mem_singleton,finite_iff x h]
    constructor
    · rintro ⟨p,⟨_,⟨f,a,k,rfl⟩,e⟩,rfl⟩
      rw [columns,Option.some.injEq] at e
      subst p
      exact ⟨h,f,a,k,rfl⟩
    · rintro ⟨_,f,a,k,rfl⟩
      exact ⟨_,⟨_,⟨f,a,k,rfl⟩,columns a⟩,rfl⟩
  · simp [prepare,Prepared,h]

theorem agreement_domain (x : Input) :
    0 < x.verb.party.count ↔ ∃ a, Agrees x a := by
  simp only [← agrees_iff,PresentGrade.chosen_iff]
  cases h : Personal.controller x.verb.party x.verb.associate with
  | none => simp [(Personal.controller_missing ..).mp h]
  | some a =>
    have ne : x.verb.party.count ≠ 0 := fun e => by
      have k := (Personal.controller_missing x.verb.party x.verb.associate).mpr e
      rw [h] at k
      contradiction
    exact iff_of_true (Nat.pos_of_ne_zero ne) ⟨a,rfl⟩

def first : Pass Input Unit Site where
  accepts := Domain
  allows x _ s := Prepared x s
  run x := (prepare x).map ((),·)
  checked := by rintro x ⟨⟩ s; simp [prepared_iff]
  progress := by
    intro x
    rw [Domain,PresentGrade.Domain,agreement_domain]
    constructor
    · rintro ⟨g,f,a,h⟩
      exact ⟨(),_,g,f,a,h,rfl⟩
    · rintro ⟨_,_,g,f,a,h,_⟩
      exact ⟨g,f,a,h⟩

def ruSite (b : String) (r : Form) : Ru.Site :=
  { body := b, right := .p .a :: r,
    context := {left := b ++ "as",right := Ru.spell (.p .a :: r)} }

theorem absorb (b : String) (r : Form) :
    (Ru.grammar Ru.chosen).outputs (ruSite b r) = [b ++ ("o" ++ Ru.spell r)] := by
  rw [Ru.actual,Ru.schedule,show Ru.zone (ruSite b r).onset = .shortA from rfl]
  change [Ru.write (ruSite b r) (Ru.elision (ruSite b r))] = _
  have no : ∀ g, ¬Ru.Reason (ruSite b r).recital g := by
    intro g
    cases g <;> simp [Ru.Reason,Ru.SameQuarter,Ru.Site.recital,ruSite]
  rw [(Ru.elision_iff _).1.mpr no]
  rfl

def merger : Sandhi.Window :=
  ⟨Sandhi.basic .a,Sandhi.basic .a,true,[Sandhi.aa]⟩

def splice (s : Site) : List String :=
  match s.edge with
  | .high =>
    ([Near.Action.keep,.glide].filter (Near.test {} .a)).map fun v =>
      s.body ++ ((if v = .keep then "i" else "y") ++ Ru.spell (.p .a :: s.more))
  | .low =>
    if Sandhi.homogeneous merger then [s.body ++ ("ā" ++ Ru.spell s.more)] else []
  | .finalS => (Ru.grammar Ru.chosen).outputs (ruSite s.body s.more)

/-- A description of the junction using audible spans rather than operations. -/
def spans : Edge → List String
  | .high => ["ia","ya"]
  | .low => ["ā"]
  | .finalS => ["o"]

def display (b t z : String) := b ++ (z ++ t)

-- connects: Panini.Whole.NearGlide | Panini.Whole.RuGrammar | splice_eq | A short i retains both readings, a coalesces, and final as reaches o with absorption of the next short a.
theorem splice_eq (s : Site) :
    splice s = (spans s.edge).map (display s.body (Ru.spell s.more)) := by
  have both : [Near.Action.keep,.glide].filter (Near.test {} .a) = [.keep,.glide] := by
    apply List.filter_eq_self.mpr
    intro v _
    rw [Near.exactly]
    cases v <;> simp [Near.Allowed]
  have one : Sandhi.homogeneous merger = true :=
    (Sandhi.exactHomogeneous.iff_spec _).mpr ⟨rfl,Sandhi.aa,.inl ⟨rfl,rfl⟩,
      .inl ⟨rfl,rfl⟩,rfl⟩
  have spell : Ru.spell (.p .a :: s.more) = "a" ++ Ru.spell s.more :=
    Phonemes.spell_append [Phonemes.from126 (.p .a)] _
  cases e : s.edge with
  | high =>
    simp only [splice,e,both,spell,spans,List.map_cons,List.map_nil,display]
    simp [← String.append_assoc]
  | low => simp [splice,e,one,spans,display]
  | finalS => simp [splice,e,absorb,spans,display]

def last : Pass Site Unit String where
  accepts _ := True
  allows s _ y := ∃ z ∈ spans s.edge, y = display s.body (Ru.spell s.more) z
  run s := (splice s).map ((),·)
  checked := by
    rintro s ⟨⟩ y
    simp [splice_eq,List.mem_map,eq_comm (b := y)]
  progress := by
    intro s
    refine iff_of_true trivial ?_
    cases h : s.edge <;> exact ⟨(),_,_,List.mem_cons_self,rfl⟩

def grammar := first.chain last (by intro _ _ _ _; exact trivial)
def run (x : Input) := grammar.outputs x

def Surface (x : Input) (y : String) :=
  Gate x ∧ PresentGrade.Frame x.verb ∧ ∃ a, Agrees x a ∧
  ∃ z ∈ spans (contact a), y = display (front a) (tail x.cue) z

-- connects: Panini.Whole.PresentGrade | Panini.Whole.RuGrammar | sound_complete | Count and person govern which drinking words reach the final-as operation and which instead enter the two vowel contacts.
theorem sound_complete (x : Input) (y : String) :
    y ∈ run x ↔ Surface x y := by
  rw [run,Pass.realizes]
  change (∃ t : Unit × Site × Unit, Prepared x t.2.1 ∧
    ∃ z ∈ spans t.2.1.edge, y = display t.2.1.body (Ru.spell t.2.1.more) z) ↔ _
  constructor
  · rintro ⟨⟨_,s,_⟩,⟨g,f,a,k,e⟩,j⟩
    change s = plan x.cue a at e
    subst s
    exact ⟨g,f,a,k,by simpa only [plan,(source x.cue).2.1] using j⟩
  · rintro ⟨g,f,a,k,j⟩
    exact ⟨((),plan x.cue a,()),⟨g,f,a,k,rfl⟩,
      by simpa only [plan,(source x.cue).2.1] using j⟩

theorem progress (x : Input) : Domain x ↔ ∃ y, y ∈ run x := by
  simp only [run,Pass.realizes]
  rw [show Domain x = grammar.accepts x from rfl,grammar.progress]
  exact exists_comm

theorem flatten (x : Input) : run x = (prepare x).flatMap splice := by
  have projection : last.outputs = splice := by
    funext s
    simp [Pass.outputs,last,Function.comp_def]
  rw [run,grammar,Pass.outputs_chain,projection]
  simp [Pass.outputs,first,Function.comp_def]

theorem prepare_bound (x : Input) : (prepare x).length ≤ 1 := by
  unfold prepare
  split
  · have k := PresentGrade.bound x.verb
    rw [(source x.cue).1]
    cases a : PresentGrade.run x.verb with
    | nil => simp
    | cons w ws =>
      rw [a] at k
      have empty : ws = [] := by simpa using k
      subst ws
      cases h : cut w <;> simp [h]
  · decide

/-- A fixed chain, with structural scanning and a maximum of one site.
Only the high-vowel branch can produce two surface strings. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  rw [flatten]
  have k := prepare_bound x
  cases h : prepare x with
  | nil => simp
  | cons s ss =>
    rw [h] at k
    have empty : ss = [] := by simpa using k
    subst ss
    cases e : s.edge <;> simp [splice_eq,e,spans]

def Two (x : Input) := ∃ u ∈ run x, ∃ v ∈ run x, u ≠ v

theorem distinct (b t : String) : display b t "ia" ≠ display b t "ya" := by
  intro e
  have h := congrArg String.data e
  simp only [display,String.data_append,List.append_cancel_left_eq,
    List.append_cancel_right_eq] at h
  contradiction

theorem optional_iff (x : Input) :
    Two x ↔ Gate x ∧ PresentGrade.Frame x.verb ∧
      (x.verb.party.count = 1 ∨ (3 ≤ x.verb.party.count ∧
        B018.agree x.verb.party.id x.verb.associate = .prathama)) := by
  have same {a b} (ha : Agrees x a) (hb : Agrees x b) : a = b := by
    have one := (PresentGrade.chosen_iff ..).mp ((agrees_iff ..).mpr ha)
    have two := (PresentGrade.chosen_iff ..).mp ((agrees_iff ..).mpr hb)
    exact Option.some.inj (one.symm.trans two)
  have high (a : Personal.Agreement) (k : Agrees x a) :
      contact a = .high ↔ x.verb.party.count = 1 ∨
        (3 ≤ x.verb.party.count ∧ B018.agree x.verb.party.id x.verb.associate = .prathama) := by
    obtain ⟨p,n⟩ := a
    obtain ⟨e,j⟩ := k
    change p = _ at e
    rw [← e]
    cases p <;> cases n <;> simp [contact,Personal.CountFits] at j ⊢ <;> omega
  constructor
  · rintro ⟨u,hu,v,hv,ne⟩
    obtain ⟨g,f,a,k,z,hz,rfl⟩ := (sound_complete ..).mp hu
    obtain ⟨_,_,b,j,w,hw,rfl⟩ := (sound_complete ..).mp hv
    obtain rfl := same k j
    refine ⟨g,f,(high a k).mp ?_⟩
    cases e : contact a with
    | high => rfl
    | low | finalS =>
      simp only [e,spans,List.mem_singleton] at hz hw
      exact (ne (by rw [hz,hw])).elim
  · rintro ⟨g,f,h⟩
    have pos : 0 < x.verb.party.count := by omega
    obtain ⟨a,k⟩ := (agreement_domain x).mp pos
    have e := (high a k).mpr h
    refine ⟨_,(sound_complete ..).mpr ⟨g,f,a,k,"ia",by simp [e,spans],rfl⟩,
      _,(sound_complete ..).mpr ⟨g,f,a,k,"ya",by simp [e,spans],rfl⟩,distinct _ _⟩

/-- The ordinary dual across the three persons and the speaker's
plural are precisely the live final-as sites. -/
theorem reaches_ru (x : Input) :
    (∃ s ∈ prepare x, s.edge = .finalS) ↔ Gate x ∧ PresentGrade.Frame x.verb ∧
      (x.verb.party.count = 2 ∨ (3 ≤ x.verb.party.count ∧
        B018.agree x.verb.party.id x.verb.associate = .uttama)) := by
  have criterion (a : Personal.Agreement) (k : Agrees x a) :
      contact a = .finalS ↔ x.verb.party.count = 2 ∨
        (3 ≤ x.verb.party.count ∧ B018.agree x.verb.party.id x.verb.associate = .uttama) := by
    obtain ⟨p,n⟩ := a
    obtain ⟨e,j⟩ := k
    change p = _ at e
    rw [← e]
    cases p <;> cases n <;> simp [contact,Personal.CountFits] at j ⊢ <;> omega
  simp only [prepared_iff,Prepared]
  constructor
  · rintro ⟨_,⟨g,f,a,k,rfl⟩,h⟩
    exact ⟨g,f,(criterion a k).mp h⟩
  · rintro ⟨g,f,h⟩
    obtain ⟨a,k⟩ := (agreement_domain x).mp (by omega)
    exact ⟨_,⟨g,f,a,k,rfl⟩,(criterion a k).mpr h⟩

def sample (n : Nat) (c : Cue := .place) (p : Option B018.Associate := none) : Input :=
  ⟨{PresentGrade.sample .drink n with associate := p},c,true⟩

theorem examples :
    run (sample 1) = ["pibatiatra","pibatyatra"] ∧
    run (sample 2) = ["pibatotra"] ∧
    run (sample 3 .time) = ["pibantiadhunā","pibantyadhunā"] ∧
    run (sample 3 .place (some ⟨.yusmad,12,.understood⟩)) = ["pibathātra"] ∧
    run (sample 3 .time (some ⟨.asmad,12,.understood⟩)) = ["pibāmodhunā"] := by
  decide

theorem controls :
    run (sample 0) = [] ∧ run {sample 2 with connected := false} = [] ∧
    run {sample 1 with verb := PresentGrade.sample .see} = [] ∧
    run {sample 1 with verb := {PresentGrade.sample .drink with current := some .syan}} = [] ∧
    "pibataḥatra" ∉ run (sample 2) ∧ "pibatoatra" ∉ run (sample 2) ∧
    "pibathātra" ∉ run (sample 3 .place (some ⟨.yusmad,13,.understood⟩)) ∧
    "pibatyadhunā" ∉ run (sample 1 .place) := by
  decide

end Panini.Whole.DrinkGrade
