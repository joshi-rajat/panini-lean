import Panini.Whole.PrefixStack
import Panini.Whole.PresentGrade
import Panini.Whole.KharRank
import Panini.Certified.SibilantLimits
import Panini.Grammar.Visarga

/-!
# The goldsmith's nis + tap, with and without expressed iteration

Kāśikā on *nisas tapatāv anāsevane*, project 8.3.102, numbered 8.3.100
in the Puṣpā edition, contrasts niṣṭapati (one contact with the fire)
with nistapati (repeated contacts). Its first explanation of the Vedic
example distinguishes factual repetition from expressed repetition.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
The Nyāsa under the same heading gives the order ru, visarga, s, ṣ,
ṣṭutva. On the following page use the Nyāsa paragraph, whose numbering
differs from that of the Kāśikā above it.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.104.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.41.htm
For the present and śap see 3.2.123 and 3.1.68.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/

One contiguous prādi occurrence with the ordinary heating root tap,
active bhvādi, a supplied agent reading and one possible pronoun.
Each distinct contact ID represents one heating of the same gold in
this event. A nonempty list of references supplies the speaker's
construal. Duplicate references count once. We require all references
to belong to the event. The time spans describe the whole activity.
Only the cited third singular pair is attested here. Other cells and
the finite unexpressed-repetition contrast are predictions.

Unlike WordRetro, it is the *left* final s that changes first. The
earlier Khar result ends at a dental s here. We use that result as
input to the lexical instruction and propagate it into the first stop
of the inflected verb. We stop at this junction, leaving any word-final
s of the verb intact. No other preverb, Vedic alternative, niṣṭhā,
accent, optional doubling, outer sandhi or sentence analysis.
-/

namespace Panini.Whole.SibilantHeat
open Batch Certified Grammar Derivation
open Grammar.Visarga (iast)

structure Focus where
  first : Nat
  others : List Nat := []

def mentions (f : Focus) := f.first :: f.others
def repeats (f : Focus) := f.others.any (· != f.first)

def Iterated (f : Focus) :=
  ∃ i ∈ mentions f, ∃ j ∈ mentions f, i ≠ j

theorem repeats_iff (f : Focus) : repeats f = true ↔ Iterated f := by
  simp only [repeats,List.any_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨i,h,d⟩
    exact ⟨i,List.mem_cons_of_mem _ h,f.first,List.mem_cons_self,d⟩
  · rintro ⟨i,hi,j,hj,d⟩
    by_cases e : i = f.first
    · subst i
      exact ⟨j,(List.mem_cons.mp hj).resolve_left (Ne.symm d),Ne.symm d⟩
    · exact ⟨i,(List.mem_cons.mp hi).resolve_left e,e⟩

structure Input where
  time : Tense.Calendar
  actor : Personal.Party
  associated : Option B018.Associate := none
  event : Nat
  links : List Nat
  contacts : List Nat
  expressed : Focus
  current : Option PastStems.Marker := none

def Frame (x : Input) :=
  x.event ∈ x.links ∧ (∀ i ∈ mentions x.expressed, i ∈ x.contacts) ∧
    Tense.Present x.time ∧ x.current = none

def Domain (x : Input) := Frame x ∧ x.actor.count ≠ 0

def Slot (x : Input) (a : Personal.Agreement) :=
  a.person = B018.agree x.actor.id x.associated ∧ Personal.CountFits x.actor.count a.number

def token (x : Input) : Stack.Token := {word := "nis",related := x.links}

def issue (x : Input) (a : Personal.Agreement) : PastStems.Query :=
  PastStems.trial
    {root := .lex "tap", form := .vocalized [.c "t"] .a ["p"],
     preverbs := [(token x).word], current := x.current,
     next := .other (Agreement.make .parasmai a.person a.number).citation,
     sarva := Absolutives.assigns (PresentGrade.personal a) .sarvadhatuka} .sap

def permit (x : Input) (a : Personal.Agreement) :=
  Stack.marked ⟨x.event,.other "tap",true⟩ (token x) &&
  (mentions x.expressed).all x.contacts.contains &&
  Tense.ongoing {time := x.time,result := .give .lat} &&
  PastStems.run PastStems.sap (issue x a)

-- connects: Panini.Whole.PrefixStack | Panini.Certified.PastStems | permit_iff | Require the nis occurrence to govern the very heating event whose active verb receives śap.
-- connects: Panini.Certified.Tense | Panini.Certified.Absolutives | permit_iff | Classify the selected present ending before admitting the stem sign.
theorem permit_iff (x : Input) (a : Personal.Agreement) :
    permit x a = true ↔ Frame x := by
  have pr : Stack.Member (token x) := ⟨by change "nis" ∈ B015.pradi; decide,rfl⟩
  have sv : Absolutives.assigns (PresentGrade.personal a) .sarvadhatuka = true :=
    (Absolutives.exactSarva.iff_spec _).mpr ⟨rfl,.inl ⟨_,_,rfl⟩,rfl⟩
  have gives : PastStems.Gives (issue x a) .sap :=
    (PastStems.shape_iff _ _ _ _ _).mp rfl
  simp only [permit,Bool.and_eq_true,Stack.marked_iff,pr,List.all_eq_true,List.contains_iff_mem,
    Tense.exactPresent.iff_spec,Tense.OngoingLaw,PastStems.exactSap.iff_spec,PastStems.Sap,
    gives,true_and,and_true,PastStems.Stem,PastStems.Vacant,PastStems.Agent]
  simp [issue,PastStems.trial,sv,Frame,token,and_assoc]

structure Seam where
  key : String
  verb : List Char
  focus : Focus

def project (x : Input) (a : Personal.Agreement) : Seam :=
  let w := (issue x a).out
  let letters := w.left.flatMap fun
    | .c c => c.toList
    | .v .a => ['a']
    | _ => []
  let vowel := PresentGrade.body (PresentGrade.parseSign w.slot)
  let ending := VerbalStem.boundary (Personal.realize .lat a .parasmai)
  ⟨w.preverbs.headD "",letters ++ (if vowel == "a" then ending.toList else []),x.expressed⟩

def canonical (f : Focus) (a : Personal.Agreement) : Seam :=
  ⟨"nis",['t','a','p'] ++ (VerbalStem.expected .lat a .parasmai).toList,f⟩

-- connects: Panini.Whole.PresentGrade | Panini.Derivation.VerbalStem | transfer | The parsed śap vowel permits the thematic boundary operation in the chosen person and number.
theorem transfer (x : Input) (a : Personal.Agreement) :
    project x a = canonical x.expressed a := by
  have v : PresentGrade.body (PresentGrade.parseSign (issue x a).out.slot) = "a" :=
    PresentGrade.retained.2.1
  unfold project
  simp only [v,beq_self_eq_true,if_true,(VerbalStem.boundary_grid .lat a .parasmai).2.2]
  rfl

def first : Pass Input Personal.Agreement Seam where
  accepts := Domain
  allows x a s := Frame x ∧ Slot x a ∧ s = canonical x.expressed a
  run x := (Personal.controller x.actor x.associated).toList.flatMap fun a =>
    if permit x a then [(a,project x a)] else []
  checked := by
    intro x a s
    have ctl (b : Personal.Agreement) :
        Personal.controller x.actor x.associated = some b ↔ Slot x b :=
      Personal.controller_iff _ _ _ _
    simp only [List.mem_flatMap,Option.mem_toList,Option.mem_def,ctl,transfer]
    constructor
    · rintro ⟨b,c,h⟩
      split at h
      · rename_i ok
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact ⟨(permit_iff ..).mp ok,c,rfl⟩
      · contradiction
    · rintro ⟨f,c,rfl⟩
      exact ⟨a,c,by rw [if_pos ((permit_iff ..).mpr f)]; exact List.mem_singleton_self _⟩
  progress := by
    intro x
    constructor
    · rintro ⟨f,p⟩
      cases e : Personal.controller x.actor x.associated with
      | none => exact False.elim (p ((Personal.controller_missing ..).mp e))
      | some a => exact ⟨a,_,f,(Personal.controller_iff ..).mp e,rfl⟩
    · rintro ⟨a,_,f,c,_⟩
      refine ⟨f,fun z => ?_⟩
      have h := (Personal.controller_missing x.actor x.associated).mpr z
      rw [(Personal.controller_iff _ _ a.person a.number).mpr c] at h
      contradiction

/- The onset and the next vowel must both survive in the actual word. -/
def Ready (s : Seam) := s.key = "nis" ∧ s.verb.take 3 = ['t','a','p']
def ta : Khar.Window := ⟨.p .t,some (.p .a)⟩

def release (s : Seam) : List Khar.Mark :=
  let tag := (['n','i'],B191.Phone.ru)
  if s.key == "nis" && s.verb.take 3 == ['t','a','p'] &&
     Pause.ruRun ⟨tag.1,'s',true,tag⟩ &&
     Pause.visargaRun ⟨tag.1,tag.2,Ru.atSite (some ta.right),tag.1 ++ ['ḥ']⟩
  then (Khar.resolve (fun _ => 0) ta).2 else []

-- connects: Panini.Certified.Pause | Panini.Whole.KharRank | dental | The tagged ending gives visarga before t. With a following vowel only the ordinary s proposal wins.
theorem dental (s : Seam) :
    release s = if s.key == "nis" && s.verb.take 3 == ['t','a','p'] then [.dental] else [] := by
  have ru : Pause.ruRun ⟨['n','i'],'s',true,(['n','i'],.ru)⟩ = true :=
    (Pause.exactRu.iff_spec _).mpr ⟨rfl,.inl rfl,rfl,rfl⟩
  have breath : Pause.visargaRun
      ⟨['n','i'],.ru,Ru.atSite (some ta.right),['n','i'] ++ ['ḥ']⟩ = true :=
    (Pause.exactVisarga.iff_spec _).mpr
      ⟨.inr rfl,.inr (.inl ⟨_,rfl,.inl ⟨_,_,rfl⟩⟩),rfl⟩
  have marks : (Khar.resolve (fun _ => 0) ta).2 = [.dental] := by
    rw [Khar.resolved]
    rfl
  simp only [release,ru,breath,Bool.and_true,marks]

def edge (s : Seam) (m : Khar.Mark) : SibilantLimits.Edge :=
  let x := match Khar.letter m with
    | .plain p => Retroflexion.Letter.simple p
    | _ => Retroflexion.Letter.visarga
  {site := {SibilantLimits.st (Retroflexion.lit .i) with focus := x},
   leftKey := s.key, next := .tap, repeatedHeating := repeats s.focus}

def sharp (s : Seam) (m : Khar.Mark) :=
  SibilantLimits.heat (edge s m)

theorem sharp_iff (s : Seam) (h : Ready s) :
    sharp s .dental = true ↔ ¬Iterated s.focus := by
  have k : SibilantLimits.FinalST (edge s .dental) := ⟨rfl,rfl,rfl,[],rfl⟩
  have r : Retroflexion.Result (edge s .dental).site .«ṣ» := rfl
  rw [sharp,SibilantLimits.exactHeat.iff_spec,SibilantLimits.HeatSpec]
  simp only [k,r,true_and,and_true]
  change (s.key = "nis" ∧ SibilantLimits.NextT.tap = .tap ∧ repeats s.focus = false) ↔ _
  simp [h.1,← Bool.not_eq_true,repeats_iff]

def stop (z : Sound) :=
  Consonants.runRetro ⟨.t,z,true,.pada .other,false,.«ṭ»⟩

theorem contact (b : Bool) :
    stop (if b then .«ṣ» else .s) = b := by
  rw [Bool.eq_iff_iff,stop,Consonants.exactRetroflex.iff_spec]
  cases b <;> simp [Consonants.retroSpec,Consonants.veto42,Consonants.veto43,
    Consonants.matchesRow,List.zip]

def heard (s : Seam) (m : Khar.Mark) : Sound × String :=
  let z : Sound := if sharp s m then .«ṣ» else .s
  let onset : Sound := if stop z then .«ṭ» else .t
  (z,"ni" ++ iast z ++ iast onset ++ String.mk (s.verb.drop 1))

def Outcome (s : Seam) (z : Sound) (w : String) :=
  (Iterated s.focus ∧ z = .s ∧ w = "nist" ++ String.mk (s.verb.drop 1)) ∨
  (¬Iterated s.focus ∧ z = .«ṣ» ∧ w = "niṣṭ" ++ String.mk (s.verb.drop 1))

-- connects: Panini.Certified.SibilantLimits | Panini.Certified.Consonants | priority | Only after testing the intended repetition on restored s may the following t assimilate to ṣ.
theorem priority (s : Seam) (h : Ready s) (z : Sound) (w : String) :
    (z,w) = heard s .dental ↔ Outcome s z w := by
  simp only [heard,contact,Outcome,Prod.mk.injEq]
  by_cases rep : Iterated s.focus
  · have k := Bool.eq_false_iff.mpr (mt (sharp_iff s h).mp (fun n => n rep))
    simp [k,rep,iast]
  · simp [(sharp_iff s h).mpr rep,rep,iast]

def last : Pass Seam Sound String where
  accepts := Ready
  allows s z w := Ready s ∧ Outcome s z w
  run s := (release s).map (heard s)
  checked := by
    intro s z w
    rw [dental]
    split
    · rename_i k
      have h : Ready s := by simpa [Ready] using k
      simp only [List.map_cons,List.map_nil,List.mem_singleton,priority s h,h,true_and]
    · rename_i k
      have h : ¬Ready s := by simpa [Ready] using k
      simp [h]
  progress := by
    intro s
    constructor
    · intro h
      exact ⟨(heard s .dental).1,(heard s .dental).2,h,(priority s h _ _).mp rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem safe : first.Feeds last := by
  rintro x a s ⟨_,_,rfl⟩
  exact ⟨rfl,rfl⟩

def grammar := first.chain last safe
def run (x : Input) := grammar.outputs x

theorem trace_iff (x : Input) (a : Personal.Agreement) (s : Seam) (z : Sound) (w : String) :
    ((a,s,z),w) ∈ grammar.run x ↔
      (Frame x ∧ Slot x a ∧ s = canonical x.expressed a) ∧ Ready s ∧ Outcome s z w :=
  grammar.checked _ _ _

theorem continues {x : Input} {a : Personal.Agreement} {s : Seam} (h : (a,s) ∈ first.run x) :
    ∃ z w, ((a,s,z),w) ∈ grammar.run x := first.continues last safe h

def Reading (x : Input) (w : String) :=
  Frame x ∧ ∃ a, Slot x a ∧
    ((Iterated x.expressed ∧ w = "nistap" ++ VerbalStem.expected .lat a .parasmai) ∨
     (¬Iterated x.expressed ∧ w = "niṣṭap" ++ VerbalStem.expected .lat a .parasmai))

-- connects: Panini.Grammar.Personal | Panini.Certified.SibilantLimits | sound_complete | Keep the thematic ending of the actual controller while the expressed fire contacts choose the internal cluster.
theorem sound_complete (x : Input) (w : String) : w ∈ run x ↔ Reading x w := by
  change w ∈ grammar.outputs x ↔ _
  rw [Pass.outputs,List.mem_map]
  constructor
  · rintro ⟨⟨⟨a,s,z⟩,u⟩,k,rfl⟩
    obtain ⟨⟨f,c,rfl⟩,_,e⟩ := (trace_iff ..).mp k
    refine ⟨f,a,c,?_⟩
    rcases e with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
    · exact .inl ⟨i,rfl⟩
    · exact .inr ⟨i,rfl⟩
  · rintro ⟨f,a,c,⟨i,rfl⟩ | ⟨i,rfl⟩⟩
    · exact ⟨((a,canonical x.expressed a,.s),_),
        (trace_iff ..).mpr ⟨⟨f,c,rfl⟩,⟨rfl,rfl⟩,.inl ⟨i,rfl,rfl⟩⟩,rfl⟩
    · exact ⟨((a,canonical x.expressed a,.«ṣ»),_),
        (trace_iff ..).mpr ⟨⟨f,c,rfl⟩,⟨rfl,rfl⟩,.inr ⟨i,rfl,rfl⟩⟩,rfl⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ run x := by
  change grammar.accepts x ↔ ∃ w, w ∈ grammar.outputs x
  rw [grammar.progress]
  simp only [Pass.realizes]
  exact exists_comm

/-- Agreement cannot obscure the intended repetition at this junction.
Testing the stop before the lexical edit would wrongly leave t in both cases. -/
theorem recover {x : Input} {w : String} (h : w ∈ run x) :
    (w.toList.take 4 = ['n','i','s','t'] ↔ Iterated x.expressed) ∧
    (w.toList.take 4 = ['n','i','ṣ','ṭ'] ↔ ¬Iterated x.expressed) := by
  obtain ⟨_,_,_,⟨i,rfl⟩ | ⟨i,rfl⟩⟩ := (sound_complete ..).mp h
  · change (['n','i','s','t'] = ['n','i','s','t'] ↔ _) ∧
      (['n','i','s','t'] = ['n','i','ṣ','ṭ'] ↔ _)
    simp [i]
  · change (['n','i','ṣ','ṭ'] = ['n','i','s','t'] ↔ _) ∧
      (['n','i','ṣ','ṭ'] = ['n','i','ṣ','ṭ'] ↔ _)
    simp [i]

/-- Two acyclic passes. All traversals are over the supplied finite lists,
with one controller candidate and at most one surviving mark. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  rw [run,grammar,Pass.outputs_chain]
  simp only [Pass.outputs,first,last]
  cases Personal.controller x.actor x.associated with
  | none => simp
  | some a =>
    simp only [Option.toList,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    split
    · simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        Pass.outputs,List.length_map,dental]
      split <;> decide
    · simp

def smith : Input :=
  {time := ⟨10,5,3,⟨8,none⟩,[]⟩, actor := ⟨7,1⟩, event := 4, links := [4],
   contacts := [11],expressed := ⟨11,[]⟩}

def twice : Input := {smith with contacts := [11,12],expressed := ⟨11,[12]⟩}

theorem attested : run smith = ["niṣṭapati"] ∧ run twice = ["nistapati"] := by
  exact ⟨rfl,rfl⟩

theorem predictions :
    run {twice with expressed := ⟨11,[11]⟩} = ["niṣṭapati"] ∧
    run {twice with actor := ⟨7,3⟩} = ["nistapanti"] ∧
    run {smith with actor := ⟨7,3⟩} = ["niṣṭapanti"] := by
  exact ⟨rfl,rfl,rfl⟩

theorem controls :
    run {smith with links := [5]} = [] ∧
    run {smith with expressed := ⟨11,[12]⟩} = [] ∧
    run {smith with current := some .yak} = [] ∧
    run {smith with actor := ⟨7,0⟩} = [] ∧
    "niṣtapati" ∉ run smith ∧ "niṣṭapati" ∉ run twice := by
  exact ⟨rfl,rfl,rfl,rfl,by rw [attested.1]; decide,by rw [attested.2]; decide⟩

end Panini.Whole.SibilantHeat
