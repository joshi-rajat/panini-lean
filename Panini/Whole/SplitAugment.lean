import Panini.Whole.Pass
import Panini.Whole.BhujAugment
import Panini.Whole.CopyStop
import Panini.Certified.Nonfinite
import Panini.Certified.WordIdentity
import Panini.Certified.VerbAlternation
import Panini.Certified.FinalConsonants

/-!
# Which gerund distinguishes the two lubh entries?

The two lexical entries have the same recital. The caller supplies a
meaning, the available class lists and two participant/time records.
Dhātupāṭha 4.153 (greed) and 6.25 (throwing into disorder)
https://thevyasa.in/dhatupatha/
https://sanskritdocuments.org/doc_z_misc_major_works/dhatupatha.html

One unprefixed nonrepeated qualifying action, ordinary speech, no
upapadas. Its inclusive interval must end before the main action.
The output stops at the isolated gerund, with no accent or external
junction. No inference of the speaker's intention from an unanalysed
text, no other senses, niṣṭhā, lyap, or denominatives. The book and
event data in the examples are tests, not quotations.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.21.htm

Follow Kāśikā, Nyāsa and Bālamanoramā on 7.2.54, reading vimohane
despite the web page title. Kāśikā gives lubhitvā and lobhitvā under
the special reading. Its closing contrast together with Nyāsa gives
the ordinary option in greed, including lubdhvā. Bālamanoramā identifies
the two classes. We generate the actual ktvā, unlike the independent
test for niṣṭhā on other roots in SuffixIt.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.48.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.54.htm

Nyāsa on 7.2.54 explains both grades by 1.2.26. Here the surviving
marker restricts a light u, and lack of iṭ exposes bh to the dental.
Use the single-consonant reading of Śākalya. Nyāsa on 8.4.53 explains
the same ordered contact for labdhā.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.26.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.5.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.40.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.51.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.53.htm
-/

namespace Panini.Whole.SplitAugment
open Batch Certified Derivation Grammar

inductive Reading where
  | greed | disorder
  deriving DecidableEq

def recital : List B008.Phone := [.c .l,.v .u .udatta false,Bhuj.bha]
def entry : ItMarkers.Lexeme := ⟨"lubh",recital ++ [Bhuj.note]⟩
def log := Markers.parse .root entry.citation

def project : B008.Phone → Option Sound
  | .c .l => some .l
  | .v .u _ false => some .u
  | .c (.stop .labial .voicedAsp) => some .bh
  | _ => none

def sounds := (Markers.audible log).filterMap project
def slp := sounds.map B175.code

theorem radical :
    ItMarkers.nasalSpec {domain := .root,text := entry.citation,pos := 3,span := [Bhuj.note]} ∧
    ItMarkers.deletionSpec ⟨recital.map ItMarkers.Block.sound ++ [.it Bhuj.note []],
      Markers.audible log⟩ ∧
    (Markers.audible log).map project = sounds.map some ∧ sounds = [.l,.u,.bh] :=
  ⟨(ItMarkers.exactNasal.iff_spec _).mp rfl,
   (ItMarkers.exactDeletion.iff_spec _).mp rfl,rfl,rfl⟩

structure Input where
  reading : Reading
  divadi : List ItMarkers.Lexeme
  tudadi : List ItMarkers.Lexeme
  agent : Nat
  mainAgent : Nat
  start : Nat
  finish : Nat
  mainStart : Nat

def row (x : Input) :=
  match x.reading with
  | .greed => x.divadi
  | .disorder => x.tudadi

def Scope (x : Input) :=
  entry ∈ row x ∧ x.start ≤ x.finish ∧ x.agent = x.mainAgent ∧ x.finish < x.mainStart

def sequence (x : Input) : Nonfinite.Sequence :=
  let code := if x.reading = .greed then 4153 else 6025
  let base : Nonfinite.Input := {root := .other code,out := .defer}
  {i := {base with out := .build (Nonfinite.attach base .ktva)},
   agent := x.agent,mainAgent := x.mainAgent,time := x.finish,mainTime := x.mainStart}

def readGrant : Nonfinite.Result → Option Bhuj.Suffix
  | .build [.base _,.affix .ktva] => some .ktva
  | _ => none

def issues (x : Input) := Bhuj.listed (row x) entry && decide (x.start ≤ x.finish) &&
  Nonfinite.earlier (sequence x)

def select (x : Input) :=
  if issues x then readGrant (sequence x).i.out else none

-- connects: Panini.Whole.BhujRoots | Panini.Certified.Nonfinite | issue_iff | The action must occupy the class row for its reading and the earlier time slot of its own agent.
theorem issue_iff (x : Input) : issues x = true ↔ Scope x := by
  rw [issues,Bool.and_eq_true,Bool.and_eq_true,Bhuj.root,Nonfinite.exactEarlier.iff_spec]
  simp [Nonfinite.EarlierSpec,Nonfinite.Prior,Nonfinite.Takes,Nonfinite.Form,
    Nonfinite.attach,sequence,Scope,and_assoc]

theorem grant (x : Input) : readGrant (sequence x).i.out = some .ktva := rfl

/-! The result of the grant provides the initial, tail, identification,
and class. Test for the special license once on its positive candidate
before filtering either alternative. Otherwise the general option could
silently reintroduce a bare suffix after a mandatory insertion. -/

def text (s : Bhuj.Suffix) (i : Bool) :=
  (if i then ['i'] else []) ++ Bhuj.slp s

def secondary (s : Bhuj.Suffix) := Absolutives.assigns (Bhuj.designation s) .ardhadhatuka

def site (r : Reading) (s : Bhuj.Suffix) (i : Bool) : AugmentChoices.Query :=
  {root := String.mk slp,onset := Bhuj.initial s,tail := Bhuj.rest s,out := text s i,
   category := if secondary s then .ardha else .other,
   affix := if s = .ktva then .ktva else .other,
   gana := if r = .disorder then 6 else 4,
   sense := if r = .disorder then .confusion else .other}

open AugmentChoices in
def permit (r : Reading) (s : Bhuj.Suffix) (i : Bool) :=
  if lubhConfusionRun (site r s true) then lubhConfusionRun (site r s i)
  else dentalRun (site r s i)

theorem classed : secondary .ktva = true :=
  (Absolutives.exactRemainder.iff_spec _).mpr (Bhuj.affix .ktva).2.2.2.2.2.2

open AugmentChoices in
theorem dentalOption (r : Reading) (i : Bool) : dentalRun (site r .ktva i) = true := by
  rw [exactDental.iff_spec]
  have key : (site r .ktva i).root = "luB" := by
    change String.mk (sounds.map B175.code) = _
    rw [radical.2.2.2]
    rfl
  refine ⟨⟨rfl,?_,?_⟩,rfl,.inr (.inr (.inl key)),?_⟩
  · change (if secondary .ktva then Category.ardha else .other) = .ardha
    exact if_pos classed
  · change 't' ∈ "vrlYmNRnJBGQDjbgqdKPCWTcwtkpSzsh".toList
    decide
  · cases i
    · exact .inl rfl
    · exact .inr rfl

open AugmentChoices in
theorem mandatory (r : Reading) (i : Bool) :
    lubhConfusionRun (site r .ktva i) = true ↔ r = .disorder ∧ i = true := by
  have h := ((exactDental.iff_spec _).mp (dentalOption r i)).1
  rw [exactLubhConfusion.iff_spec,LubhConfusion,KSite,and_iff_right h]
  have key : (site r .ktva i).root = "luB" := rfl
  have aff : (site r .ktva i).affix = .ktva := rfl
  have short : Short (site r .ktva i) ↔ i = true := by
    change text .ktva i = ['i','t','v','A'] ↔ _
    cases i <;> decide
  simp only [key,aff,short,true_or,true_and]
  cases r <;> simp [site]

-- connects: Panini.Whole.BhujSuffix | Panini.Certified.AugmentChoices | priority | The residual t of the issued ārdhadhātuka grants both candidates until vimohana selects just one.
theorem priority (r : Reading) (i : Bool) :
    permit r .ktva i = true ↔ r = .greed ∨ i = true := by
  unfold permit
  split
  · rename_i h
    have d := ((mandatory r true).mp h).1
    rw [mandatory,d]
    simp
  · rename_i h
    rw [mandatory] at h
    rw [dentalOption]
    cases r <;> simp_all

/-! The general 1.2.18 suppression reads the actual augment. The u of
lubh and the last bh permit the positive branch of 1.2.26 as well. -/

def request (i k : Bool) : WordIdentity.Request :=
  ⟨some {entry := .other,phonemes := sounds},.ktva,(Bhuj.suppress i).front,
    .other,if k then .kit else .nonKit⟩

open WordIdentity in
def retain (s : Bhuj.Suffix) (i k : Bool) :=
  answer [.san,.ktva] (fun r _ => ralTest r) true (request i k) ||
    (k == ((Bhuj.tags s).contains 'k' && !Retention.suppress (Bhuj.suppress i)))

open WordIdentity in
theorem ral (i k : Bool) : ralSpec (request i k) ↔ i = true := by
  have shape : After (request i k) RalShape := by
    refine ⟨{entry := .other,phonemes := sounds},rfl,?_,?_⟩
    · exact ⟨.l,[.u,.bh],radical.2.2.2,by unfold Retention.consonant; decide⟩
    · exact ⟨[.l],.u,.bh,radical.2.2.2,.inl rfl,by unfold Retention.consonant; decide⟩
  have status : Choice (request i k) := by
    cases k
    · exact .inr rfl
    · exact .inl rfl
  have suff : (request i k).suffix = .ktva := rfl
  simp only [ralSpec,shape,status,suff,or_true,and_true]
  change (Bhuj.suppress i).front = .itAugment ↔ _
  cases i <;> decide

-- connects: Panini.Whole.BhujAugment | Panini.Certified.WordIdentity | effective | The seṭ ktvā that suffers ordinary suppression can regain k through the shape of the preceding root.
theorem effective (i k : Bool) : retain .ktva i k = true ↔ i = true ∨ k = true := by
  have loss := (Retention.exactLoss.iff_spec (Bhuj.suppress i)).trans (Bhuj.hypothetical i)
  have tags : Bhuj.tags .ktva = ['k'] := (Bhuj.affix .ktva).2.2.2.1
  rw [retain,Bool.or_eq_true,WordIdentity.exactRal.iff_spec,ral,tags]
  cases h : Retention.suppress (Bhuj.suppress i) <;> cases i <;> cases k <;>
    simp [h] at loss ⊢

/-! Guṇa reads the effective mark. For the contact rules only the
spoken suffix remains. Keep the entire joint between both operations. -/

def gradeSite (s : Bhuj.Suffix) (i k : Bool) : VerbAlternation.Site :=
  {left := slp.take 1,trial := 'u',right := slp.drop 2,
   a := {cls := if secondary s then .ardha else .other,
         text := text s i,marks := if k then [.k] else []},
   out := slp.take 1 ++ B175.guna 'u' ++ slp.drop 2}

def stem (s : Bhuj.Suffix) (i k : Bool) :=
  let q := gradeSite s i k
  if VerbAlternation.internalRun q then q.out else slp

open VerbAlternation in
theorem grade_iff (i k : Bool) :
    internalRun (gradeSite .ktva i k) = true ↔ k = false := by
  have light : Light (gradeSite .ktva i k) :=
    ⟨.inr (.inl rfl),'B',by decide,rfl⟩
  have later : Graded (gradeSite .ktva i k) :=
    ⟨['o'],.inr (.inl ⟨.inl rfl,rfl⟩),rfl⟩
  rw [exactInternal.iff_spec]
  simp only [Internal,light,later,true_or,and_true]
  cases k <;> simp [Free,Verbal,gradeSite,classed]

def joint (s : Bhuj.Suffix) (i k : Bool) : B187.Joint :=
  let u := stem s i k
  ⟨u.dropLast,u.getLast?.getD '?',text s i⟩

def vowel (k : Bool) := if k then 'u' else 'o'

theorem joint_eq (i k : Bool) :
    joint .ktva i k = ⟨['l',vowel k],'B',text .ktva i⟩ := by
  simp only [joint,stem,grade_iff]
  cases k <;> rfl

def proposal (s : Bhuj.Suffix) (i k : Bool) :
    FinalConsonants.Proposal FinalConsonants.Site B187.Joint :=
  let j := joint s i k
  ⟨⟨j,some (String.mk slp),false⟩,{j with right := 'D' :: j.right.tail}⟩

def dental (s : Bhuj.Suffix) (i k : Bool) :=
  FinalConsonants.test FinalConsonants.dentalActions (proposal s i k)

def changed (s : Bhuj.Suffix) (i k : Bool) :=
  if dental s i k then (proposal s i k).out else joint s i k

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.FinalConsonants | contact_iff | Both grades retain bh. Only an unaugmented right member can trigger the following dental change.
theorem contact_iff (i k : Bool) : dental .ktva i k = true ↔ i = false := by
  rw [dental,FinalConsonants.exactDental.iff_spec]
  simp only [FinalConsonants.dentalSpec,proposal,joint_eq]
  cases i
  · exact iff_of_true ⟨by decide,by decide,'t',['v','A'],rfl,.inl rfl,rfl⟩ rfl
  · refine iff_of_false (fun h => ?_) (by decide)
    obtain ⟨_,_,c,cs,eq,hc,_⟩ := h
    change ['i','t','v','A'] = c :: cs at eq
    cases eq
    exact (by decide : ¬ ('i' = 't' ∨ 'i' = 'T')) hc

def remaining (i : Bool) : List Char :=
  if i then ['i','t','v','A'] else ['D','v','A']

theorem changed_eq (i k : Bool) :
    changed .ktva i k = ⟨['l',vowel k],'B',remaining i⟩ := by
  simp only [changed,contact_iff,proposal,joint_eq]
  cases i <;> rfl

/-- Only the adjacent sound can condition jaś. Keep vowel length in
the unexamined tail instead of projecting it to a short representative. -/
def next (j : B187.Joint) := (j.right.take 1).filterMap Phonemes.readSound?
def left (j : B187.Joint) := (Phonemes.readSound? j.last).getD .h
def stop (j : B187.Joint) := CopyStop.move (left j) (next j)

-- connects: Panini.Certified.FinalConsonants | Panini.Whole.CopyStop | stop_eq | The dh created by t substitution, and only that dh, places bh before a voiced stop.
theorem stop_eq (i k : Bool) :
    stop (changed .ktva i k) = if i then .bh else .b := by
  rw [stop,changed_eq,CopyStop.move_iff]
  cases i
  · exact .inl ((ConsonantChoice.exactBeforeVoiced.iff_spec _).mp rfl)
  · refine .inr ⟨rfl,fun z h => ?_⟩
    obtain ⟨onset,rest,e,m⟩ := h.1
    change [Sound.i] = onset :: rest at e
    cases e
    exact (by decide : Sound.i ∉ [.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d]) m

def readWord (s : Bhuj.Suffix) (i k : Bool) : Option String :=
  let j := changed s i k
  Phonemes.slpToIAST? (String.mk (j.lead ++ B175.code (stop j) :: j.right))

def spelling (i k : Bool) :=
  "l" ++ (if k then "u" else "o") ++ (if i then "bhit" else "bdh") ++ "vā"

theorem spoken (i k : Bool) : readWord .ktva i k = some (spelling i k) := by
  simp only [readWord,stop_eq,changed_eq]
  cases i <;> cases k <;> rfl

/-! In the recorded path the first bit is insertion, the second is
effective kit. Neither is requested of the caller. The specification
uses the event conditions, two necessary disjunctions and the surface
segments. It makes no reference to the search or its local testers. -/

abbrev Path := Bool × Bool

def Evidence (x : Input) (p : Path) (w : String) :=
  Scope x ∧ (x.reading = .greed ∨ p.1 = true) ∧ (p.1 = true ∨ p.2 = true) ∧
    w = spelling p.1 p.2

def trials : List Path := [false,true].flatMap fun i => [true,false].map (i,·)

def variants (r : Reading) (s : Bhuj.Suffix) : List (Path × String) :=
  (trials.filter fun p => permit r s p.1 && retain s p.1 p.2).filterMap fun p =>
    (readWord s p.1 p.2).map (fun w => (p,w))

def run (x : Input) :=
  match select x with
  | some s => variants x.reading s
  | none => []

theorem variants_iff (r : Reading) (p : Path) (w : String) :
    (p,w) ∈ variants r .ktva ↔
      (r = .greed ∨ p.1 = true) ∧ (p.1 = true ∨ p.2 = true) ∧ w = spelling p.1 p.2 := by
  have all (q : Path) : q ∈ trials := by
    rcases q with ⟨i,k⟩
    cases i <;> cases k <;> decide
  rw [variants,List.mem_filterMap]
  constructor
  · rintro ⟨q,m,e⟩
    have t := (Bool.and_eq_true _ _).mp (List.mem_filter.mp m).2
    rw [spoken] at e
    change some (q,spelling q.1 q.2) = some (p,w) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨(priority ..).mp t.1,(effective ..).mp t.2,rfl⟩
  · rintro ⟨a,b,rfl⟩
    refine ⟨p,List.mem_filter.mpr ⟨all p,?_⟩,?_⟩
    · exact (Bool.and_eq_true _ _).mpr ⟨(priority ..).mpr a,(effective ..).mpr b⟩
    · rw [spoken]
      rfl

-- connects: Panini.Certified.Nonfinite | Panini.Certified.AugmentChoices | sound_complete | Feed the actually selected ktvā to the lexical iṭ competition.
-- connects: Panini.Certified.WordIdentity | Panini.Certified.VerbAlternation | sound_complete | The independently recovered status of the same ktvā determines the strength of u.
-- connects: Panini.Certified.AugmentChoices | Panini.Certified.ConsonantChoice | sound_complete | The veto on an augmentless disorder reading removes the only branch that could pronounce b.
theorem sound_complete (x : Input) (p : Path) (w : String) :
    (p,w) ∈ run x ↔ Evidence x p w := by
  by_cases h : issues x = true
  · simp [run,select,h,grant,variants_iff,Evidence,(issue_iff x).mp h]
  · simp [run,select,h,Evidence,← issue_iff]

theorem progress (x : Input) : Scope x ↔ ∃ p w, Evidence x p w := by
  constructor
  · exact fun h => ⟨(true,true),"lubhitvā",h,.inr rfl,.inl rfl,rfl⟩
  · exact fun ⟨_,_,h⟩ => h.1

def grammar : Pass Input Path String where
  accepts := Scope
  allows := Evidence
  run := run
  checked := sound_complete
  progress := progress

theorem forms_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Scope x ∧
      (w = "lubhitvā" ∨ w = "lobhitvā" ∨ (x.reading = .greed ∧ w = "lubdhvā")) := by
  rw [Pass.realizes]
  change (∃ p, Evidence x p w) ↔ _
  constructor
  · rintro ⟨⟨i,k⟩,h,a,b,rfl⟩
    refine ⟨h,?_⟩
    cases i
    · have m : k = true := b.resolve_left Bool.false_ne_true
      subst k
      exact .inr (.inr ⟨a.resolve_right Bool.false_ne_true,rfl⟩)
    · cases k
      · exact .inr (.inl rfl)
      · exact .inl rfl
  · rintro ⟨h,rfl | rfl | ⟨g,rfl⟩⟩
    · exact ⟨(true,true),h,.inr rfl,.inl rfl,rfl⟩
    · exact ⟨(true,false),h,.inr rfl,.inl rfl,rfl⟩
    · exact ⟨(false,true),h,.inl g,.inr rfl,rfl⟩

/-- The only discriminating spelling identifies the divādi reading.
Both augmented spellings survive irrespective of the intended sense. -/
theorem contrast (x : Input) :
    ("lubdhvā" ∈ grammar.outputs x ↔ Scope x ∧ x.reading = .greed) ∧
    ("lubhitvā" ∈ grammar.outputs x ↔ Scope x) ∧
    ("lobhitvā" ∈ grammar.outputs x ↔ Scope x) := by
  simp [forms_iff]

/-- Termination uses a finite search in the supplied row, then four
trials, each a fixed number of nonrecursive operations on bounded
phoneme strings. Exactly three or two histories survive a valid input. -/
theorem bound (x : Input) :
    (run x).length = (if issues x then (if x.reading = .greed then 3 else 2) else 0) ∧
    (run x).length ≤ 3 := by
  by_cases h : issues x = true
  · simp only [run,select,h,if_true,grant]
    cases x.reading <;> exact ⟨rfl,by decide⟩
  · simp [run,select,h]

def sample (r : Reading) : Input := ⟨r,[entry],[entry],3,3,0,2,4⟩

theorem attestations :
    grammar.outputs (sample .disorder) = ["lubhitvā","lobhitvā"] ∧
    grammar.outputs (sample .greed) = ["lubdhvā","lubhitvā","lobhitvā"] :=
  ⟨rfl,rfl⟩

theorem controls :
    "lubdhvā" ∉ grammar.outputs (sample .disorder) ∧
    "lobdhvā" ∉ grammar.outputs (sample .greed) ∧
    "lubhtvā" ∉ grammar.outputs (sample .greed) ∧
    grammar.outputs {sample .greed with divadi := []} = [] ∧
    grammar.outputs {sample .disorder with mainAgent := 5} = [] ∧
    grammar.outputs {sample .disorder with mainStart := 2} = [] := by
  rw [attestations.1,attestations.2]
  exact ⟨by decide,by decide,by decide,rfl,rfl,rfl⟩

end Panini.Whole.SplitAugment
