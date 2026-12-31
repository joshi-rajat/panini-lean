import Panini.Whole.Pass
import Panini.Whole.PrefixStack
import Panini.Whole.RuFinish
import Panini.Certified.ActionNames
import Panini.Certified.VerbAlternation
import Panini.Certified.Absolutives
import Panini.Certified.ItMarkers
import Panini.Certified.Sandhi
import Panini.Derivation.Markers

/-!
# Action and conventional nonagent nouns with competing a-suffixes

Scope: ordinary nonfeminine, nonneuter derivation in the ac/ap domain
on śri, nī, bhū, kṣu and śru. One candidate pra, vi or ava, with
supplied reference and links to events. A detached item is outside
the derivative, as with the distinction between verbal pra and a
later independent compound in the discussion of prabhāva. Return
the preverb separately from the IAST stem, before prefix contact,
retroflexion (particularly pra + naya), inflection and pitch.

The intended meaning and conventional status are supplied. The quantity
reading belongs to the derivative itself. We follow the strict 3.3.19
naming reading of Certified.ActionNames. The domain excludes the special
non-name proposals, separate 3.3.113 uses such as naya, ud, pari,
pervasion, reciprocity, further lexical prescriptions and other
competing kṛt affixes. The model predicts within these assumptions.
It does not assert that every generated combination is attested.
No finite verb, motion-root ā substitution or locative compound is used.

Kāśikā on 3.3.18–20, 24–26 and 56–57 explicitly contrasts the bare
and pra forms, vi and the bare u-roots, and the ava exception for nī.
Its quantification rule displaces either of the two ordinary suffixes.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.57.htm
* https://avg-sanskrit.org/documents/सूत्र-सूचिः-part-iii/
For the ñit grade, ordinary grade and contact with the residual a:
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
-/

namespace Panini.Whole.ActionGhan
open Batch Certified Derivation
open ActionNouns (Meaning Preverb)

inductive Root where | sri | ni | bhu | ksu | sru
  deriving DecidableEq

def Root.key : Root → String
  | .sri => "śri" | .ni => "nī" | .bhu => "bhū" | .ksu => "kṣu" | .sru => "śru"

inductive Particle where | pra | vi | ava
  deriving DecidableEq

def Particle.key : Particle → String
  | .pra => "pra" | .vi => "vi" | .ava => "ava"

def Particle.code : Particle → Preverb
  | .pra => .pra | .vi => .vi | .ava => .ava

structure Link where
  word : Particle
  related : List Nat
  reference : Particles.Reference := .nonSubstantial

inductive Quantity where | plain | measure | count
  deriving DecidableEq

structure Input where
  root : Root
  event : Nat
  left : Option Link := none
  sense : Meaning := .action
  quantity : Quantity := .plain

def governs (x : Input) (l : Link) :=
  Stack.marked ⟨x.event,.other x.root.key,true⟩
    {word := l.word.key, related := l.related, reference := l.reference}

def governing (x : Input) :=
  (x.left.filter (governs x)).map Link.word

def Bound (x : Input) (l : Link) :=
  l.reference = .nonSubstantial ∧ x.event ∈ l.related

def Position (x : Input) (p : Option Particle) :=
  (p = none ∧ ∀ l, x.left = some l → ¬ Bound x l) ∨
  ∃ l, x.left = some l ∧ Bound x l ∧ p = some l.word

theorem position_iff (x : Input) (p : Option Particle) :
    Position x p ↔ p = governing x := by
  have eq (l : Link) : governs x l = true ↔ Bound x l := by
    have k : l.word.key ∈ B015.pradi := by cases l.word <;> decide
    simp [governs,Stack.marked_iff,Stack.Member,k,Bound]
  cases e : x.left with
  | none => simp [Position,governing,e]
  | some l =>
    by_cases h : Bound x l <;> simp [Position,governing,e,Option.filter,eq,h]

inductive Ending where | ghan | ac | ap
  deriving DecidableEq

def Ending.code : Ending → ActionNouns.Affix
  | .ghan => .ghan | .ac => .ac | .ap => .ap

def features : Quantity → List ActionNouns.Feature
  | .plain => [] | .measure => [.measure] | .count => [.count]

def request (x : Input) (p : Option Particle) (a : Ending) : ActionNouns.Query :=
  let ps := p.toList.map Particle.code
  ⟨{key := x.root.key, sounds := x.root.key, preverbs := ps,
     meaning := x.sense, facts := features x.quantity},⟨ps,x.root.key,a.code⟩⟩

def Nominal (m : Meaning) :=
  m = .action ∨ ∃ r, m = .participant r true ∧ r ≠ .agent

def permits (x : Input) (p : Option Particle) :=
  let q := request x p .ghan
  ActionNouns.action q || ActionNames.nonagentGrant (.grant q)

-- connects: Panini.Certified.ActionNouns | Panini.Certified.ActionNames | permits_iff | The same base and proposed ghañ enter the two alternative headings before any narrower exception.
theorem permits_iff (x : Input) (p : Option Particle) :
    permits x p = true ↔ Nominal x.sense := by
  have h (m : Meaning) : ActionNames.Nonagent m ↔
      ∃ r, m = .participant r true ∧ r ≠ .agent := by
    rw [← ActionNames.participant_iff]
    cases m with
    | participant r b => cases b <;> simp [ActionNames.participant]
    | _ => simp [ActionNames.participant]
  simp [permits,ActionNouns.exactAction.iff_spec,ActionNames.exactNonagent.iff_spec,
    ActionNouns.Event,ActionNames.NonagentReading,h,ActionNouns.Gives,
    ActionNouns.Result,request,Ending.code,Nominal]

/-- The sound-class competitor is identified before considering overrides. -/
def fallback (x : Input) (p : Option Particle) : Option Ending :=
  if ActionNouns.select ActionNouns.acEnding [.ac] (request x p .ac) then some .ac
  else if ActionNouns.select ActionNouns.apEnding [.ap] (request x p .ap) then some .ap
  else none

def IClass (r : Root) := r = .sri ∨ r = .ni

def Initial (r : Root) (a : Ending) :=
  (IClass r ∧ a = .ac) ∨ (¬ IClass r ∧ a = .ap)

theorem fallback_iff (x : Input) (p : Option Particle) (a : Ending)
    (d : Nominal x.sense) : fallback x p = some a ↔ Initial x.root a := by
  have i : ActionNouns.acEnding (request x p .ac).x = true ↔ IClass x.root := by
    change (ActionNouns.endsAt _ 'i' || ActionNouns.endsAt _ 'ī') = true ↔ _
    generalize e : x.root = r
    simp only [ActionNouns.endsAt, request, e]
    cases r <;> simp [IClass] <;> decide
  have u : ActionNouns.apEnding (request x p .ap).x = true ↔ ¬ IClass x.root := by
    simp only [ActionNouns.apEnding,List.any_cons,List.any_nil,ActionNouns.endsAt,request]
    cases x.root <;> simp [IClass] <;> decide
  have first : ActionNouns.select ActionNouns.acEnding [.ac] (request x p .ac) = true ↔
      IClass x.root := by
    rw [ActionNouns.exactAc.iff_spec,ActionNouns.AcReading]
    have h : ActionNouns.Ordinary (request x p .ac).x := d
    simp only [h, true_and, ← ActionNouns.ends_iff, ← Bool.or_eq_true]
    exact (and_iff_left ⟨rfl,rfl,rfl⟩).trans i
  have second : ActionNouns.select ActionNouns.apEnding [.ap] (request x p .ap) = true ↔
      ¬ IClass x.root := by
    rw [ActionNouns.exactAp.iff_spec,ActionNouns.ApReading]
    have h : ActionNouns.Ordinary (request x p .ap).x := d
    simp only [h,true_and,← ActionNouns.ends_iff]
    simp only [ActionNouns.apEnding,List.any_cons,List.any_nil,Bool.or_eq_true,
      Bool.false_eq_true,or_false] at u
    exact (and_iff_left ⟨rfl,rfl,rfl⟩).trans u
  by_cases h : IClass x.root <;> simp [fallback,first,second,h,Initial,eq_comm]

def overrides (x : Input) (p : Option Particle) (a : Ending) :=
  let q := request x p .ghan
  ActionNames.quantify ⟨q,.ordinary a.code⟩ ||
    ActionNouns.select ActionNouns.withoutPrefixTest [.ghan] q ||
    ActionNouns.select ActionNouns.apartTest [.ghan] q ||
    ActionNouns.select ActionNouns.leadingTest [.ghan] q

def Special (x : Input) (p : Option Particle) :=
  x.quantity = .measure ∨ x.quantity = .count ∨
  (p = none ∧ (x.root = .sri ∨ x.root = .ni ∨ x.root = .bhu)) ∨
  ((x.root = .ksu ∨ x.root = .sru) ∧ p = some .vi) ∨
  (x.root = .ni ∧ p = some .ava)

-- connects: Panini.Certified.ActionNames | Panini.Certified.ActionNouns | override_iff | The quantity test takes the actual ac or ap rival and shares its base and reading with the preverb-sensitive exceptions.
theorem override_iff (x : Input) (p : Option Particle) (a : Ending)
    (d : Nominal x.sense) (i : Initial x.root a) :
    overrides x p a = true ↔ Special x p := by
  let q := request x p .ghan
  have h : ActionNouns.Ordinary q.x := d
  have g : ActionNouns.Gives q .ghan := ⟨rfl,rfl,rfl⟩
  have prior : ActionNames.Default.ordinary a.code = .ordinary .ac ∨
      ActionNames.Default.ordinary a.code = .ordinary .ap := by
    rcases i with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  have facts : (.measure ∈ q.x.facts ∨ .count ∈ q.x.facts) ↔
      (x.quantity = .measure ∨ x.quantity = .count) := by
    change (.measure ∈ features x.quantity ∨ .count ∈ features x.quantity) ↔ _
    cases x.quantity <;> decide
  have keys : (q.x.key = "śri" ↔ x.root = .sri) ∧ (q.x.key = "nī" ↔ x.root = .ni) ∧
      (q.x.key = "bhū" ↔ x.root = .bhu) ∧ (q.x.key = "kṣu" ↔ x.root = .ksu) ∧
      (q.x.key = "śru" ↔ x.root = .sru) := by
    simp only [q,request]
    cases x.root <;> decide
  have pre : (q.x.preverbs = [] ↔ p = none) ∧
      (ActionNouns.With q.x .vi ↔ p = some .vi) ∧
      ((ActionNouns.With q.x .ava ∨ ActionNouns.With q.x .ud) ↔ p = some .ava) := by
    simp only [← ActionNouns.next_iff,ActionNouns.nextTo,q,request]
    cases p with
    | none => decide
    | some b => cases b <;> decide
  change (_ || _ || _ || _) = true ↔ _
  simp only [Bool.or_eq_true,ActionNames.exactMeasure.iff_spec,
    ActionNouns.exactWithoutPrefix.iff_spec,ActionNouns.exactApart.iff_spec,
    ActionNouns.exactLeading.iff_spec,ActionNames.Measure,ActionNouns.WithoutPrefixReading,
    ActionNouns.ApartReading,ActionNouns.LeadingReading]
  simp only [q] at h g facts keys pre
  simp only [prior,h,g,true_and,and_true,facts,keys.1,keys.2.1,keys.2.2.1,keys.2.2.2.1,
    keys.2.2.2.2,pre.1,pre.2.1,pre.2.2,Special,or_assoc]

structure Host where
  root : Root
  pre : Option Particle
  affix : Ending
  deriving DecidableEq

abbrev Trial := Option Particle × Ending

def choose (x : Input) : List (Trial × Host) :=
  let p := governing x
  if permits x p then
    (fallback x p).toList.map fun a =>
      ((p,a),⟨x.root,p,if overrides x p a then .ghan else a⟩)
  else []

def Choice (x : Input) (t : Trial) (h : Host) :=
  Nominal x.sense ∧ Position x t.1 ∧ Initial x.root t.2 ∧
    ((Special x t.1 ∧ h = ⟨x.root,t.1,.ghan⟩) ∨
     (¬ Special x t.1 ∧ h = ⟨x.root,t.1,t.2⟩))

-- connects: Panini.Whole.PrefixStack | Panini.Certified.ActionNouns | choice_iff | The actual attachment to this event can suppress a bare exception or license the vi and ava exceptions.
theorem choice_iff (x : Input) (t : Trial) (h : Host) :
    (t,h) ∈ choose x ↔ Choice x t h := by
  rcases t with ⟨p,a⟩
  by_cases d : Nominal x.sense
  · simp only [choose,permits_iff,d,if_true,List.mem_map,Option.mem_toList,
      Prod.mk.injEq,Choice,position_iff,true_and]
    constructor
    · rintro ⟨b,k,⟨rfl,rfl⟩,rfl⟩
      have i := (fallback_iff x _ b d).mp k
      refine ⟨rfl,i,?_⟩
      by_cases s : Special x (governing x) <;> simp [override_iff x _ b d i,s]
    · rintro ⟨rfl,i,e⟩
      refine ⟨a,(fallback_iff x _ a d).mpr i,⟨rfl,rfl⟩,?_⟩
      rcases e with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;> simp [override_iff x _ a d i,s]
  · simp [choose,permits_iff,d,Choice]

theorem choice_progress (x : Input) :
    Nominal x.sense ↔ ∃ t h, Choice x t h := by
  refine ⟨fun d => ?_, fun ⟨_,_,d,_⟩ => d⟩
  obtain ⟨a,i⟩ : ∃ a, Initial x.root a := by
    by_cases k : IClass x.root
    · exact ⟨.ac,.inl ⟨k,rfl⟩⟩
    · exact ⟨.ap,.inr ⟨k,rfl⟩⟩
  let p := governing x
  have j := (position_iff x p).mpr rfl
  by_cases s : Special x p
  · exact ⟨(p,a),_,d,j,i,.inl ⟨s,rfl⟩⟩
  · exact ⟨(p,a),_,d,j,i,.inr ⟨s,rfl⟩⟩

def select : Pass Input Trial Host where
  accepts x := Nominal x.sense
  allows := Choice
  run := choose
  checked := choice_iff
  progress := choice_progress

/-! Remove the teaching markers from the winning affix only. The text
survives to the vowel contact and the marker record to the grade test. -/

def gh : B008.Phone := .c (.stop .velar .voicedAsp)

def finalPhone : Ending → B008.Phone
  | .ghan => .c (.stop .palatal .nasal)
  | .ac => .c (.stop .palatal .voiceless)
  | .ap => .c (.stop .labial .voiceless)

def citation (a : Ending) : List B008.Phone :=
  (if a = .ghan then [gh] else []) ++ [B008.oral .a,finalPhone a]

def log (a : Ending) := Markers.parse (.affix false false) (citation a)
def tags (a : Ending) := (Markers.spell (Markers.deleted (log a))).data
def residue (a : Ending) := (Markers.spell (Markers.audible (log a))).data

def designation (a : Ending) : Absolutives.Designation :=
  {basis := .dhatoh, personal := none, markers := tags a, out := [.ardhadhatuka]}

def suffix (a : Ending) : VerbAlternation.Suffix :=
  {cls := if Absolutives.assigns (designation a) .ardhadhatuka then .ardha else .other
   text := residue a
   marks := (if (tags a).contains 'ñ' then [.ny] else []) ++
            (if (tags a).contains 'p' then [.p] else [])}

def MarkersOf (a : Ending) :=
  (a = .ghan → ItMarkers.startSpec ItMarkers.lashakuSpec
    {domain := .affix false false,text := citation a,pos := 0,span := [gh]}) ∧
  ItMarkers.finalSpec
    {domain := .affix false false,text := citation a,
     pos := (citation a).length - 1,span := [finalPhone a]} ∧
  ItMarkers.deletionSpec
    ⟨(if a = .ghan then [.it gh []] else []) ++
      [.sound (B008.oral .a),.it (finalPhone a) []],Markers.audible (log a)⟩ ∧
  Absolutives.RemainderSpec (designation a) ∧
  (suffix a).text = ['a'] ∧
  (VerbAlternation.Marked (suffix a) ↔ a = .ghan)

-- connects: Panini.Certified.ItMarkers | Panini.Certified.Absolutives | markers | The recorded losses of the selected suffix give the designation while all three audible residues coincide.
theorem markers (a : Ending) : MarkersOf a := by
  refine ⟨?_,(ItMarkers.exactFinal.iff_spec _).mp ?_,
    (ItMarkers.exactDeletion.iff_spec _).mp ?_,(Absolutives.exactRemainder.iff_spec _).mp ?_,?_,?_⟩
  · rintro rfl
    exact (ItMarkers.exactLashaku.iff_spec _).mp rfl
  · cases a <;> rfl
  · cases a <;> rfl
  · cases a <;> rfl
  · cases a <;> rfl
  · rw [← VerbAlternation.marked_iff]
    cases a <;> decide

def onset : Root → List Sound
  | .sri | .sru => [.«ś»,.r] | .ni => [.n] | .bhu => [.bh] | .ksu => [.k,.«ṣ»]

def nucleus : Root → Char
  | .sri => 'i' | .ni => 'I' | .bhu => 'U' | .ksu | .sru => 'u'

inductive Grade where | front | back | ai | au
  deriving DecidableEq

def Grade.sound : Grade → Sound
  | .front => .e | .back => .o | .ai => .ai | .au => .au

def high (r : Root) : Grade := if ['i','I'].contains (nucleus r) then .ai else .au
def low (r : Root) : Grade := if ['i','I'].contains (nucleus r) then .front else .back

def site (r : Root) (a : Ending) (e : Grade) : VerbAlternation.Site :=
  let lead := (onset r).map B175.code
  {left := lead, trial := nucleus r, right := [], a := suffix a,
   out := lead ++ [B175.code e.sound]}

def grade (r : Root) (a : Ending) : Option Grade :=
  if VerbAlternation.lastRun (site r a (high r)) then some (high r)
  else if VerbAlternation.regularRun (site r a (low r)) then some (low r)
  else none

def Graded (r : Root) (a : Ending) (e : Grade) :=
  VerbAlternation.Last (site r a e) ∨
    (¬ VerbAlternation.Marked (suffix a) ∧ VerbAlternation.Regular (site r a e))

theorem grade_iff (r : Root) (a : Ending) (e : Grade) :
    grade r a = some e ↔ Graded r a e := by
  rw [Graded,← VerbAlternation.exactLast.iff_spec,← VerbAlternation.exactRegular.iff_spec,
    ← VerbAlternation.marked_iff]
  cases r <;> cases a <;> cases e <;> decide

theorem total_grade (r : Root) (a : Ending) :
    grade r a = some (if a = .ghan then high r else low r) := by
  cases r <;> cases a <;> rfl

def rightVowel (a : Ending) : B126.Phone :=
  if (suffix a).text.head? = some 'a' then .p .a else .p .h

def change (e : Grade) (a : Ending) (out : B126.Form) : Sandhi.Window :=
  ⟨Sandhi.basic e.sound,.ordinary (rightVowel a),true,out.map Sandhi.Letter.ordinary⟩

def expand (e : Grade) (a : Ending) := B126.ecExpansion e.sound ++ [rightVowel a]

theorem contact_iff (e : Grade) (a : Ending) (out : B126.Form) :
    Sandhi.BeforeVowel Sandhi.ecRows (change e a out) ↔ out = expand e a := by
  let read : Sandhi.Letter → B126.Phone
    | .ordinary phoneme => phoneme
    | _ => .p .h
  have restore (z : B126.Form) : (z.map Sandhi.Letter.ordinary).map read = z := by
    induction z with
    | nil => rfl
    | cons u us ih => simp only [List.map_cons,ih]; rfl
  rw [← Sandhi.exactExpansion.iff_spec]
  have test : Sandhi.beforeVowel Sandhi.ec (change e a out) =
      [(expand e a).map Sandhi.Letter.ordinary].contains (out.map Sandhi.Letter.ordinary) := by
    cases e <;> cases a <;> rfl
  rw [test]
  simp only [List.contains_iff_mem,List.mem_singleton]
  constructor
  · intro h
    simpa only [restore] using congrArg (List.map read) h
  · exact congrArg (List.map _)

abbrev Stem := Option Particle × String

def write (r : Root) (out : B126.Form) :=
  Ru.spell ((onset r).map B126.Phone.p ++ out)

def form (h : Host) (e : Grade) : Stem := (h.pre,write h.root (expand e h.affix))

def Realization (h : Host) (e : Grade) (w : Stem) :=
  MarkersOf h.affix ∧ Graded h.root h.affix e ∧
  ∃ z, Sandhi.BeforeVowel Sandhi.ecRows (change e h.affix z) ∧
    w = (h.pre,write h.root z)

def realize (h : Host) := (grade h.root h.affix).toList.map fun e => (e,form h e)

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.Sandhi | realize_iff | Only the licensed grade meets the surviving a, so the two suffix histories give distinct expansion lengths.
theorem realize_iff (h : Host) (e : Grade) (w : Stem) :
    (e,w) ∈ realize h ↔ Realization h e w := by
  simp only [realize,List.mem_map,Option.mem_toList,Prod.mk.injEq,Realization,
    markers,true_and,contact_iff,grade_iff,form,exists_eq_left]
  constructor
  · rintro ⟨_,k,rfl,rfl⟩
    exact ⟨(grade_iff ..).mp k,rfl⟩
  · rintro ⟨k,rfl⟩
    exact ⟨_,(grade_iff ..).mpr k,rfl,rfl⟩

def finish : Pass Host Grade Stem where
  accepts _ := True
  allows := Realization
  run := realize
  checked := realize_iff
  progress h := by
    simp only [← realize_iff,realize,total_grade,Option.toList_some,List.map_cons,
      List.map_nil,List.mem_singleton,Prod.mk.injEq]
    exact ⟨fun _ => ⟨_,_,rfl,rfl⟩,fun _ => trivial⟩

theorem feeds : select.Feeds finish := fun _ _ _ _ => trivial

abbrev History := Trial × Host × Grade
def grammar := select.chain finish feeds

-- connects: Panini.Certified.ActionNouns | Panini.Certified.VerbAlternation | sound_complete | The sound-class rival survives exactly outside the stronger environments, and the actual winning suffix supplies the marker sequence tested for grade.
theorem sound_complete (x : Input) (t : Trial) (h : Host) (e : Grade) (w : Stem) :
    ((t,h,e),w) ∈ grammar.run x ↔ Choice x t h ∧ Realization h e w :=
  grammar.checked x (t,h,e) w

theorem continues {x : Input} {t : Trial} {h : Host} (k : (t,h) ∈ choose x) :
    ∃ e w, ((t,h,e),w) ∈ grammar.run x :=
  select.continues finish feeds k

theorem progress (x : Input) :
    Nominal x.sense ↔ ∃ path w, (path,w) ∈ grammar.run x := by
  simp only [grammar.checked]
  exact grammar.progress x

theorem bound (x : Input) : (grammar.run x).length ≤ 1 := by
  change ((choose x).flatMap fun (t,h) =>
    (realize h).map fun (e,w) => ((t,h,e),w)).length ≤ 1
  simp only [choose]
  split
  · cases fallback x (governing x) <;> simp [realize,total_grade]
  · simp

/-- A direct spelling criterion independent of affix parsing and grade
selection. The semantic and lexical alternatives determine the length. -/
def Surface (x : Input) (w : Stem) :=
  Nominal x.sense ∧ Position x w.1 ∧
  ((Special x w.1 ∧ w.2 = x.root.key.dropRight 1 ++
      (if x.root = .sri ∨ x.root = .ni then "āya" else "āva")) ∨
   (¬ Special x w.1 ∧ w.2 = x.root.key.dropRight 1 ++
      (if x.root = .sri ∨ x.root = .ni then "aya" else "ava")))

theorem realized_shape (h : Host) (w : Stem) :
    (∃ e, Realization h e w) ↔ w.1 = h.pre ∧
    w.2 = h.root.key.dropRight 1 ++
      (if h.affix = .ghan then
        (if h.root = .sri ∨ h.root = .ni then "āya" else "āva")
       else (if h.root = .sri ∨ h.root = .ni then "aya" else "ava")) := by
  rcases w with ⟨p,s⟩
  rcases h with ⟨r,q,a⟩
  simp only [Realization,markers,true_and,← grade_iff,total_grade,Option.some.injEq,
    contact_iff]
  have fixed (g : Grade) (P : Grade → Prop) : (∃ e, g = e ∧ P e) ↔ P g := by
    exact ⟨by rintro ⟨_,rfl,k⟩; exact k,fun k => ⟨_,rfl,k⟩⟩
  simp only [exists_eq_left,Prod.mk.injEq,fixed]
  cases r <;> cases a <;> rfl

theorem outputs_iff (x : Input) (w : Stem) : w ∈ grammar.outputs x ↔ Surface x w := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨⟨⟨p,a⟩,h,e⟩,⟨d,j,i,u⟩,v⟩
    dsimp only at u i j
    obtain ⟨t,b⟩ := (realized_shape h w).mp ⟨e,v⟩
    rcases u with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;> simp only [Surface,t]
    · exact ⟨d,j,.inl ⟨s,by simpa using b⟩⟩
    · have n : a ≠ .ghan := by rcases i with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
      exact ⟨d,j,.inr ⟨s,by simpa [n] using b⟩⟩
  · rintro ⟨d,j,u⟩
    obtain ⟨a,i⟩ : ∃ a, Initial x.root a := by
      by_cases k : IClass x.root
      · exact ⟨.ac,.inl ⟨k,rfl⟩⟩
      · exact ⟨.ap,.inr ⟨k,rfl⟩⟩
    rcases u with ⟨s,b⟩ | ⟨s,b⟩
    · obtain ⟨e,k⟩ := (realized_shape ⟨x.root,w.1,.ghan⟩ w).mpr ⟨rfl,by simpa using b⟩
      exact ⟨((w.1,a),_,e),⟨d,j,i,.inl ⟨s,rfl⟩⟩,k⟩
    · have n : a ≠ .ghan := by rcases i with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
      obtain ⟨e,k⟩ := (realized_shape ⟨x.root,w.1,a⟩ w).mpr ⟨rfl,by simpa [n] using b⟩
      exact ⟨((w.1,a),_,e),⟨d,j,i,.inr ⟨s,rfl⟩⟩,k⟩

def sample (r : Root) (p : Particle) : Input :=
  {root := r,event := 3,left := some {word := p,related := [1,3]}}

/-- The same spelling of the suffix before contact masks different grades.
The displaced suffix and the winning suffix both remain in the trace. -/
theorem witness :
    grammar.run (sample .ni .ava) =
      [(((some .ava,.ac),⟨.ni,some .ava,.ghan⟩,.ai),(some .ava,"nāya"))] ∧
    grammar.run (sample .ni .pra) =
      [(((some .pra,.ac),⟨.ni,some .pra,.ac⟩,.front),(some .pra,"naya"))] ∧
    grammar.run (sample .sru .vi) =
      [(((some .vi,.ap),⟨.sru,some .vi,.ghan⟩,.au),(some .vi,"śrāva"))] := by
  exact ⟨rfl,rfl,rfl⟩

theorem contrasts :
    grammar.outputs {root := .sri,event := 3} = [(none,"śrāya")] ∧
    grammar.outputs (sample .sri .pra) = [(some .pra,"śraya")] ∧
    grammar.outputs (sample .bhu .pra) = [(some .pra,"bhava")] ∧
    grammar.outputs {sample .bhu .pra with event := 2} = [(none,"bhāva")] ∧
    grammar.outputs (sample .ksu .vi) = [(some .vi,"kṣāva")] ∧
    grammar.outputs {root := .ksu,event := 3} = [(none,"kṣava")] ∧
    grammar.outputs (sample .sru .vi) = [(some .vi,"śrāva")] ∧
    grammar.outputs (sample .ni .ava) = [(some .ava,"nāya")] := by decide

theorem controls :
    (some .pra,"bhāva") ∉ grammar.outputs (sample .bhu .pra) ∧
    (some .vi,"śrava") ∉ grammar.outputs (sample .sru .vi) ∧
    grammar.outputs {sample .sru .vi with sense := .participant .agent true} = [] ∧
    grammar.outputs {sample .sru .vi with sense := .participant .instrument false} = [] ∧
    grammar.outputs {sample .sru .vi with sense := .participant .instrument true} =
      [(some .vi,"śrāva")] := by decide

theorem quantity_changes_grade :
    grammar.outputs (sample .ni .pra) = [(some .pra,"naya")] ∧
    grammar.outputs {sample .ni .pra with quantity := .count} = [(some .pra,"nāya")] ∧
    grammar.outputs {root := .sru,event := 3} = [(none,"śrava")] ∧
    grammar.outputs {root := .sru,event := 3,quantity := .measure} = [(none,"śrāva")] := by
  decide

end Panini.Whole.ActionGhan
