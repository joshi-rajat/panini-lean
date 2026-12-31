import Panini.Whole.ObjectsFromEvents
import Panini.Whole.Dependent
import Panini.Whole.DigStem
import Panini.Whole.StriyaGround
import Panini.Whole.ClassStem
import Panini.Whole.EndTone
import Panini.Whole.PitchControl
import Panini.Certified.AccentRemainders
import Panini.Certified.FinalAccent
import Panini.Certified.WordEndings

/-!
# What is piled, and the piling of it

For transitive unprefixed ciñ, derive the object from the builder's
ranking. In the ritual reading require brickwork at this event and a
site intended to hold the specified fire. The fire and the site are
distinct. The choice between naming the object and naming the activity
changes both the history of t and the accent of the common inner citya.

AgentNouns.fire_contrast starts with a supplied interpretation and
compares unaccented strings. Here an action needs the genitive of its
own object. Competing expressions and an outstanding agent can remove
that support. We follow Tattvabodhinī on 3.1.132, in particular the
Śabdakaustubha reading it reports. For the altar kyap displaces yat,
with regular tuk. For the action ya has explicit tuk, with final accent.
We omit the competing ṇyat account. Bālamanoramā supplies the genitive
agni and conventional feminine use. Tattvabodhinī at 131 distinguishes
the brick site from the flame. Kāśikā at 97 and 132 contrasts ceyam.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.131.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.132.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.97.htm

For the action we test a prospective kṛtya head through the inclusive
end of the heading, and use the two-role restriction in Dependent.
An agent counts only as an additional syntactic dependent, separately
from the actor required to identify the object. The controls with
additional dependents are conditional predictions of that analysis.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.95.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.71.htm

Reuse the grade and tuk tests of DigStem at the simple c + i edge.
No generalization of its lexical selection is assumed. For the fixed
action retain prescribed cit. The common residue ya alone cannot
determine affix pitch. For the joined name, retain the kṛt member's
pitch and merge the suffix vowel with low feminine ā internally.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.162.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.213.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.139.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.6.htm

Assume analyzed participant IDs, intentions, construction facts and
lexical labels. Only the conventional joined action term with a single
agni is returned. Its tatpuruṣa status and internal case loss are taken
as given once that construction is licensed. No other affix competition,
preverbs, Vedic alternatives, inflection, or dependent pitch. Results
are IAST stems and one independent pitch entry per vowel. Refusal of a
reading concerns only this projection.
-/

namespace Panini.Whole.AltarYa
open Batch Certified Derivation
open B132 (Pattern)
open CaseAssignment (Unexpressed)

inductive Focus where
  | product | action
  deriving DecidableEq

structure Scene where
  event : Nat
  builder : Nat
  site : Nat
  people : B015.Scene
  aims : Nat → Relations.Scale
  focus : Focus
  /-- None positively specifies secular use. A failed ritual analysis
      cannot fall back to that reading. -/
  fire : Option Nat
  brickwork : List (Nat × Nat) := []
  supports : List (Nat × Nat) := []
  labels : List (Nat × String) := []
  expressed : List CaseAssignment.Expression := []
  siblings : List CaseAssignment.Slot := []

def project (x : Scene) : ObjectsFromEvents.Action :=
  {scene := x.people, token := x.event, target := x.site,
   grounds := .effects .other x.builder x.aims [] [],
   wording := .derived, marks := x.expressed}

def intended (x : Scene) :=
  x.builder != x.site && ObjectsFromEvents.offered (project x)

def ObjectOf (x : Scene) :=
  x.builder ≠ x.site ∧ x.site ∈ x.people.participants ∧
  Relations.Principal x.people x.builder ∧ 0 < x.aims x.builder x.site ∧
    ∀ y ∈ x.people.participants, x.aims x.builder y ≤ x.aims x.builder x.site

theorem intended_iff (x : Scene) : intended x = true ↔ ObjectOf x := by
  simp [intended,ObjectsFromEvents.offered_iff,ObjectsFromEvents.Supported,
    ObjectsFromEvents.Mimics,project,ObjectOf]

def ritual (x : Scene) :=
  x.fire.any fun f => x.site != f && x.brickwork.contains (x.event,x.site) &&
    x.supports.contains (x.site,f)

def Altar (x : Scene) :=
  ∃ f, x.fire = some f ∧ x.site ≠ f ∧ (x.event,x.site) ∈ x.brickwork ∧
    (x.site,f) ∈ x.supports

theorem ritual_iff (x : Scene) : ritual x = true ↔ Altar x := by
  cases h : x.fire <;> simp [ritual,Altar,h,and_assoc]

def argument (x : Scene) : CaseAssignment.Argument :=
  (ObjectsFromEvents.act (project x)).arg

def facts (x : Scene) : Dependent.Facts :=
  {g := {head := {affix := .krtya, reversed := ['a','y'], root := "ciñ"},
         argument := argument x, others := x.siblings}}

def genitive (x : Scene) :=
  x.labels.contains (x.site,"agni") && Dependent.gen (facts x) .sg

def Companion (x : Scene) :=
  (x.site,"agni") ∈ x.labels ∧ Unexpressed (argument x) ∧
    ¬ ∃ s ∈ x.siblings, s.predicate = x.event ∧
      Unexpressed ⟨s,x.expressed⟩ ∧ s.role = .agent

-- connects: Panini.Whole.ObjectsFromEvents | Panini.Whole.Dependent | genitive_iff | The prospective action head needs the object genitive at this very predicate, with no open agent competing there.
theorem genitive_iff (x : Scene) : genitive x = true ↔ Companion x := by
  simp [genitive,Dependent.gen_iff,Dependent.Genitive,Dependent.Eligible,
    Dependent.Restored,Dependent.Survives,Dependent.Blocked,Dependent.Priority,
    Dependent.Special,Dependent.coarse,CaseOptions.Participant,CaseOptions.Prohibited,
    CaseOptions.Opposed,facts,Companion,argument,ObjectsFromEvents.act,project]

/-! ## The two exceptional analyses and the live default -/

inductive Ending where
  | object (s : DigStem.Suffix) | action
  deriving DecidableEq

def citation : Ending → String
  | .object s => DigStem.name s
  | .action => "ya"

def fixed : Ending → Option String
  | .object _ => none
  | .action => some "cit"

def role : Ending → KrtFormation.Role
  | .object _ => .object
  | .action => .action

def entry (x : Scene) : KrtFormation.Input :=
  {key := "ciñ", sounds := [.c "c",.i],
   companion := if x.focus = .action ∧ genitive x then some (.nominal "agni" 6) else none,
   gender := if x.focus = .action then .f else if ritual x then .m else .n,
   meaning := if ritual x then
     (if x.focus = .product then .fireAltar else .altarConstruction)
     else .unspecified}

def marked (x : Scene) (e : Ending) :=
  KrtFormation.assemble (entry x) (role e) (citation e) (fixed e)

def special (x : Scene) (e : Ending) :=
  KrtFormation.run KrtFormation.building ⟨entry x,marked x e⟩

def regular (x : Scene) :=
  KrtFormation.run KrtFormation.vowelYat ⟨entry x,marked x (.object .yat)⟩

theorem regular_offer (x : Scene) : regular x = true := by
  rw [regular,KrtFormation.exactVowel.iff_spec,← KrtFormation.regular_iff]
  exact ⟨⟨[.c "c"],.i,rfl,by intro k h; cases h⟩,rfl⟩

theorem product_iff (x : Scene) :
    special x (.object .kyap) = true ↔ x.focus = .product ∧ Altar x := by
  rw [special,KrtFormation.exactBuilding.iff_spec]
  have no : ¬ KrtFormation.Parses ⟨entry x,marked x (.object .kyap)⟩
      .action "ya" (some "cit") := fun h =>
    (by decide : KrtFormation.Role.object ≠ .action) h.2.1
  have yes : KrtFormation.Parses ⟨entry x,marked x (.object .kyap)⟩
      .object "kyap" := (KrtFormation.parses_iff ..).mp rfl
  simp only [KrtFormation.Building,no,yes,and_false,or_false,and_true]
  cases h : x.focus <;> by_cases a : Altar x <;> simp [entry,h,ritual_iff,a]

theorem action_iff (x : Scene) :
    special x .action = true ↔ x.focus = .action ∧ Altar x ∧ Companion x := by
  rw [special,KrtFormation.exactBuilding.iff_spec]
  have no : ¬ KrtFormation.Parses ⟨entry x,marked x .action⟩ .object "kyap" :=
    fun h => (by decide : KrtFormation.Role.action ≠ .object) h.2.1
  have yes : KrtFormation.Parses ⟨entry x,marked x .action⟩
      .action "ya" (some "cit") := (KrtFormation.parses_iff ..).mp rfl
  simp only [KrtFormation.Building,no,yes,and_false,false_or,and_true]
  cases h : x.focus <;> by_cases a : Altar x <;>
    simp [entry,h,ritual_iff,genitive_iff,a]

def choose (x : Scene) : Option Ending :=
  if intended x && (x.fire.isNone || ritual x) then
    match x.focus with
    | .product =>
      if special x (.object .kyap) then some (.object .kyap)
      else if regular x then some (.object .yat) else none
    | .action => if special x .action then some .action else none
  else none

def Condition (x : Scene) : Ending → Prop
  | .object .yat => x.focus = .product ∧ x.fire = none
  | .object .kyap => x.focus = .product ∧ Altar x
  | .action => x.focus = .action ∧ Altar x ∧ Companion x

def Domain (x : Scene) :=
  ObjectOf x ∧ ((x.focus = .product ∧ (x.fire = none ∨ Altar x)) ∨
    (x.focus = .action ∧ Altar x ∧ Companion x))

theorem choice_iff (x : Scene) (e : Ending) :
    choose x = some e ↔ ObjectOf x ∧ Condition x e := by
  by_cases a : Altar x
  · have f : x.fire ≠ none := by obtain ⟨f,h,_⟩ := a; simp [h]
    cases h : x.focus <;> rcases e with (_ | _) | _ <;>
      simp [choose,intended_iff,ritual_iff,action_iff,product_iff,regular_offer,
        h,Condition,a,f]
  · cases h : x.focus <;> rcases e with (_ | _) | _ <;>
      simp [choose,intended_iff,ritual_iff,action_iff,product_iff,regular_offer,
        h,Condition,a]

def select : Pass Scene KrtFormation.Output Ending where
  accepts := Domain
  allows x y e := ObjectOf x ∧ Condition x e ∧ y = marked x e
  run x := (choose x).toList.map fun e => (marked x e,e)
  checked := by
    intro x y e
    simp only [List.mem_map,Prod.mk.injEq,Option.mem_toList]
    constructor
    · rintro ⟨a,h,rfl,rfl⟩
      obtain ⟨o,c⟩ := (choice_iff x a).mp h
      exact ⟨o,c,rfl⟩
    · exact fun ⟨o,c,h⟩ => ⟨e,(choice_iff x e).mpr ⟨o,c⟩,h.symm,rfl⟩
  progress x := by
    constructor
    · rintro ⟨o,⟨p,f|a⟩|a⟩
      · exact ⟨_,.object .yat,o,⟨p,f⟩,rfl⟩
      · exact ⟨_,.object .kyap,o,⟨p,a⟩,rfl⟩
      · exact ⟨_,.action,o,a,rfl⟩
    · rintro ⟨_,(_ | _) | _,o,c,_⟩
      · exact ⟨o,.inl ⟨c.1,.inr c.2⟩⟩
      · exact ⟨o,.inl ⟨c.1,.inl c.2⟩⟩
      · exact ⟨o,.inr c⟩

/-! ## At the same c + i boundary the deleted k blocks grade and
the deleted p licenses t. The explicit cit on the action branch is
already fixed in the proposal and never enters this regular operation. -/

def line (s : DigStem.Suffix) : DigStem.Line := ⟨[],⟨[],.p .c,.p .i⟩,s⟩

def expectedEdits : DigStem.Suffix → DigStem.Edits
  | .kyap => ⟨false,false,true⟩
  | .yat => ⟨false,true,false⟩

theorem edits (s : DigStem.Suffix) :
    DigStem.decideEdits (line s) = expectedEdits s := by
  symm
  rw [DigStem.edits_iff]
  constructor
  · have no : ¬ Sandhi.A (DigStem.contact (line s)).x := by
      change ¬ (some Sound.c = some Sound.a)
      decide
    cases s <;> exact iff_of_false (by decide) (fun h => no h.2.1)
  · cases s
    · constructor
      · exact iff_of_false (by decide) (fun h => h.1.2.1 (by decide))
      · exact iff_of_true rfl ⟨rfl,by decide,rfl,by decide,rfl⟩
    · constructor
      · refine iff_of_true rfl ⟨?_,rfl,⟨['e'],.inl ⟨.inl rfl,rfl⟩,rfl⟩⟩
        unfold VerbAlternation.Free VerbAlternation.Verbal
        decide
      · exact iff_of_false (by decide) (fun h => (by decide : B126.Phone.short (.p .e) ≠ true) h.2.1)

def actionLog := Markers.parse (.affix false false) [.c .y,B008.oral .a]

def markers : Ending → List Char
  | .object s => DigStem.marks s
  | .action => (Markers.spell (Markers.deleted actionLog)).toList

def body : Ending → String
  | .object s => DigStem.residue s
  | .action => Markers.spell (Markers.audible actionLog)

def inner : Ending → String
  | .object s => DigStem.write (line s) (DigStem.decideEdits (line s))
  | .action => (fixed .action).getD "ci" ++ body .action

theorem inner_eq (e : Ending) :
    inner e = if e = .object .yat then "ceya" else "citya" := by
  cases e with
  | object s =>
    rw [inner,edits]
    cases s <;> rfl
  | action => rfl

abbrev Word := String × Pattern
def first : Pattern := [.udatta,.low]
def last : Pattern := [.low,.udatta]

def ask (e : Ending) : AccentBases.Ask :=
  ⟨{base := (inner e).dropRight (body e).length, ending := body e,
    root := true, key := "ci", markers := markers e},first⟩

def startsHigh (e : Ending) :=
  AccentRemainders.fromYat
    ⟨ask e,if markers e == ['t'] then .yat else .other⟩

def site (e : Ending) : RootFormation.Accent :=
  ⟨(body e).toList.map (fun c =>
    if B132.isVowel c then .vowel c else .consonant c),false,(markers e).contains 'p'⟩

def lowers (e : Ending) :=
  RootFormation.run RootFormation.lower
    ⟨site e,B032.markFirst .anudatta (site e).sounds⟩

def raises (e : Ending) :=
  RootFormation.run (RootFormation.marked .udatta)
    ⟨site e,B032.markFirst .udatta (site e).sounds⟩

theorem marked_low (e : Ending) : lowers e = true ↔ e = .object .kyap := by
  simp only [lowers,RootFormation.exactLow.iff_spec,RootFormation.lowReading,
    ← RootFormation.mark_iff,and_true]
  rcases e with (_ | _) | _ <;> decide

theorem yat_high (e : Ending) : startsHigh e = true ↔ e = .object .yat := by
  rw [startsHigh,AccentRemainders.exactYat.iff_spec]
  rcases e with (_ | _) | _ <;>
    unfold AccentRemainders.FromYat AccentBases.Initial AccentBases.Peak <;> decide

theorem root_high : AccentBases.rootMark (ask (.object .kyap)) = true := by
  rw [AccentBases.exactRoot.iff_spec]
  unfold AccentBases.RootMark AccentBases.BeforeSuffix AccentBases.Peak
  decide

theorem affix_high (e : Ending) : raises e = true :=
  (RootFormation.exactAcute.iff_spec _).mpr ((RootFormation.mark_iff ..).mp rfl)

def lexical (e : Ending) : Pattern :=
  if startsHigh e then first
  else if lowers e then
    if AccentBases.rootMark (ask e) then first else []
  else if raises e then last else []

-- connects: Panini.Whole.DigStem | Panini.Certified.RootFormation | inner_contrast | Tuk and the kit obstacle converge on the prescribed cit spelling, while only the regular tuk branch has a low p-marked suffix.
theorem inner_contrast (e : Ending) :
    (inner e,lexical e) = (match e with
      | .object .yat => ("ceya",first)
      | .object .kyap => ("citya",first)
      | .action => ("citya",last)) := by
  simp only [lexical,yat_high,marked_low,affix_high,inner_eq]
  rcases e with (_ | _) | _ <;> simp [root_high]

/-! ## Retention in the object compound and the accent of the merger

The output of the local accent decision enters the right member. The
left member contributes two seats and loses independent pitch. The
feminine suffix starts inside this same word. Its own low tone therefore
does not make the final long vowel low or license a word-initial option.
-/

def pair (w : Word) : FinalAccent.Frame :=
  {left := ⟨"agni",⟨.low,.low⟩,[⟨.high,.low⟩]⟩,
   right := ⟨w.1,⟨EndTone.fTone (w.2.headD .low),.low⟩,
     w.2.tail.map fun t => ⟨EndTone.fTone t,.low⟩⟩,
   kind := .tatpurusa, sourceCase := .genitive, karaka := some .object,
   gender := .feminine, rightFunction := .action, rightAffix := some (.other (citation .action))}

def retained (w : Word) := B132.lows 2 ++ w.2

def preserve (w : Word) :=
  FinalAccent.run .natural FinalAccent.derivative ⟨pair w,(retained w).map EndTone.fTone⟩

theorem preserve_iff (w : Word) : preserve w = true ↔ w.2 ≠ [] := by
  rw [preserve,FinalAccent.exactDerivative.iff_spec,FinalAccent.Assign,
    FinalAccent.pattern_iff]
  have d : FinalAccent.Connected (pair w) ∧ ∃ k, (pair w).rightAffix = some k :=
    ⟨⟨rfl,.inr (.inl ⟨.object,rfl⟩)⟩,_,rfl⟩
  rw [and_iff_right d]
  rcases w with ⟨s,_ | ⟨h,t⟩⟩
  · change ([FinalAccent.Pitch.low,.low] = [.low,.low,.low]) ↔ ([] : Pattern) ≠ []
    decide
  · simp [pair,FinalAccent.score,FinalAccent.Member.all,FinalAccent.mute,retained,
      B132.lows,EndTone.fTone,Function.comp_def]

def combined (w : Word) := "agni" ++ w.1

def feminine (w : Word) :=
  Striya.introduce {word := combined w} .aOrList

def attached (w : Word) :=
  ClassStem.render ((combined w).toList.dropLast,.tap)

def unionSite (p : Pattern) (f : ClassStem.Form) (out : WordEndings.Tone) : WordEndings.Union :=
  ⟨PitchControl.toPitch (p.getLast?.getD .low),
   if f.accent = .anudatta then .low else .high,
   f.word.toList.getLast? == some 'ā',false,⟨.aa,.low,false⟩,⟨.aa,out,false⟩⟩

def attach (w : Word) : List Word :=
  if preserve w && feminine w then
    let f := attached w
    let p := retained w
    if WordEndings.highUnion (unionSite p f .high) then
      (f.word,p.dropLast ++ [.udatta]) ::
       (if WordEndings.initialUnion (unionSite p f .svarita) then
          [(f.word,p.dropLast ++ [.svarita])] else [])
    else []
  else []

def actionWord : Word := ("agnicityā",[.low,.low,.low,.udatta])
def productWord : Word := ("citya",first)
def ordinaryWord : Word := ("ceya",first)

theorem tap_admitted : feminine ("citya",last) = true := by
  rw [feminine,Striya.introduction]
  exact ⟨⟨rfl,rfl⟩,.inr ⟨"agnicity".toList,rfl⟩⟩

theorem tap_result :
    attached ("citya",last) = ⟨"agnicityā",.anudatta⟩ := by
  let b : ClassStem.Boundary := ("agnicity".toList,.tap)
  have r := (ClassStem.realize_iff b (ClassStem.record .tap) (ClassStem.render b)).mpr
    ⟨rfl,rfl⟩
  have pitch := (ClassStem.accent_iff .tap _).mp r.2.1
  obtain h|h := r.2.2
  · exact absurd h.1 (by decide)
  · change ClassStem.render b = _
    exact ClassStem.Form.mk.injEq .. |>.mpr ⟨h.2.2.2,pitch⟩

-- connects: Panini.Certified.FinalAccent | Panini.Certified.WordEndings | action_result | The retained right-member peak supplies the high source of the internal ā merger. No following pada begins here.
-- connects: Panini.Whole.StriyaGround | Panini.Whole.ClassStem | action_result | A short-a action stem licenses ṭāp and passes its resulting vowel and affix pitch to the union.
theorem action_result : attach ("citya",last) = [actionWord] := by
  let p := retained ("citya",last)
  let f : ClassStem.Form := ⟨"agnicityā",.anudatta⟩
  have a : preserve ("citya",last) = true := (preserve_iff _).mpr (by decide)
  have hi : WordEndings.highUnion (unionSite p f .high) = true :=
    (WordEndings.exactHighUnion.iff_spec _).mpr ⟨⟨rfl,.inl ⟨rfl,rfl⟩⟩,rfl⟩
  have no : WordEndings.initialUnion (unionSite p f .svarita) ≠ true := by
    rw [ne_eq,WordEndings.exactInitialUnion.iff_spec]
    exact fun h => Bool.noConfusion h.2.2.2.1
  simp only [attach,a,tap_admitted,Bool.and_self,if_true,tap_result,hi,no,if_false]
  rfl

/-! ## Composition and elimination of the hidden history -/

def expand (e : Ending) : List (Word × Word) :=
  let m := (inner e,lexical e)
  match e with
  | .object _ => [(m,m)]
  | .action => (attach m).map fun w => (m,w)

def Reading : Ending → Word × Word
  | .object .yat => (ordinaryWord,ordinaryWord)
  | .object .kyap => (productWord,productWord)
  | .action => (("citya",last),actionWord)

theorem expand_eq (e : Ending) : expand e = [Reading e] := by
  simp only [expand,inner_contrast]
  rcases e with (_ | _) | _
  · rfl
  · rfl
  · rw [action_result]; rfl

def realize : Pass Ending Word Word where
  accepts _ := True
  allows e m w := (m,w) = Reading e
  run := expand
  checked e m w := by rw [expand_eq,List.mem_singleton]
  progress e := iff_of_true trivial ⟨(Reading e).1,(Reading e).2,rfl⟩

def safe : select.Feeds realize := fun _ _ _ _ => trivial
def grammar := select.chain realize safe

theorem path_iff (x : Scene) (q : KrtFormation.Output) (e : Ending) (m w : Word) :
    ((q,e,m),w) ∈ grammar.run x ↔
      (ObjectOf x ∧ Condition x e ∧ q = marked x e) ∧ (m,w) = Reading e :=
  grammar.checked x (q,e,m) w

/-- The criterion refers only to event and participant data and the
observed stem with its independent pitch. -/
def Licensed (x : Scene) (w : Word) :=
  ObjectOf x ∧
    ((x.focus = .product ∧ x.fire = none ∧ w = ordinaryWord) ∨
     (x.focus = .product ∧ Altar x ∧ w = productWord) ∨
     (x.focus = .action ∧ Altar x ∧ Companion x ∧ w = actionWord))

-- connects: Panini.Whole.Dependent | Panini.Certified.KrtFormation | complete | Only a surviving genitive on the very object whose altar is being piled can fill the companion slot of the action term.
-- connects: Panini.Certified.KrtFormation | Panini.Whole.DigStem | complete | Bare ci retains the vowel-final yat proposal unless altar reference displaces it, switching the actual grade and tuk decisions.
-- connects: Panini.Certified.AccentRemainders | Panini.Certified.RootFormation | complete | The two product stems have initial accent for different reasons. The unmarked action suffix preserves its own high vowel.
theorem complete (x : Scene) (w : Word) :
    w ∈ grammar.outputs x ↔ Licensed x w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨q,e,m⟩,r⟩
    obtain ⟨⟨o,c,_⟩,h⟩ := (path_iff ..).mp ((grammar.checked ..).mpr r)
    have out := congrArg Prod.snd h
    refine ⟨o,?_⟩
    rcases e with (_ | _) | _
    · exact .inr (.inl ⟨c.1,c.2,out⟩)
    · exact .inl ⟨c.1,c.2,out⟩
    · exact .inr (.inr ⟨c.1,c.2.1,c.2.2,out⟩)
  · rintro ⟨o,⟨p,f,rfl⟩|⟨p,a,rfl⟩|⟨p,a,c,rfl⟩⟩
    · exact ⟨(marked x (.object .yat),.object .yat,ordinaryWord),⟨o,⟨p,f⟩,rfl⟩,rfl⟩
    · exact ⟨(marked x (.object .kyap),.object .kyap,productWord),⟨o,⟨p,a⟩,rfl⟩,rfl⟩
    · exact ⟨(marked x .action,.action,("citya",last)),⟨o,⟨p,a,c⟩,rfl⟩,rfl⟩

theorem continued {x q e} (h : (q,e) ∈ select.run x) :
    ∃ m w, ((q,e,m),w) ∈ grammar.run x := select.continues realize safe h

theorem progress (x : Scene) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  simp only [Pass.realizes]
  exact (grammar.progress x).trans exists_comm

/-- Two nonrecursive passes. Only finite input lists and the short
citations are traversed. Neither pass can return two competing paths. -/
theorem bound (x : Scene) : (grammar.run x).length ≤ 1 := by
  simp only [grammar,Pass.chain,select,realize,expand_eq]
  cases choose x <;> simp

theorem meeting :
    inner (.object .kyap) = inner .action ∧
    (DigStem.decideEdits (line .kyap)).tuk = true ∧
    fixed (.object .kyap) = none ∧ fixed .action = some "cit" ∧
    lexical (.object .kyap) ≠ lexical .action := by
  rw [inner_eq,inner_eq,edits]
  exact ⟨rfl,rfl,rfl,rfl,by decide⟩

/-- With all event evidence held fixed, the availability of the
action term is strictly stronger. Its extra condition is exactly
the labelled object's surviving genitive. -/
theorem same_event (x : Scene) :
    actionWord ∈ grammar.outputs {x with focus := .action} ↔
      productWord ∈ grammar.outputs {x with focus := .product} ∧ Companion x := by
  have distinct : productWord ≠ ordinaryWord := by decide
  rw [complete,complete]
  simp [Licensed,distinct,and_assoc]
  rfl

def platform : Scene :=
  {event := 8, builder := 1, site := 2,
   people := {participants := [1,2,3], controls := [(1,2)]},
   aims := fun _ j => if j = 2 then 2 else 0,
   focus := .product, fire := some 3, brickwork := [(8,2)],
   supports := [(2,3)], labels := [(2,"agni")]}

def piling : Scene := {platform with focus := .action}
def common : Scene := {platform with fire := none,supports := [],labels := []}
def opposed : Scene := {piling with siblings := [⟨8,1,.agent⟩]}

theorem examples :
    regular platform = true ∧
    grammar.outputs platform = [productWord] ∧
    grammar.outputs common = [ordinaryWord] ∧
    grammar.outputs piling = [actionWord] ∧
    grammar.outputs {piling with siblings := [⟨7,1,.agent⟩]} = [actionWord] ∧
    grammar.outputs {opposed with expressed := [⟨⟨8,1,.agent⟩,some .krt⟩]} = [actionWord] :=
  by decide

theorem rejects :
    ordinaryWord ∉ grammar.outputs platform ∧
    ("citya",last) ∉ grammar.outputs platform ∧
    ("agnicityā",[.low,.low,.udatta,.low]) ∉ grammar.outputs piling ∧
    grammar.outputs {platform with brickwork := [(7,2)]} = [] ∧
    grammar.outputs {platform with supports := [(3,2)]} = [] ∧
    grammar.outputs {piling with labels := [(3,"agni")]} = [] ∧
    grammar.outputs {piling with expressed := [⟨⟨8,2,.object⟩,some .compound⟩]} = [] ∧
    grammar.outputs opposed = [] ∧
    grammar.outputs {platform with aims := fun _ j => if j = 3 then 2 else 1} = [] :=
  by decide

end Panini.Whole.AltarYa
