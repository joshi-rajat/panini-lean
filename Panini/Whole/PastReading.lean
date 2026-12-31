import Panini.Whole.StudyStem
import Panini.Whole.Visibility

/-!
# Quoting a short report or prohibition about studying

Take StudyStem's agentive third-person middle, aniṭ sic and two root
histories. The quoted fragment has either no introduction, just māṅ
targeting this event or that particle followed immediately by sma.
The verb is followed by ordinary quotative iti in saṃhitā. No pluta,
protected hiatus, pitch, extra words or Vedic variants. Write without
spaces. Reject intervening words at this interface even when the
underlying prohibition still binds. Project luṅ only. In particular
a second history with laṅ in the sma case is not a second luṅ input.

StudyStem stops at a verb. Here the same introductory tokens determine
both the augment and the left external contact. The right contact uses
the original ending for guṇa and checks that the observed verb has the
suffix produced in the later view. The sibilant changes but the final
segment does not. No claim of an ordering conflict at that final segment.

Kāśikā on the two series, the additional laṅ history and augment loss
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.176.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.74.htm
On a/ā + a, a + i, prior visibility and the two retroflexions
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.41.htm

The quoted strings and unaugmented forms are predictions. The commentary
on 2.4.50 supplies the six positive augmented verb forms alone.
-/

namespace Panini.Whole.PastReading
open Certified Batch Grammar
open StudyStem (Input Frame Route)
open PastContext (Token Mark)
open B018 (Vacana)

inductive Intro where
  | report | forbid | withSma
  deriving DecidableEq

def tokens (event : Nat) : Intro → List Token
  | .report => []
  | .forbid => [.mang event]
  | .withSma => [.mang event,.sma]

def opening (x : Input) : Option Intro :=
  if x.words = [] then some .report
  else if PastContext.paired (StudyStem.scene x) = true ∧ x.words.length = 2 then some .withSma
  else if PastContext.prohibit (StudyStem.scene x) = true ∧ x.words.length = 1 then some .forbid
  else none

theorem short_pair (x : Input) :
    (PastContext.paired (StudyStem.scene x) = true ∧ x.words.length = 2) ↔
    x.words = [.mang x.event,.sma] := by
  rw [PastContext.paired_iff]
  change (∃ l r, x.words = l ++ Token.mang x.event :: .sma :: r) ∧ _ ↔ _
  constructor
  · rintro ⟨⟨l,r,h⟩,k⟩
    rw [h,List.length_append,List.length_cons,List.length_cons] at k
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [hl,hr] using h
  · intro h
    exact ⟨⟨[],[],h⟩,by rw [h]; rfl⟩

theorem single (x : Input) :
    (PastContext.prohibit (StudyStem.scene x) = true ∧ x.words.length = 1) ↔
    x.words = [.mang x.event] := by
  rw [PastContext.prohibit_iff]
  change StudyStem.Linked x ∧ _ ↔ _
  constructor
  · rintro ⟨⟨l,r,h⟩,k⟩
    rw [h,List.length_append,List.length_cons] at k
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [hl,hr] using h
  · intro h
    exact ⟨⟨[],[],h⟩,by rw [h]; rfl⟩

theorem opening_iff (x : Input) (p : Intro) :
    opening x = some p ↔ x.words = tokens x.event p := by
  simp only [opening,short_pair,single]
  split
  · rename_i h
    cases p <;> simp [h,tokens]
  split
  · rename_i h
    cases p <;> simp [h,tokens]
  split
  · rename_i h
    cases p <;> simp [h,tokens]
  cases p <;> simp_all [tokens]

def bare (p : Intro) := p != .report
def frame (p : Intro) (r : Route) (n : Vacana) : Frame := ⟨r,n,bare p⟩

def Eligible (x : Input) (p : Intro) (n : Vacana) :=
  x.root = .iNg ∧ x.preverbs = ["adhi"] ∧ x.words = tokens x.event p ∧
    (p = .report → Tense.Past x.time ∧ ¬ Tense.Earlier x.time) ∧
    Personal.CountFits x.count n

private theorem context (x : Input) (p : Intro) (h : x.words = tokens x.event p) :
    (bare p = true ↔ StudyStem.Linked x) ∧
    (StudyStem.Occasion x ↔ (p = .report → Tense.Past x.time ∧ ¬ Tense.Earlier x.time)) := by
  have eq : StudyStem.Linked x ↔ bare p = true := by
    rw [StudyStem.Linked,h,← List.mem_iff_append]
    cases p <;> simp [tokens,bare]
  rw [StudyStem.Occasion,eq]
  cases p <;> simp [bare]

/-- The unused imperfect allomorph can be arbitrary. Use the actual
post-grade host for the aorist in the earlier, more general pass. -/
def history (x : Input) (r : Route) (other : PastContext.Host) : PastContext.Input :=
  ⟨x.event,x.words,x.time,fun t => match t with
    | .aorist => StudyStem.actual r
    | .imperfect => other⟩

-- connects: Panini.Whole.PastContext | Panini.Whole.StudyStem | same_history | The full context pass on the graded host recovers the very augment and material rendered in this verb, uniformly in the unused imperfect stem.
theorem same_history {x : Input} {r : Route} {f : Frame} {m : Mark} {w : String}
    (h : ((r,f,m),w) ∈ StudyStem.grammar.run x) (other : PastContext.Host) :
    ((PastContext.Kind.aorist,⟨.aorist,StudyStem.actual r,f.bare⟩,m),
      PastContext.letters (StudyStem.body f)) ∈ PastContext.grammar.run (history x r other) ∧
    StudyStem.render f.number (PastContext.letters (StudyStem.body f)) = some w := by
  obtain ⟨⟨_,_,ok,_,rfl,hb⟩,rfl,rfl⟩ := (StudyStem.trace_iff ..).mp h
  refine ⟨(PastContext.trace_iff ..).mpr ⟨⟨ok,rfl,rfl,hb⟩,?_⟩,StudyStem.render_eq _⟩
  apply (PastContext.changes_iff ..).mp
  have e := StudyStem.augmented_eq f
  rw [StudyStem.augmented,StudyStem.sites_eq,List.flatMap_singleton] at e
  rw [e]
  exact List.mem_singleton.mpr rfl

theorem additional (x : Input) (r : Route) (other : PastContext.Host)
    (h : x.words = [.mang x.event,.sma]) :
    PastContext.Kind.imperfect ∈ PastContext.select (history x r other) ∧
    PastContext.Kind.aorist ∈ PastContext.select (history x r other) := by
  have k : PastContext.Immediate (history x r other) := ⟨[],[],h⟩
  exact ⟨(PastContext.select_iff ..).mpr (.inl k),
    (PastContext.select_iff ..).mpr (.inl (PastContext.immediate_link k))⟩

/-! ## Both views of the original sic and the same inflection -/

def edit (f : Frame) : Visibility.Edit :=
  {producer := ⟨Catalog.ordinal ⟨8,3,59⟩,by decide⟩,old := [.s],
   new := [StudyStem.sibilant (StudyStem.joined f) (StudyStem.after f.number)]}

def vowel : Visibility.Client := {observer := ⟨Catalog.ordinal ⟨6,1,87⟩,by decide⟩}
def stop : Visibility.Client := {observer := ⟨Catalog.ordinal ⟨8,4,41⟩,by decide⟩}

-- connects: Panini.Whole.StudyStem | Panini.Whole.Visibility | views | The earlier reader of the quoted ending sees sic with s. The later internal stop rule sees the actual substituted ṣ.
theorem views (f : Frame) :
    Visibility.read (edit f) vowel = (.old,[.s]) ∧
    Visibility.read (edit f) stop = (.new,[.«ṣ»]) := by
  have h : Visibility.Hidden (edit f) vowel := by
    simp [Visibility.Hidden,edit,vowel,ConsonantChoice.nLopa,ConsonantChoice.mu,
      ConsonantChoice.tripadi,Visibility.Consults] <;> decide
  have k : ¬ Visibility.Hidden (edit f) stop := by
    simp [Visibility.Hidden,edit,stop,ConsonantChoice.nLopa,ConsonantChoice.mu,
      ConsonantChoice.tripadi,Visibility.Consults] <;> decide
  rw [Visibility.before _ _ h,Visibility.after _ _ k]
  simp [edit,StudyStem.sharp]

def earlier (f : Frame) :=
  (Visibility.read (edit f) vowel).2 ++ (StudyStem.after f.number).map B126.Phone.radical

def later (f : Frame) :=
  match (Visibility.read (edit f) stop).2 with
  | [sib] => StudyStem.soundEnd sib (StudyStem.after f.number)
  | _ => []

def suffix (f : Frame) := Integration.Nasal.spell ((later f).map Phonemes.from126)

theorem late_eq (f : Frame) : suffix f = StudyStem.endingText f.number := by
  have e := StudyStem.ending_eq f
  rw [StudyStem.sharp] at e
  simp only [suffix,later,(views f).2,e]
  cases f.number <;> rfl

def joint (sym : Sound) : Sandhi.Window :=
  ⟨Sandhi.basic sym,Sandhi.basic .i,true,[Sandhi.basic .e]⟩

def merges (f : Frame) := (earlier f).getLast?.any fun sym => Sandhi.basicGuna (joint sym)

-- connects: Panini.Whole.StudyStem | Panini.Certified.Sandhi | merges_iff | Only third dual ātām keeps the initial i of iti separate. The other selected inflections expose final a.
theorem merges_iff (f : Frame) : merges f = true ↔ f.number ≠ .dvi := by
  have g (sym : Sound) : Sandhi.basicGuna (joint sym) = true ↔ sym = .a := by
    rw [Sandhi.exactGuna.iff_spec]
    constructor
    · intro h
      exact Option.some.inj h.2.1
    · rintro rfl
      exact ⟨rfl,rfl,.i,rfl,.head _⟩
  rw [merges,earlier,(views f).1]
  cases f.number
  · exact iff_of_true ((g .a).mpr rfl) (by decide)
  · exact iff_of_false (mt (g .m).mp (by decide)) (by decide)
  · exact iff_of_true ((g .a).mpr rfl) (by decide)

def leftWindow (a : Sandhi.Letter) : Sandhi.Window :=
  ⟨a,Sandhi.basic .a,true,[Sandhi.aa]⟩

def attach (p : Intro) (w : String) : Option String :=
  match p,w.toList with
  | .report,_ => some w
  | .forbid,'a' :: tail =>
    if Sandhi.homogeneous (leftWindow Sandhi.aa) then some ("mā" ++ String.mk tail) else none
  | .withSma,'a' :: tail =>
    if Sandhi.homogeneous (leftWindow (Sandhi.basic .a)) then
      some ("māsmā" ++ String.mk tail) else none
  | _,_ => none

def utter (p : Intro) (f : Frame) (w : String) : Option String := do
  guard ((suffix f).toList.isSuffixOf w.toList)
  let joined ← attach p w
  if merges f then return String.mk joined.toList.dropLast ++ "eti"
  else return joined ++ "iti"

/-- The direct phrase criterion in IAST makes no reference to the verb
renderer, segment classes, visibility, or the junction procedures. -/
def headText : Intro → Route → String
  | .report,.substitute => "adhyagī"
  | .report,.retain => "adhyai"
  | .forbid,.substitute => "mādhigī"
  | .forbid,.retain => "mādhye"
  | .withSma,.substitute => "māsmādhigī"
  | .withSma,.retain => "māsmādhye"

def tailText : Vacana → String
  | .eka => "ṣṭeti"
  | .dvi => "ṣātāmiti"
  | .bahu => "ṣateti"

def phrase (p : Intro) (r : Route) (n : Vacana) := headText p r ++ tailText n

theorem transfer (p : Intro) (r : Route) (n : Vacana) :
    utter p (frame p r n) (StudyStem.word (frame p r n)) = some (phrase p r n) := by
  have a : Sandhi.homogeneous (leftWindow Sandhi.aa) = true :=
    (Sandhi.exactHomogeneous.iff_spec _).mpr
      ⟨rfl,Sandhi.aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩
  have b : Sandhi.homogeneous (leftWindow (Sandhi.basic .a)) = true :=
    (Sandhi.exactHomogeneous.iff_spec _).mpr
      ⟨rfl,Sandhi.aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩
  simp only [utter,late_eq,merges_iff,attach,a,b,if_true]
  cases p <;> cases r <;> cases n <;> rfl

/-! ## Traces, independent language, witnesses and bound -/

abbrev Trace := Intro × Route × Frame × Mark × String

def run (x : Input) : List (Trace × String) :=
  (opening x).toList.flatMap fun p =>
    (StudyStem.grammar.run x).filterMap fun ((r,f,m),w) =>
      (utter p f w).map fun y => ((p,r,f,m,w),y)

def Licenses (x : Input) (t : Trace) (y : String) : Prop :=
  let (p,r,f,m,w) := t
  ∃ n, Eligible x p n ∧ f = frame p r n ∧ m = StudyStem.mark f ∧
    w = StudyStem.word f ∧ y = phrase p r n

theorem path (x : Input) (p : Intro) (r : Route) (f : Frame) (m : Mark) (w y : String) :
    ((p,r,f,m,w),y) ∈ run x ↔
    opening x = some p ∧ ((r,f,m),w) ∈ StudyStem.grammar.run x ∧ utter p f w = some y := by
  simp only [run,List.mem_flatMap,Option.mem_toList,Option.mem_def,List.mem_filterMap,Prod.exists,
    Option.map_eq_some',Prod.mk.injEq]
  constructor
  · rintro ⟨_,a,_,_,_,_,b,_,c,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨p,a,r,f,m,w,b,y,c,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

-- connects: Panini.Whole.PastContext | Panini.Whole.StudyStem | trace_iff | Exact alignment of the actual introductory sequence, the verb's bare flag, the numerical ending and both external contacts.
theorem trace_iff (x : Input) (t : Trace) (y : String) :
    (t,y) ∈ run x ↔ Licenses x t y := by
  rcases t with ⟨p,r,f,m,w⟩
  rw [path,opening_iff,StudyStem.trace_iff]
  constructor
  · rintro ⟨hp,⟨⟨a,b,c,d,e,h⟩,rfl,rfl⟩,k⟩
    obtain ⟨u,v⟩ := context x p hp
    have bf := Bool.eq_iff_iff.mpr (h.trans u.symm)
    have ef : f = frame p r f.number := by
      cases f
      simp_all only [frame]
    refine ⟨f.number,⟨a,b,hp,v.mp c,d⟩,ef,rfl,rfl,?_⟩
    rw [ef,transfer] at k
    exact (Option.some.inj k).symm
  · rintro ⟨n,⟨a,b,hp,c,d⟩,rfl,rfl,rfl,rfl⟩
    obtain ⟨u,v⟩ := context x p hp
    exact ⟨hp,⟨⟨a,b,v.mpr c,d,rfl,u⟩,rfl,rfl⟩,transfer ..⟩

def Domain (x : Input) := ∃ p n, Eligible x p n

def witness (p : Intro) (r : Route) (n : Vacana) : Trace :=
  let f := frame p r n
  (p,r,f,StudyStem.mark f,StudyStem.word f)

theorem every_route {x : Input} {p : Intro} {n : Vacana} (h : Eligible x p n) (r : Route) :
    (witness p r n,phrase p r n) ∈ run x :=
  (trace_iff ..).mpr ⟨n,h,rfl,rfl,rfl,rfl⟩

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Licenses
  run := run
  checked := trace_iff
  progress := by
    intro x
    constructor
    · rintro ⟨p,n,h⟩
      exact ⟨_,_,(trace_iff ..).mp (every_route h .retain)⟩
    · rintro ⟨⟨p,r,f,m,w⟩,y,n,h,_⟩
      exact ⟨p,n,h⟩

def Reading (x : Input) (y : String) :=
  ∃ p n, Eligible x p n ∧ (y = phrase p .substitute n ∨ y = phrase p .retain n)

theorem output_iff (x : Input) (y : String) :
    y ∈ grammar.outputs x ↔ Reading x y := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨⟨p,r,f,m,w⟩,n,h,_,_,_,eq⟩
    exact ⟨p,n,h,by cases r <;> simp [eq]⟩
  · rintro ⟨p,n,h,rfl|rfl⟩
    · exact ⟨_,(trace_iff ..).mp (every_route h .substitute)⟩
    · exact ⟨_,(trace_iff ..).mp (every_route h .retain)⟩

theorem progress (x : Input) : Domain x ↔ run x ≠ [] := grammar.productive x

theorem distinct (x : Input) (d : Domain x) :
    ∃ u v, u ∈ grammar.outputs x ∧ v ∈ grammar.outputs x ∧ u ≠ v := by
  obtain ⟨p,n,h⟩ := d
  refine ⟨phrase p .substitute n,phrase p .retain n,
    (output_iff ..).mpr ⟨p,n,h,.inl rfl⟩,(output_iff ..).mpr ⟨p,n,h,.inr rfl⟩,?_⟩
  cases p <;> cases n <;> decide

/-- One optional introduction, two root histories, at most one quotation
per history. The underlying date and token scans are structural, and all
additional traversals are on finite lists without recursive search. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  rw [run]
  cases opening x with
  | none => exact Nat.zero_le _
  | some p =>
    simp only [Option.toList_some,List.flatMap_singleton]
    exact Nat.le_trans (List.length_filterMap_le ..) (StudyStem.bounded x).1

private def lesson : Input :=
  {root := .iNg,preverbs := ["adhi"],count := 1,event := 3,time := ⟨100,70,80,⟨79,some 4⟩,[]⟩}

private def ongoing := {lesson with time := {lesson.time with first := ⟨80,none⟩}}

example : grammar.outputs lesson = ["adhyagīṣṭeti","adhyaiṣṭeti"] ∧
    grammar.outputs {lesson with count := 2} = ["adhyagīṣātāmiti","adhyaiṣātāmiti"] ∧
    grammar.outputs {lesson with count := 4} = ["adhyagīṣateti","adhyaiṣateti"] := by decide

example : grammar.outputs {ongoing with words := [.mang 3]} = ["mādhigīṣṭeti","mādhyeṣṭeti"] ∧
    grammar.outputs {ongoing with words := [.mang 3,.sma]} =
      ["māsmādhigīṣṭeti","māsmādhyeṣṭeti"] ∧
    grammar.outputs {ongoing with words := [.mang 4,.sma]} = [] ∧
    grammar.outputs {ongoing with words := [.ma,.sma]} = [] ∧
    grammar.outputs ongoing = [] := by decide

example : grammar.outputs {lesson with count := 0} = [] ∧
    grammar.outputs {lesson with time := {lesson.time with first := ⟨40,some 8⟩}} = [] ∧
    grammar.outputs {lesson with words := [.mang 3,.other,.sma]} = [] ∧
    "adhyagīṣṭaiti" ∉ grammar.outputs lesson ∧
    "adhyagīṣāteti" ∉ grammar.outputs {lesson with count := 2} := by decide

end Panini.Whole.PastReading
