import Panini.Whole.VetoRetro
import Panini.Whole.VidWitness
import Panini.Whole.WeakGrade
import Panini.Certified.StemChanges
import Panini.Certified.Sandhi
import Panini.Certified.Consonants

/-!
# Two reasons to preserve st in prefixed stu

The issue is whether the Vedic exception actually adds a word. On stu
8.3.71 already gives optionality across aṭ after pari, ni and vi. Under
ni and vi one dental word can have both grounds. Only after abhi does
8.3.119 add a word here. A granted ṣ changes the following t as well.

Kāśikā at 8.3.65 gives abhiṣṭauti and abhyaṣṭaut. Its final paragraph
on nivyabhibhyo 'ḍvyavāye vā chandasi (117 in this edition, 119 in the
project) explicitly goes beyond sad and lists abhyaṣṭaut and abhyastaut.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
Kāśikā at 119 in the following witness also gives vyaṣṭaut and vyastaut.
Nyāsa at 71 identifies stu among those already receiving ṣ. Tattvabodhinī
there gives nyaṣṭaut and nyastaut. The joint attribution below is our
analysis of the overlapping scopes, not an extra attested spelling.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.119.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.71.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.41.htm
Kāśikā at 7.3.89 lists stauti. See also the formation of t from ti,
aṭ before the stem, and the conditioning vowel for yaṇ.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.89.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.100.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.71.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm

Scope: simple adādi stu, licensed third singular parasmaipada and
ordinary śap input. A single adjacent particle is analysed for this
event. Directly witnessed non-today past or ongoing action, with the
ordinary tense, śap-luk and augmentation branches also fixed in Vedic.
Exclude prohibitions, narrative particles, exceptional Vedic losses or
insertions, accent, doubling and external sandhi. The output is through
internal ṣṭutva, retaining t for the final pause. The calendars and
individual register assignments used as tests are model settings.
-/

namespace Panini.Whole.SibilantVeto

open Certified
open Batch.B126 (Phone Form)
open VetoRetro (Prep)
open SibilantLimits (Register)

abbrev Phase := WeakGrade.Tense

structure Input where
  prep : Prep
  event : Nat
  related : List Nat
  time : Tense.Calendar
  register : Register := .ordinary
  reference : Certified.Particles.Reference := .nonSubstantial
  joined : Bool := true
  group : RootChanges.Class := .adadi

def attached (x : Input) :=
  x.joined && Stack.marked ⟨x.event,.other "stu",true⟩
    {word := x.prep.key,related := x.related,reference := x.reference}

def Attached (x : Input) :=
  x.joined = true ∧ x.reference = .nonSubstantial ∧ x.event ∈ x.related

theorem attached_iff (x : Input) : attached x = true ↔ Attached x := by
  have mem : x.prep.key ∈ Batch.B015.pradi := by cases x.prep <;> decide
  simp [attached,Stack.marked_iff,Stack.Member,Attached,mem]

def scene (x : Input) (s : Tense.Sign) : Tense.Base :=
  {time := x.time, result := .give s, root := .other x.event,
   speech := if SibilantLimits.vedic x.register then .chandas else .bhasa}

def timeChoice (x : Input) : Option Phase :=
  if Tense.ongoing (scene x .lat) then some .present
  else if Tense.imperfect (scene x .lan) then some .imperfect
  else none

def Dated (x : Input) : Phase → Prop
  | .present => Tense.Present x.time
  | .imperfect => Tense.Earlier x.time

theorem time_iff (x : Input) (k : Phase) : timeChoice x = some k ↔ Dated x k := by
  have a : Tense.ongoing (scene x .lat) = true ↔ Tense.Present x.time := by
    rw [Tense.exactPresent.iff_spec]
    simp [Tense.OngoingLaw,scene]
  have b : Tense.imperfect (scene x .lan) = true ↔ Tense.Earlier x.time := by
    rw [Tense.exactEarlier.iff_spec]
    simp [Tense.ImperfectLaw,scene]
  by_cases p : Tense.Present x.time
  · cases k <;> simp [timeChoice,Dated,a,p,VidWitness.disjoint x.time p]
  · by_cases e : Tense.Earlier x.time <;> cases k <;> simp [timeChoice,Dated,a,b,p,e]

/-! WeakGrade supplies the third singular ending with all its effective
markers after any loss of i. The lexical boundary here belongs to stu. -/

def slot (k : Phase) : WeakGrade.Address := ⟨k,⟨.third,.one⟩⟩

def trial (x : Input) (k : Phase) : VerbAlternation.Boundary :=
  {word := "stu",a := WeakGrade.affix (slot k) (slot k).body,
   vikLuk := RootChanges.sapBy .luk ⟨x.group,.sap,.luk⟩,
   vedic := SibilantLimits.vedic x.register, out := ['s','t','O']}

def formed (x : Input) (k : Phase) :=
  WeakGrade.validate (slot k) (slot k).body && VerbAlternation.shortURun (trial x k)

-- connects: Panini.Whole.WeakGrade | Panini.Certified.VerbAlternation | formed_iff | The actual ti or t still bears p, so the adādi deletion opens the au grade in both cells.
theorem formed_iff (x : Input) (k : Phase) :
    formed x k = true ↔ x.group = .adadi := by
  have strong : VerbAlternation.Strong (trial x k).a := by
    rw [← VerbAlternation.strong_iff]
    cases k <;> rfl
  have luk : (trial x k).vikLuk = true ↔ x.group = .adadi := by
    simp [trial,RootChanges.exactAd.iff_spec,RootChanges.adSpec]
  rw [formed,Bool.and_eq_true,WeakGrade.validate_iff,WeakGrade.ending_iff,
      VerbAlternation.exactShortU.iff_spec]
  exact ⟨fun h => luk.mp h.2.2.1,
    fun h => ⟨rfl,strong,luk.mpr h,rfl,⟨['s','t'],rfl,rfl⟩⟩⟩

def augment (k : Phase) :=
  StemChanges.addPast 'a'
    ⟨if (slot k).cell.mode == .lang then .lang else .other,
     .other,'s',['t','u'],(['a','s','t','u'],some 0)⟩

theorem augment_iff (k : Phase) : augment k = true ↔ k = .imperfect := by
  rw [augment,StemChanges.exactPast.iff_spec]
  cases k <;> simp [StemChanges.AddPast,StemChanges.PastDomain,slot,WeakGrade.Address.cell]

/-- Only the sounds of ti and t occur at this interface. -/
def audible (k : Phase) : Form :=
  (slot k).body.filterMap fun c => match c with
    | .t => some (.p .t)
    | .i => some (.p .i)
    | _ => none

structure Frame where
  prep : Prep
  event : Nat
  register : Register
  added : Bool
  tail : Form
  deriving DecidableEq

def build (x : Input) (k : Phase) : Frame :=
  ⟨x.prep,x.event,x.register,augment k,.p .au :: audible k⟩

def boundary (x : Input) : Phase → Frame
  | .present => ⟨x.prep,x.event,x.register,false,[.p .au,.p .t,.p .i]⟩
  | .imperfect => ⟨x.prep,x.event,x.register,true,[.p .au,.p .t]⟩

theorem build_eq (x : Input) (k : Phase) : build x k = boundary x k := by
  have a : augment k = decide (k = .imperfect) := by
    apply Bool.eq_iff_iff.mpr
    simp only [augment_iff,decide_eq_true_eq]
  rw [build,a]
  cases k <;> rfl

def select (x : Input) : Option Phase :=
  if attached x then (timeChoice x).filter (formed x) else none

def Eligible (x : Input) (k : Phase) := Attached x ∧ Dated x k ∧ x.group = .adadi

def Domain (x : Input) := ∃ k, Eligible x k

theorem select_iff (x : Input) (k : Phase) : select x = some k ↔ Eligible x k := by
  by_cases h : attached x = true
  · simp only [select,h,if_true,Eligible,← attached_iff,true_and,← time_iff,← formed_iff]
    cases timeChoice x with
    | none => simp
    | some m =>
      by_cases f : formed x m = true
      · simp [Option.filter,f]
        exact fun _ => (formed_iff x m).mp f
      · simp [Option.filter,f]
        exact fun _ => mt (formed_iff x m).mpr f
  · simp [select,h,Eligible,← attached_iff]

def start : Pass Input Phase Frame where
  accepts := Domain
  allows x k q := Eligible x k ∧ q = boundary x k
  run x := (select x).toList.map fun k => (k,build x k)
  checked := by
    intro x k q
    simp [List.mem_map,select_iff,build_eq,eq_comm (a := q)]
    exact ⟨fun ⟨_,h,rfl,e⟩ => ⟨h,e⟩,fun ⟨h,e⟩ => ⟨_,h,rfl,e⟩⟩
  progress := by
    intro x
    simp [Domain]

/-! Keep the edge of the actual prefix separate from the intervening
augment. The y left by yaṇ belongs to iṇ. The intervening a does not. -/

def glide (q : Frame) :=
  let right := Sandhi.basic (if q.added then .a else .s)
  Sandhi.beforeVowel Sandhi.yan
    ⟨.ordinary (q.prep.phones.getLast?.getD (.p .a)),right,true,[Sandhi.basic .y,right]⟩

theorem glide_iff (q : Frame) : glide q = true ↔ q.added = true := by
  unfold glide
  rw [Sandhi.exactGlide.iff_spec]
  have last : q.prep.phones.getLast?.getD (.p .a) = .p .i := by cases q.prep <;> rfl
  rw [last]
  cases q.added <;>
    simp [Sandhi.BeforeVowel,Sandhi.Ac,Sandhi.Short,Sandhi.Long,Sandhi.MapsTo,
      Sandhi.Letter.base,Sandhi.basic,Sandhi.yanRows,Sandhi.aa,Sandhi.ii,
      Sandhi.uu,Sandhi.rr,Phone.radical]

def edge (q : Frame) :=
  if glide q then q.prep.phones.dropLast ++ [.p .y] else q.prep.phones

def left (q : Frame) := edge q ++ if q.added then [.p .a] else []

def gap (q : Frame) : List Retroflexion.Gap :=
  if q.added then [.augmentA] else []

def site (q : Frame) (sym : Sound) := VetoRetro.window (left q) (.p .t :: q.tail) sym

def preverb (q : Frame) (sym : Sound) : SibilantCases.Verbal :=
  {prep := q.prep.name,edge := (edge q).map Retroflexion.Letter.simple,
   item := .stu,owner := q.event,host := q.event,gap := gap q,site := site q sym}

def attempt (q : Frame) : SibilantLimits.Attempt :=
  {origin := .preverb q.prep.name q.event (gap q),verbId := q.event,
   root := "stu",site := site q .s,register := q.register}

def propose (q : Frame) :=
  SibilantCases.reachA (preverb q .«ṣ») && SibilantCases.eleven (preverb q .«ṣ»)

def relax (q : Frame) := SibilantCases.optionalA (preverb q .s)
def bar (q : Frame) := SibilantLimits.optionalBar (attempt q)

def General (q : Frame) := q.added = true ∧ q.prep ≠ .abhi
def Vedic (q : Frame) := q.added = true ∧ q.prep ≠ .pari ∧ q.register ≠ .ordinary

open SibilantCases in
-- connects: Panini.Certified.Sandhi | Panini.Certified.SibilantCases | proposal | The glide is the actual governing edge before aṭ, distinct from the final letter of the entire left window.
theorem proposal (q : Frame) : propose q = true := by
  have cause : FromPrefix (preverb q .«ṣ») := by
    rw [FromPrefix,← Retroflexion.governs_iff]
    simp only [preverb,edge,glide_iff]
    cases q.prep <;> cases q.added <;> decide
  have group : InitialGroup (preverb q .«ṣ») :=
    ⟨cause,.inl (.inr (.inr (.inr (.inl rfl))))⟩
  have path : Basic (preverb q .«ṣ») := by
    simp only [Basic,preverb,gap]
    cases q.added <;> simp
  rw [propose,Bool.and_eq_true,exactAugment.iff_spec,exactEleven.iff_spec]
  exact ⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,.inl group,path,rfl⟩,
         ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,group,.inl path,rfl⟩⟩

open SibilantCases in
theorem relax_iff (q : Frame) : relax q = true ↔ General q := by
  rw [relax,exactFive.iff_spec]
  have e : Three (preverb q .s) ↔ q.prep ≠ .abhi := by
    simp only [Three,preverb]
    cases q.prep <;> decide
  have pair : Retroflexion.Both (preverb q .s).site := .inr rfl
  rw [OptionalASpec,e]
  have g : (preverb q .s).gap = [.augmentA] ↔ q.added = true := by
    simp [preverb,gap]
  exact ⟨fun h => ⟨g.mp h.2.2.2.2.2.1,h.2.2.1⟩,
    fun h => ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,h.2,.inr (.inr (.inr (.inl rfl))),
      rfl,g.mpr h.1,pair⟩⟩

open SibilantLimits in
theorem bar_iff (q : Frame) : bar q = true ↔ Vedic q := by
  rw [bar,exactOptionalBar.iff_spec,OptionalBarSpec]
  have a : Augmented (attempt q) ↔ q.added = true ∧ q.prep ≠ .pari := by
    simp only [Augmented,attempt,gap]
    cases q.prep <;> cases q.added <;> simp [Prep.name]
  have v : SibilantLimits.Vedic (attempt q).register ↔ q.register ≠ .ordinary := by
    rw [← vedic_iff]
    simp [attempt,vedic]
  rw [a,v]
  exact ⟨fun h => ⟨h.2.2.1.1,h.2.2.1.2,h.2.1⟩,
    fun h => ⟨⟨rfl,rfl,rfl⟩,h.2.2,⟨h.1,h.2.1⟩,.inr rfl⟩⟩

/-- Record both reasons on a single retained onset when the scopes overlap. -/
inductive Reading where
  | changed
  | kept (general vedic : Bool)
  deriving DecidableEq

def choices (q : Frame) : List Reading :=
  if propose q then
    .changed :: (if relax q || bar q then [.kept (relax q) (bar q)] else [])
  else []

def Allowed (q : Frame) : Reading → Prop
  | .changed => True
  | .kept g v => (g = true ↔ General q) ∧ (v = true ↔ Vedic q) ∧ (g = true ∨ v = true)

-- connects: Panini.Certified.SibilantCases | Panini.Certified.SibilantLimits | priority | An optional Vedic refusal of the proposal can overlap the earlier aṭ option without producing a second dental word.
theorem priority (q : Frame) (r : Reading) : r ∈ choices q ↔ Allowed q r := by
  rw [choices,if_pos (proposal q)]
  cases r with
  | changed => simp [Allowed]
  | kept g v =>
    simp only [Allowed,← relax_iff,← bar_iff]
    cases relax q <;> cases bar q <;> cases g <;> cases v <;> decide

def onset : Reading → Sound
  | .changed => .«ṣ»
  | .kept _ _ => .s

def stop (r : Reading) : Sound :=
  if Consonants.runRetro ⟨.t,onset r,true,.internal,false,.«ṭ»⟩ then .«ṭ» else .t

def cluster : Reading → Form
  | .changed => [.p .«ṣ»,.p .«ṭ»]
  | .kept _ _ => [.p .s,.p .t]

theorem contact (r : Reading) : [Phone.p (onset r),.p (stop r)] = cluster r := by
  have h : Consonants.runRetro ⟨.t,onset r,true,.internal,false,.«ṭ»⟩ = true ↔
      r = .changed := by
    rw [Consonants.exactRetroflex.iff_spec]
    cases r <;> simp [onset,Consonants.retroSpec,Consonants.veto42,
      Consonants.veto43,Consonants.matchesRow,List.zip]
  simp only [stop,h]
  cases r <;> simp [cluster,onset]

def front (q : Frame) :=
  if q.added then q.prep.phones.dropLast ++ [.p .y,.p .a] else q.prep.phones

def write (q : Frame) (r : Reading) := left q ++ [.p (onset r),.p (stop r)] ++ q.tail

theorem write_eq (q : Frame) (r : Reading) :
    write q r = front q ++ cluster r ++ q.tail := by
  rw [write,contact]
  simp only [left,edge,glide_iff,front]
  cases q.added <;> simp

def finish : Pass Frame Reading Form where
  accepts _ := True
  allows q r w := Allowed q r ∧ w = front q ++ cluster r ++ q.tail
  run q := (choices q).map fun r => (r,write q r)
  checked := by
    intro q r w
    simp [List.mem_map,priority,write_eq,eq_comm (a := w)]
    exact ⟨fun ⟨_,h,rfl,e⟩ => ⟨h,e⟩,fun ⟨h,e⟩ => ⟨_,h,rfl,e⟩⟩
  progress := by
    intro q
    exact iff_of_true trivial ⟨.changed,_,trivial,rfl⟩

theorem feeds : start.Feeds finish := fun _ _ _ _ => trivial

def grammar := start.chain finish feeds

def Path (x : Input) (k : Phase) (q : Frame) (r : Reading) (w : Form) :=
  (Eligible x k ∧ q = boundary x k) ∧ Allowed q r ∧ w = front q ++ cluster r ++ q.tail

-- connects: Panini.Whole.WeakGrade | Panini.Certified.SibilantLimits | trace_iff | Carry the selected ti or t and corresponding aṭ history through the preverb's optional veto and subsequent contact.
theorem trace_iff (x : Input) (k : Phase) (q : Frame) (r : Reading) (w : Form) :
    ((k,q,r),w) ∈ grammar.run x ↔ Path x k q r w := grammar.checked x (k,q,r) w

def form (p : Prep) (k : Phase) (sharp : Bool) : Form :=
  let initial := match k with
    | .present => p.phones
    | .imperfect => p.phones.dropLast ++ [.p .y,.p .a]
  let pair : Form := if sharp then [.p .«ṣ»,.p .«ṭ»] else [.p .s,.p .t]
  let ending : Form := match k with
    | .present => [.p .t,.p .i]
    | .imperfect => [.p .t]
  initial ++ pair ++ (.p .au :: ending)

/-- No rule tests, intermediate representations or derivation traces. -/
def Dental (x : Input) (k : Phase) :=
  k = .imperfect ∧ (x.prep ≠ .abhi ∨ x.register ≠ .ordinary)

def Surface (x : Input) (w : Form) :=
  ∃ k, Eligible x k ∧ (w = form x.prep k true ∨ (Dental x k ∧ w = form x.prep k false))

theorem available (x : Input) (k : Phase) :
    (General (boundary x k) ∨ Vedic (boundary x k)) ↔ Dental x k := by
  cases k <;> cases h : x.prep <;> simp [General,Vedic,boundary,Dental,h]

theorem retained (q : Frame) :
    (∃ g v, Allowed q (.kept g v)) ↔ (General q ∨ Vedic q) := by
  constructor
  · rintro ⟨g,v,h,j,a|b⟩
    · exact .inl (h.mp a)
    · exact .inr (j.mp b)
  · intro h
    exact ⟨relax q,bar q,relax_iff q,bar_iff q,h.imp (relax_iff q).mpr (bar_iff q).mpr⟩

theorem changed_form (x : Input) (k : Phase) :
    front (boundary x k) ++ cluster .changed ++ (boundary x k).tail = form x.prep k true := by
  cases k <;> rfl

theorem kept_form (x : Input) (k : Phase) (g v : Bool) :
    front (boundary x k) ++ cluster (.kept g v) ++ (boundary x k).tail =
      form x.prep k false := by
  cases k <;> rfl

-- connects: Panini.Certified.SibilantLimits | Panini.Certified.Consonants | sound_complete | The Vedic option on the derived aṭ path selects the entire st or ṣṭ onset. Neither mixed cluster survives.
-- connects: Panini.Whole.PrefixStack | Panini.Certified.StemChanges | sound_complete | One syntactically attached preverb and the chosen tense jointly determine whether the prefix reaches stu across aṭ.
theorem sound_complete (x : Input) (w : Form) : w ∈ grammar.outputs x ↔ Surface x w := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨⟨k,q,r⟩,h⟩
    obtain ⟨⟨e,rfl⟩,a,rfl⟩ := (trace_iff x k q r w).mp ((grammar.checked ..).mpr h)
    refine ⟨k,e,?_⟩
    cases r with
    | changed => exact .inl (changed_form x k)
    | kept g v =>
      exact .inr ⟨(available x k).mp ((retained _).mp ⟨g,v,a⟩),kept_form x k g v⟩
  · rintro ⟨k,e,rfl|⟨d,rfl⟩⟩
    · exact ⟨(k,boundary x k,.changed),⟨e,rfl⟩,trivial,(changed_form x k).symm⟩
    · obtain ⟨g,v,h⟩ := (retained _).mpr ((available x k).mpr d)
      exact ⟨(k,boundary x k,.kept g v),⟨e,rfl⟩,h,(kept_form x k g v).symm⟩

theorem witness (x : Input) (k : Phase) (h : Eligible x k) :
    ((k,boundary x k,Reading.changed),form x.prep k true) ∈ grammar.run x :=
  (trace_iff ..).mpr ⟨⟨h,rfl⟩,trivial,(changed_form x k).symm⟩

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] := grammar.productive x

theorem continues {x : Input} {k : Phase} {q : Frame} (h : (k,q) ∈ start.run x) :
    ∃ r w, ((k,q,r),w) ∈ grammar.run x := start.continues finish feeds h

/-- One finite scan of the attachment list and calendar tests, one
cell, at most two onsets and exactly one stop realization per onset. -/
theorem bounded (x : Input) : (grammar.run x).length ≤ 2 := by
  unfold grammar Pass.chain start finish
  cases h : select x with
  | none => simp [h]
  | some k =>
    simp only [h,Option.toList_some,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.length_map]
    rw [choices,if_pos (proposal _)]
    split <;> simp

/-- A second output requires the earlier date even in Vedic. In the
ordinary register the earlier option covers exactly the other prefixes. -/
theorem two_iff (x : Input) : (grammar.outputs x).length = 2 ↔
    Eligible x .imperfect ∧ (x.prep ≠ .abhi ∨ x.register ≠ .ordinary) := by
  rw [Pass.outputs,List.length_map,← select_iff]
  unfold grammar Pass.chain start finish
  cases h : select x with
  | none => simp [h]
  | some k =>
    simp only [h,Option.toList_some,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.length_map,build_eq,Option.some.injEq]
    rw [choices,if_pos (proposal _)]
    have e : (relax (boundary x k) || bar (boundary x k)) = true ↔ Dental x k := by
      rw [Bool.or_eq_true,relax_iff,bar_iff,available]
    change _ ↔ Dental x k
    by_cases d : Dental x k <;> simp [e,d]

private def sample : Input :=
  {prep := .abhi,event := 9,related := [1,9],time := ⟨40,30,20,⟨22,some 2⟩,[]⟩,
   register := .rc}

private def now : Input := {sample with time := ⟨40,30,20,⟨31,none⟩,[]⟩}

private def both (q : Input) := (grammar.run q).map (fun p => p.1.2.2)

/-- Kāśikā's two Vedic words and the ordinary default without that veto. -/
theorem contrast :
    grammar.outputs sample =
      [[.p .a,.p .bh,.p .y,.p .a,.p .«ṣ»,.p .«ṭ»,.p .au,.p .t],
       [.p .a,.p .bh,.p .y,.p .a,.p .s,.p .t,.p .au,.p .t]] ∧
    grammar.outputs {sample with register := .ordinary} =
      [[.p .a,.p .bh,.p .y,.p .a,.p .«ṣ»,.p .«ṭ»,.p .au,.p .t]] ∧
    grammar.outputs now =
      [[.p .a,.p .bh,.p .i,.p .«ṣ»,.p .«ṭ»,.p .au,.p .t,.p .i]] := by decide

/-- The ni dental word stays the same while its justifications change.
The distribution of grounds is predicted from the two commentaries. -/
theorem overlap :
    grammar.outputs {sample with prep := .ni} =
      grammar.outputs {sample with prep := .ni,register := .ordinary} ∧
    both {sample with prep := .ni} = [.changed,.kept true true] ∧
    both {sample with prep := .ni,register := .ordinary} = [.changed,.kept true false] ∧
    both {sample with prep := .pari} = [.changed,.kept true false] ∧
    both sample = [.changed,.kept false true] := by decide

theorem controls :
    [.p .a,.p .bh,.p .y,.p .a,.p .s,.p .«ṭ»,.p .au,.p .t] ∉ grammar.outputs sample ∧
    [.p .a,.p .bh,.p .y,.p .a,.p .«ṣ»,.p .t,.p .au,.p .t] ∉ grammar.outputs sample ∧
    form .abhi .present false ∉ grammar.outputs now ∧
    grammar.outputs {sample with related := [1,8]} = [] ∧
    grammar.outputs {sample with joined := false} = [] ∧
    grammar.outputs {sample with group := .other} = [] ∧
    grammar.outputs {sample with time := ⟨40,30,20,⟨38,some 1⟩,[]⟩} = [] := by decide

end Panini.Whole.SibilantVeto
