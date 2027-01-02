import Panini.Whole.HabitKrt
import Panini.Certified.AccentBases
import Panini.Certified.RootFormation

/-!
# Which accent can distinguish the two Vedic derivatives in i?

Enumerate the marked proposals of 3.2.155,157–159,161–162,165–166,
168–171,173,176 together. Readings and the agent versus karmakartṛ
analysis are given. The calendar is for this disposition, custom or
skill. Preceding elements arrive nearest first. The segments used at
171 belong to the same verbal analysis as the lexical key. The affix
and any required changes to the input are computed. The liṭ directive
preserves both present reference and the kṛt status of ki and kin.

For each surviving proposal we expose the suffix after it loss and
compute a local accent tier in vowel order. We model the competition
of 6.1.163 and 197 with affix-initial 3.1.3 on a surviving suffix.
The realized pre-suffix material at the accent step is a parameter,
in SLP1, indexed by the segmented result. Its spelling, including any
reduplication, is outside this calculation. The two i analyses can
thus be compared on the very same material. No global kṛt priority,
other exceptional accents, inflection or dependent svarita is asserted.

See Certified.Habitual for the Kāśikā and Padamañjarī readings, including
the two first-member changes, ṇic and yaṅ layers, and the register and
liṭ conditions. Compare the unaccented ki/kin pair in
Derivation.Desiderative.ki_equivalence and the ghurac/kurac residues in
Derivation.CharacterNouns.parse. The contours are predictions of this
limited competition. See also Kāśikā on 1.3.2–9, 3.1.3 and 6.1.163,197.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
-/

namespace Panini.Whole.DispositionName
open Batch Certified Derivation
open Habitual (Stem Role Reading Prior Segment Part)
open B132 (Pattern acute nuclei)

structure Input where
  stem : Stem
  front : List Prior := []
  sounds : List Segment := []
  time : Tense.Calendar
  role : Role := .agent
  readings : List Reading
  vedic : Bool := false

inductive Choice where
  | shakan | ini | alu | ru | ghurac | kurac | uka
  | u | vind | ich | ki | kin | aru | varac
  deriving DecidableEq

def title : Choice → String
  | .shakan => "ṣākan" | .ini => "ini" | .alu => "āluc" | .ru => "ru"
  | .ghurac => "ghurac" | .kurac => "kurac" | .uka => "ūka"
  | .u | .vind | .ich => "u" | .ki => "ki" | .kin => "kin"
  | .aru => "āru" | .varac => "varac"

def Qualified (x : Input) :=
  Tense.Present x.time ∧ (x.role = .agent ∨ x.role = .objectAsAgent) ∧
    (.disposition ∈ x.readings ∨ .custom ∈ x.readings ∨ .excellence ∈ x.readings)

def PerfectBase (x : Input) :=
  x.vedic = true ∧
  ((∃ s, x.sounds = s ++ [.vowel "ā"]) ∨ (∃ s, x.sounds = s ++ [.vowel "ṛ"]) ∨
   (∃ s, x.sounds = s ++ [.vowel "ṝ"]) ∨ x.stem = .root "gam" ∨
    x.stem = .root "han" ∨ x.stem = .root "jan")

def Host (x : Input) : Choice → Prop
  | .shakan => x.stem = .root "jalp" ∨ x.stem = .root "bhikṣ" ∨
      x.stem = .derived "kuṭṭ" "ṇic" ∨ x.stem = .derived "luṇṭ" "ṇic" ∨ x.stem = .root "vṛṅ"
  | .ini => (x.front = [.upa "vi"] ∧ x.stem = .root "śri") ∨
      (x.front = [.word "nañ"] ∧ x.stem = .root "vyath") ∨
      (x.front = [.upa "abhi"] ∧ x.stem = .root "am.ill") ∨
      (x.front = [.upa "pari"] ∧ x.stem = .root "bhū") ∨
      (x.front = [.upa "pra"] ∧ x.stem = .root "sū.impel") ∨
      x.stem = .root "ji" ∨ x.stem = .root "dṛṅ" ∨ x.stem = .root "kṣi.loss" ∨
      x.stem = .root "kṣi.dwell" ∨ x.stem = .root "iṇ" ∨ x.stem = .root "vam"
  | .alu => ((x.front = [.upa "ni"] ∨ x.front = [.word "tad"]) ∧ x.stem = .root "drā") ∨
      (x.front = [.word "śrat"] ∧ x.stem = .root "dhāñ") ∨
      x.stem = .derived "spṛha" "ṇic" ∨ x.stem = .derived "gṛha" "ṇic" ∨
      x.stem = .derived "pata" "ṇic" ∨ x.stem = .root "day"
  | .ru => (x.stem = .root "dāñ" ∨ x.stem = .root "do" ∨ x.stem = .root "deṅ") ∨
      x.stem = .root "dheṭ" ∨ x.stem = .root "ṣiñ" ∨ x.stem = .root "śad" ∨ x.stem = .root "sad"
  | .ghurac => x.stem = .root "bhās" ∨ x.stem = .root "mid" ∨
      (x.stem = .root "bhañj" ∧ x.role = .objectAsAgent)
  | .kurac => x.stem = .root "vid.know" ∨ (x.stem = .root "bhid" ∧ x.role = .objectAsAgent) ∨
      (x.stem = .root "chid" ∧ x.role = .objectAsAgent)
  | .uka => x.stem = .root "jāgṛ" ∨ x.stem = .derived "yaj" "yaṅ" ∨
      x.stem = .derived "jap" "yaṅ" ∨ x.stem = .derived "daṃś" "yaṅ"
  | .u => ((∃ r, x.stem = .derived r "san") ∨
      (x.front = [.upa "ā"] ∧ x.stem = .root "śaṃs.wish") ∨ x.stem = .root "bhikṣ") ∨
      (x.vedic = true ∧ ((∃ r, x.stem = .derived r "kyac") ∨
      (∃ r, x.stem = .derived r "kyaṅ") ∨ (∃ r, x.stem = .derived r "kyaṣ") ∨
      (∃ r, x.stem = .derived r "yak")))
  | .vind => x.stem = .root "vid.know"
  | .ich => x.stem = .root "iṣ.wish"
  | .ki | .kin => PerfectBase x
  | .aru => x.stem = .root "śṝ" ∨ x.stem = .root "vand"
  | .varac => x.stem = .derived "yā" "yaṅ"

/-! Generate the local word, including a replacement only in the
appropriate branch. Both u proposals for a modified radical face the
same insertion test. Both perfect proposals face the same liṭ test. -/

def preceding (x : Input) : Choice → List Prior
  | .ini => if x.stem == .root "vyath" then [.word "a"] else x.front
  | .alu => if x.front == [.word "tad"] && x.stem == .root "drā" then [.word "tan"] else x.front
  | _ => x.front

def body (x : Input) : Choice → Part
  | .vind => .adjusted x.stem "vind"
  | .ich => .adjusted x.stem "ich"
  | _ => .base x.stem

def perfect : Choice → Bool
  | .ki | .kin => true
  | _ => false

def before (x : Input) (a : Choice) :=
  ((preceding x a).map Part.prior).reverse ++ [body x a]

def query (x : Input) (a : Choice) : Habitual.Query :=
  {stem := x.stem, front := x.front, present := Tense.going x.time, role := x.role,
   readings := x.readings, vedic := x.vedic,
   result := .give (before x a ++ [.krt (title a)] ++
     if perfect a then [.perfectOperations] else [])}

def offer (x : Input) (a : Choice) :=
  let q := query x a
  match a with
  | .shakan => Habitual.listed q Habitual.shakanSet "ṣākan"
  | .ini => Habitual.ini q
  | .alu => Habitual.alu q
  | .ru => Habitual.listed q Habitual.ruSet "ru"
  | .ghurac => Habitual.brittle q
  | .kurac => Habitual.split q
  | .uka => Habitual.listed q [.root "jāgṛ"] "ūka" || Habitual.intensive q
  | .u => Habitual.want q || Habitual.denominative q
  | .vind | .ich => Habitual.insertion q
  | .ki | .kin => Habitual.imitate ⟨q,x.sounds⟩
  | .aru => Habitual.listed q [.root "śṝ",.root "vand"] "āru"
  | .varac => Habitual.listed q [.derived "yā" "yaṅ"] "varac"

section
open Habitual

private theorem ready (x : Input) (a : Choice) :
    ((query x a).present = true ∧ Relevant (query x a)) ↔ Qualified x := by
  simp only [query,Relevant,Typical,Qualified,Tense.going_iff]

private theorem plain (x : Input) (a : Choice) (h : preceding x a = x.front)
    (k : body x a = .base x.stem) (p : perfect a = false) :
    Licensed (query x a) (title a) ↔ Qualified x := by
  have t : Takes (query x a) (title a) := by
    rw [← takes_iff]
    simp [query,before,h,k,p,attach,assemble]
  rw [Licensed,and_iff_left t,ready]

private theorem ini_iff (x : Input) : offer x .ini = true ↔ Host x .ini ∧ Qualified x := by
  rw [offer,exactIni.iff_spec]
  change Host x .ini ∧ MemberSpec (query x .ini) "vyath" "a" "ini" ↔ _
  apply and_congr_right
  intro _
  by_cases e : x.stem = .root "vyath"
  · simp [MemberSpec,query,before,preceding,body,perfect,title,e,Qualified,Relevant,
      Typical,Tense.going_iff]
  · have t := plain x .ini (by simp [preceding,e]) rfl rfl
    simp only [MemberSpec,show (query x .ini).stem = x.stem from rfl,e,false_and,
      false_or,ne_eq,not_false_eq_true,true_and]
    exact t

private theorem alu_iff (x : Input) : offer x .alu = true ↔ Host x .alu ∧ Qualified x := by
  rw [offer,exactAlu.iff_spec,AluSpec]
  apply and_congr_right
  intro _
  by_cases f : x.front = [.word "tad"]
  · by_cases e : x.stem = .root "drā"
    · simp [MemberSpec,query,before,preceding,body,perfect,title,e,f,Qualified,Relevant,
        Typical,Tense.going_iff]
    · have t := plain x .alu (by simp [preceding,e]) rfl rfl
      simp only [MemberSpec,show (query x .alu).stem = x.stem from rfl,
        show (query x .alu).front = x.front from rfl,e,f,false_and,false_or,or_false,
        ne_eq,not_false_eq_true,true_and,not_true_eq_false]
      exact t
  · have t := plain x .alu (by simp [preceding,f]) rfl rfl
    simp only [show (query x .alu).front = x.front from rfl,f,false_and,false_or,ne_eq,
      not_false_eq_true,true_and]
    exact t

private theorem edits (x : Input) (a : Choice) (u : title a = "u")
    (h : preceding x a = x.front) (p : perfect a = false) (w : String) :
    Changed (query x a) w "u" ↔ Qualified x ∧ body x a = .adjusted x.stem w := by
  simp [Changed,formation_iff,query,before,assemble,h,p,u,Qualified,Relevant,Typical,
    Tense.going_iff,and_assoc]

private theorem perfect_iff (x : Input) (a : Choice) (h : a = .ki ∨ a = .kin) :
    offer x a = true ↔ Host x a ∧ Qualified x := by
  have grant : AsPerfect (query x a) "ki" ∨ AsPerfect (query x a) "kin" := by
    rcases h with rfl | rfl
    · left
      exact ⟨_,by simp [query,before,preceding,body,perfect,title,assemble],
        (formation_iff ..).mpr rfl⟩
    · right
      exact ⟨_,by simp [query,before,preceding,body,perfect,title,assemble],
        (formation_iff ..).mpr rfl⟩
  have eq : offer x a = imitate ⟨query x a,x.sounds⟩ := by rcases h with rfl|rfl <;> rfl
  have key : Host x a = PerfectBase x := by rcases h with rfl|rfl <;> rfl
  rw [eq,exactImitate.iff_spec,PerfectSpec,and_iff_left grant,key]
  simp only [query,Relevant,Typical,Tense.going_iff,Qualified,PerfectBase]
  exact ⟨fun ⟨v,t,⟨r,s⟩,d⟩ => ⟨⟨v,d⟩,t,r,s⟩,fun ⟨⟨v,d⟩,t,r,s⟩ => ⟨v,t,⟨r,s⟩,d⟩⟩

theorem offer_iff (x : Input) (a : Choice) : offer x a = true ↔ Host x a ∧ Qualified x := by
  cases a with
  | shakan =>
    rw [offer,exactShakan.iff_spec,ShakanSpec]
    exact and_congr_right fun _ => plain x .shakan rfl rfl rfl
  | ini => exact ini_iff x
  | alu => exact alu_iff x
  | ru =>
    rw [offer,exactRu.iff_spec,RuSpec]
    exact and_congr_right fun _ => plain x .ru rfl rfl rfl
  | ghurac =>
    rw [offer,exactBrittle.iff_spec,BrittleSpec]
    exact and_congr_right fun _ => plain x .ghurac rfl rfl rfl
  | kurac =>
    rw [offer,exactSplit.iff_spec,SplitSpec]
    exact and_congr_right fun _ => plain x .kurac rfl rfl rfl
  | uka =>
    rw [offer,Bool.or_eq_true,exactWake.iff_spec,exactIntensive.iff_spec,IntensiveSpec,
      ← or_and_right]
    exact and_congr_right fun _ => plain x .uka rfl rfl rfl
  | u =>
    rw [offer,Bool.or_eq_true,exactWant.iff_spec,WantSpec,
      exactDenominative.iff_spec,DenominativeSpec,← and_assoc,← or_and_right]
    exact and_congr_right fun _ => plain x .u rfl rfl rfl
  | vind =>
    rw [offer,exactInsertion.iff_spec,InsertionSpec,edits x .vind rfl rfl rfl,
      edits x .vind rfl rfl rfl]
    simp [Host,body,query]
  | ich =>
    rw [offer,exactInsertion.iff_spec,InsertionSpec,edits x .ich rfl rfl rfl,
      edits x .ich rfl rfl rfl]
    simp [Host,body,query]
  | ki => exact perfect_iff x .ki (.inl rfl)
  | kin => exact perfect_iff x .kin (.inr rfl)
  | aru =>
    rw [offer,exactAru.iff_spec]
    exact and_congr_right fun _ => plain x .aru rfl rfl rfl
  | varac =>
    rw [offer,exactWander.iff_spec]
    exact and_congr_right fun _ => plain x .varac rfl rfl rfl
end

/-! ## From the actual citation to the accent site

Use the marker parser of HabitKrt. The final i of ini is nasal in
instruction. The medial n therefore stays audible and cannot trigger
initial accent. The n of kin has exactly the opposite behaviour. -/

open B008 (Phone oral)

private def k : Phone := .c (.stop .velar .voiceless)
private def c : Phone := .c (.stop .palatal .voiceless)
private def n : Phone := .c (.stop .dental .nasal)

def citation : Choice → List Phone
  | .shakan => [.c .ss,oral .aa,k,oral .a,n]
  | .ini => [oral .i,n,.v .i .unspecified true]
  | .alu => [oral .aa,.c .l,oral .u,c]
  | .ru => [.c .r,oral .u]
  | .ghurac => [.c (.stop .velar .voicedAsp),oral .u,.c .r,oral .a,c]
  | .kurac => [k,oral .u,.c .r,oral .a,c]
  | .uka => [oral .uu,k,oral .a]
  | .u | .vind | .ich => [oral .u]
  | .ki => [k,oral .i]
  | .kin => [k,oral .i,n]
  | .aru => [oral .aa,.c .r,oral .u]
  | .varac => [.c .v,oral .a,.c .r,oral .a,c]

def code : Phone → Char
  | .c (.stop .velar .voiceless) => 'k'
  | .c .l => 'l' | .c .r => 'r' | .c .v => 'v'
  | .v .a .. => 'a' | .v .aa .. => 'A' | .v .uu .. => 'U'
  | p => HabitKrt.slp p

def log (a : Choice) := Markers.parse (.affix false false) (citation a)
def marks (a : Choice) := (Markers.deleted (log a)).map code
def residue (a : Choice) := String.mk ((Markers.audible (log a)).map code)

/-- The IAST key convention in Habitual omits recitational nasality. -/
def key (a : Choice) := Markers.spell ((citation a).map fun
  | .v v t _ => .v v t false
  | p => p)

def ending : Choice → String
  | .shakan => "Aka" | .ini => "in" | .alu => "Alu" | .ru => "ru"
  | .ghurac | .kurac => "ura" | .uka => "Uka"
  | .u | .vind | .ich => "u" | .ki | .kin => "i"
  | .aru => "Aru" | .varac => "vara"

def Initial (a : Choice) := a = .shakan ∨ a = .kin
def Final (a : Choice) := a = .alu ∨ a = .ghurac ∨ a = .kurac ∨ a = .varac

theorem parsed (a : Choice) :
    Markers.source (log a) = citation a ∧ key a = title a ∧ residue a = ending a ∧
    ('c' ∈ marks a ↔ Final a) ∧ ('Y' ∈ marks a ∨ 'n' ∈ marks a ↔ Initial a) := by
  refine ⟨(Markers.accounting ..).1,?_⟩
  cases a <;> unfold Initial Final <;> decide

def contact (s : String) (a : Choice) : AccentBases.Form :=
  {base := s, ending := residue a, markers := marks a, meaning := .agent}

def lastTest (s : String) (a : Choice) :=
  let f := contact s a
  AccentBases.cit ⟨f,acute (AccentBases.size f - 1) 0⟩

def firstTest (s : String) (a : Choice) :=
  let f := contact s a
  AccentBases.nasal ⟨f,acute 0 (AccentBases.size f - 1)⟩

theorem nonempty (a : Choice) : 0 < nuclei (ending a) := by cases a <;> decide

theorem accents (s : String) (a : Choice) :
    (lastTest s a = true ↔ Final a) ∧ (firstTest s a = true ↔ Initial a) := by
  have pos : 0 < AccentBases.size (contact s a) := by
    rw [AccentBases.size]
    change 0 < nuclei s + nuclei (residue a)
    rw [(parsed a).2.2.1]
    have := nonempty a
    omega
  have endPos : AccentBases.size (contact s a) - 1 < AccentBases.size (contact s a) := by omega
  have rest : AccentBases.size (contact s a) - (AccentBases.size (contact s a) - 1) - 1 = 0 :=
    by omega
  simp only [lastTest,firstTest,AccentBases.exactCit.iff_spec,AccentBases.exactNasals.iff_spec,
    AccentBases.Cit,AccentBases.Nasal,AccentBases.Initial,AccentBases.Ult,AccentBases.Peak,
    endPos,rest,pos,Nat.sub_zero,true_and,and_true,show (contact s a).elided = false from rfl]
  exact (parsed a).2.2.2

/-- The default marks the first *vowel* of the audible suffix. In ru
the consonant r has no position on the vowel tier. -/
def ordinary (a : Choice) : Pattern :=
  let sounds := (residue a).toList.map fun z =>
    if B132.isVowel z then B032.Sound.vowel z else .consonant z
  let marked := RootFormation.marked .udatta ⟨sounds,false,false⟩
  marked.flatten.filterMap fun
    | (.consonant _,_) => none
    | (.vowel _,some .udatta) => some .udatta
    | (.vowel _,_) => some .low

def pitch (s : String) (a : Choice) :=
  let len := AccentBases.size (contact s a)
  if lastTest s a then acute (len - 1) 0 else
  if firstTest s a then acute 0 (len - 1) else B132.lows (nuclei s) ++ ordinary a

/-- A description by kṛt families, without marker positions, deleted
letters, or candidate tests. -/
def contour (m : Nat) : Choice → Pattern
  | .shakan => acute 0 (m + 1)
  | .kin => acute 0 m
  | .alu | .ghurac | .kurac | .varac => acute (m + 1) 0
  | .uka | .aru => acute m 1
  | .ini | .ru | .u | .vind | .ich | .ki => acute m 0

theorem pitch_eq (s : String) (a : Choice) : pitch s a = contour (nuclei s) a := by
  have width : AccentBases.size (contact s a) = nuclei s + nuclei (ending a) := by
    simp only [AccentBases.size,contact,(parsed a).2.2.1]
  have last : lastTest s a = decide (a = .alu ∨ a = .ghurac ∨ a = .kurac ∨ a = .varac) :=
    by rw [Bool.eq_iff_iff,(accents s a).1,decide_eq_true_eq]; rfl
  have first : firstTest s a = decide (a = .shakan ∨ a = .kin) :=
    by rw [Bool.eq_iff_iff,(accents s a).2,decide_eq_true_eq]; rfl
  simp only [pitch,last,first,width]
  cases a <;> rfl

/-! ## Compose the stages

A frame contains the surviving suffix and instructions for preparing
its left context. No erased marker is visible to the supplier of that
context. The accent operation on the other hand still has the log. -/

structure Frame where
  parts : List Part
  ending : String
  lit : Bool
  deriving DecidableEq

abbrev Prepare := Frame → String

structure Output where
  frame : Frame
  tier : Pattern
  deriving DecidableEq

def frame (x : Input) (a : Choice) : Frame := ⟨before x a,residue a,perfect a⟩

def realize (x : Input) (left : Prepare) (a : Choice) : Output :=
  let f := frame x a
  ⟨f,pitch (left f) a⟩

def choices : List Choice :=
  [.shakan,.ini,.alu,.ru,.ghurac,.kurac,.uka,.u,.vind,.ich,.ki,.kin,.aru,.varac]

def run (x : Input) (left : Prepare) :=
  (choices.filter (offer x)).map fun a => (a,realize x left a)

def outputs (x : Input) (left : Prepare) := (run x left).map Prod.snd

/-- Read the left material outward from the suffix. The adjustments of
3.2.169 leave every governing element untouched. -/
def Inward (x : Input) : Choice → List Part
  | .ini => .base x.stem :: (if x.stem = .root "vyath" then [.prior (.word "a")]
      else x.front.map .prior)
  | .alu => .base x.stem :: (if x.front = [.word "tad"] ∧ x.stem = .root "drā"
      then [.prior (.word "tan")] else x.front.map .prior)
  | .vind => .adjusted x.stem "vind" :: x.front.map .prior
  | .ich => .adjusted x.stem "ich" :: x.front.map .prior
  | _ => .base x.stem :: x.front.map .prior

def Segmented (x : Input) (a : Choice) (f : Frame) :=
  f.parts.reverse = Inward x a ∧ f.ending = ending a ∧
    (f.lit = true ↔ a = .ki ∨ a = .kin)

theorem frame_iff (x : Input) (a : Choice) (f : Frame) :
    f = frame x a ↔ Segmented x a f := by
  have parts : (before x a).reverse = Inward x a := by
    cases a <;> simp [before,body,preceding,Inward,apply_ite List.map]
    all_goals split <;> simp_all
  have directive : perfect a = true ↔ a = .ki ∨ a = .kin := by cases a <;> decide
  rcases f with ⟨ps,e,b⟩
  simp only [Segmented,frame,Frame.mk.injEq,← parts,← directive,← Bool.eq_iff_iff,
    List.reverse_inj,(parsed a).2.2.1]

def Derives (x : Input) (left : Prepare) (a : Choice) (y : Output) :=
  Qualified x ∧ Host x a ∧ Segmented x a y.frame ∧
  y.tier = contour (nuclei (left y.frame)) a

theorem realize_iff (x : Input) (left : Prepare) (a : Choice) (y : Output) :
    y = realize x left a ↔ Segmented x a y.frame ∧
      y.tier = contour (nuclei (left y.frame)) a := by
  rcases y with ⟨f,t⟩
  simp only [realize,Output.mk.injEq,← frame_iff,pitch_eq]
  exact and_congr_right fun h => by rw [h]

-- connects: Panini.Certified.Habitual | Panini.Certified.AccentBases | trace_iff | The licensed word fixes the changed material, overt affix and accent site after marker loss.
theorem trace_iff (x : Input) (left : Prepare) (a : Choice) (y : Output) :
    (a,y) ∈ run x left ↔ Derives x left a y := by
  have total (b : Choice) : b ∈ choices := by cases b <;> decide
  simp only [run,List.mem_map,List.mem_filter,total,true_and,Prod.mk.injEq,offer_iff]
  constructor
  · rintro ⟨_,⟨h,q⟩,rfl,rfl⟩
    exact ⟨q,h,(realize_iff ..).mp rfl⟩
  · rintro ⟨q,h,f,t⟩
    exact ⟨a,⟨h,q⟩,rfl,((realize_iff ..).mpr ⟨f,t⟩).symm⟩

-- connects: Panini.Certified.Habitual | Panini.Certified.AccentBases | sound_complete | Recover every permitted segmented and accented output without supplying the kṛt or any markers.
theorem sound_complete (x : Input) (left : Prepare) (y : Output) :
    y ∈ outputs x left ↔ ∃ a, Derives x left a y := by
  rw [outputs,List.mem_map]
  constructor
  · rintro ⟨⟨a,t⟩,h,rfl⟩
    exact ⟨a,(trace_iff ..).mp h⟩
  · rintro ⟨a,h⟩
    exact ⟨(a,y),(trace_iff ..).mpr h,rfl⟩

theorem bound (x : Input) (left : Prepare) : (run x left).length ≤ 14 := by
  rw [run,List.length_map]
  exact List.length_filter_le ..

/-! ## Inverting an audible i

No overt n and no perfect flag need be supplied. The recovered
directive preserves the present construction. The two histories
coincide in pitch precisely when the left piece has no vowel. -/

def iFrame (x : Input) : Frame :=
  ⟨(x.front.map Part.prior).reverse ++ [.base x.stem],"i",true⟩

theorem read_i (x : Input) (left : Prepare) (y : Output) :
    y ∈ outputs x left ∧ y.frame.ending = "i" ↔
      Qualified x ∧ PerfectBase x ∧ y.frame = iFrame x ∧
        (y.tier = acute (nuclei (left y.frame)) 0 ∨
         y.tier = acute 0 (nuclei (left y.frame))) := by
  rw [sound_complete]
  constructor
  · rintro ⟨⟨a,q,h,f,t⟩,e⟩
    have eq : ending a = "i" := f.2.1.symm.trans e
    have possible : a = .ki ∨ a = .kin := by
      cases a <;> simp_all only [ending] <;> first | decide | contradiction
    rcases possible with rfl|rfl
    · exact ⟨q,h,(frame_iff ..).mpr f,.inl t⟩
    · exact ⟨q,h,(frame_iff ..).mpr f,.inr t⟩
  · rintro ⟨q,h,f,t⟩
    refine ⟨?_,by rw [f]; rfl⟩
    rcases t with t|t
    · exact ⟨.ki,q,h,(frame_iff ..).mp f,t⟩
    · exact ⟨.kin,q,h,(frame_iff ..).mp f,t⟩

theorem distinct (x : Input) (left : Prepare) :
    realize x left .ki ≠ realize x left .kin ↔ 0 < nuclei (left (iFrame x)) := by
  simp only [realize,pitch_eq,ne_eq,Output.mk.injEq,contour]
  change ¬ (iFrame x = iFrame x ∧
    acute (nuclei (left (iFrame x))) 0 = acute 0 (nuclei (left (iFrame x)))) ↔ _
  rw [and_iff_right rfl]
  constructor
  · intro h
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero] at h
    exact h rfl
  · exact fun h => B132.different_sites (Nat.ne_of_gt h)

/-! Local controls. The Vedic example uses the left piece of jagmi
(B047.litContrast) and the promoted-object example uses the left
piece of bhaṅgura (B047.ghuracRole). Input strings at the pitch step
are SLP1. -/
private def sample (r : String) : Input :=
  {stem := .root r,time := ⟨10,5,8,⟨8,some 3⟩,[]⟩,readings := [.custom]}

private def chandas : Input :=
  {sample "gam" with vedic := true, sounds := [.consonant "g",.vowel "a",.consonant "m"]}

theorem two_accents :
    outputs chandas (fun _ => "jagm") =
      [⟨⟨[.base (.root "gam")],"i",true⟩,[.low,.udatta]⟩,
       ⟨⟨[.base (.root "gam")],"i",true⟩,[.udatta,.low]⟩] ∧
    outputs {chandas with vedic := false} (fun _ => "jagm") = [] := by
  exact ⟨rfl,rfl⟩

/-- The ā of dāñ supplies eligibility by its sound alone at 171.
Only ki and kin give the supplier of the left piece a liṭ directive.
Compare dadi and dāru in B047. -/
theorem three_histories :
    outputs {chandas with stem := .root "dāñ",sounds := [.consonant "d",.vowel "ā"]}
        (fun f => if f.lit then "dad" else "dA") =
      [⟨⟨[.base (.root "dāñ")],"ru",false⟩,[.low,.udatta]⟩,
       ⟨⟨[.base (.root "dāñ")],"i",true⟩,[.low,.udatta]⟩,
       ⟨⟨[.base (.root "dāñ")],"i",true⟩,[.udatta,.low]⟩] := by
  rfl

theorem overlaps :
    outputs (sample "bhikṣ") (fun _ => "Bikz") =
      [⟨⟨[.base (.root "bhikṣ")],"Aka",false⟩,[.udatta,.low,.low]⟩,
       ⟨⟨[.base (.root "bhikṣ")],"u",false⟩,[.low,.udatta]⟩] ∧
    outputs (sample "vid.know") (fun f => if f.ending == "u" then "vind" else "vid") =
      [⟨⟨[.base (.root "vid.know")],"ura",false⟩,[.low,.low,.udatta]⟩,
       ⟨⟨[.adjusted (.root "vid.know") "vind"],"u",false⟩,[.low,.udatta]⟩] := by
  exact ⟨rfl,rfl⟩

theorem modified_members :
    outputs {sample "vyath" with front := [.word "nañ"]} (fun _ => "avyaT") =
      [⟨⟨[.prior (.word "a"),.base (.root "vyath")],"in",false⟩,[.low,.low,.udatta]⟩] ∧
    outputs {sample "drā" with front := [.word "tad"]} (fun _ => "tandr") =
      [⟨⟨[.prior (.word "tan"),.base (.root "drā")],"Alu",false⟩,[.low,.low,.udatta]⟩] ∧
    outputs {sample "bhañj" with role := .objectAsAgent} (fun _ => "BaNg") =
      [⟨⟨[.base (.root "bhañj")],"ura",false⟩,[.low,.low,.udatta]⟩] := by
  exact ⟨rfl,rfl,rfl⟩

private def derived (s a : String) : Input := {sample s with stem := .derived s a}

theorem layers :
    outputs (derived "yaj" "yaṅ") (fun _ => "yAyaj") =
      [⟨⟨[.base (.derived "yaj" "yaṅ")],"Uka",false⟩,[.low,.low,.udatta,.low]⟩] ∧
    outputs (derived "yā" "yaṅ") (fun _ => "yAyA") =
      [⟨⟨[.base (.derived "yā" "yaṅ")],"vara",false⟩,[.low,.low,.low,.udatta]⟩] ∧
    outputs {derived "mitra" "kyac" with vedic := true} (fun _ => "mitray") =
      [⟨⟨[.base (.derived "mitra" "kyac")],"u",false⟩,[.low,.low,.udatta]⟩] := by
  exact ⟨rfl,rfl,rfl⟩

theorem vowel_suffixes :
    outputs (sample "jāgṛ") (fun _ => "jAgar") =
      [⟨⟨[.base (.root "jāgṛ")],"Uka",false⟩,[.low,.low,.udatta,.low]⟩] ∧
    outputs (sample "vand") (fun _ => "vand") =
      [⟨⟨[.base (.root "vand")],"Aru",false⟩,[.low,.udatta,.low]⟩] ∧
    outputs (sample "iṣ.wish") (fun _ => "icC") =
      [⟨⟨[.adjusted (.root "iṣ.wish") "ich"],"u",false⟩,[.low,.udatta]⟩] ∧
    outputs (derived "kṛñ" "san") (fun _ => "cikIrz") =
      [⟨⟨[.base (.derived "kṛñ" "san")],"u",false⟩,[.low,.low,.udatta]⟩] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem controls (left : Prepare) :
    outputs (sample "bhañj") left = [] ∧
    outputs (sample "vid.acquire") left = [] ∧
    outputs (sample "vyath") left = [] ∧
    outputs (sample "yā") left = [] ∧
    outputs (derived "mitra" "kyac") left = [] ∧
    outputs {sample "bhikṣ" with readings := [.ability]} left = [] ∧
    outputs {chandas with time := ⟨10,5,8,⟨8,some 3⟩,[⟨1,some 1⟩]⟩} left = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.DispositionName
