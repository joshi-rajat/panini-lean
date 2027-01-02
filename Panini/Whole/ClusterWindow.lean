import Panini.Certified.NasalExceptions
import Panini.Certified.SoundRestrictions

/-!
# One source of ṇ, with the boundaries put back

Given a proposed trigger in the first constituent and a dental n in
the last, derive the whole unaccented interval, including both flanks.
A first pass checks the actual sounds. A second consults the constituent
boundaries, lexical evidence and history of the *same* focus. In
particular we factor the test already implicit in 8.4.2. A whole
intervening pada can defeat a perfectly transparent sequence of phones.
No sound is deleted to make that test.

The analysis identifies the lexical entries, the original first form
(before coalescence), the dependency indices, the root at suffix
assignment and the indexed log of root finals. The current flanks give
the source offset, both edge tests, the avagraha index and the entire
headword for additional gaṇa citations. This slice uses binary members
(including nas from nāsikā) or verbal and antar contacts. No ācārya
derivative, final an exception, competing trigger or independent later
edit is assumed. Empty output means no reading through these clauses.
The two shapes for bahulam describe usage collectively.

The conventions and contrasts follow the Kāśikā and Nyāsa readings in
Certified.ClusterChanges (especially 4–8, 17–18, 21 and 29–34),
Certified.SoundRestrictions and Certified.NasalExceptions.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.21.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.38.htm
-/

namespace Panini.Whole.ClusterWindow

open Certified ClusterChanges
open ClusterChanges (Unit)

structure Frame where
  left : List Letter := []
  src : Letter
  rest : List Letter := []
  intervening : List ClusterChanges.Unit := []
  onset : List Letter := []
  tail : List Letter := []
  connected : Bool := true
  nextPada : Bool := true
  sense : Nat := 0
  book : List NasalExceptions.BookEntry := []

def Frame.units (f : Frame) :=
  f.rest.map Unit.segment ++ f.intervening ++ f.onset.map Unit.segment

def Frame.gap (f : Frame) := f.units.flatMap Unit.spell
def Frame.before (f : Frame) := f.left ++ (f.src :: f.gap)

def sound (retro : Bool) : Sound := if retro then .«ṇ» else .n

/-- Strip grouping, retaining every phone, for the preliminary permission. -/
def trial (f : Frame) (retro : Bool) : Span :=
  {propose f.src f.gap (sound retro) with connected := f.connected}

def original (f : Frame) : Span :=
  {trial f false with gap := f.units}

def form (f : Frame) (retro : Bool) :=
  f.left ++ (trial f retro).out ++ f.tail

theorem spelling (f : Frame) (b : Bool) :
    form f b = f.before ++ lit (sound b) :: f.tail := by
  simp [form,Frame.before,trial,propose,List.append_assoc]

theorem distinct (f : Frame) : form f false ≠ form f true := by
  rw [spelling,spelling]
  simp [sound,lit]

theorem retained (f : Frame) : Keeps (original f) := rfl

/-- The same phones are passed to all the local tests. -/
theorem flatten (xs : List Letter) :
    (xs.map Unit.segment).flatMap Unit.spell = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [Unit.spell,ih]

def OpenSounds (f : Frame) :=
  f.connected = true ∧ Cause f.src ∧ ∀ a ∈ f.gap, Pass a

def Across (f : Frame) := ∃ xs, Unit.pada xs ∈ f.units

theorem path_iff (f : Frame) (b : Bool) :
    Path (trial f b) ↔ OpenSounds f := by
  simp [Path,trial,propose,Transparent,Unit.spell,OpenSounds]

theorem grouped (f : Frame) :
    Path (original f) ↔ OpenSounds f ∧ ¬ Across f := by
  constructor
  · rintro ⟨conn,src,h,_⟩
    refine ⟨⟨conn,src,?_⟩,?_⟩
    · intro a ha
      obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp ha
      exact (h u hu).2 a ha
    · rintro ⟨xs,hx⟩
      exact (h _ hx).1 xs rfl
  · rintro ⟨⟨conn,src,h⟩,clear⟩
    refine ⟨conn,src,?_,rfl⟩
    intro u hu
    exact ⟨fun xs e => clear ⟨xs,e ▸ hu⟩,
      fun x hx => h x (List.mem_flatMap.mpr ⟨u,hu,hx⟩)⟩

/-! ## Positive contributions from the two members -/

structure Pair where
  first : String
  second : String
  named : Bool := false
  citation : List Letter := []
  plant : Plant := .other
  irikadi : Bool := false
  load : Bool := false
  origin : String := ""
  vedic : Bool := false
  cuts : List Nat := []

def member (f : Frame) (p : Pair) (b : Bool) : Compound :=
  {w := trial f b, first := p.first, second := p.second, name := p.named,
   firstForm := p.citation, plant := p.plant, irikadi := p.irikadi, loaded := p.load}

def recited (f : Frame) (p : Pair) (b : Bool) : Recitation :=
  ⟨member f p b,p.vedic,f.left.length,p.cuts⟩

def usage (f : Frame) (p : Pair) : NasalExceptions.Variants :=
  ⟨⟨trial f false,p.first,p.origin,p.second⟩,(trial f false).out,(trial f true).out⟩

theorem usage_iff (f : Frame) (p : Pair) :
    NasalExceptions.both (usage f p) = true ↔
      OpenSounds f ∧ p.first ∈ Batch.B015.pradi ∧ p.second = "nas" ∧
        (p.origin = "asmad" ∨ p.origin = "nāsikā") := by
  rw [NasalExceptions.exactVariants.iff_spec]
  simp only [NasalExceptions.BothSpec,usage,path_iff,Keeps,Changes]
  simp [trial,propose,sound,flatten]

/-- 5 overrides 4. The restriction for a named vana replaces the
general name test, even when the gap contains g. -/
def inPair (f : Frame) (p : Pair) (b : Bool) :=
  let q := member f p b
  if p.second == "vana" then
    forestTen q || (forestLimit q && !ten p.first) || plantForest q
  else
    names q || day q || vehicle q || divided (recited f p b) ||
      NasalExceptions.both (usage f p)

def PairReading (f : Frame) (p : Pair) (b : Bool) :=
  let q := member f p b
  (p.second = "vana" ∧
    (ForestTenSpec q ∨ (ForestLimitSpec q ∧ ¬Ten p.first) ∨ PlantSpec q)) ∨
  (p.second ≠ "vana" ∧
    (NameSpec q ∨ DaySpec q ∨ VehicleSpec q ∨ DividedSpec (recited f p b) ∨
     (OpenSounds f ∧ p.first ∈ Batch.B015.pradi ∧ p.second = "nas" ∧
       (p.origin = "asmad" ∨ p.origin = "nāsikā"))))

theorem pair_iff (f : Frame) (p : Pair) (b : Bool) :
    inPair f p b = true ↔ PairReading f p b := by
  by_cases h : p.second = "vana" <;>
    simp only [inPair,PairReading,beq_iff_eq,h,ne_eq,if_true,if_false,not_true_eq_false,
      false_and,not_false_eq_true,true_and,false_or,or_false,Bool.or_eq_true,
      Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,ten_iff,exactForestTen.iff_spec,
      exactForestLimit.iff_spec,exactPlant.iff_spec,exactNames.iff_spec,exactDay.iff_spec,
      exactVehicle.iff_spec,exactDivision.iff_spec,usage_iff,or_assoc]

theorem pair_path {f : Frame} {p : Pair} {b : Bool} (h : PairReading f p b) :
    OpenSounds f := by
  rcases h with ⟨_,a | ⟨a,_⟩ | a⟩ | ⟨_,a | a | a | a | a⟩
  all_goals first | exact a.1 | exact (path_iff f b).mp a.1

/-! ## Governing prefixes, antar and the time of suffix assignment -/

structure Predicate where
  source : Source
  node : Nat
  verb : String
  citation : List Letter := []
  locus : Locus := .root
  ghu : Bool := false
  afterNi : List BetweenNiAndRoot := []
  regional : Bool := false
  atAssignment : List Letter := []
  extension : Option String := none
  snapshots : List (Nat × Sound) := []

def host (p : Predicate) (w : Span) : Verbal :=
  {w,source := p.source, node := p.node, verb := p.verb,
   citation := p.citation, locus := p.locus, ghu := p.ghu, niGap := p.afterNi,
   region := p.regional, krtBase := p.atAssignment, extensionAtKrt := p.extension}

def ask (f : Frame) (p : Predicate) (b : Bool) := host p (trial f b)

/-- Check the seven-root veto on the dental proposal. The nasal-base
restriction can prescribe either shape, so ask it about both before
consulting the general kṛt rule and its options. -/
def suffix (f : Frame) (p : Predicate) (b : Bool) :=
  let d := ask f p false
  let r := ask f p true
  let q := ask f p b
  if sevenRoots d then !b
  else if numLimit d || numLimit r then numLimit q
  else primary q || causative q || consonantStart q

def SuffixReading (f : Frame) (p : Predicate) (b : Bool) :=
  let d := ask f p false
  let r := ask f p true
  let q := ask f p b
  (SevenSpec d ∧ b = false) ∨
  (¬ SevenSpec d ∧ (NumLimitSpec q ∨
    (¬ NumLimitSpec d ∧ ¬ NumLimitSpec r ∧
      (PrimarySpec q ∨ CausativeSpec q ∨ ConsonantStartSpec q))))

theorem suffix_iff (f : Frame) (p : Predicate) (b : Bool) :
    suffix f p b = true ↔ SuffixReading f p b := by
  have step (c x y : Bool) : (if c then x else y) = true ↔
      (c = true ∧ x = true) ∨ (¬c = true ∧ y = true) := by cases c <;> simp
  simp only [suffix,SuffixReading,step,Bool.or_eq_true,exactSeven.iff_spec,
    exactNasalBase.iff_spec,exactPrimary.iff_spec,exactNiKrt.iff_spec,
    exactPenultimate.iff_spec]
  by_cases h : SevenSpec (ask f p false)
  · simp [h]
  by_cases d : NumLimitSpec (ask f p false)
  · simp [h,d]
  by_cases r : NumLimitSpec (ask f p true)
  · simp [h,d,r]
  have empty : ¬ NumLimitSpec (ask f p b) := by cases b <;> assumption
  simp [h,d,r,empty,or_assoc]

def inVerb (f : Frame) (p : Predicate) (b : Bool) :=
  let q := ask f p b
  restored q || threeRoots q || niFixed q || remainder q ||
    internalHan q || ayana q || suffix f p b

def VerbReading (f : Frame) (p : Predicate) (b : Bool) :=
  let q := ask f p b
  RestoredSpec q ∨ ThreeSpec q ∨ NiFixedSpec q ∨ RemainderSpec q ∨
    InsideHanSpec q ∨ AyanaSpec q ∨ SuffixReading f p b

theorem verb_iff (f : Frame) (p : Predicate) (b : Bool) :
    inVerb f p b = true ↔ VerbReading f p b := by
  simp only [inVerb,VerbReading,Bool.or_eq_true,or_assoc,exactRestore.iff_spec,
    exactThree.iff_spec,exactNi.iff_spec,exactRemainder.iff_spec,
    exactInsideHan.iff_spec,exactAyana.iff_spec,suffix_iff]

theorem verb_path {f : Frame} {p : Predicate} {b : Bool} (h : VerbReading f p b) :
    OpenSounds f := by
  rcases h with a | a | a | a | a | a | h
  · exact (path_iff f b).mp a.1.1
  · exact (path_iff f b).mp a.1.1
  · exact (path_iff f b).mp a.1.1
  · exact (path_iff f b).mp a.1.1
  · exact (path_iff f b).mp a.1
  · exact (path_iff f b).mp a.1
  rcases h with ⟨a,_⟩ | ⟨_,a | ⟨_,_,a | a | a⟩⟩
  · exact (path_iff f false).mp a.1.1
  all_goals exact (path_iff f b).mp a.1.1

inductive Analysis where
  | members (p : Pair)
  | verbal (p : Predicate)

def localTest (f : Frame) (a : Analysis) (b : Bool) :=
  match a with
  | .members p => inPair f p b
  | .verbal p => inVerb f p b

def License (f : Frame) (a : Analysis) (b : Bool) :=
  match a with
  | .members p => PairReading f p b
  | .verbal p => VerbReading f p b

theorem local_iff (f : Frame) (a : Analysis) (b : Bool) :
    localTest f a b = true ↔ License f a b := by
  cases a
  · exact pair_iff ..
  · exact verb_iff ..

theorem licensed_path {f : Frame} {a : Analysis} {b : Bool}
    (h : License f a b) : OpenSounds f := by
  cases a
  · exact pair_path h
  · exact verb_path h

/-! ## Reinsert the boundaries and test the history of the same focus -/

def edge (f : Frame) : Edge :=
  ⟨original f,f.left.length,(f.left ++ f.src :: f.rest).length,f.nextPada⟩

def previous (f : Frame) : Analysis → Bool
  | .members _ => false
  | .verbal p => SoundRestrictions.past ⟨host p (original f),p.snapshots⟩

def HadSha : Analysis → Prop
  | .members _ => False
  | .verbal p => p.source = .upasarga p.node ∧ p.locus = .root ∧
      p.verb = "naś" ∧ (p.node, Sound.«ṣ») ∈ p.snapshots

theorem previous_iff (f : Frame) (a : Analysis) :
    previous f a = true ↔ Path (original f) ∧ HadSha a := by
  cases a with
  | members => simp [previous,HadSha]
  | verbal p =>
    rw [previous,SoundRestrictions.exactHistory.iff_spec]
    simp only [SoundRestrictions.PastVeto,Prefix,host,HadSha,retained,and_true,and_assoc]

def part : Analysis → NasalExceptions.Part
  | .members p => .second p.first p.second p.named
  | .verbal p => .verb p.verb (p.extension.getD "")

def entry (f : Frame) (a : Analysis) : NasalExceptions.Veto :=
  {w := original f,part := part a,lexicon := f.book,sense := f.sense,
   left := f.before,right := f.tail}

def Lexical (f : Frame) (a : Analysis) :=
  NasalExceptions.Listed (part a) ∨
    ∃ e ∈ f.book, e.sense = f.sense ∧ e.index = f.before.length ∧
      e.word = f.before ++ lit .n :: f.tail

theorem entry_iff (f : Frame) (a : Analysis) :
    NasalExceptions.veto (entry f a) = true ↔ Path (original f) ∧ Lexical f a := by
  have no : ¬NasalExceptions.BothTeacher (entry f a) := by
    cases a <;> simp [NasalExceptions.BothTeacher,entry,part]
  rw [NasalExceptions.exactVeto.iff_spec]
  simp only [NasalExceptions.VetoSpec,no,false_and,false_or,not_false_eq_true,true_and]
  change _ ∧ Lexical f a ∧ Keeps (original f) ↔ _
  rw [and_iff_left (retained f)]
  rfl

def stops (f : Frame) (a : Analysis) :=
  SoundRestrictions.intervenes (original f) || boundary (edge f) ||
  previous f a || SoundRestrictions.boundary ⟨original f,f.tail⟩ ||
  NasalExceptions.veto (entry f a)

def Barred (f : Frame) (a : Analysis) :=
  Across f ∨ (f.src = lit .«ṣ» ∧ f.rest = [] ∧ f.nextPada = true) ∨
    HadSha a ∨ f.tail = [] ∨ Lexical f a

theorem at_source (f : Frame) :
    boundary (edge f) = true ↔
    Path (original f) ∧ f.src = lit .«ṣ» ∧ f.rest = [] ∧ f.nextPada = true := by
  rw [exactBoundary.iff_spec]
  have src : (original f).src = f.src := rfl
  simp [BoundarySpec,edge,retained,src,Nat.succ_eq_add_one]

theorem at_target (f : Frame) :
    SoundRestrictions.boundary ⟨original f,f.tail⟩ = true ↔
      Path (original f) ∧ f.tail = [] := by
  rw [SoundRestrictions.exactBoundaryVeto.iff_spec]
  simp only [SoundRestrictions.AtEdge,retained,and_true]
  cases f.tail with
  | nil => simp
  | cons x xs =>
    simp only [List.cons_ne_nil,and_false,iff_false]
    exact fun h => h.2 x List.mem_cons_self

theorem crossing (f : Frame) (h : OpenSounds f) :
    SoundRestrictions.intervenes (original f) = true ↔ Across f := by
  rw [SoundRestrictions.exactIntervention.iff_spec]
  exact ⟨fun p => p.2.2.2.1, fun p => ⟨h.1,h.2.1,rfl,p,retained _⟩⟩

theorem stops_iff (f : Frame) (a : Analysis) (h : OpenSounds f) :
    stops f a = true ↔ Barred f a := by
  simp only [stops,Bool.or_eq_true,crossing f h,at_source,previous_iff,at_target,
    entry_iff,grouped,h,true_and,Barred,or_assoc]
  by_cases c : Across f <;> simp [c]

/-- An optional proposal and its blocked retroflex branch produce
only one dental reading. No prohibition creates a missing proposal. -/
def choices (f : Frame) (a : Analysis) : List Bool :=
  if localTest f a true then
    if stops f a then [false]
    else if localTest f a false then [false,true] else [true]
  else if localTest f a false then [false] else []

def Allowed (f : Frame) (a : Analysis) : Bool → Prop
  | true => License f a true ∧ ¬Barred f a
  | false => License f a false ∨ (License f a true ∧ Barred f a)

theorem choices_iff (f : Frame) (a : Analysis) (b : Bool) :
    b ∈ choices f a ↔ Allowed f a b := by
  by_cases r : localTest f a true = true
  · have s := stops_iff f a (licensed_path ((local_iff ..).mp r))
    by_cases stop : stops f a = true <;> by_cases d : localTest f a false = true <;>
      cases b <;> simp [choices,Allowed,← local_iff,← s,r,stop,d]
  · by_cases d : localTest f a false = true <;>
      cases b <;> simp [choices,Allowed,← local_iff,r,d]

def derive (f : Frame) (a : Analysis) := (choices f a).map (form f)

def Reading (f : Frame) (a : Analysis) (xs : List Letter) :=
  (Allowed f a false ∧ xs = f.before ++ lit .n :: f.tail) ∨
  (Allowed f a true ∧ xs = f.before ++ lit .«ṇ» :: f.tail)

-- connects: Panini.Certified.ClusterChanges | Panini.Certified.SoundRestrictions | surface_iff | The same indexed root log and both computed edges settle whether a proposed change survives.
-- connects: Panini.Certified.ClusterChanges | Panini.Certified.NasalExceptions | surface_iff | Both usage shapes and the compound grant face the same lexical and indexed headword vetoes.
theorem surface_iff (f : Frame) (a : Analysis) (xs : List Letter) :
    xs ∈ derive f a ↔ Reading f a xs := by
  rw [derive,List.mem_map]
  constructor
  · rintro ⟨b,m,rfl⟩
    cases b
    · exact .inl ⟨(choices_iff ..).mp m,spelling ..⟩
    · exact .inr ⟨(choices_iff ..).mp m,spelling ..⟩
  · rintro (⟨h,rfl⟩ | ⟨h,rfl⟩)
    · exact ⟨false,(choices_iff ..).mpr h,spelling ..⟩
    · exact ⟨true,(choices_iff ..).mpr h,spelling ..⟩

theorem restored_path {f : Frame} {a : Analysis} (h : form f true ∈ derive f a) :
    Path (original f) := by
  obtain ⟨b,m,e⟩ := List.mem_map.mp h
  cases b
  · exact (distinct f e).elim
  · have k := (choices_iff f a true).mp m
    exact (grouped _).mpr ⟨licensed_path k.1,fun c => k.2 (.inl c)⟩

theorem progress (f : Frame) (a : Analysis) :
    (∃ xs, xs ∈ derive f a) ↔ License f a false ∨ License f a true := by
  constructor
  · rintro ⟨xs,m⟩
    rcases (surface_iff ..).mp m with ⟨d | ⟨r,_⟩,_⟩ | ⟨⟨r,_⟩,_⟩
    · exact .inl d
    · exact .inr r
    · exact .inr r
  · rintro (d | r)
    · exact ⟨_,(surface_iff ..).mpr (.inl ⟨.inl d,rfl⟩)⟩
    · by_cases stop : Barred f a
      · exact ⟨_,(surface_iff ..).mpr (.inl ⟨.inr ⟨r,stop⟩,rfl⟩)⟩
      · exact ⟨_,(surface_iff ..).mpr (.inr ⟨⟨r,stop⟩,rfl⟩)⟩

theorem finite_choices (f : Frame) (a : Analysis) :
    (derive f a).Nodup ∧ (derive f a).length ≤ 2 := by
  unfold derive choices
  split
  · split
    · simp
    · split <;> simp [distinct]
  · split <;> simp

/-- An unexempted crossing forces
a dental result for *every* live proposal, including an option. -/
theorem opaque_result (f : Frame) (a : Analysis) (c : Across f)
    (h : License f a false ∨ License f a true) :
    derive f a = [form f false] := by
  by_cases r : localTest f a true = true
  · have s := (stops_iff f a (licensed_path ((local_iff ..).mp r))).mpr (.inl c)
    simp [derive,choices,r,s]
  · have d := (local_iff f a false).mpr (h.resolve_right (mt (local_iff ..).mpr r))
    simp [derive,choices,r,d]

/-! ## A copy and the linked root of an

For the joint grant, work at the permission stage, before external
prohibitions. The first n is the beginning of the copy. A supplied
offset into its actual tail locates the second target. The second n
cannot be reached by trying 19 twice. The first n is itself opaque.
The one extended proposal must change both sites.
-/

structure Copy where
  owner : Option Nat
  offset : Nat

def copied (f : Frame) (p : Predicate) (c : Copy) : Echo :=
  let between := f.tail.take c.offset
  let next := (f.tail.drop c.offset).headD Letter.other
  let w := {(original f) with
    out := (original f).emit .«ṇ» ++ between ++ [lit .«ṇ»]}
  ⟨host p w,c.owner,between,next⟩

def joint (f : Frame) (p : Predicate) (c : Copy) :=
  let e := copied f p c
  if double e then some (f.left ++ e.q.w.out ++ f.tail.drop (c.offset + 1))
  else none

def farther (f : Frame) (p : Predicate) (c : Copy) : Verbal :=
  let w := {(original f) with
    gap := f.units ++ Unit.segment (lit .n) :: (f.tail.take c.offset).map Unit.segment,
    target := (f.tail.drop c.offset).headD Letter.other}
  host p {w with out := w.emit .«ṇ»}

theorem opaque_copy (f : Frame) (p : Predicate) (c : Copy) :
    breath (farther f p c) = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [exactBreath.iff_spec] at h
  have mem : Unit.segment (lit .n) ∈ (farther f p c).w.gap :=
    List.mem_append_right _ List.mem_cons_self
  have pass := (h.1.1.2.2.1 _ mem).2 _ (List.mem_cons_self (a := lit .n))
  exact absurd ((through_iff _).mpr pass) (by decide)

theorem joint_test (f : Frame) (p : Predicate) (c : Copy) :
    double (copied f p c) = true ↔
      (Path (original f) ∧ p.source = .upasarga p.node ∧ p.locus = .root ∧ p.verb = "aniti") ∧
      c.owner = some p.node ∧ (f.tail.drop c.offset).headD Letter.other = lit .n := by
  rw [exactBoth.iff_spec]
  simp [DoubleSpec,copied,Prefix,Breathe,Path,host,Span.emit,List.append_assoc,and_assoc]

def JointReading (f : Frame) (p : Predicate) (c : Copy) (xs : List Letter) :=
  Path (original f) ∧ p.source = .upasarga p.node ∧ p.locus = .root ∧
  p.verb = "aniti" ∧ c.owner = some p.node ∧
  ∃ mid rest, mid.length = c.offset ∧ f.tail = mid ++ lit .n :: rest ∧
    xs = f.before ++ lit .«ṇ» :: (mid ++ lit .«ṇ» :: rest)

theorem at_copy (f : Frame) (c : Copy)
    (n : (f.tail.drop c.offset).headD Letter.other = lit .n) :
    (f.tail.take c.offset).length = c.offset ∧
      f.tail = f.tail.take c.offset ++ lit .n :: f.tail.drop (c.offset + 1) := by
  cases e : f.tail.drop c.offset with
  | nil => simp [e,List.headD,lit] at n
  | cons x xs =>
    have size : c.offset ≤ f.tail.length := by
      have := congrArg List.length e
      simp only [List.length_drop,List.length_cons] at this
      omega
    have eq : x = lit .n := by simpa [e,List.headD] using n
    rw [List.length_take,Nat.min_eq_left size,← List.drop_drop,e,← eq]
    simpa only [e,List.drop_succ_cons,List.drop_zero,true_and]
      using (List.take_append_drop c.offset f.tail).symm

theorem write_copy (f : Frame) (p : Predicate) (c : Copy) :
    f.left ++ (copied f p c).q.w.out ++ f.tail.drop (c.offset+1) =
    f.before ++ lit .«ṇ» ::
      (f.tail.take c.offset ++ lit .«ṇ» :: f.tail.drop (c.offset+1)) := by
  simp [copied,host,Frame.before,Frame.gap,Span.emit,original,trial,propose,List.append_assoc]

theorem joint_iff (f : Frame) (p : Predicate) (c : Copy) (xs : List Letter) :
    joint f p c = some xs ↔ JointReading f p c xs := by
  have ht := joint_test f p c
  simp only [joint,write_copy,JointReading]
  constructor
  · split
    · rename_i h
      obtain ⟨⟨path,src,loc,key⟩,owner,n⟩ := ht.mp h
      rintro ⟨⟩
      have m := at_copy f c n
      exact ⟨path,src,loc,key,owner,_,_,m.1,m.2,rfl⟩
    · simp
  · rintro ⟨path,src,loc,key,owner,mid,rest,len,eq,rfl⟩
    have n : (f.tail.drop c.offset).headD Letter.other = lit .n := by
      simp [eq,← len,List.headD]
    rw [if_pos (ht.mpr ⟨⟨path,src,loc,key⟩,owner,n⟩)]
    simp [eq,← len,← List.drop_drop]

/-! ## Whole intervals and controls

The lexical examples follow the controls in the certified sources.
The altered cuts, links, edges and log indices test the analysis, with
no claim that these altered inputs are attested forms.
-/

private def grove : Frame :=
  {left := [lit .«ś»,lit .a],src := lit .r,rest := [lit .a],onset := [lit .v,lit .a],
   tail := [lit .a]}

private def sara : Pair :=
  {first := "śara",second := "vana",named := true,plant := .herb,
    citation := [lit .«ś»,lit .a,lit .r,lit .a]}

private def herb : Frame :=
  {grove with left := [lit .d,.plain .uu],rest := [lit .v,.plain .aa]}

private def durva : Pair :=
  {sara with
    first := "dūrvā",named := false,
    citation := [lit .d,.plain .uu,lit .r,lit .v,.plain .aa]}

theorem woods :
    forestLimit (member grove sara false) = true ∧
    derive grove (.members sara) = [form grove true] ∧
    derive herb (.members durva) = [form herb false,form herb true] ∧
    derive herb (.members {durva with named := true}) = [form herb false] ∧
    derive herb (.members {durva with irikadi := true}) = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def morning : Frame :=
  {left := [lit .p,.plain .uu],src := lit .r,rest := [lit .v,.plain .aa],
    onset := [lit .h],tail := [lit .a]}

private def purva : Pair :=
  {first := "pūrva",second := "ahna",
    citation := [lit .p,.plain .uu,lit .r,lit .v,lit .a]}

private def cart : Frame :=
  {left := [lit .i,lit .k],src := lit .«ṣ»,rest := [lit .u],
   onset := [lit .v,.plain .aa,lit .h,lit .a],tail := [lit .a]}

private def sugar : Pair := {first := "ikṣu",second := "vāhana",load := true}

theorem day_and_load :
    derive morning (.members purva) =
      [[lit .p,.plain .uu,lit .r,lit .v,.plain .aa,lit .h,lit .«ṇ»,lit .a]] ∧
    derive morning (.members {purva with second := "ahan"}) = [] ∧
    derive cart (.members sugar) = [form cart true] ∧
    derive cart (.members {sugar with load := false}) = [] ∧
    derive {cart with rest := []} (.members sugar) = [form {cart with rest := []} false] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def pra : Frame :=
  {left := [lit .p],src := lit .r,rest := [lit .a],tail := [lit .i,lit .p,lit .a,lit .c]}

private def pac : Predicate :=
  {source := .upasarga 2,node := 2,locus := .ni 2,verb := "pac",
    citation := [lit .p,lit .a,lit .c]}

private def gad : Predicate :=
  {pac with verb := "gad",citation := [lit .g,lit .a,lit .d]}

theorem ni :
    derive pra (.verbal pac) = [form pra false,form pra true] ∧
    derive pra (.verbal {pac with afterNi := [.augmentAt]}) = [] ∧
    derive pra (.verbal {pac with locus := .ni 3}) = [] ∧
    choices {pra with tail := [lit .i,lit .g,lit .a,lit .d]} (.verbal gad) = [true] ∧
    choices {pra with tail := [lit .y,lit .a,lit .g,lit .a,lit .d]}
      (.verbal {gad with afterNi := [.augmentAt]}) = [true] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def antar : Frame :=
  {left := [lit .a,lit .n,lit .t,lit .a],src := lit .r,
   onset := [lit .h,lit .a],tail := [lit .a]}

private def insideHan : Predicate := {source := .antar,node := 4,verb := "hanti"}

private def recitation : Frame :=
  {left := [lit .n],src := lit .«ṛ»,onset := [lit .m,lit .a],tail := [lit .a,lit .s]}

private def nrmana : Pair := {first := "nṛ",second := "manas",vedic := true,cuts := [2]}

theorem division :
    derive antar (.verbal insideHan) = [form antar true] ∧
    choices antar (.verbal {insideHan with regional := true}) = [] ∧
    choices {antar with onset := [lit .a,lit .y,lit .a]}
      (.verbal {insideHan with verb := "",locus := .ayana}) = [true] ∧
    derive recitation (.members nrmana) = [form recitation true] ∧
    derive recitation (.members {nrmana with cuts := [3]}) = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The explicit nṛ + namana exclusion faces an actual Vedic proposal
at the same avagraha, with no intervening word. -/
theorem lexical_override :
    let f := {recitation with onset := [],tail := [lit .a,lit .m,lit .a,lit .n,lit .a]}
    let p := {nrmana with second := "namana"}
    divided (recited f p true) = true ∧ derive f (.members p) = [form f false] := by
  exact ⟨rfl,rfl⟩

private def nose : Pair := {first := "pra",second := "nas",origin := "nāsikā"}
private def pranas : Frame := {pra with tail := [lit .a,lit .s]}

theorem usage_shapes :
    derive pranas (.members nose) =
      [[lit .p,lit .r,lit .a,lit .n,lit .a,lit .s],
       [lit .p,lit .r,lit .a,lit .«ṇ»,lit .a,lit .s]] ∧
    choices {pranas with intervening := [.pada [lit .g,lit .o]]} (.members nose) = [false] ∧
    choices {pranas with intervening := [.taddhita [lit .g,lit .o]]} (.members nose) =
      [false,true] ∧
    choices {pranas with intervening := [.segment (lit .t)]} (.members nose) = [] ∧
    choices {pranas with tail := []} (.members nose) = [false] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def send : Predicate :=
  {source := .upasarga 1,node := 1,verb := "yāti",locus := .krt,
    atAssignment := [lit .y,.plain .aa,lit .p,lit .i],extension := some "ṇi"}

private def swing : Predicate :=
  {send with verb := "iṅkh",extension := none,atAssignment := [lit .i,.anusvara,lit .kh]}

private def mang : Predicate :=
  {send with
    verb := "maṅg",extension := none,
    atAssignment := [lit .m,lit .a,.anusvara,lit .g]}

private def krt (xs : List Letter) : Frame :=
  {pra with rest := [],onset := xs,tail := [lit .a]}

theorem assignments :
    choices (krt [lit .a,lit .y,.plain .aa,lit .p,lit .a]) (.verbal send) = [false,true] ∧
    choices (krt [lit .e,.anusvara,lit .kh,lit .a]) (.verbal swing) = [true] ∧
    primary (ask (krt [lit .a,lit .m,lit .a,.anusvara,lit .g,lit .a]) mang true) = true ∧
    choices (krt [lit .a,lit .m,lit .a,.anusvara,lit .g,lit .a]) (.verbal mang) = [false] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def loss : Predicate :=
  {source := .upasarga 2,node := 2,verb := "naś",citation := [lit .«ṇ»,lit .a,lit .«ś»],
    snapshots := [(2,.«ś»),(2,.«ṣ»),(2,.k)]}

private def censure : Predicate :=
  {loss with verb := "nind",citation := [lit .«ṇ»,lit .i,lit .n,lit .d],snapshots := []}

private def cite : NasalExceptions.BookEntry :=
  ⟨4,[lit .p,lit .r,lit .a,lit .n,lit .i,lit .n,lit .d],3⟩

theorem indexed :
    choices {pra with tail := [lit .a,lit .k]} (.verbal loss) = [false] ∧
    choices {pra with tail := [lit .a,lit .k]}
      (.verbal {loss with snapshots := [(1,.«ṣ»),(2,.k)]}) = [true] ∧
    choices {pra with tail := [lit .i,lit .n,lit .d]} (.verbal censure) = [false,true] ∧
    choices {pra with tail := [lit .i,lit .n,lit .d],sense := 4,book := [cite]}
      (.verbal censure) = [false] ∧
    choices {pra with tail := [lit .i,lit .n,lit .d],sense := 4,book := [{cite with index := 5}]}
      (.verbal censure) = [false,true] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def repeated : Frame :=
  {pra with rest := [.plain .aa],tail := [lit .i,lit .n,lit .i,lit .s]}

private def breatheRoot : Predicate := {source := .upasarga 2,node := 2,verb := "aniti"}

theorem copied_sites :
    joint repeated breatheRoot ⟨some 2,1⟩ =
      some [lit .p,lit .r,.plain .aa,lit .«ṇ»,lit .i,lit .«ṇ»,lit .i,lit .s] ∧
    joint repeated breatheRoot ⟨some 3,1⟩ = none ∧
    joint repeated breatheRoot ⟨some 2,0⟩ = none ∧
    joint repeated breatheRoot ⟨some 2,7⟩ = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Panini.Whole.ClusterWindow
