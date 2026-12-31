import Panini.Certified.FeminineAffixes
import Panini.Certified.Feminines
import Panini.Certified.ItMarkers
import Panini.Certified.RemainingVoices
import Panini.Certified.RootFormation
import Panini.Certified.Bases
import Panini.Certified.StemEndings
import Panini.Certified.Sandhi
import Panini.Derivation.Markers
import Panini.Whole.Pass

/-!
# A short-a compound to an accented feminine suffix and the resulting stem

In 4.1.50–60 the kta predicates care about the *first* member and the
pitch of the incoming stem, while the svāṅga grants inspect a subordinate
*last* member. The latter grants interact with three prohibitions. By the
Nyāsa on 4.1.60 a direction changes the surviving ī option in pitch and
does not permit a third choice. The ā alternative has a different edit.

The interface is the analysed compound in FeminineAffixes. It supplies
normalised IAST at this boundary, lexical identity before internal
changes, the compound relation, pitch, Sanskrit cluster and vowel count,
register, meaning and class membership. We trust those analyses. We
restrict kta to unambiguous instrument-first or bahuvrīhi readings and
separate them from final body parts. Unrelated affix sources, 4.1.47–49,
4.1.61 and supplementary extensions are outside this competition.
The output records the affix's own pitch *before* any vowel merger,
and the stem after the specified boundary edit, before further changes
or inflection. It does not predict the accent of the complete word.

Kāśikā, including the examples and the scope of the prohibitions
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
Nyāsa on the alternative and its accent
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.60.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.4.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
-/

namespace Panini.Whole.ClassStem

open Certified FeminineAffixes

inductive Ending where
  | ngis | ngip | tap
  deriving DecidableEq

def mark : Ending → Mark
  | .ngis => .ngis
  | .ngip => .ngip
  | .tap => .tap

def Scope (s : Stem) : Prop :=
  Principal s ∧ Ends s 'a' ∧ s.first ≠ "" ∧ s.last ≠ "" ∧
    ((s.kta ∧ s.lastPart = false ∧
      ((s.instrumentFirst ∧ s.bahuvrihi = false) ∨
       (s.instrumentFirst = false ∧ s.bahuvrihi))) ∨
      (s.kta = false ∧ s.lastPart ∧ s.dependentLast ∧ s.instrumentFirst = false))

def inScope (s : Stem) : Bool :=
  active s && FeminineAffixes.ends s 'a' && s.first != "" && s.last != "" &&
    ((s.kta && !s.lastPart &&
      ((s.instrumentFirst && !s.bahuvrihi) || (!s.instrumentFirst && s.bahuvrihi))) ||
      (!s.kta && s.lastPart && s.dependentLast && !s.instrumentFirst))

theorem scope_iff (s : Stem) : inScope s ↔ Scope s := by
  simp [inScope, Scope, active_iff, ends_iff, and_assoc]

/-- Linguistic conditions on the original input, without looking at any
candidate checks, intermediate proposal lists or derivation traces. -/
def Obligatory (s : Stem) : Prop :=
  (s.instrumentFirst ∧ s.last = "krīta") ∨
  (s.instrumentFirst ∧ s.kta ∧ s.slight) ∨
  (HighKta s ∧ s.firstPart) ∨
  (s.vedic ∧ s.name ∧ s.word = "dīrghajihva")

def Flexible (s : Stem) : Prop := HighKta s ∧ s.firstPart = false

def Live (s : Stem) : Prop :=
  Part s ∧ (Seven s ∨ (s.penultCluster = false ∧ ¬ ForbiddenLast s)) ∧
    ¬ ForbiddenFirst s ∧ ¬ ForbiddenName s

def Licensed (s : Stem) (a : Ending) : Prop :=
  Scope s ∧ ((Obligatory s ∧ a = .ngis) ∨
    (¬ Obligatory s ∧ (a = .tap ∨
      (a = .ngis ∧ (Flexible s ∨ (Live s ∧ s.directionFirst = false))) ∨
      (a = .ngip ∧ Live s ∧ s.directionFirst))))

private def atStem (s : Stem) (a : Mark) : Query := ⟨s, .attach s.word a⟩

def required (s : Stem) : Bool :=
  check bought (atStem s .ngis) || check slight (atStem s .ngis) ||
  check highRequired (atStem s .ngis) || check tongue (atStem s .ngis)

def optionalKta (s : Stem) : Bool := check highOptional (atStem s .ngis)

def grantI (s : Stem) : Bool :=
  check limbGrant (atStem s .ngis) || check sevenGrant (atStem s .ngis)

def vetoI (s : Stem) : Bool :=
  check blockedLast (atStem s .tap) || check blockedFirst (atStem s .tap) ||
  check blockedName (atStem s .tap)

def survives (s : Stem) := grantI s && !vetoI s

def change (s : Stem) := check directional (atStem s .ngip)

def regular (s : Stem) :=
  Feminines.run Feminines.regularA ⟨{word := s.word}, s.word, .tap⟩

theorem required_iff {s : Stem} (d : Scope s) : required s ↔ Obligatory s := by
  have k : Instrumental s ↔ s.instrumentFirst := by
    simp [Instrumental, d.2.1, d.2.2.1]
  simp [required, exactBought.iff_spec, exactSlight.iff_spec, exactHighKta.iff_spec,
    exactTongue.iff_spec, boughtSpec, slightSpec, highRequiredSpec, tongueSpec,
    Appends, atStem, d.1, k, Obligatory, or_assoc]

theorem optional_iff {s : Stem} (d : Scope s) : optionalKta s ↔ Flexible s := by
  simp [optionalKta, exactOptionalKta.iff_spec, highOptionalSpec, Appends, atStem, d.1,
    Flexible]

theorem grant_iff {s : Stem} (d : Scope s) :
    grantI s ↔ (Part s ∧ s.penultCluster = false) ∨ (Part s ∧ Seven s) := by
  simp [grantI, exactLimb.iff_spec, exactSeven.iff_spec, limbGrantSpec, sevenGrantSpec,
    LimbChoice, Appends, atStem, d.1]

theorem veto_iff {s : Stem} (d : Scope s) :
    vetoI s ↔ (Part s ∧ s.penultCluster = false ∧ ¬ Seven s ∧ ForbiddenLast s) ∨
      (Admitted s ∧ ForbiddenFirst s) ∨ (Admitted s ∧ ForbiddenName s) := by
  simp [vetoI, exactLongPart.iff_spec, exactForbiddenFirst.iff_spec,
    exactForbiddenName.iff_spec, blockedLastSpec, blockedFirstSpec, blockedNameSpec,
    Appends, atStem, d.1, or_assoc]

/-- Resolve the two positive rules against all three independent vetoes.
In particular a listed limb escapes the count restriction even on a
stem where 54 also fires. It still faces both subsequent prohibitions. -/
theorem survives_iff {s : Stem} (d : Scope s) : survives s ↔ Live s := by
  have n : (!vetoI s) = true ↔ ¬(vetoI s = true) := by simp
  rw [survives, Bool.and_eq_true, n, grant_iff d, veto_iff d]
  constructor
  · rintro ⟨g, no⟩
    have h : Admitted s := by
      rcases g with ⟨p, c⟩ | ⟨p, z⟩
      · by_cases k : Seven s
        · exact ⟨p, .inl k⟩
        · exact ⟨p, .inr ⟨c, fun l => no (.inl ⟨p, c, k, l⟩)⟩⟩
      · exact ⟨p, .inl z⟩
    exact ⟨h.1, h.2, fun f => no (.inr (.inl ⟨h, f⟩)),
      fun n => no (.inr (.inr ⟨h, n⟩))⟩
  · rintro ⟨p, yes, f, n⟩
    constructor
    · exact yes.elim (fun z => .inr ⟨p, z⟩) (fun c => .inl ⟨p, c.1⟩)
    · rintro (⟨_, _, z, l⟩ | ⟨_, k⟩ | ⟨_, k⟩)
      · exact (yes.resolve_left z).2 l
      · exact f k
      · exact n k

theorem change_iff {s : Stem} (d : Scope s) (live : Live s) :
    change s ↔ s.directionFirst := by
  have good : Admitted s := ⟨live.1, live.2.1⟩
  simp [change, exactDirection.iff_spec, directionalSpec, Appends, atStem,
    d.1, good, live.2.2.1, live.2.2.2]

theorem base_available {s : Stem} (d : Scope s) : regular s := by
  apply (Feminines.exactTap.iff_spec _).mpr
  exact ⟨⟨rfl, rfl⟩, .inr d.2.1, rfl⟩

private theorem separate {s : Stem} (d : Scope s) (l : Live s) : ¬ Flexible s := by
  intro k
  rcases d.2.2.2.2 with t | t
  · exact Bool.noConfusion (t.2.1.symm.trans l.1.2.1)
  · exact Bool.noConfusion (t.1.symm.trans k.1.2.1)

/-- Each admissible branch is proposed once. Detection of a direction
takes place only after the body-part branch has survived the vetoes. -/
def choices (s : Stem) : List Ending :=
  if inScope s then
    if required s then [.ngis]
    else
      let rest := if regular s then [Ending.tap] else []
      if survives s then (if change s then Ending.ngip else .ngis) :: rest
      else if optionalKta s then .ngis :: rest else rest
  else []

-- connects: Panini.Certified.FeminineAffixes | Panini.Certified.Feminines | choices_iff | Resolve the two kta readings and surviving svāṅga alternatives against ṭāp, retaining a low ī only for the directional replacement.
theorem choices_iff (s : Stem) (a : Ending) : a ∈ choices s ↔ Licensed s a := by
  by_cases d : Scope s
  · simp only [choices, (scope_iff s).mpr d, if_true, base_available d, Licensed,
      true_and, d]
    by_cases h : Obligatory s
    · simp [h, (required_iff d).mpr h]
    rw [if_neg (mt (required_iff d).mp h)]
    by_cases l : Live s
    · have repl := change_iff d l
      cases e : s.directionFirst <;>
        simp [h, l, (survives_iff d).mpr l, repl, e, separate d l, or_comm]
    · rw [if_neg (mt (survives_iff d).mp l)]
      by_cases f : Flexible s
      · simp [h, l, f, (optional_iff d).mpr f, or_comm]
      · simp [h, l, f, mt (optional_iff d).mp f]
  · simp [choices, scope_iff, d, Licensed]

/-! ## The first pass hands the same short-a boundary to each suffix. -/

abbrev Boundary := List Char × Ending

def Selected (s : Stem) (t : Operation) (b : Boundary) : Prop :=
  Licensed s b.2 ∧ s.word.toList = b.1 ++ ['a'] ∧ t = .attach s.word (mark b.2)

def selectRun (s : Stem) : List (Operation × Boundary) :=
  (choices s).map fun a => (.attach s.word (mark a), s.word.toList.dropLast, a)

def selectPass : Pass Stem Operation Boundary where
  accepts := Scope
  allows := Selected
  run := selectRun
  checked := by
    rintro s t ⟨pre, a⟩
    simp only [selectRun, List.mem_map, Prod.mk.injEq, choices_iff, Selected]
    constructor
    · rintro ⟨m, k, rfl, rfl, rfl⟩
      obtain ⟨x, hx⟩ := k.1.2.1
      exact ⟨k, by rw [hx, List.dropLast_concat], rfl⟩
    · rintro ⟨k, h, rfl⟩
      exact ⟨a, k, rfl, by rw [h, List.dropLast_concat], rfl⟩
  progress := by
    intro s
    constructor
    · intro d
      obtain ⟨x, hx⟩ := d.2.1
      by_cases h : Obligatory s
      · exact ⟨_, (x, .ngis), ⟨d, .inl ⟨h, rfl⟩⟩, hx, rfl⟩
      · exact ⟨_, (x, .tap), ⟨d, .inr ⟨h, .inl rfl⟩⟩, hx, rfl⟩
    · rintro ⟨_, _, k⟩
      exact k.1.1

/-! ## The citation is common to the two marker tests and to deletion. -/

open Derivation
open Batch.B008 (Phone oral)
open Batch.B032 (Pitch)

def pa : Phone := .c (.stop .labial .voiceless)

def onset : Ending → Phone
  | .tap => .c (.stop .retroflex .voiceless)
  | _ => .c (.stop .velar .nasal)

def nucleus : Ending → Phone
  | .tap => oral .aa
  | _ => oral .ii

def coda : Ending → Phone
  | .ngis => .c .ss
  | _ => pa

def source (a : Ending) := [onset a, nucleus a, coda a]
def log (a : Ending) := Markers.parse (.affix false false) (source a)
def visible (a : Ending) := Markers.audible (log a)
def deleted (a : Ending) := Markers.deleted (log a)

def Start (a : Ending) : Prop :=
  match a with
  | .tap => RemainingVoices.markSpec ⟨.affix .other, true, [.«ṭ», .a, .p], 0, .«ṭ»⟩
  | _ => ItMarkers.startSpec ItMarkers.lashakuSpec
      {domain := .affix false false, text := source a, pos := 0, span := [onset a]}

def Marked (a : Ending) (v r : List Phone) : Prop :=
  Start a ∧ ItMarkers.finalSpec
    {domain := .affix false false, text := source a, pos := 2, span := [coda a]} ∧
  ItMarkers.deletionSpec ⟨[.it (onset a) [], .sound (nucleus a), .it (coda a) []], v⟩ ∧
  r = [onset a, coda a]

-- connects: Panini.Derivation.Markers | Panini.Certified.ItMarkers | marking_iff | Recover exactly the audible vowel and the two discarded markers of the selected affix from their positions in instruction.
theorem marking_iff (a : Ending) (v r : List Phone) :
    Marked a v r ↔ v = visible a ∧ r = deleted a := by
  have first : Start a := by
    cases a with
    | tap => exact (RemainingVoices.exactCutu.iff_spec _).mp rfl
    | _ => exact (ItMarkers.exactLashaku.iff_spec _).mp rfl
  have last : ItMarkers.finalSpec
      {domain := .affix false false, text := source a, pos := 2, span := [coda a]} :=
    (ItMarkers.exactFinal.iff_spec _).mp (by cases a <;> rfl)
  have hv : visible a = [nucleus a] := by cases a <;> rfl
  have hr : deleted a = [onset a, coda a] := by cases a <;> rfl
  simp [Marked, first, last, ← ItMarkers.exactDeletion.iff_spec,
    ItMarkers.erase, ItMarkers.Block.overt, hv, hr, eq_comm]

/-- The low exception reads the removed p. The segment to mark comes
from the visible sequence of that same parse. -/
def accentInput (v r : List Phone) : RootFormation.Accent :=
  ⟨(Markers.spell v).toList.map Batch.B032.Sound.vowel, false, r.contains pa⟩

def pitch (a : Ending) : Pitch :=
  if (RootFormation.lower (accentInput (visible a) (deleted a))).isEmpty then
    .udatta else .anudatta

def Accented (v r : List Phone) (p : Pitch) : Prop :=
  let x := accentInput v r
  let out := x.sounds.map (fun y => (y, some p))
  RootFormation.lowReading ⟨x, out⟩ ∨
    (x.pit = false ∧ RootFormation.acuteReading ⟨x, out⟩)

theorem accent_iff (a : Ending) (p : Pitch) :
    Accented (visible a) (deleted a) p ↔ p = pitch a := by
  simp only [Accented, ← RootFormation.exactLow.iff_spec, ← RootFormation.exactAcute.iff_spec]
  cases a <;> cases p <;> decide

/-! ## The two alternative edits of the very same boundary

The input on the left ends in short a by the first pass. Only this
letter is in the SLP1 window. The IAST flank is preserved separately
and never reinterpreted as a list of SLP1 sounds. The bha classifier
projects long ī to its i class. Its marker field distinguishes ṣ from s.
-/

inductive Edit where
  | elide | contract
  deriving DecidableEq

def edge (a : Ending) : Bases.Edge :=
  ⟨[.a], some {
    family := .afterSupThroughKap (Markers.spell (source a))
    onset := if a = .tap then .a else .i
    markers := match a with
      | .tap => [.«ṭ», .p]
      | .ngip => [.«ṅ», .p]
      | .ngis => [.«ṅ», .«ṣ»]
    }, .bha⟩

def cut (a : Ending) (out : List Char) : StemEndings.Junction :=
  ⟨Bases.classify Bases.bha (edge a), [], 'a',
    {tag := .feminineNi, taddhita := false, exposed := ['I']}, out⟩

def joint (out : List Sandhi.Letter) : Sandhi.Window :=
  ⟨Sandhi.basic .a, Sandhi.aa, true, out⟩

def Elision (a : Ending) : Prop :=
  Bases.bhaSpec (edge a) ∧ ∀ out, StemEndings.elideAI (cut a out) ↔ out = []

def Merger : Prop :=
  ∀ out, Sandhi.homogeneous (joint out) ↔ out = [Sandhi.aa]

theorem elision (a : Ending) (h : visible a = [oral .ii]) : Elision a := by
  have bha : Bases.classify Bases.bha (edge a) := by
    cases a with
    | tap => exact False.elim ((by decide : visible .tap ≠ [oral .ii]) h)
    | _ => rfl
  refine ⟨(Bases.exactBha.iff_spec _).mp bha, ?_⟩
  intro out
  rw [StemEndings.exactAI.iff_spec]
  simp [cut, bha]

theorem merger : Merger := by
  intro out
  rw [Sandhi.exactHomogeneous.iff_spec]
  simp [Sandhi.Homogeneous, joint, Sandhi.Family, Sandhi.Letter.base,
    Sandhi.basic, Sandhi.aa, Batch.B126.Phone.radical]

structure Form where
  word : String
  accent : Pitch
  deriving DecidableEq

structure Record where
  vowel : List Phone
  markers : List Phone
  edit : Edit
  deriving DecidableEq

def Edited (b : Boundary) (t : Record) (w : String) : Prop :=
  (t.edit = .elide ∧ t.vowel = [oral .ii] ∧ Elision b.2 ∧
    w = String.mk (b.1 ++ ['ī'])) ∨
  (t.edit = .contract ∧ t.vowel = [oral .aa] ∧ Merger ∧
    w = String.mk (b.1 ++ ['ā']))

def Realized (b : Boundary) (t : Record) (f : Form) : Prop :=
  Marked b.2 t.vowel t.markers ∧ Accented t.vowel t.markers f.accent ∧
    Edited b t f.word

def record (a : Ending) : Record :=
  ⟨visible a, deleted a, if visible a = [oral .ii] then .elide else .contract⟩

def render (b : Boundary) : Form :=
  ⟨String.mk (b.1 ++ (Markers.spell (visible b.2)).toList), pitch b.2⟩

-- connects: Panini.Certified.StemEndings | Panini.Certified.Sandhi | edited_iff | Check a single short-a boundary against both legal edits, comparing the exact preserved flank and the whole new stem.
theorem edited_iff (pre : List Char) (a : Ending) (e : Edit) (w : String) :
    Edited (pre, a) ⟨visible a, deleted a, e⟩ w ↔
      e = (record a).edit ∧ w = (render (pre, a)).word := by
  cases a <;>
    simp [Edited, show visible .ngis = [oral .ii] from rfl,
      show visible .ngip = [oral .ii] from rfl, show visible .tap = [oral .aa] from rfl,
      elision .ngis rfl, elision .ngip rfl, merger, Batch.B008.oral] <;> rfl

theorem realize_iff (b : Boundary) (t : Record) (f : Form) :
    Realized b t f ↔ (t = record b.2 ∧ f = render b) := by
  rcases b with ⟨pre, a⟩
  rcases t with ⟨v, r, e⟩
  rcases f with ⟨w, p⟩
  simp only [Realized, marking_iff]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, k, h⟩
    obtain ⟨rfl, rfl⟩ := (edited_iff pre a e w).mp h
    obtain rfl := (accent_iff a p).mp k
    exact ⟨rfl, rfl⟩
  · rintro ⟨h, k⟩
    cases h
    cases k
    exact ⟨⟨rfl, rfl⟩, (accent_iff a _).mpr rfl,
      (edited_iff pre a _ _).mpr ⟨rfl, rfl⟩⟩

def realization : Pass Boundary Record Form where
  accepts _ := True
  allows := Realized
  run b := [(record b.2, render b)]
  checked := by
    intro b t f
    simp [realize_iff]
  progress := by
    intro b
    exact iff_of_true trivial ⟨_, _, (realize_iff b _ _).mpr ⟨rfl, rfl⟩⟩

abbrev Trace := Operation × Boundary × Record

def grammar : Pass Stem Trace Form :=
  selectPass.chain realization (fun _ _ _ _ => trivial)

-- connects: Panini.Certified.FeminineAffixes | Panini.Certified.ItMarkers | replay_iff | Check the operation, its short-a split and the actual vowel and markers passed to the edit and pitch tests on every trace.
theorem replay_iff (s : Stem) (op : Operation) (b : Boundary) (t : Record) (f : Form) :
    ((op, b, t), f) ∈ grammar.run s ↔ Selected s op b ∧ Realized b t f :=
  grammar.checked s (op, b, t) f

theorem produces (s : Stem) : grammar.run s ≠ [] ↔ Scope s :=
  (grammar.productive s).symm

/-- An independent observation, with no reference to marker logs,
local checks or the execution order of the two passes. -/
inductive Appearance (pre : List Char) : Ending → Form → Prop where
  | strong : Appearance pre .ngis ⟨String.mk (pre ++ ['ī']), .udatta⟩
  | weak : Appearance pre .ngip ⟨String.mk (pre ++ ['ī']), .anudatta⟩
  | merged : Appearance pre .tap ⟨String.mk (pre ++ ['ā']), .anudatta⟩

def Derives (s : Stem) (f : Form) : Prop :=
  ∃ pre a, s.word.toList = pre ++ ['a'] ∧ Licensed s a ∧ Appearance pre a f

theorem appearance_iff (pre : List Char) (a : Ending) (f : Form) :
    Appearance pre a f ↔ f = render (pre, a) := by
  constructor
  · intro h
    cases h <;> rfl
  · rintro rfl
    cases a with
    | ngis => exact .strong
    | ngip => exact .weak
    | tap => exact .merged

-- connects: Panini.Certified.FeminineAffixes | Panini.Certified.RootFormation | complete | The selected ṅīṣ or ṅīp determines the accented ī despite identical marker-free segments, with ṭāp as the controlled ā alternative.
theorem complete (s : Stem) (f : Form) : f ∈ grammar.outputs s ↔ Derives s f := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨⟨op, ⟨pre, a⟩, t⟩, h⟩
    have k := (replay_iff s op (pre, a) t f).mp ((grammar.checked _ _ _).mpr h)
    exact ⟨pre, a, k.1.2.1, k.1.1,
      (appearance_iff pre a f).mpr ((realize_iff _ _ _).mp k.2).2⟩
  · rintro ⟨pre, a, h, k, z⟩
    exact ⟨(.attach s.word (mark a), (pre, a), record a), ⟨k, h, rfl⟩,
      (realize_iff _ _ _).mpr ⟨rfl, (appearance_iff pre a f).mp z⟩⟩

theorem output_list (s : Stem) :
    grammar.outputs s = (choices s).map (fun a => render (s.word.toList.dropLast, a)) := by
  rw [grammar, Pass.outputs_chain]
  simp [Pass.outputs, selectPass, selectRun, realization, List.flatMap_map, Function.comp_def]
  induction choices s with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Two total passes. The first scans finite lists of features and
makes at most two proposals. The second parses a three-phone affix and
produces one word for each proposal. No recursion re-enters selection. -/
theorem bounded (s : Stem) : (grammar.run s).length ≤ 2 := by
  have e : (grammar.run s).length = (grammar.outputs s).length := by simp [Pass.outputs]
  rw [e, output_list, List.length_map]
  unfold choices
  split
  · split
    · decide
    · simp only
      split <;> split <;> split <;> simp
  · decide

/-! ## Reading the result backwards

Pitch here belongs to the suffix. The same spelling with a different
suffix accent therefore calls for a fresh licence check. No recovery
of the compound's semantic analysis from unaccented text is assumed. -/

def inferEnding (c : Option Char) : Pitch → Option Ending
  | .udatta => if c = some 'ī' then some .ngis else none
  | .anudatta =>
    if c = some 'ā' then some .tap else if c = some 'ī' then some .ngip else none

def recover (f : Form) : Option (String × Ending) :=
  (inferEnding f.word.toList.getLast? f.accent).map
    (fun a => (String.mk (f.word.toList.dropLast ++ ['a']), a))

private def terminal : Ending → Char
  | .tap => 'ā'
  | _ => 'ī'

private def tone : Ending → Pitch
  | .ngis => .udatta
  | _ => .anudatta

private theorem infer_iff (c : Option Char) (p : Pitch) (a : Ending) :
    inferEnding c p = some a ↔ c = some (terminal a) ∧ p = tone a := by
  by_cases h : c = some 'ā'
  · subst c
    cases a <;> cases p <;> decide
  · cases a <;> cases p <;> simp [inferEnding, terminal, tone, h]

theorem recover_iff (f : Form) (w : String) (a : Ending) :
    recover f = some (w, a) ↔ ∃ pre, w.toList = pre ++ ['a'] ∧ Appearance pre a f := by
  rcases f with ⟨⟨xs⟩, p⟩
  change (inferEnding xs.getLast? p).map
    (fun m => (String.mk (xs.dropLast ++ ['a']), m)) = some (w, a) ↔ _
  simp only [Option.map_eq_some', Prod.mk.injEq, infer_iff]
  constructor
  · rintro ⟨m, ⟨e, rfl⟩, rfl, rfl⟩
    obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp e
    refine ⟨pre, by rw [List.dropLast_concat]; rfl, ?_⟩
    cases m <;> constructor
  · rintro ⟨pre, h, z⟩
    refine ⟨a, ?_, ?_, rfl⟩
    · cases z <;> exact ⟨List.getLast?_concat, rfl⟩
    · cases z <;> rw [List.dropLast_concat] <;> exact congrArg String.mk h.symm

-- connects: Panini.Certified.RootFormation | Panini.Certified.FeminineAffixes | inverse | Reconstruct a unique base spelling and affix from the stem and suffix pitch, then check all the original semantic and structural restrictions.
theorem inverse (s : Stem) (f : Form) :
    f ∈ grammar.outputs s ↔ ∃ a, recover f = some (s.word, a) ∧ Licensed s a := by
  rw [complete]
  constructor
  · rintro ⟨pre, a, h, k, z⟩
    exact ⟨a, (recover_iff _ _ _).mpr ⟨pre, h, z⟩, k⟩
  · rintro ⟨a, h, k⟩
    obtain ⟨pre, e, z⟩ := (recover_iff _ _ _).mp h
    exact ⟨pre, a, e, k, z⟩

/-- A directional request alone cannot revive a vetoed ī. The low ī
is observable precisely on the directional residue of 54–58. -/
theorem low_iff (s : Stem) :
    (∃ pre, ⟨String.mk (pre ++ ['ī']), .anudatta⟩ ∈ grammar.outputs s) ↔
      Scope s ∧ ¬ Obligatory s ∧ Live s ∧ s.directionFirst := by
  constructor
  · rintro ⟨pre, h⟩
    obtain ⟨a, k, l⟩ := (inverse _ _).mp h
    have y : recover ⟨String.mk (pre ++ ['ī']), .anudatta⟩ =
        some (String.mk (pre ++ ['a']), .ngip) :=
      (recover_iff _ _ _).mpr ⟨pre, rfl, .weak⟩
    have eq := congrArg Prod.snd (Option.some.inj (k.symm.trans y))
    change a = .ngip at eq
    subst a
    simpa [Licensed] using l
  · rintro ⟨d, no, l, dir⟩
    obtain ⟨pre, h⟩ := d.2.1
    exact ⟨pre, (complete _ _).mpr ⟨pre, .ngip, h,
      ⟨d, .inr ⟨no, .inr (.inr ⟨rfl, l, dir⟩)⟩⟩, .weak⟩⟩

/-- Distinguish genuine optionality from two reasons for the same
mandatory outcome. The boundary and the two distinct vowels are forced. -/
theorem alternatives (s : Stem) :
    (grammar.outputs s).length = 2 ↔
      Scope s ∧ ¬ Obligatory s ∧ (Flexible s ∨ Live s) := by
  rw [output_list, List.length_map]
  by_cases d : Scope s
  · simp only [choices, (scope_iff s).mpr d, if_true, base_available d, d, true_and]
    by_cases h : Obligatory s
    · simp [h, (required_iff d).mpr h]
    rw [if_neg (mt (required_iff d).mp h)]
    by_cases l : Live s
    · simp [h, l, (survives_iff d).mpr l]
    rw [if_neg (mt (survives_iff d).mp l)]
    by_cases k : Flexible s
    · simp [h, l, k, (optional_iff d).mpr k]
    · simp [h, l, k, mt (optional_iff d).mp k]
  · simp [choices, scope_iff, d]

/-! ## Worked examples and rejecting controls

The compound examples follow the Kāśikā cited above. Feature changes
on an otherwise fixed input are controls on the interface.
-/

private def paste : Stem :=
  {word := "sūpavilipta", first := "sūpa", last := "vilipta",
   instrumentFirst := true, kta := true, slight := true}

private def thigh : Stem :=
  {word := "ūrubhinna", first := "ūru", last := "bhinna", firstPart := true,
   bahuvrihi := true, kta := true, finalAccent := .high}

private def hand : Stem :=
  {thigh with word := "pāṇigṛhīta", first := "pāṇi", last := "gṛhīta"}

private def wine : Stem :=
  {thigh with word := "surāpīta", first := "surā", last := "pīta", firstPart := false}

theorem instrument_examples :
    grammar.outputs {paste with
      word := "vastrakrīta", first := "vastra", last := "krīta",
      slight := false} = [⟨"vastrakrītī", .udatta⟩] ∧
    grammar.outputs paste = [⟨"sūpaviliptī", .udatta⟩] ∧
    grammar.outputs {paste with
      word := "candanānulipta", first := "candana",
      last := "anulipta", slight := false} = [⟨"candanānuliptā", .anudatta⟩] := by
  exact ⟨rfl, rfl, rfl⟩

theorem kta_examples :
    grammar.outputs thigh = [⟨"ūrubhinnī", .udatta⟩] ∧
    grammar.outputs hand = [⟨"pāṇigṛhītā", .anudatta⟩] ∧
    grammar.outputs {hand with meaning := "ritual wife"} = [⟨"pāṇigṛhītī", .udatta⟩] ∧
    grammar.outputs wine = [⟨"surāpītī", .udatta⟩, ⟨"surāpītā", .anudatta⟩] ∧
    grammar.outputs {wine with finalAccent := .low} = [⟨"surāpītā", .anudatta⟩] ∧
    grammar.outputs {thigh with word := "dantajāta", first := "danta", last := "jāta"} =
      [⟨"dantajātā", .anudatta⟩] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def face : Stem :=
  {word := "candramukha", first := "candra", last := "mukha",
   lastPart := true, dependentLast := true, lastVowels := 2}

private def east : Stem :=
  {face with word := "prāṅmukha", first := "prāc", directionFirst := true}

private def nose : Stem :=
  {east with word := "prāṅnāsika", last := "nāsikā", lastVowels := 3}

private def vedic : Stem :=
  {face with
   word := "dīrghajihva", first := "dīrgha", last := "jihvā",
   penultCluster := true, name := true, vedic := true}

theorem limb_examples :
    grammar.outputs face = [⟨"candramukhī", .udatta⟩, ⟨"candramukhā", .anudatta⟩] ∧
    grammar.outputs east = [⟨"prāṅmukhī", .anudatta⟩, ⟨"prāṅmukhā", .anudatta⟩] ∧
    grammar.outputs nose = [⟨"prāṅnāsikī", .anudatta⟩, ⟨"prāṅnāsikā", .anudatta⟩] ∧
    grammar.outputs {face with
      word := "dīrghajaṅgha", first := "dīrgha", last := "jaṅghā",
      penultCluster := true} = [⟨"dīrghajaṅghī", .udatta⟩, ⟨"dīrghajaṅghā", .anudatta⟩] ∧
    grammar.outputs vedic = [⟨"dīrghajihvī", .udatta⟩] ∧
    grammar.outputs {vedic with name := false} = [⟨"dīrghajihvā", .anudatta⟩] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem veto_examples :
    grammar.outputs {east with word := "prāgjaghana", last := "jaghana", lastVowels := 3} =
      [⟨"prāgjaghanā", .anudatta⟩] ∧
    grammar.outputs {east with word := "prākkroḍa", last := "kroḍa", classes := [.krodadi]} =
      [⟨"prākkroḍā", .anudatta⟩] ∧
    grammar.outputs {east with word := "prāggulpha", last := "gulpha", penultCluster := true} =
      [⟨"prāggulphā", .anudatta⟩] ∧
    grammar.outputs {nose with word := "sanāsika", first := "saha", directionFirst := false} =
      [⟨"sanāsikā", .anudatta⟩] ∧
    grammar.outputs {face with word := "gauramukha", first := "gaura", name := true} =
      [⟨"gauramukhā", .anudatta⟩] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem rejections :
    grammar.outputs {face with dependent := true} = [] ∧
    grammar.outputs {face with dependentLast := false} = [] ∧
    grammar.outputs {east with feminine := false} = [] ∧
    grammar.outputs {paste with first := ""} = [] ∧
    grammar.outputs {paste with word := "sūpaviliptā"} = [] ∧
    grammar.outputs {thigh with instrumentFirst := true} = [] ∧
    recover ⟨"prāṅmukhā", .udatta⟩ = none ∧
    recover ⟨"prāṅmukhī", .anudatta⟩ = some ("prāṅmukha", .ngip) ∧
    (⟨"prāṅmukhī", .udatta⟩ : Form) ∉ grammar.outputs east := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [limb_examples.2.1]
  decide

end Panini.Whole.ClassStem
