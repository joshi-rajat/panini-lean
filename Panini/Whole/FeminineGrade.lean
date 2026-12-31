import Panini.Whole.FearBase
import Panini.Whole.Pass
import Panini.Certified.RootFormation
import Panini.Certified.VrddhiBases
import Panini.Certified.VerbAlternation
import Panini.Derivation.SecondaryRoots

/-!
# Causative final substitutions through the third singular

This is the verbal part of the assignment, 7.3.41–43. Input supplies
an analysis of prompting, a lexical reading and an unprefixed unit.
The target is ordinary kartari laṭ, third singular parasmaipada, one
causative, with no other voice grounds, accent, or external sandhi.
We use the participant conventions of RootFormation.Causing. Edges of
execution dependence run from dependent to controller. The intended
initiator is the speaker's choice of whose prompting to express.
Lexical disambiguation is upstream, including birth or growth for ruh
and the motion distinction for śad. No nominal āp, other roots, other
causative augments or general rule ordering are covered.

Kāśikā on 3.1.26, the independent actor and the intended prompting
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
On 7.3.41–43 including flowers versus driving cattle and both forms
with rice, and on 7.3.84,86 for guṇa
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
Nyāsa on the distinction between ruh and independent rup
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.43.htm
On penultimate short a with ṇit, 7.2.116
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
-/

namespace Panini.Whole.FeminineGrade
open Certified Derivation

inductive Reading where
  | sphay
  | sad (motion : Bool)
  | ruh
  deriving DecidableEq, Repr

def Reading.key : Reading → String
  | .sphay => "sPAy"
  | .sad _ => "Sad"
  | .ruh => "ruh"

def Reading.sense : Reading → VrddhiBases.Use
  | .sad true => .motion
  | _ => .other

structure Input where
  reading : Reading
  unit : RootFormation.UnitKind
  actors : List Nat
  dependencies : List (Nat × Nat)
  prompts : List (Nat × Nat)
  intended : Option Nat

def situation (x : Input) : RootFormation.Causing :=
  ⟨x.reading.key, x.unit, x.actors, x.dependencies, x.prompts, x.intended⟩

def Licensed (x : Input) : Prop :=
  x.unit = .root ∧ ∃ h a, (h,a) ∈ x.prompts ∧ x.intended = some h ∧
    a ∈ x.actors ∧ ∀ y, (a,y) ∉ x.dependencies

open RootFormation in
theorem selected (x : Input) (s : Step) :
    s ∈ cause (situation x) ↔ Licensed x ∧ s = .add x.reading.key .nic := by
  have h := exactCause.iff_spec ⟨situation x,s⟩
  rw [run_iff] at h
  simpa only [causeSpec, situation, Licensed, and_assoc] using h

open RootFormation in
theorem selection (x : Input) :
    (Licensed x ∧ cause (situation x) = [.add x.reading.key .nic]) ∨
    (¬ Licensed x ∧ cause (situation x) = []) := by
  have h := selected x (.add x.reading.key .nic)
  have shape : cause (situation x) = [.add x.reading.key .nic] ∨
      cause (situation x) = [] := by
    unfold cause whenTrue
    split
    · exact .inl rfl
    · exact .inr rfl
  rcases shape with yes | no
  · exact .inl ⟨(h.mp (by simp [yes])).1,yes⟩
  · refine .inr ⟨fun p => ?_,no⟩
    have m := h.mpr ⟨p,rfl⟩
    simp [no] at m

/-! The stem comes from the actual successful addition. Test each
single-segment replacement and the unedited final in the same context.
When there is no grant at all, the base is inherited. This case matters
for śad in motion. The retained h of ruh has an explicit grant. -/

def last (host : String) := host.toList.getLast?.getD ' '

def replace (host : String) (c : Char) := host.toList.dropLast ++ [c]

def site (r : Reading) (host : String) (c : Char) : VrddhiBases.Verb :=
  { key := host, stem := host.toList.dropLast, final := last host,
    affix := ⟨.nic,['R','c'],"Ric"⟩, sense := r.sense, out := replace host c }

open VrddhiBases in
def grants (r : Reading) (host : String) (c : Char) : Bool :=
  let q := site r host c
  sphayRun q || sadRun q || ruhRun q

def proposals (r : Reading) (host : String) :=
  ['v','t','p',last host].filter (grants r host)

def finals (r : Reading) (host : String) :=
  let xs := proposals r host
  if xs.isEmpty then [last host] else xs

def Grant : Reading → Char → Prop
  | .sphay,c => c = 'v'
  | .sad m,c => m = false ∧ c = 't'
  | .ruh,c => c = 'p' ∨ c = 'h'

instance (r : Reading) (c : Char) : Decidable (Grant r c) := by
  cases r <;> unfold Grant <;> infer_instance

def Final : Reading → Char → Prop
  | .sphay,c => c = 'v'
  | .sad m,c => (m = false ∧ c = 't') ∨ (m = true ∧ c = 'd')
  | .ruh,c => c = 'p' ∨ c = 'h'

open VrddhiBases in
theorem granted (r : Reading) (c : Char) :
    grants r r.key c = true ↔ Grant r c := by
  simp only [grants, Bool.or_eq_true, exactSphay.iff_spec, exactSad.iff_spec,
    exactRuh.iff_spec, Sphay, Sad, Ruh, Effect, site, replace]
  cases r with
  | sad m => cases m <;> simp [Reading.key, Reading.sense, Grant, last]
  | _ => simp [Reading.key, Reading.sense, Grant, last]

theorem choices (r : Reading) :
    finals r r.key = match r with
      | .sphay => ['v']
      | .sad m => [if m then 'd' else 't']
      | .ruh => ['p','h'] := by
  have test (c : Char) : grants r r.key c = decide (Grant r c) := by
    apply Bool.eq_iff_iff.mpr
    rw [granted,decide_eq_true_iff]
  simp only [finals, proposals, List.filter_cons, List.filter_nil, test]
  cases r with
  | sad m => cases m <;> rfl
  | _ => rfl

theorem final_iff (r : Reading) (c : Char) :
    c ∈ finals r r.key ↔ Final r c := by
  rw [choices]
  cases r with
  | sad m => cases m <;> simp [Final]
  | _ => simp [Final]

theorem consonant (r : Reading) (c : Char) (h : Final r c) :
    c ∈ Batch.B175.consonants := by
  cases r with
  | sphay => change c = 'v' at h; subst c; decide
  | sad m => rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  | ruh => rcases h with rfl | rfl <;> decide

/-! Recover the penultimate site from the edited string. In particular
the p replacing h is not puk. There is no surviving h between u and p.
The light-penultimate test sees exactly one following consonant. -/

def gradeSite (left : List Char) (v c : Char) (g : List Char) : VerbAlternation.Site :=
  { left := left, trial := v, right := [c],
    a := { cls := .ardha, text := ['i'], marks := [.nn] },
    out := left ++ g ++ [c] }

open VerbAlternation in
def grade (w : List Char) : List Char :=
  match w.reverse with
  | c :: v :: xs =>
      let strong := gradeSite xs.reverse v c (vrddhi v)
      let normal := gradeSite xs.reverse v c (Batch.B175.guna v)
      if penultRun strong then strong.out
      else if internalRun normal then normal.out else w
  | _ => w

open VerbAlternation in
theorem grade_at (xs : List Char) (c : Char) (hc : c ∈ Batch.B175.consonants) :
    grade (xs ++ ['a',c]) = xs ++ ['A',c] ∧
    grade (xs ++ ['A',c]) = xs ++ ['A',c] ∧
    grade (xs ++ ['u',c]) = xs ++ ['o',c] := by
  have up : penultRun (gradeSite xs 'a' c (vrddhi 'a')) = true := by
    apply (exactPenult.iff_spec _).mpr
    exact ⟨.inr (by simp [gradeSite]),rfl,c,rfl,by simp [gradeSite, vrddhi]⟩
  have no (v : Char) (h : v ≠ 'a') :
      ¬ penultRun (gradeSite xs v c (vrddhi v)) = true :=
    fun k => h ((exactPenult.iff_spec _).mp k).2.1
  have stay : ¬ internalRun (gradeSite xs 'A' c (Batch.B175.guna 'A')) = true := by
    intro k
    rcases ((exactInternal.iff_spec _).mp k).2.1 with h | h
    · have z := h.1
      simp [gradeSite] at z
    · cases h.1
  have light : internalRun (gradeSite xs 'u' c (Batch.B175.guna 'u')) = true := by
    apply (exactInternal.iff_spec _).mpr
    refine ⟨?_, .inl ⟨.inr (.inl rfl),c,hc,rfl⟩, ['o'], .inr (.inl ⟨.inl rfl,rfl⟩), ?_⟩
    · simp [Free, Verbal, gradeSite]
    · simp [gradeSite, Batch.B175.guna]
  simp only [grade, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.reverse_reverse, up, if_true,
    if_neg (no 'A' (by decide)), if_neg (no 'u' (by decide)), if_neg stay, light]
  simp [gradeSite, vrddhi, Batch.B175.guna]

def Reading.onset : Reading → List Char
  | .sphay => ['s','P']
  | .sad _ => ['S']
  | .ruh => ['r']

def Reading.vowel : Reading → Char
  | .sphay => 'A'
  | .sad _ => 'a'
  | .ruh => 'u'

def Reading.strong : Reading → Char
  | .ruh => 'o'
  | _ => 'A'

theorem replacement (r : Reading) (c : Char) :
    replace r.key c = r.onset ++ [r.vowel,c] := by cases r <;> rfl

-- connects: Panini.Certified.VrddhiBases | Panini.Certified.VerbAlternation | graded | Each licensed replacement leaves precisely one consonant to the right of the original vowel for grading.
theorem graded (r : Reading) (c : Char) (h : c ∈ finals r r.key) :
    grade (replace r.key c) = r.onset ++ [r.strong,c] := by
  rw [replacement]
  have g := grade_at r.onset c (consonant r c ((final_iff r c).mp h))
  cases r with
  | sphay => exact g.2.1
  | sad _ => exact g.1
  | ruh => exact g.2.2

/-! SecondaryRoots transcribes the sounds in its original sample.
SLP1 P survives that transcription. Expand it only for display. -/

def display (s : String) : String :=
  String.mk (s.toList.flatMap fun c => if c = 'P' then ['p','h'] else [c])

structure Trace where
  final : Char
  edited : List Char
  secondary : List Char
  deriving DecidableEq, Repr

def finish (host : String) (c : Char) : List (Trace × String) :=
  let edited := replace host c
  let secondary := grade edited ++ ['i']
  (SecondaryRoots.lat secondary .parasmai).map fun w =>
    (⟨c, edited, secondary⟩, display w)

def continueWith (r : Reading) : RootFormation.Step → List (Trace × String)
  | .add host .nic => (finals r host).flatMap (finish host)
  | _ => []

def run (x : Input) : List (Trace × String) :=
  (RootFormation.cause (situation x)).flatMap (continueWith x.reading)

/-! Independent criterion for both the intermediate SLP1 sounds and
the IAST result. Its single consonant variable must survive both grades. -/

def record (r : Reading) (c : Char) : Trace :=
  ⟨c, r.onset ++ [r.vowel,c], r.onset ++ [r.strong,c,'i']⟩

def surface (r : Reading) (c : Char) : String :=
  let head := match r with
    | .sphay => "sphā"
    | .sad _ => "śā"
    | .ruh => "ro"
  head ++ String.singleton c ++ "ayati"

def Derives (x : Input) (t : Trace) (w : String) : Prop :=
  Licensed x ∧ ∃ c, Final x.reading c ∧ t = record x.reading c ∧ w = surface x.reading c

-- connects: Panini.Certified.VerbAlternation | Panini.Whole.FearBase | realization | The graded host receives causative i and reaches śap and the ordinary parasmaipada third singular.
theorem realization (r : Reading) (c : Char) (h : c ∈ finals r r.key) :
    finish r.key c = [(record r c,surface r c)] := by
  have legal := (final_iff r c).mp h
  simp only [finish, graded r c h, replacement]
  rw [FearBase.final_contact]
  · cases r with
    | sphay => change c = 'v' at legal; subst c; rfl
    | sad m => rcases legal with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
    | ruh => rcases legal with rfl | rfl <;> rfl
  · cases r with
    | sphay => change c = 'v' at legal; subst c; rfl
    | sad m => rcases legal with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
    | ruh => rcases legal with rfl | rfl <;> rfl

theorem complete_branches (x : Input) (h : Licensed x) :
    run x = (finals x.reading x.reading.key).map
      (fun c => (record x.reading c, surface x.reading c)) := by
  obtain ⟨_,e⟩ | ⟨n,_⟩ := selection x
  · rw [run,e,List.flatMap_cons,List.flatMap_nil,List.append_nil,continueWith]
    have go (cs : List Char) (p : ∀ c ∈ cs, c ∈ finals x.reading x.reading.key) :
        cs.flatMap (finish x.reading.key) =
        cs.map (fun c => (record x.reading c, surface x.reading c)) := by
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        rw [List.flatMap_cons,realization _ c (p c (by simp)),
          ih (fun z m => p z (List.mem_cons_of_mem _ m))]
        rfl
    exact go _ (fun _ m => m)
  · exact False.elim (n h)

theorem rejected (x : Input) (h : ¬ Licensed x) : run x = [] := by
  obtain ⟨p,_⟩ | ⟨_,e⟩ := selection x
  · exact False.elim (h p)
  · rw [run,e,List.flatMap_nil]

-- connects: Panini.Certified.RootFormation | Panini.Certified.VrddhiBases | exact | Only a successful prompted ṇic addition is sent to the consonant choice, including the retained motion and optional branches.
theorem exact (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Derives x t w := by
  by_cases h : Licensed x
  · rw [complete_branches x h]
    simp only [List.mem_map, final_iff, Prod.mk.injEq, Derives, h, true_and]
    exact exists_congr fun _ => and_congr_right fun _ => and_congr eq_comm eq_comm
  · simp [rejected x h, Derives, h]

def witness : Reading → Char
  | .sphay => 'v'
  | .sad m => if m then 'd' else 't'
  | .ruh => 'h'

theorem progress (x : Input) (h : Licensed x) :
    (record x.reading (witness x.reading),surface x.reading (witness x.reading)) ∈ run x := by
  apply (exact ..).mpr
  refine ⟨h,_,?_,rfl,rfl⟩
  cases x.reading with
  | sad m => cases m <;> simp [Final,witness]
  | _ => simp [Final,witness]

def grammar : Pass Input Trace String where
  accepts := Licensed
  allows := Derives
  run := run
  checked := exact
  progress x := by
    constructor
    · intro h
      exact ⟨_,_,(exact ..).mp (progress x h)⟩
    · rintro ⟨_,_,h,_⟩
      exact h

/-- The only unbounded searches scan finite participant lists.
There is at most one attachment, four final probes and two visits to
the grade and contact stages. Each licensed final gives one word. -/
theorem bound (x : Input) :
    (run x).length ≤ 2 ∧ ((run x).length = 2 ↔ Licensed x ∧ x.reading = .ruh) := by
  by_cases h : Licensed x
  · rw [complete_branches x h,List.length_map,choices]
    cases x.reading <;> simp [h]
  · simp [rejected x h,h]

/-- The two visits for ruh preserve different consonants all the way to
the finite word, regardless of how many participants license the suffix. -/
theorem optional_words (x : Input) (h : Licensed x) (r : x.reading = .ruh) :
    grammar.outputs x = ["ropayati","rohayati"] := by
  change (run x).map Prod.snd = _
  rw [complete_branches x h,choices,r]
  rfl

def sample (r : Reading) : Input :=
  ⟨r,.root,[4,5],[(5,3)],[(7,4),(9,5)],some 7⟩

theorem examples :
    grammar.outputs (sample .sphay) = ["sphāvayati"] ∧
    grammar.outputs (sample (.sad false)) = ["śātayati"] ∧
    grammar.outputs (sample (.sad true)) = ["śādayati"] ∧
    grammar.outputs (sample .ruh) = ["ropayati","rohayati"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    run {sample .ruh with intended := some 9} = [] ∧
    run {sample .sphay with prompts := [(4,7)]} = [] ∧
    run {sample (.sad true) with unit := .subanta} = [] ∧
    "śātayati" ∉ grammar.outputs (sample (.sad true)) ∧
    "śādayati" ∉ grammar.outputs (sample (.sad false)) ∧
    "ruhpayati" ∉ grammar.outputs (sample .ruh) ∧
    "rupayati" ∉ grammar.outputs (sample .ruh) ∧
    "sphāyayati" ∉ grammar.outputs (sample .sphay) := by
  rw [examples.1,examples.2.1,examples.2.2.1,examples.2.2.2]
  exact ⟨rfl,rfl,rfl,by decide,by decide,by decide,by decide,by decide⟩

end Panini.Whole.FeminineGrade
