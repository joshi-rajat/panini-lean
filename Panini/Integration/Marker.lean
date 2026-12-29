import Panini.Fruit
import Panini.Batch.B003
import Panini.Batch.B008

/-!
# Marker deletion in the short-a neuter nominative

`Fruit` combines recognition and deletion into one transition. Here we
replace it by the analysis of the *taught* affix in `Batch.B008`. Each
piece is transcribed to a sign of `Batch.B003`. The script survives long
enough to ask for sarvanāmasthāna after deletion. The dual has oral ī,
the plural oral i. Only the initial ś is lost in either case.

The domain and the substitutions are supplied. We keep the stem, case,
accent and exceptional-stem restrictions of `Fruit`. The transcription
below covers just the phones used in this comparison and fails on any
other phone. We do not scan a whole derived word as an instruction.

Compare the Kāśikā and Vasu on the initial exception and deletion
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.3.8/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.3.9/
and the nominal substitutions and designation
https://avg-sanskrit.org/sutras/7-1-19.html
https://avg-sanskrit.org/sutras/7-1-20.html
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.42/ .
-/

namespace Panini.Integration.Marker

open Panini.Batch

def inflection : B008.Domain := .affix false true

def spell? : B008.Phone → Option String
  | .c .sh => some "ś"
  | .v .i .unspecified false => some "i"
  | .v .ii .unspecified false => some "ī"
  | _ => none

/-- Preserve the distinction between a marker and an audible phone. -/
def script? : List B008.Piece → Option B003.Script
  | [] => some []
  | .kept p :: ps => do return .sound (← spell? p) :: (← script? ps)
  | .marker p :: ps => do return .it (← spell? p) :: (← script? ps)
  | .opening _ _ :: _ => none

private theorem audible_script {pieces : List B008.Piece} {s : B003.Script}
    (h : script? pieces = some s) :
    (pieces.flatMap B008.Piece.overt).mapM spell? = some (B003.audible s) := by
  induction pieces generalizing s with
  | nil => simp [script?] at h; subst s; rfl
  | cons p ps ih =>
    cases p with
    | opening => contradiction
    | kept x | marker x =>
      cases hx : spell? x <;> cases hp : script? ps <;> simp [script?, hx, hp] at h
      subst s
      simp [B008.Piece.overt, B003.audible, List.mapM_cons, hx,
        show (ps.flatMap B008.Piece.overt).mapM spell? = _ from ih hp]

-- coverage: 1.3.9 | audible_agreement | Every transcribable analysis has precisely the audible sequence obtained by deleting the recorded markers.
-- connects: Panini.Batch.B008 | Panini.Batch.B003 | audible_agreement | Piece deletion and script projection commute on every successful transcription.
theorem audible_agreement (d : B008.Domain) (phones : List B008.Phone) {s : B003.Script}
    (h : script? (B008.analyse d phones) = some s) :
    (B008.surface d phones).mapM spell? = some (B003.audible s) :=
  audible_script h

/-- A bare vowel does not certify the removal of an initial ś. -/
def recover? (d : B008.Domain) (phones : List B008.Phone) :
    Option (Fruit.Ending × B003.Script) := do
  let s ← script? (B008.analyse d phones)
  match s with
  | [.it "ś", .sound "ī"] => return (.longI, s)
  | [.it "ś", .sound "i"] => return (.shortI, s)
  | _ => none

def marked (v : B008.Vowel) : List B008.Phone := [.c .sh, B008.oral v]

/-- Inflectional status does not affect the initial ś in these inputs.
The real derivations use the inflectional domain. -/
def eligible : B008.Domain → Bool
  | .affix false _ => true
  | _ => false

-- coverage: 1.3.8 | recognition | Exactly non-taddhita taught affixes license deletion in śī and śi.
-- connects: Panini.Batch.B008 | Panini.Fruit | recognition | Analysis of initial ś yields distinct ī and i endings in eligible affixes.
theorem recognition (d : B008.Domain) :
    recover? d (marked .ii) =
      (if eligible d then some (.longI, B003.longShi) else none) ∧
    recover? d (marked .i) =
      (if eligible d then some (.shortI, B003.shi) else none) := by
  cases d with
  | affix t f => cases t <;> cases f <;> decide
  | _ => decide

theorem unmarked (d : B008.Domain) :
    recover? d [B008.oral .ii] = none ∧ recover? d [B008.oral .i] = none := by
  cases d with
  | affix t f => cases t <;> cases f <;> decide
  | _ => decide

structure Node where
  state : Fruit.State
  script : Option B003.Script := none
  deriving DecidableEq, Repr

abbrev Event := Fruit.Rule × Node

def project (e : Event) : Fruit.Rule × Fruit.State := (e.1, e.2.state)

/-- Use the quantity returned by the analysis. A failed analysis halts
the branch without substituting an unverified ending. -/
def erase? (d : B008.Domain) (s : Fruit.State) (v : B008.Vowel) : Option Event := do
  let (ending, script) ← recover? d (marked v)
  return (.eraseMarker, ⟨{ s with ending }, some script⟩)

/-- `Fruit.step` supplies the surrounding operations. The two marker
cases and the designation of short śi are computed here. -/
def step (d : B008.Domain) (x : Node) : Option Event :=
  let s := x.state
  match s.vowel, s.nasal, s.ending with
  | .a, false, .longShi => erase? d s .ii
  | .a, false, .shortShi => erase? d s .i
  | .a, false, .shortI => do
    let script ← x.script
    guard (B003.strong true script)
    return (.classify, { x with state := { s with ending := .strongI } })
  | _, _, _ => (Fruit.step s).map fun (r, t) => (r, ⟨t, x.script⟩)

/-- Required precisely at the states where a post-deletion identity
must be preserved. All generated histories satisfy this invariant. -/
def Consistent (x : Node) : Prop :=
  match x.state.ending with
  | .shortI | .strongI => x.script = some B003.shi
  | .longI => x.script = some B003.longShi
  | _ => True

-- coverage: 1.1.42 | step_agreement | Positive designation on the retained śi script agrees with the neuter plural transition.
-- connects: Panini.Batch.B003 | Panini.Fruit | step_agreement | Replacing classification by the script test preserves the Fruit transition and the identity invariant.
theorem step_agreement (x : Node) (h : Consistent x) :
    (step inflection x).map project = Fruit.step x.state ∧
      ∀ e, step inflection x = some e → Consistent e.2 := by
  rcases x with ⟨⟨v, n, a⟩, script⟩
  cases v <;> cases n <;> cases a <;>
    simp [Consistent, step, Fruit.step, project] at h ⊢
  case mk.mk.a.false.pending number => cases number <;> trivial
  case mk.mk.a.false.longShi | mk.mk.a.false.shortShi =>
    simp [erase?, (recognition inflection).1, (recognition inflection).2,
      show eligible inflection = true from rfl, Option.bind]
    exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩
  case mk.mk.a.false.shortI =>
    subst script
    simp [Option.bind, guard, project, show B003.strong true B003.shi = true from rfl]
  case mk.mk.a.false.strongI => exact fun _ => h
  case mk.mk.a.true.strongI => exact h

def run (d : B008.Domain) : Nat → Node → List Event
  | 0, _ => []
  | fuel + 1, x =>
    match step d x with
    | none => []
    | some e => e :: run d fuel e.2

/-- Agreement holds at arbitrary fuel and starting states with coherent
marker information, including computations stopped partway through. -/
theorem run_agreement (fuel : Nat) (x : Node) (h : Consistent x) :
    (run inflection fuel x).map project = Fruit.run fuel x.state := by
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨hs, hc⟩ := step_agreement x h
    rw [run, Fruit.run, ← hs]
    cases he : step inflection x with
    | none => rfl
    | some e =>
      change project e :: (run inflection fuel e.2).map project =
        project e :: Fruit.run fuel e.2.state
      rw [ih e.2 (hc e he)]

def history (d : B008.Domain) (n : Fruit.Number) : List Event :=
  run d 6 ⟨Fruit.start n, none⟩

def trace (d : B008.Domain) (n : Fruit.Number) : Fruit.Trace :=
  (history d n).map project

-- connects: Panini.Batch.B008 | Panini.Fruit | trace_eq | Running the actual marker analysis recovers each intermediate rule and state for every number.
theorem trace_eq (n : Fruit.Number) : trace inflection n = Fruit.trace n :=
  run_agreement 6 ⟨Fruit.start n, none⟩ trivial

theorem complete_trace (n : Fruit.Number) :
    Fruit.complete (Fruit.start n) (trace inflection n) = true := by
  rw [trace_eq]
  exact Fruit.trace_complete n

-- connects: Panini.Batch.B008 | Panini.Fruit | complete_iff | Taddhita and non-affix analyses cannot complete either deletion branch, while the singular bypasses marker analysis.
theorem complete_iff (d : B008.Domain) (n : Fruit.Number) :
    Fruit.complete (Fruit.start n) (trace d n) = true ↔
      n = .singular ∨ eligible d = true := by
  cases d with
  | affix t f => cases t <;> cases f <;> cases n <;> decide
  | _ => cases n <;> decide

/-- Extract the script from the deletion event, independent of the
subsequent decision about the grammatical designation. -/
def recorded (n : Fruit.Number) : Option B003.Script :=
  (history inflection n).findSome? fun e =>
    if e.1 = .eraseMarker then e.2.script else none

theorem identities :
    recorded .dual = some B003.longShi ∧ recorded .plural = some B003.shi ∧
    recorded .singular = none := by decide

-- connects: Panini.Batch.B003 | Panini.Fruit | designation_iff | The recorded script passes the neuter designation test precisely on traces that classify and insert num.
theorem designation_iff (n : Fruit.Number) :
    ((recorded n).any (B003.strong true) = true ↔
      .classify ∈ (trace inflection n).map Prod.fst) ∧
    ((recorded n).any (B003.strong true) = true ↔
      .insertNum ∈ (trace inflection n).map Prod.fst) := by
  rw [trace_eq, (Fruit.dual_plural_contrast n).2.1,
    (Fruit.dual_plural_contrast n).2.2.1]
  cases n <;> decide

/-- Run the whole-replacement test with the actual retained script.
Licensing of a particular substitute for a given target is external. -/
def replacement? (n : Fruit.Number) (old : B003.Form) : Option B003.Form :=
  (recorded n).map (B003.replaceAt false old)

-- coverage: 1.1.55 | replacement_scope | The ś-marked single-vowel scripts replace the whole target while a bare i replaces only the last sound of as.
-- connects: Panini.Batch.B008 | Panini.Batch.B003 | replacement_scope | The script retained from each marker analysis suffices for whole replacement, unlike an unmarked i.
theorem replacement_scope (old : B003.Form) :
    replacement? .dual old = some ["ī"] ∧
    replacement? .plural old = some ["i"] ∧
    (script? (B008.analyse inflection [B008.oral .i])).map
      (B003.replaceAt false (B003.audible B003.jas)) = some ["a", "i"] := by
  rw [replacement?, replacement?, identities.1, identities.2.1]
  exact ⟨rfl, rfl, rfl⟩

/-- Retaining the marker is essential even when quantity is available.
A bare i and śi give identical sounds but different designation tests.
The bare i is a control input, outside the selected Fruit paradigm. -/
-- connects: Panini.Batch.B008 | Panini.Batch.B003 | no_surface_classifier | A bare i and śi have equal B008 surfaces and opposite B003 strong designations.
theorem no_surface_classifier :
    ¬ ∃ f : List B008.Phone → Bool, ∀ phones script,
      script? (B008.analyse inflection phones) = some script →
      f (B008.surface inflection phones) = B003.strong true script := by
  rintro ⟨f, hf⟩
  have positive : f [B008.oral .i] = true := hf (marked .i) B003.shi rfl
  have negative : f [B008.oral .i] = false := hf [B008.oral .i] [.sound "i"] rfl
  exact Bool.false_ne_true (negative.symm.trans positive)

/-- The base here omits the final a, following `Fruit.form`. -/
def form (base : String) (n : Fruit.Number) : String :=
  let last := ((trace inflection n).getLast?.map Prod.snd).getD (Fruit.start n)
  base ++ last.tail

theorem form_eq (base : String) (n : Fruit.Number) :
    form base n = Fruit.form base n := by
  rw [form, trace_eq]
  rfl

theorem phala_and_controls :
    form "phal" .singular = "phalam" ∧ form "phal" .dual = "phale" ∧
    form "phal" .plural = "phalāni" ∧
    step inflection ⟨{ ending := .shortI }, none⟩ = none ∧
    step inflection ⟨{ ending := .shortI }, some B003.longShi⟩ = none ∧
    step inflection ⟨{ ending := .shortI }, some [.sound "i"]⟩ = none ∧
    trace (.affix true true) .dual =
      [(.attach, { ending := .au }), (.replaceAu, { ending := .longShi })] ∧
    trace .prose .plural =
      [(.attach, { ending := .jas }), (.replaceJas, { ending := .shortShi })] := by decide

end Panini.Integration.Marker
