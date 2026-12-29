import Panini.Intervals
import Panini.Aja
import Panini.Bhavanti
import Panini.Derivation.YatSelection

/-!
# What do the three examples distinguish?

We take a product of four *modeling decisions*, varied independently
to see what the data identify. These 24 possibilities do not represent
24 claims by scholars. The assumptions and source readings are in
Bhavanti, Aja and YatSelection. A counterfactual result is a diagnostic,
never an added option in the grammar.

We separate ordinary outputs from a supplied intermediate input, the
actual order of two steps, and the host seen at attachment. The result
applies to arbitrary lists of the listed probes, including repetitions.
-/
namespace Panini.Experiments
open Batch Integration

structure Model where
  side : Bool
  gate : Bhavanti.Gate
  tap : Aja.Order
  premature : Bool
  deriving DecidableEq, Repr

def models : List Model :=
  [false,true].flatMap fun side =>
  [Bhavanti.Gate.fused,.span].flatMap fun gate =>
  [Aja.Order.first,.middle,.last].flatMap fun tap =>
  [false,true].map fun prem => ⟨side,gate,tap,prem⟩

theorem size : models.length = 24 ∧ models.Nodup := by decide

theorem included (m : Model) : m ∈ models := by
  rcases m with ⟨p,g,t,e⟩
  cases p <;> cases g <;> cases t <;> cases e <;> decide

inductive Test where
  | mantra (s : Conflict.State)
  | verb
  | givenAnti
  | expansionOrder
  | host
  | decision (s : B160.Sup)
  | goats
  | be (root : Derivation.YatSelection.Source) (needed : Bool)
  deriving DecidableEq, Repr

inductive Finding where
  | old (states : List Conflict.State)
  | forms (words : List (Option String))
  | before (expandedOnPieces : Bool)
  | attached (host : B063.Base)
  | endings (choices : List B160.Ending)
  | nominal (words : List String)
  deriving DecidableEq, Repr

def policy (m : Model) := if m.side then Bhavanti.right else Bhavanti.scope m.gate

def trace (m : Model) : Bool :=
  (Engine.runs (Bhavanti.system m.gate (policy m)) .start).any fun r =>
    r.1.any fun step => step.1 == .expand && (step.2 == .early || step.2 == .both)

def observe (m : Model) : Test → Finding
  | .mantra s => .old (Conflict.outcomes
      (if m.side then Conflict.rightFirst else Conflict.scopeFirst) s)
  | .verb => .forms (Bhavanti.forms m.gate (policy m) .start)
  | .givenAnti => .forms (Bhavanti.forms m.gate (policy m) .early)
  | .expansionOrder => .before (trace m)
  | .host => .attached (Aja.host "aj" m.tap)
  | .decision s => .endings (Aja.result "aj" m.tap s)
  | .goats => .nominal (Aja.words "aj" m.tap)
  | .be r n => .nominal ((if m.premature then Derivation.YatSelection.premature r n
                          else Derivation.YatSelection.be r n).map Prod.snd)

inductive Fact where
  | joint | side | span | first | last | root | fixed
  deriving DecidableEq, Repr

def asks : Test → Fact
  | .mantra _ => .fixed
  | .verb => .joint
  | .givenAnti => .side
  | .expansionOrder => .span
  | .host => .first
  | .decision s => if s ∈ Aja.probes then .last else .fixed
  | .goats => .last
  | .be .asMain false => .root
  | .be _ _ => .fixed

def answer (m : Model) : Fact → Bool
  | .joint => m.side && m.gate == .span
  | .side => m.side
  | .span => m.gate == .span
  | .first => m.tap == .first
  | .last => m.tap == .last
  | .root => m.premature
  | .fixed => false

theorem verbal (m : Model) :
    observe m .verb = .forms [some (if answer m .joint then "bhuvanti" else "bhavanti")] ∧
    observe m .givenAnti = .forms [some (if m.side then "bhuvanti" else "bhavanti")] ∧
    observe m .expansionOrder = .before (m.gate == .span) := by
  rcases m with ⟨p,g,t,e⟩
  simp only [observe,trace,policy,answer,Bhavanti.scope_eq_serial]
  cases p <;> cases g <;> exact ⟨rfl,rfl,rfl⟩


theorem selection (m : Model) (r : Derivation.YatSelection.Source) (n : Bool) :
    observe m (.be r n) = .nominal
      [if n || (m.premature && r == .asMain) then "bhāvya" else "bhavya"] := by
  unfold observe
  cases m.premature <;> cases r <;> cases n <;> rfl

theorem nominal (m : Model) :
    observe m .goats =
      .nominal [if m.tap = .last then "ajaiḥ" else "ajābhiḥ"] ∧
    observe m .host =
      .attached (if m.tap = .first then .extended "aja" .tap else .plain "aja") := by
  simp only [observe,Aja.pause]
  cases m.tap <;> exact ⟨rfl,rfl⟩

-- coverage: 1.4.2 | sufficient | Each listed test distinguishes precisely one binary property, which can depend jointly on priority and eligibility. Some tests are constant.
-- connects: Panini.Aja | Panini.Bhavanti | sufficient | Prove an equality criterion simultaneously for a verb, supplied input, timeline, and twelve nominal ending decisions.
-- connects: Panini.Derivation.YatSelection | Panini.Conflict | sufficient | Root selection distinguishes the timing variants only in one reading, whereas the four old nominal comparisons are constant.
theorem sufficient (m q : Model) (x : Test) :
    observe m x = observe q x ↔ answer m (asks x) = answer q (asks x) := by
  cases x with
  | mantra s =>
    simp only [observe,asks,answer]
    cases m.side <;> cases q.side <;> simp [Conflict.policies_indistinguishable]
  | verb =>
    rw [(verbal m).1,(verbal q).1]
    change _ ↔ answer m .joint = answer q .joint
    cases answer m .joint <;> cases answer q .joint <;> decide
  | givenAnti =>
    rw [(verbal m).2.1,(verbal q).2.1]
    change _ ↔ m.side = q.side
    cases m.side <;> cases q.side <;> decide
  | expansionOrder =>
    rw [(verbal m).2.2,(verbal q).2.2]
    simp [asks,answer]
  | host =>
    rw [(nominal m).2,(nominal q).2]
    simp only [asks,answer]
    cases m.tap <;> cases q.tap <;> decide
  | goats =>
    rw [(nominal m).1,(nominal q).1]
    simp only [asks,answer]
    cases m.tap <;> cases q.tap <;> decide
  | be r n =>
    rw [selection,selection]
    cases r <;> cases n <;> simp only [asks,answer] <;>
      cases m.premature <;> cases q.premature <;> decide
  | decision s =>
    have h := not_congr (Aja.distinguishes "aj" m.tap q.tap s)
    simp only [ne_eq,Classical.not_not] at h
    simp only [observe,Finding.endings.injEq,h,asks]
    by_cases hs : s ∈ Aja.probes <;> simp [hs, answer] <;> cases m.tap <;> cases q.tap <;> decide


/-- One comparison of arbitrary panels, reduced to independent bits. -/
theorem panel (m q : Model) (xs : List Test) :
    xs.map (observe m) = xs.map (observe q) ↔
    ∀ f ∈ xs.map asks, answer m f = answer q f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.cons.injEq,ih,sufficient,List.forall_mem_cons]

def identifies (xs : List Test) : Prop :=
  ∀ m q, xs.map (observe m) = xs.map (observe q) → m = q

def required : List Fact := [.side,.span,.first,.last,.root]

def baseline : Model := ⟨false,.fused,.middle,false⟩

/-- A distinct pair of models witnesses the need for each observation.
The baseline suppresses the joint bit even after either single switch. -/
def toggle : Fact → Model
  | .side => {baseline with side := true}
  | .span => {baseline with gate := .span}
  | .first => {baseline with tap := .first}
  | .last => {baseline with tap := .last}
  | .root => {baseline with premature := true}
  | _ => baseline

private theorem witness (f : Fact) (hf : f ∈ required) :
    baseline ≠ toggle f ∧
    ∀ g, answer baseline g ≠ answer (toggle f) g ↔ g = f := by
  cases f <;> first | contradiction | (constructor; decide; intro g; cases g <;> decide)

private theorem recover (m q : Model)
    (h : ∀ f ∈ required, answer m f = answer q f) : m = q := by
  have side := h .side (by decide)
  have gate := h .span (by decide)
  have first := h .first (by decide)
  have last := h .last (by decide)
  have timing := h .root (by decide)
  simp only [answer] at side gate first last timing
  have hg : m.gate = q.gate := by
    revert gate
    cases m.gate <;> cases q.gate <;> decide
  have ht : m.tap = q.tap := by
    revert first last
    cases m.tap <;> cases q.tap <;> decide
  cases m
  cases q
  simp_all

theorem identifies_iff (xs : List Test) :
    identifies xs ↔ ∀ f ∈ required, f ∈ xs.map asks := by
  constructor
  · intro h f hf
    have hw := witness f hf
    apply Classical.byContradiction
    intro missing
    apply hw.1
    apply h
    rw [panel]
    intro g hg
    apply Classical.byContradiction
    intro disagree
    exact missing (((hw.2 g).mp disagree) ▸ hg)
  · intro h m q he
    exact recover _ _ (fun f hf => (panel _ _ _).mp he f (h f hf))

def five : List Test := [.givenAnti,.expansionOrder,.host,.goats,.be .asMain false]

theorem minimum :
    identifies five ∧ five.length = 5 ∧ ∀ xs, identifies xs → 5 ≤ xs.length := by
  refine ⟨(identifies_iff _).mpr ?_,rfl,?_⟩
  · intro f hf
    exact hf
  · intro xs hx
    have n : required.Nodup := by decide
    have h := length_le_of_cover n ((identifies_iff xs).mp hx)
    simpa [required] using h


/-- The three example outputs, starting with jhi and using ordinary
meaning for as. Controls and intermediate observations are excluded. -/
def words : List Test := [.verb,.goats,.be .asMain false]
def expected : List Finding := [.forms [some "bhavanti"],.nominal ["ajābhiḥ"],.nominal ["bhavya"]]

def signature (xs : List Test) (m : Model) : List Bool := (xs.map asks).map (answer m)
def classes (xs : List Test) := (models.map (signature xs)).eraseDups

theorem code_iff (xs : List Test) (m q : Model) :
    signature xs m = signature xs q ↔ xs.map (observe m) = xs.map (observe q) := by
  rw [panel]
  unfold signature
  generalize xs.map asks = fs
  induction fs with
  | nil => simp
  | cons f fs ih => simp [ih]

/-- The three spellings have eight possible profiles in the factorial
experiment. Giving the intermediate anti as a separate input raises
the number to twelve. The five-test panel separates all 24. -/
theorem sizes :
    (classes words).length = 8 ∧
    (classes (.givenAnti :: words)).length = 12 ∧
    (classes five).length = 24 := by decide +kernel

-- coverage: 2.4.52 | fit_iff | The ordinary bhavya target from as requires replacement before selection in every matching configuration.
-- coverage: 7.1.9 | fit_iff | A matching ajābhiḥ word rules out freezing ais on the short-a boundary but allows two attachment times.
-- coverage: 7.1.3 | fit_iff | The bhavanti target excludes allowing expansion over separate pieces together with the modeled right-hand preference.
-- connects: Panini.Bhavanti | Panini.Derivation.YatSelection | fit_iff | Derive exact joint conditions from the visible verb, feminine noun and potential participle.
theorem fit_iff (m : Model) :
    words.map (observe m) = expected ↔
      (m.side = false ∨ m.gate = .fused) ∧ m.tap ≠ .last ∧ m.premature = false := by
  simp only [words,expected,List.map_cons,List.map_nil,(verbal m).1,
    (nominal m).1,selection,answer]
  rcases m with ⟨p,g,t,r⟩
  cases p <;> cases g <;> cases t <;> cases r <;> decide

def matchesTargets (m : Model) : Bool :=
  (!m.side || m.gate == .fused) && m.tap != .last && !m.premature

theorem six :
    (models.filter matchesTargets).length = 6 ∧
    ∀ m, m ∈ models.filter matchesTargets ↔ words.map (observe m) = expected := by
  refine ⟨by decide,?_⟩
  intro m
  rw [List.mem_filter,fit_iff]
  simp [included,matchesTargets,and_assoc]

end Panini.Experiments
