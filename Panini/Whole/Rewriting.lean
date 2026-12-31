import Panini.Whole.Ranked
import Panini.Bhavanti

/-!
# Completeness against rewriting the visible pieces of bhū + śap + jhi

The reference side has no table of stage transitions. It invokes the
piece rewrites at each rule, tests the timing of expansion, and keeps all
maximal priorities. Crucially we first show that **every possible output**
of a permitted string rewrite is represented in the stage graph.
-/

namespace Panini.Whole.Rewriting
open Integration Bhavanti

abbrev Pieces := List String

def permitted (g : Gate) (x : Pieces) (r : Rule) : Bool :=
  r != .expand || g == .span || x.length == 2

def targets (g : Gate) (x : Pieces) (r : Rule) : List Pieces :=
  if permitted g x r then rewrite r x else []

/-- Project all stage edges with one label onto visible pieces. -/
def image (g : Gate) (s : Stage) (r : Rule) :=
  ((moves g s).filter (fun e => e.1 == r)).map fun e => pieces e.2

-- connects: Panini.Bhavanti | Panini.Derivation.Markers | exhaustive | Every string rewrite at every represented configuration has a stage successor in the graph, with multiplicity and the gate checked before ordering.
theorem exhaustive (g : Gate) (s : Stage) (r : Rule) :
    targets g (pieces s) r = image g s r := by
  cases g <;> cases s <;> cases r <;> decide +kernel

theorem target_iff (g : Gate) (s : Stage) (r : Rule) (y : Pieces) :
    y ∈ targets g (pieces s) r ↔ ∃ t, (r,t) ∈ moves g s ∧ pieces t = y := by
  rw [exhaustive]
  simp [image,List.mem_map,Prod.exists]
  constructor
  · rintro ⟨_,t,⟨h,rfl⟩,k⟩
    exact ⟨t,h,k⟩
  · rintro ⟨t,h,k⟩
    exact ⟨r,t,⟨h,rfl⟩,k⟩

theorem faithful (s t : Stage) : pieces s = pieces t ↔ s = t := by
  cases s <;> cases t <;> decide

def RulesFor (g : Gate) (p : Priority) : Rules Stage Rule where
  step s r t := pieces t ∈ targets g (pieces s) r ∧
    ∀ q y, y ∈ targets g (pieces s) q → p s q ≤ p s r
  finished t := pieces t = ["Bavanti"] ∨ pieces t = ["Buvanti"]

theorem selected (g : Gate) (p : Priority) (s : Stage) (r : Rule) (t : Stage) :
    (r,t) ∈ (system g p).next s ↔ (RulesFor g p).step s r t := by
  simp only [system,chosen,List.mem_filter,List.all_eq_true,decide_eq_true_eq,
    RulesFor,target_iff,faithful,exists_eq_right]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    rintro q y ⟨u,hu,_⟩
    exact k (q,u) hu
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    rintro ⟨q,u⟩ hu
    exact k q (pieces u) ⟨u,hu,rfl⟩

theorem last (g : Gate) (p : Priority) (t : Stage) :
    (system g p).next t = [] ↔ (RulesFor g p).finished t := by
  have ends : (RulesFor g p).finished t ↔ t = .target ∨ t = .rival := by
    cases t <;> simp [RulesFor,pieces]
  rw [ends]
  constructor
  · intro h
    exact Bhavanti.complete (Engine.mem_outcomes.mpr ⟨[],.stop h⟩)
  · rintro (rfl|rfl) <;> rfl

def correct (g : Gate) (p : Priority) : Implements (system g p) (RulesFor g p) :=
  ⟨selected g p,last g p⟩

-- connects: Panini.Whole.Ranked | Panini.Bhavanti | execute | For arbitrary state-dependent priority assignments all and only complete permitted rewrite histories are returned.
theorem execute (g : Gate) (p : Priority) (s : Stage) (a : Engine.Trace Stage Rule) (t : Stage) :
    (a,t) ∈ Engine.runs (system g p) s ↔ (RulesFor g p).Complete s a t :=
  (correct g p).exact_runs _ _ _

theorem length (g : Gate) (p : Priority) {a : Engine.Trace Stage Rule} {t : Stage}
    (h : (RulesFor g p).Prefix .start a t) : a.length + level t ≤ 4 :=
  (correct g p).bound h

end Panini.Whole.Rewriting
