import Panini.Whole.Rewriting
import Panini.Whole.Representation

/-!
# Derivations written entirely in visible segments

Here the score can inspect all the pieces. The input is the analyzed
third-person plural after thematic insertion. Compare Bhavanti for the
two competing timing assumptions and the SLP1 strings. All results
concern the five specified rewrites, including the rival prediction.
-/

namespace Panini.Whole.Rewriting
open Integration Bhavanti

abbrev Score := Pieces → Rule → Nat

def priority (p : Score) : Priority := fun s => p (pieces s)

def visible (g : Gate) (p : Score) : Rules Pieces Rule where
  step x r y := y ∈ targets g x r ∧ ∀ q z, z ∈ targets g x q → p x q ≤ p x r
  finished x := x = ["Bavanti"] ∨ x = ["Buvanti"]

theorem represents (g : Gate) (p : Score) :
    Represents (RulesFor g (priority p)) (visible g p) pieces where
  next s r y := by
    constructor
    · rintro ⟨h,k⟩
      obtain ⟨t,_,rfl⟩ := (target_iff _ _ _ _).mp h
      exact ⟨t,⟨h,k⟩,rfl⟩
    · rintro ⟨_,h,rfl⟩
      exact h
  final _ := Iff.rfl

abbrev Path := Engine.Trace Pieces Rule

def search (g : Gate) (p : Score) (s : Stage) : List (Path × Pieces) :=
  (Engine.runs (system g (priority p)) s).map fun e => (convert pieces e.1,pieces e.2)

-- connects: Panini.Whole.Representation | Panini.Bhavanti | exact_search | Search is complete even for proposed histories written in arbitrary visible segment lists without a preassigned inventory of intermediate states.
theorem exact_search (g : Gate) (p : Score) (s : Stage) (a : Path) (y : Pieces) :
    (a,y) ∈ search g p s ↔ (visible g p).Complete (pieces s) a y := by
  rw [(represents g p).exact (correct _ _)]
  simp [search,List.mem_map,Prod.exists]

theorem finishes (g : Gate) (p : Score) {a : Path} {y : Pieces}
    (h : (visible g p).Prefix ["BU","a","Ji"] a y) :
    ∃ b z, (visible g p).Complete y b z ∧ (a ++ b,z) ∈ search g p .start ∧
      a.length + b.length ≤ 4 := by
  simp only [exact_search]
  exact (represents g p).extend (correct _ _) (s := .start) h

theorem terminates (g : Gate) (p : Score) (x : Nat → Pieces) (h : x 0 = ["BU","a","Ji"]) :
    ¬∀ n, ∃ r, (visible g p).step (x n) r (x (n+1)) :=
  (represents g p).no_infinite (correct _ _) (s := .start) x h

def Completes (g : Gate) (p : Score) (z : Pieces) :=
  ∃ a, (visible g p).Complete ["BU","a","Ji"] a z

theorem possible (g : Gate) (p : Score) (t : Stage) :
    Completes g p (pieces t) ↔ reaches g (priority p) .start t := by
  change (∃ a, (visible g p).Complete (pieces .start) a (pieces t)) ↔ _
  rw [reaches,Engine.mem_outcomes]
  simp only [← exact_search,search,List.mem_map,Prod.exists,Prod.mk.injEq,
    faithful,Engine.mem_runs]
  constructor
  · rintro ⟨_,tr,_,h,_,rfl⟩
    exact ⟨tr,h⟩
  · rintro ⟨tr,h⟩
    exact ⟨_,tr,t,h,rfl,rfl⟩

/-- No internal stage names in either the input, the trace relation or
the conditions on the two scores. Equality at either comparison keeps
both applicable moves at that configuration. -/
theorem alternatives (g : Gate) (p : Score) :
    (Completes g p ["Bavanti"] ↔ g = .fused ∨
      p ["BU","a","Ji"] .expand ≤ p ["BU","a","Ji"] .grade ∨
      p ["BU","a","anti"] .contract ≤ p ["BU","a","anti"] .grade) ∧
    (Completes g p ["Buvanti"] ↔ g = .span ∧
      p ["BU","a","Ji"] .grade ≤ p ["BU","a","Ji"] .expand ∧
      p ["BU","a","anti"] .grade ≤ p ["BU","a","anti"] .contract) :=
  ⟨(possible g p .target).trans (predictions g (priority p)).1,
    (possible g p .rival).trans (predictions g (priority p)).2⟩

/-- A supplied visible path is checked without guessing a priority
ordering for any configuration not on the path. -/
def examples : Path :=
  [(.expand,["BU","a","anti"]),(.contract,["BU","anti"]),(.uv,["Buvanti"])]

theorem early :
    (examples,["Buvanti"]) ∈ search .span (fun _ _ => 0) .start ∧
    (examples,["Buvanti"]) ∉ search .fused (fun _ _ => 0) .start ∧
    (examples,["Bavanti"]) ∉ search .span (fun _ _ => 0) .start ∧
    (examples.take 2,["BU","anti"]) ∉ search .span (fun _ _ => 0) .start := by
  decide +kernel

end Panini.Whole.Rewriting
