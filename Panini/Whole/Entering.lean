import Panini.Whole.RoleContrast
import Panini.Certified.UsageLimits

/-!
# Alignment of the location tests in 1.4.45 and 1.4.47

A location edge need not register its endpoint in the scene. The two
local readings therefore have different domains when taken alone.
Preserve the general designation as a prerequisite for this change.
-/

namespace Panini.Whole.Entering
open Batch Designation Certified.UsageLimits
open Certified.CaseAssignment (Role)
open Certified.Relations (locus exactSupport locusSpec Receives Principal)
open B063 (Case Count)

structure Data where
  token : Nat
  scene : B015.Scene
  focus : Nat
  root : Root
  ps : List String
  sense : Action

def prior (a : Data) := locus ⟨a.scene,a.focus,[.adhikarana]⟩

def ask (a : Data) (r : B015.Role) : Locus :=
  ⟨a.scene,a.focus,a.root,a.ps,a.sense,[r]⟩

def Scoped (a : Data) :=
  a.root = .vish ∧ (∃ rest, a.ps = "ni" :: "abhi" :: rest) ∧ Support a.scene a.focus

def Local (a : Data) (r : Role) :=
  (a.sense = .entering ∧ r = .object) ∨ (a.sense ≠ .entering ∧ r = .locus)

def query (a : Data) (r : Role) : Bool :=
  match r with
  | .object => assess (ask a .karman)
  | .locus => assess (ask a .adhikarana)
  | _ => false

theorem query_iff (a : Data) (r : Role) :
    query a r = true ↔ Scoped a ∧ Local a r := by
  cases r <;> simp [query,exactEntry.iff_spec,designationReading,ask,Scoped,Local,and_assoc]

theorem prior_iff (a : Data) :
    prior a = true ↔ Support a.scene a.focus ∧ a.focus ∈ a.scene.participants := by
  simp [prior,exactSupport.iff_spec,locusSpec,Certified.Relations.Support,
    Receives,Principal,Support,and_comm]

-- connects: Panini.Certified.UsageLimits | Panini.Certified.Relations | gap | Exactly identify the missing membership premise at a location accepted by the specialized rule.
theorem gap (a : Data) (r : Role) (h : query a r = true) :
    prior a = false ↔ a.focus ∉ a.scene.participants := by
  have u := ((query_iff _ _).mp h).1.2.2
  rw [← Bool.not_eq_true,prior_iff,and_iff_right u]

def exampleData (s : Action) : Data :=
  ⟨9,⟨[1,2],[(1,2)],[],[(1,2)]⟩,2,.vish,["ni","abhi"],s⟩

def missing : Data :=
  {exampleData .entering with scene := ⟨[1],[],[],[(1,2)]⟩}

theorem counterexample : query missing .object = true ∧ prior missing = false := by
  decide +kernel

def Grants (a : Data) (r : Role) :=
  a.focus ∈ a.scene.participants ∧ Scoped a ∧ Local a r

def plan : Designator Data where
  event := Data.token
  participant := Data.focus
  proposes a r := prior a && query a r
  grants := Grants
  correct a r := by
    rw [Bool.and_eq_true,prior_iff,query_iff,Grants]
    exact ⟨fun ⟨⟨_,m⟩,q⟩ => ⟨m,q⟩,fun ⟨m,q,y⟩ => ⟨⟨q.2.2,m⟩,q,y⟩⟩

-- coverage: 1.4.47 | forms | Require an earlier support role and the two innermost preverbs. Carry the distinction between entering and other readings to the case and noun.
-- connects: Panini.Certified.UsageLimits | Panini.Whole.Designation | forms | A specialized entry decision is applied to an actual role candidate under its general prerequisite.
theorem forms (s : Bool) (x : Input Data) (r : Role) (c : Case) (n : Count) (w : String) :
    (∃ y z h, ((r,y,(c,n),z,h),w) ∈ (derive plan s).run x) ↔
      Grants x.facts r ∧ CaseFor (arg plan x r) c ∧ Nominal.Numbered x.count n ∧
        (x.entry,c,n) ∈ Unknown.identify w :=
  inverse plan s x r c n w

theorem controls :
    let words := fun a => (derive plan true).outputs ⟨a,[],.ordinary "grāma" .masc,1⟩
    words missing = [] ∧ words (exampleData .entering) = ["grāmam"] ∧
    words (exampleData .intentness) = ["grāme"] ∧
    words {(exampleData .entering) with ps := ["abhi","ni"]} = [] ∧
    words {(exampleData .entering) with ps := ["ni","abhi","upa"]} = ["grāmam"] := by
  decide +kernel

end Panini.Whole.Entering
