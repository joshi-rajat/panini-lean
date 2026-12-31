import Panini.Whole.KharWindow

/-!
# Four different instructions at one contact

Keep a list of individual proposals before resolving any overlap.
-/

namespace Panini.Whole.Khar
open Batch Certified

inductive Rule where
  | dental | cluster | hiss | breath
  deriving Repr, DecidableEq

def proposes (i : Window) (m : Mark) : Rule → Bool
  | .dental => Sibilants.dental (contact i m)
  | .cluster => Sibilants.cluster (contact i m)
  | .hiss => Sibilants.hiss (contact i m)
  | .breath => Sibilants.breath (contact i m)

def Offered (c : Class) (q : Bool) (m : Mark) : Rule → Prop
  | .dental => c ≠ .other ∧ m = .dental
  | .cluster => c ≠ .other ∧ q = true ∧ m = .keep
  | .hiss => c = .hiss ∧ (m = .keep ∨ m = .dental)
  | .breath => q = false ∧
      ((c = .back ∧ (m = .keep ∨ m = .back)) ∨ (c = .lip ∧ (m = .keep ∨ m = .lip)))

theorem agreement (i : Window) (m : Mark) (r : Rule) :
    proposes i m r = true ↔ Offered i.cls i.cluster m r := by
  have d := edit i m .dental
  have b := edit i m .back
  have l := edit i m .lip
  change Sibilants.Output _ (Sibilants.lit .s) ↔ _ at d
  change Sibilants.Output _ .jihvamuliya ↔ _ at b
  change Sibilants.Output _ .upadhmaniya ↔ _ at l
  have k : Sibilants.Khar (contact i m).y ↔ i.cls ≠ .other := is_hard i
  have h : Sibilants.Shar (contact i m).y ↔ i.cls = .hiss := is_hiss i
  have x : Sibilants.Back (contact i m).y ↔ i.cls = .back := is_back i
  have y : Sibilants.Lip (contact i m).y ↔ i.cls = .lip := is_lip i
  cases r <;> simp only [proposes,Offered,Sibilants.exactDental.iff_spec,
    Sibilants.exactCluster.iff_spec,Sibilants.exactHiss.iff_spec,
    Sibilants.exactBreath.iff_spec,Sibilants.DentalSpec,Sibilants.ClusterSpec,
    Sibilants.HissSpec,Sibilants.BreathSpec,origin,true_and,k,h,x,y,keep,d,b,l,
    follows,Bool.not_eq_true]

def table (i : Window) (r : Rule) :=
  [Mark.keep,.dental,.back,.lip].filter fun m => proposes i m r

theorem table_iff (i : Window) (r : Rule) (m : Mark) :
    m ∈ table i r ↔ Offered i.cls i.cluster m r := by
  rw [table,List.mem_filter,agreement]
  exact and_iff_right (by cases m <;> decide)

def rows (c : Class) (q : Bool) : Rule → List Mark
  | .dental => if c = .other then [] else [.dental]
  | .cluster => if c != .other && q then [.keep] else []
  | .hiss => if c = .hiss then [.keep,.dental] else []
  | .breath =>
    if q then [] else
      match c with
      | .back => [.keep,.back]
      | .lip => [.keep,.lip]
      | _ => []

theorem computed (i : Window) (r : Rule) : table i r = rows i.cls i.cluster r := by
  have h (m : Mark) : proposes i m r = (rows i.cls i.cluster r).contains m := by
    rw [Bool.eq_iff_iff,agreement,List.contains_iff_mem]
    cases i.cls <;> cases i.cluster <;> cases r <;> simp [rows,Offered]
  simp only [table,h]
  cases i.cls <;> cases i.cluster <;> cases r <;> rfl

end Panini.Whole.Khar
