import Panini.Whole.AdhyaCommon

/-!
# The common accusative

The same command applies to every target. The verb marks the
addressee as agent. Check every patient, since another expression
may already mark one of them. Each selected form is singular.
-/

namespace Panini.Whole.Adhya
open Batch Certified Integration
open Nitya (Level)
open Nominal Construction
open Approach (Roles plan trace object_case objCase NominalPath Free)

def Input.roles (x : Input) (i : Nat) : Roles :=
  ⟨x.command.id,x.command.actor,i,x.prior⟩

def request (x : Input) (i : Nat) (l : Level) : Construction.Input CaseAssignment.Argument :=
  ⟨(x.roles i).right,form x.quality l,.masc,1⟩

def base (q : Quality) (l : Level) :=
  String.mk (form q l).data.dropLast

theorem parses (q : Quality) (l : Level) : BaseOf (form q l) (base q l) := by
  rw [← parse_iff]
  cases q <;> cases l <;> decide

def history (x : Input) (i : Nat) (l : Level) := trace (request x i l) .acc (base x.quality l)
def tail (q : Quality) (l : Level) : Tail := ⟨base q l,"am"⟩

def candidates (a : Bool) (x : Input) (i : Nat) (l : Level) :=
  (plan.before a).run (request x i l)

theorem produced_case (a : Bool) (x : Input) (i : Nat) (l : Level) :
    candidates a x i l =
    [(trace (request x i l) (objCase (x.roles i)) (base x.quality l),
      ⟨base x.quality l,underlying .masc (objCase (x.roles i)) .sg⟩)] :=
  Approach.one _ _ _ _ (parses ..) rfl (Approach.selection _).2

theorem case_iff (a : Bool) (x : Input) (i : Nat) (l : Level) (h : Before) (z : Tail) :
    (h,z) ∈ candidates a x i l ∧ h.1.1 = .acc ↔
      Free (x.roles i) ∧ h = history x i l ∧ z = tail x.quality l := by
  rw [produced_case,List.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl,rfl⟩,e⟩
    change objCase (x.roles i) = .acc at e
    rw [e]
    exact ⟨(object_case _).mp e,rfl,rfl⟩
  · rintro ⟨f,rfl,rfl⟩
    rw [(object_case _).mpr f]
    exact ⟨⟨rfl,rfl⟩,rfl⟩

def check (a : Bool) (x : Input) (l : Level) :=
  x.scene.targets.all fun i => (candidates a x i l).any fun (h,_) => h.1.1 == .acc

def Patients (x : Input) := ∀ i ∈ x.scene.targets, Free (x.roles i)

theorem checked (a : Bool) (x : Input) (l : Level) :
    check a x l = true ↔ Patients x := by
  simp [check,produced_case,trace,Patients,object_case]

def Acc (x : Input) (l : Level) :=
  ∀ i ∈ x.scene.targets, NominalPath (request x i l) (history x i l) (tail x.quality l) ∧
    (history x i l).1 = (.acc,.sg) ∧ (history x i l).2.2.2.1.suffix = "am"

theorem paths (x : Input) (l : Level) : Acc x l ↔ Patients x := by
  have j (i : Nat) : NominalPath (request x i l) (history x i l) (tail x.quality l) ↔
      Free (x.roles i) := by
    rw [NominalPath,← plan.before_iff false]
    exact (and_iff_left (show (history x i l).1.1 = .acc from rfl)).symm.trans
      ((case_iff ..).trans (and_iff_left ⟨rfl,rfl⟩))
  simp only [Acc,j]
  exact ⟨fun h i k => (h i k).1,fun h i k => ⟨h i k,rfl,rfl⟩⟩

end Panini.Whole.Adhya
