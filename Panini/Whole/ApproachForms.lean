import Panini.Whole.ApproachRoles

/-!
# Keep the two noun histories up to the word boundary

Both choices of the nominal conflict solver produce the same unique
path. This also covers the rejected object reading, where the same
pre-pause sounds come from su instead of am.
-/

namespace Panini.Whole.Approach
open Batch Certified Integration Nominal Construction
open B063 (Case Count)
open CaseAssignment (Argument)

def designation : Absolutives.Assignment :=
  {affix := .lakara .lat,result := .agent,valency := .objectIntended,motion := true}

def useOf (r : Roles) : B061.Use := {root := Eti.go.entry,objectId := some r.goal}

theorem mark (r : Roles) :
    Absolutives.FiniteSpec designation ∧
    ((Grammar.Roles.finiteMark? (useOf r) r.event r.actor .active).toList.map Arguments.channel
      ++ r.prior) = r.marks := by
  exact ⟨(Absolutives.exactFinite.iff_spec _).mp rfl,rfl⟩

def objCase (r : Roles) : Case :=
  if CaseAssignment.pending r.right then .acc else .nom

theorem object_case (r : Roles) : objCase r = .acc ↔ Free r := by
  simp [objCase,CaseAssignment.exactScope.iff_spec,(test r).2]

theorem selection (r : Roles) :
    plan.rows r.left .singular = [.nom] ∧
    plan.rows r.right .singular = [objCase r] := by
  refine ⟨UniqueRow.singleton (Arguments.simple.nodup ..) ?_,
    UniqueRow.singleton (Arguments.simple.nodup ..) ?_⟩
  · intro c
    exact (plan.exactRows _ .sg c).trans (agent_row ..)
  · intro c
    refine (plan.exactRows _ .sg c).trans ((object_row ..).trans ?_)
    by_cases h : Free r
    · simp [h,(object_case r).mpr h]
    · have p := mt ((test r).2.mp ∘ (CaseAssignment.exactScope.iff_spec _).mp) h
      simp [h,objCase,p]

def trace (i : Input Argument) (c : Case) (b : String) : Before :=
  ((c,.sg),i.request c,cellIndex c .sg,attachAt (i.request c) b .sg,(site c .sg).map Boundary.principal)

theorem one (a : Bool) (i : Input Argument) (b : String) (c : Case)
    (baseOk : BaseOf i.stem b) (count : i.count = 1) (row : plan.rows i.context .singular = [c]) :
    (plan.before a).run i =
      [(trace i c b,⟨b,underlying i.gender c .sg⟩)] := by
  have s : plan.select i = [((c,.sg),i.request c)] := by
    rw [select,(parse_iff ..).mpr baseOk,count]
    change ((plan.rows i.context .singular).map _ ++ []) = _
    rw [row]
    rfl
  have j : produce (i.request c) = some (cellIndex c .sg,attachAt (i.request c) b .sg) := by
    simp [selected,Input.request,count,(parse_iff ..).mpr baseOk]
    exact ⟨.sg,rfl,rfl,rfl⟩
  simp only [before,Pass.chain,Construction.selection,s,prePause,attachment,j,resolution,
    computed,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_singleton]
  simp [attachAt,trace,Input.request]

theorem actor_form (a : Bool) (r : Roles) (s : Stem) :
    (plan.before a).run (actor r s) =
      [(trace (actor r s) .nom s.body,⟨s.body,"as"⟩)] :=
  one _ _ _ _ (base _) rfl (selection r).1

theorem goal_form (a : Bool) (r : Roles) (s : Stem) :
    (plan.before a).run (goal r s) =
      [(trace (goal r s) (objCase r) s.body,⟨s.body,"am"⟩)] := by
  rw [one _ _ _ _ (base s) rfl (selection r).2]
  unfold objCase
  split <;> rfl

end Panini.Whole.Approach
