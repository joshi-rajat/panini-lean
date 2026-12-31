import Panini.Whole.Conjugate

/-!
# Three noun phrases with only one expressed agent

Both the instigator and the cook carry the agent designation. Only
the instigator supplies the active finite ending. Carry the occurrence
identities through the case tests and use the actual raw counts.
-/

namespace Panini.Whole.Cooking
open Grammar Batch Nominal Construction Arguments
open Certified.CaseAssignment (Argument)
open B063 (Case Count)

def marks (a : Event) := (Roles.finiteMark? {root := "pācaya",objectId := some a.food}
  a.token a.mover .active).toList

abbrev Noun := Input Argument

def causer (a : Event) (k : Nat) : Noun :=
  ⟨argument (marks a) ⟨a.token,a.mover,.kartr⟩,"deva",.masc,k⟩

def worker (a : Event) (k : Nat) : Noun :=
  ⟨argument (marks a) ⟨a.token,a.cook,.kartr⟩,"bāla",.masc,k⟩

def foodItem (a : Event) (k : Nat) : Noun :=
  ⟨argument (marks a) ⟨a.token,a.food,.karman⟩,"phala",.neuter,k⟩

private theorem single {l : List Case} {c : Case} (u : l.Nodup)
    (h : ∀ x, x ∈ l ↔ x = c) : l = [c] := by
  cases l with
  | nil => exact False.elim (List.not_mem_nil ((h c).mpr rfl))
  | cons b xs =>
    have e := (h b).mp List.mem_cons_self
    cases xs with
    | nil => rw [e]
    | cons y ys =>
      have f := (h y).mp (by simp)
      exact False.elim ((List.nodup_cons.mp u).1 (by simp [e,f]))

def localCase (ms : List B024.Mark) (t : B024.Slot) : Case :=
  if B024.expressed ms t then .nom else row (role t.role)

theorem one_case (ms : List B024.Mark) (t : B024.Slot) (b : B026.Count) :
    simple.plan.rows (argument ms t) b = [localCase ms t] := by
  apply single (simple.nodup _ _)
  intro x
  simp only [Cases.Test.plan]
  rw [List.mem_filter,and_iff_right (Cases.all _)]
  change ordinary (Cases.canonical (argument ms t) (Cases.count b) x) = true ↔ _
  rw [ordinary_exact]
  simp only [Prescribed,Cases.reads_iff]
  simp only [Cases.canonical,free_iff]
  cases h : B024.expressed ms t <;> simp [localCase,h,argument,Arguments.slot]

-- connects: Panini.Whole.Arguments | Panini.Whole.Cooking | rows | In a valid event only one of the two agents has its own prior expression.
theorem rows (a : Event) (h : Domain a) (k : Nat) (b : B026.Count) :
    simple.plan.rows (causer a k).context b = [.nom] ∧
    simple.plan.rows (worker a k).context b = [.instr] ∧
    simple.plan.rows (foodItem a k).context b = [.acc] := by
  have m : marks a = [⟨⟨a.token,a.mover,.kartr⟩,.ting⟩] := rfl
  have ne : a.mover ≠ a.cook := h.2.1.1
  simp [causer,worker,foodItem,one_case,localCase,m,B024.expressed,ne,row,role]

def spell (s : Bool) (i : Noun) := ((Frame.nouns s).run i).map Frame.spells

theorem spelling (s : Bool) (i : Noun) (c : Case) (n : Count) (b : String)
    (hb : BaseOf i.stem b) (hn : Numbered i.count n)
    (hc : simple.plan.rows i.context (Roles.nominalCount n) = [c]) :
    spell s i = [b ++ underlying i.gender c n] := by
  have e := simple.plan.before_outputs s i b n hb hn
  rw [hc] at e
  simpa only [spell,Frame.nouns,Pass.outputs,List.map_map,List.map_singleton,
    Function.comp_def,Frame.spells] using congrArg (List.map (fun t => t.base ++ t.text)) e

def firstWord (n : Count) := "dev" ++ underlying .masc .nom n
def secondWord (n : Count) := "bāl" ++ underlying .masc .instr n

theorem noun_forms (s : Bool) {a : Event} (h : Domain a) {x y z : Nat} {i j k : Count}
    (u : Numbered x i) (v : Numbered y j) (w : Numbered z k) :
    spell s (causer a x) = [firstWord i] ∧
    spell s (worker a y) = [secondWord j] ∧
    spell s (foodItem a z) = [Clause.patientWord k] := by
  refine ⟨spelling s _ .nom i "dev" ((parse_iff _ _).mp rfl) u (rows a h x _).1,
    spelling s _ .instr j "bāl" ((parse_iff _ _).mp rfl) v (rows a h y _).2.1,?_⟩
  rw [spelling s _ .acc k "phal" ((parse_iff _ _).mp rfl) w (rows a h z _).2.2]
  cases k <;> rfl

end Panini.Whole.Cooking
