import Panini.Whole.DeclRosterRank

/-!
# Selecting roster analyses by local role constraints

For each candidate controller, the additional test sees the controller,
the participant being mentioned and the proposed role. It must hold
at every occurrence. Reject the transition immediately when it fails.
The wrapper uses the original state set and the original final test.

The ordering is that of DeclRoster.all after filtering. Counting and
retrieval use state counts for the restricted machine and never construct
the complete list of readings.
-/

namespace Panini.Whole.DeclRosterFilter

open Certified.CaseAssignment (Role)
open DeclRoster (Analysis Context Pick actors initial machine)
open DeclState (Machine)

section Local
variable {α σ : Type} (a : Machine α σ) (p : α → Bool)

def wrapped : Machine α σ where
  states := a.states
  covers := a.covers
  step s first x := if p x then a.step s first x else none
  accept := a.accept

theorem allows (s : σ) (first : Bool) (xs : List α) :
    DeclState.allows (wrapped a p) s first xs =
      (xs.all p && DeclState.allows a s first xs) := by
  induction xs generalizing s first with
  | nil => rfl
  | cons x xs ih =>
    have h : (wrapped a p).step s first x = if p x then a.step s first x else none := rfl
    simp only [DeclState.allows,h,List.all_cons]
    cases p x <;> cases a.step s first x <;> simp [ih]

theorem allows_iff (s : σ) (first : Bool) (xs : List α) :
    DeclState.allows (wrapped a p) s first xs = true ↔
      DeclState.allows a s first xs = true ∧ xs.all p = true := by
  rw [allows,Bool.and_eq_true,and_comm]

theorem retained (s : σ) (first : Bool) (xss : List (List α)) :
    xss.filter (DeclState.allows (wrapped a p) s first) =
      (xss.filter (DeclState.allows a s first)).filter (fun xs => xs.all p) := by
  rw [List.filter_filter]
  exact List.filter_congr fun xs _ => allows a p s first xs

end Local

variable (P : Nat → Nat → Role → Bool)

def test (z : Analysis) := z.2.all fun x => P z.1 x.1 x.2.role

private def check (r : Context) (a : Nat) :=
  wrapped (machine r.plan) fun x => P a x.1 x.2.role

private theorem kept (r : Context) (a : Nat) (xss : List (List Pick)) :
    ((xss.filter (DeclState.allows (machine r.plan) initial true)).map (a,·)).filter (test P) =
      (xss.filter (DeclState.allows (check P r a) initial true)).map (a,·) := by
  rw [List.filter_map,check,retained]
  rfl

private def block (r : Context) (h : Option DeclListen.Header) (a : Nat) :=
  DeclRosterRank.blockWith r h a (check P r a)

private theorem block_eq (r : Context) (w : String) (a : Nat) :
    let xs := ((DeclRoster.read r a w).map (a,·)).filter (test P)
    (block P r (DeclListen.header w) a).1 = xs.length ∧
      ∀ i, (block P r (DeclListen.header w) a).2 i = xs[i]? := by
  unfold DeclRoster.read DeclRoster.ready DeclIntent.ready
  cases DeclListen.header w with
  | none => simp [block,DeclRosterRank.blockWith,DeclRosterRank.empty]
  | some h =>
    rcases h with ⟨u,q,e,m⟩
    simp only [block,DeclRosterRank.blockWith,Option.toList_some,List.flatMap_singleton,
      Option.any_some]
    split
    · simp [kept,DeclState.exact,DeclStateRank.exact]
    · simp [DeclRosterRank.empty]

def count (r : Context) (w : String) :=
  let b := block P r (DeclListen.header w)
  ((actors r).map fun a => (b a).1).sum

def get (r : Context) (w : String) (i : Nat) :=
  DeclChartCount.seek (block P r (DeclListen.header w)) (actors r) i

theorem exact (r : Context) (w : String) :
    count P r w = ((DeclRoster.all r w).filter (test P)).length := by
  rw [DeclRoster.all,List.filter_flatMap,List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun a _ => (block_eq P r w a).1)

-- connects: Panini.Whole.DeclRosterRank | Panini.Whole.DeclStateRank | at_index | Blocking individual transitions preserves the order of roster analyses satisfying every local role test.
theorem at_index (r : Context) (w : String) (i : Nat) :
    get P r w i = ((DeclRoster.all r w).filter (test P))[i]? := by
  rw [DeclRoster.all,List.filter_flatMap]
  exact DeclChartCount.seek_eq _ _ _ _ (fun a _ => (block_eq P r w a).1)
    (fun a _ => (block_eq P r w a).2)

theorem outside (r : Context) (w : String) (i : Nat) :
    get P r w i = none ↔ count P r w ≤ i := by
  rw [at_index,exact,List.getElem?_eq_none_iff]

theorem reaches (r : Context) (w : String) (z : Analysis) :
    (∃ i, get P r w i = some z) ↔ z ∈ DeclRoster.all r w ∧ test P z = true := by
  simp only [at_index,← List.mem_iff_getElem?,List.mem_filter]

/-- Removing the first controller moves the second analysis to rank
zero. Forbidding the agent role here removes both analyses. -/
example :
    let r := DeclRosterRank.shared
    let keep := fun (a i : Nat) (role : Role) => a == 1 && i == a && role == .agent
    count keep r "rāmotrapaśyati" = 1 ∧
    get keep r "rāmotrapaśyati" 0 = some (1,[(1,⟨"rām",.masc,.agent,.sg⟩)]) ∧
    get keep r "rāmotrapaśyati" 1 = none ∧
    count (fun _ _ role => role != .agent) r "rāmotrapaśyati" = 0 := by
  simp only [exact,at_index]
  decide +kernel

end Panini.Whole.DeclRosterFilter
