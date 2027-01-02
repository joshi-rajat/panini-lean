import Panini.Whole.DeclCycle

/-!
# Reconsidering one participant at a time

A visit reads the current roles of all bearers and changes just one
slot. A complete pass visits each participant at least once, possibly
with duplicates. The first pass settles who is an object. The second
pass settles every name, including the locations that depend on those
objects. Arbitrary later visits leave the answers unchanged.
-/

namespace Panini.Whole.DeclSettle
open Certified.CaseAssignment (Role)
open DeclGround (Facts)
open DeclFeedback (State advance)
open DeclCycle (safe finalRole)
open DeclOrders (Rank catalog)

abbrev Labels := Nat → Option Role

def objects (m : Labels) : State := fun i => m i == some .object

variable (x : Rank) (f : Facts) (a : Nat)

def answer := finalRole x f a (advance x f a (fun _ => false))

def visit (m : Labels) (j i : Nat) :=
  if i = j then finalRole x f a (objects m) i else m i

def pass (m : Labels) (js : List Nat) := js.foldl (visit x f a) m

def Covers (js : List Nat) := f.participants ⊆ js

def Ready (m : Labels) :=
  ∀ i ∈ f.participants, objects m i = advance x f a (fun _ => false) i

theorem first (h : safe x = true) (m : Labels) (js : List Nat) (i : Nat) :
    objects (pass x f a m js) i =
      if i ∈ js then advance x f a (fun _ => false) i else objects m i := by
  induction js generalizing m with
  | nil => simp [pass]
  | cons j js ih =>
    change objects (pass x f a (visit x f a m j) js) i = _
    simp only [ih,List.mem_cons]
    by_cases b : i ∈ js
    · simp [b]
    by_cases e : i = j
    · subst i
      simp only [b,if_false,true_or,if_true]
      change (visit x f a m j j == some Role.object) = _
      rw [visit,if_pos rfl]
      exact congrFun (DeclCycle.constant x h f a (objects m) (fun _ => false)) j
    · simp [objects,visit,e,b]

theorem ready (h : safe x = true) (m : Labels) {js : List Nat} (c : Covers f js) :
    Ready x f a (pass x f a m js) := by
  intro i k
  rw [first x f a h,if_pos (c k)]

theorem next (m : Labels) (k : Ready x f a m) :
    finalRole x f a (objects m) = answer x f a := by
  have e : f.participants.filter (objects m) =
      f.participants.filter (advance x f a (fun _ => false)) :=
    List.filter_congr (fun i b => k i b)
  funext i
  simp only [answer,finalRole,DeclFeedback.proposals,DeclFeedback.site,e]

theorem preserved (h : safe x = true) (m : Labels) (k : Ready x f a m) (js : List Nat) :
    Ready x f a (pass x f a m js) := by
  intro i b
  rw [first x f a h,k i b,ite_self]

theorem second (h : safe x = true) (m : Labels) (k : Ready x f a m)
    (js : List Nat) (i : Nat) (b : i ∈ js) : pass x f a m js i = answer x f a i := by
  induction js generalizing m with
  | nil => contradiction
  | cons j js ih =>
    change pass x f a (visit x f a m j) js i = _
    have r : Ready x f a (visit x f a m j) := preserved x f a h m k [j]
    by_cases w : i ∈ js
    · exact ih _ r w
    have eq := (List.mem_cons.mp b).resolve_right w
    subst i
    have untouched (y : Labels) (ls : List Nat) (v : j ∉ ls) :
        pass x f a y ls j = y j := by
      induction ls generalizing y with
      | nil => rfl
      | cons u us ind =>
        change pass x f a (visit x f a y u) us j = _
        rw [ind _ (fun z => v (List.mem_cons_of_mem u z)),visit,if_neg]
        exact fun e => v (List.mem_cons.mpr (.inl e))
    rw [untouched _ _ w,visit,if_pos rfl,next x f a m k]

theorem settles (h : safe x = true) (m : Labels) {u v : List Nat} (hu : Covers f u)
    (hv : Covers f v) (rest : List Nat) (i : Nat) (b : i ∈ f.participants) :
    pass x f a m (u ++ v ++ rest) i = answer x f a i := by
  rw [List.append_assoc]
  unfold pass
  rw [List.foldl_append]
  exact second x f a h _ (ready x f a h m hu) _ i (List.mem_append_left _ (hv b))

/-- Starting with no labels, the first reading of the location precedes
the selection of the desired object. It must be reconsidered. -/
theorem sharp :
    let g := DeclCycle.chain false
    let start : Labels := fun _ => none
    let order := [2,1,0]
    Covers g order ∧ pass catalog g 0 start order 2 = none ∧
      pass catalog g 0 start (order ++ order) 2 = some .locus := by
  refine ⟨?_,by decide +kernel⟩
  simp [Covers,DeclCycle.chain,List.subset_def]

theorem standard (m : Labels) {u v : List Nat} (hu : Covers f u)
    (hv : Covers f v) (rest : List Nat) (i : Nat) (b : i ∈ f.participants) (r : Role) :
    pass catalog f a m (u ++ v ++ rest) i = some r ↔
      DeclPriority.BeatsAll (DeclProfile.profile f a i) r := by
  rw [settles catalog f a (by decide) m hu hv rest i b,answer,DeclFeedback.retained,
    finalRole,DeclFeedback.original,DeclOrders.catalog_eq,
    ← DeclPriority.comparisons (DeclProfile.proper ..),
    DeclPriority.single_iff (DeclProfile.proper ..)]

-- connects: Panini.Whole.DeclCycle | Panini.Whole.DeclResolve | exact | The sequential updates select exactly the analyses accepted by the ranked reader after two complete passes in either order.
theorem exact (q : DeclRoster.Context) (w : String) (xs : List DeclLine.Item)
    (m : Labels) {u v : List Nat} (hu : Covers q.facts u) (hv : Covers q.facts v)
    (rest : List Nat) :
    (∃ i, DeclResolve.get q w i = some (a,xs)) ↔
      DeclRosterExact.Valid q a xs w ∧ ∀ z ∈ xs,
        pass catalog q.facts a m (u ++ v ++ rest) z.focus.id = some z.role := by
  rw [DeclResolve.exact,DeclResolve.Resolved]
  apply and_congr_right
  intro k
  have e := (DeclIntent.names ..).mpr k.1
  apply forall_congr'
  intro z
  apply forall_congr'
  intro b
  have g := DeclName.offered e b
  have p := DeclGround.participant ((DeclGround.exact ..).mp g)
  exact (standard q.facts a m hu hv rest z.focus.id p z.role).symm

end Panini.Whole.DeclSettle
