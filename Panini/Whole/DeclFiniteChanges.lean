import Panini.Whole.DeclRevisit

/-!
# Effective changes terminate without a prescribed schedule

In any nonempty sequence of updates, some touched participant has
no predecessor among the touched participants if support is acyclic.
No update can alter the role proposed for that participant. After
its first effective change it therefore cannot change again. Cutting
the trace there leaves two traces on smaller sets of participants.
-/

namespace Panini.Whole.DeclFiniteChanges
open DeclDependency (Acyclic Walk Edge)
open DeclGround (Facts)
open DeclOrders (Rank)
open DeclCycle (finalRole)
open DeclSettle (Labels objects visit pass)
open DeclChanges (Changes Normal)

variable (x : Rank) (f : Facts) (a : Nat)

theorem source (ac : Acyclic f) {is : List Nat} (ne : is ≠ []) (p : is ⊆ f.participants) :
    ∃ i ∈ is, ∀ j ∈ is, ¬Edge f j i := by
  apply Classical.byContradiction
  intro no
  have prev (i : Nat) (m : i ∈ is) : ∃ j ∈ is, Edge f j i := by
    apply Classical.byContradiction
    intro none
    exact no ⟨i,m,fun j k e => none ⟨j,k,e⟩⟩
  have path (n i : Nat) (m : i ∈ is) : ∃ js, Walk f (i :: js) ∧ js.length = n := by
    induction n generalizing i with
    | zero => exact ⟨[],p m,rfl⟩
    | succ n ih =>
      obtain ⟨j,k,e⟩ := prev i m
      obtain ⟨js,w,l⟩ := ih j k
      exact ⟨j :: js,⟨p m,e,w⟩,by rw [List.length_cons,l]⟩
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨js,w,l⟩ := path f.participants.length i m
  have b := DeclDependency.bounded f ac _ w
  rw [List.length_cons,l] at b
  omega

theorem scale {m : Labels} {js : List Nat} (h : Changes x f a m js) :
    js ⊆ f.participants := by
  induction js generalizing m with
  | nil => exact List.nil_subset _
  | cons j js ih =>
    rw [Changes] at h
    exact List.cons_subset.mpr ⟨h.1.1,ih h.2⟩

theorem cut (m : Labels) (us vs : List Nat) :
    Changes x f a m (us ++ vs) ↔
      Changes x f a m us ∧ Changes x f a (pass x f a m us) vs := by
  induction us generalizing m with
  | nil => simp [Changes,pass]
  | cons i is ih =>
    rw [List.cons_append,Changes,Changes,ih,and_assoc]
    rfl

theorem stays (m : Labels) (i j : Nat) (h : ¬Edge f j i) :
    finalRole x f a (objects (visit x f a m j)) i = finalRole x f a (objects m) i := by
  apply DeclDependency.local_role
  intro k e
  have d : k ≠ j := fun eq => h (eq ▸ e)
  rw [objects,objects,visit,if_neg d]

theorem excludes (m : Labels) (i : Nat) (js : List Nat)
    (h : Changes x f a m js) (ready : m i = finalRole x f a (objects m) i)
    (free : ∀ j ∈ js, ¬Edge f j i) : i ∉ js := by
  induction js generalizing m with
  | nil => simp
  | cons j js ih =>
    rw [Changes] at h
    have d : i ≠ j := by
      rintro rfl
      exact h.1.2 ready
    apply List.not_mem_cons_of_ne_of_not_mem d
    apply ih _ h.2 _ (fun k u => free k (List.mem_cons_of_mem j u))
    rw [stays x f a m i j (free j List.mem_cons_self),visit,if_neg d,ready]

theorem bound (ac : Acyclic f) (n : Nat) {support js : List Nat}
    (m : Labels) (h : Changes x f a m js) (p : js ⊆ support)
    (size : support.length ≤ n) : js.length < 2^n := by
  induction n generalizing js support m with
  | zero =>
    have e : support = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)
    subst support
    cases js with
    | nil => decide
    | cons i is => exact False.elim (List.not_mem_nil (p List.mem_cons_self))
  | succ n ih =>
    by_cases empty : js = []
    · subst js
      exact Nat.pow_pos (by decide)
    obtain ⟨i,u,no⟩ := source f ac empty (scale x f a h)
    have s : (support.erase i).length ≤ n := by
      rw [List.length_erase_of_mem (p u)]
      omega
    obtain ⟨ys,zs,rfl,before⟩ := List.eq_append_cons_of_mem u
    obtain ⟨left,right⟩ := (cut x f a m ys (i :: zs)).mp h
    rw [Changes] at right
    have after : i ∉ zs := by
      apply excludes x f a _ i zs right.2 _ (fun j v =>
        no j (List.mem_append_right _ (List.mem_cons_of_mem _ v)))
      rw [stays x f a _ i i (no i u),visit,if_pos rfl]
    have l := ih m left (support := support.erase i) (fun j k =>
      (List.mem_erase_of_ne (show j ≠ i from fun e => before (e ▸ k))).mpr
        (p (List.mem_append_left _ k))) s
    have r := ih _ right.2 (support := support.erase i) (fun j k =>
      (List.mem_erase_of_ne (show j ≠ i from fun e => after (e ▸ k))).mpr
        (p (List.mem_append_right _ (List.mem_cons_of_mem _ k)))) s
    rw [List.length_append,List.length_cons,Nat.pow_succ]
    omega

open DeclChanges (trace choose)

theorem progress (fuel : Nat) (m : Labels) :
    let js := trace x f a fuel m
    Changes x f a m js ∧ (Normal x f a (pass x f a m js) ∨ js.length = fuel) := by
  induction fuel generalizing m with
  | zero => exact ⟨trivial,Or.inr rfl⟩
  | succ n ih =>
    rw [trace]
    cases h : choose x f a m with
    | none => exact ⟨trivial,Or.inl ((DeclChanges.done ..).mp h)⟩
    | some j =>
      obtain ⟨k,z⟩ := ih (visit x f a m j)
      exact ⟨⟨DeclChanges.enabled x f a h,k⟩,z.imp_right (congrArg Nat.succ)⟩

theorem finishes (ac : Acyclic f) (m : Labels) :
    let js := trace x f a (2^f.participants.length) m
    Changes x f a m js ∧ Normal x f a (pass x f a m js) := by
  obtain ⟨k,h⟩ := progress x f a (2^f.participants.length) m
  exact ⟨k,h.resolve_right (Nat.ne_of_lt (bound x f a ac _ m k
    (scale x f a k) (Nat.le_refl _)))⟩

theorem stationary (m : Labels) (h : Normal x f a m) (js : List Nat)
    (sub : js ⊆ f.participants) : pass x f a m js = m := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨b,k⟩ := List.cons_subset.mp sub
    have fixed : visit x f a m j = m := by
      funext i
      rw [visit]
      split
      · subst i
        exact (Classical.byContradiction (fun d => h j ⟨b,d⟩) :
          m j = finalRole x f a (objects m) j).symm
      · rfl
    change pass x f a (visit x f a m j) js = _
    rw [fixed,ih k]

-- connects: Panini.Whole.DeclRevisit | Panini.Whole.DeclChanges | exact | A terminal assignment can be compared with the simultaneous equations by replaying complete passes that do not change it.
theorem exact (r : DeclRoster.Context) (w : String) (xs : List DeclLine.Item)
    (k : Nat) (ac : Acyclic r.facts) (m : Labels) (h : Normal x r.facts a m) :
    (a,xs) ∈ DeclJoint.read x k r w ↔
      DeclRosterExact.Valid r a xs w ∧ ∀ z ∈ xs, m z.focus.id = some z.role := by
  let ps := r.facts.participants
  let rs := List.replicate ps.length ps
  have each (js : List Nat) (b : js ∈ rs) : js = ps := (List.mem_replicate.mp b).2
  have cover : ∀ js ∈ rs, DeclSettle.Covers r.facts js := by
    intro js b
    rw [each js b]
    exact List.Subset.refl _
  have many : ps.length ≤ rs.length := by simp [rs]
  have sub : rs.flatten ⊆ ps := by
    intro i b
    obtain ⟨js,j,t⟩ := List.mem_flatten.mp b
    rwa [each js j] at t
  rw [DeclRevisit.exact x a r w xs k ac m rs cover many [],List.append_nil,
    stationary x r.facts a m h _ sub]

end Panini.Whole.DeclFiniteChanges
