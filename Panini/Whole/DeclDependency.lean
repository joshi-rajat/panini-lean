import Panini.Whole.DeclEquilibria

/-!
# Where can a disagreement between object assignments come from?

Record paths backwards along possible support dependencies. An edge
from a principal cannot cause a disagreement, since the principal
already offers support independently of the object label. Walks of
positive length here count vertices, including repeated vertices.
-/

namespace Panini.Whole.DeclDependency
open DeclGround (Facts Principal)
open DeclFeedback (State site advance)
open DeclEquilibria (bounds step)
open DeclOrders (Rank)

def Edge (f : Facts) (j i : Nat) :=
  j ∈ f.participants ∧ ¬Principal f j ∧ (j,i) ∈ f.locations

def Walk (f : Facts) : List Nat → Prop
  | [] => True
  | [i] => i ∈ f.participants
  | i :: j :: js => i ∈ f.participants ∧ Edge f j i ∧ Walk f (j :: js)

def Acyclic (f : Facts) := ∀ js, Walk f js → js.Nodup

variable (x : Rank) (f : Facts) (a : Nat)

theorem within (js : List Nat) (w : Walk f js) : js ⊆ f.participants := by
  induction js with
  | nil => exact List.nil_subset _
  | cons i is ih =>
    cases is with
    | nil => exact List.cons_subset.mpr ⟨w,List.nil_subset _⟩
    | cons j js =>
      rw [Walk] at w
      exact List.cons_subset.mpr ⟨w.1,ih w.2.2⟩

theorem bounded (ac : Acyclic f) (js : List Nat) (w : Walk f js) :
    js.length ≤ f.participants.length :=
  Capacity.bound_by_cover (ac js w) _ (within f js w)

theorem carry {s t : State} {i : Nat} (e : ∀ j, Edge f j i → s j = t j) :
    site f a s i = true → site f a t i = true := by
  rw [DeclFeedback.site_iff,DeclFeedback.site_iff]
  rintro ⟨b,m,c,j,h,k⟩
  refine ⟨b,m,c,j,?_,k⟩
  rcases h with h|⟨p,d⟩
  · exact Or.inl h
  by_cases g : Principal f j
  · exact Or.inl g
  · exact Or.inr ⟨p,(e j ⟨p,g,k⟩).symm.trans d⟩

theorem local_role {s t : State} {i : Nat} (e : ∀ j, Edge f j i → s j = t j) :
    DeclCycle.finalRole x f a s i = DeclCycle.finalRole x f a t i :=
  DeclChanges.agree x f a s t i (Bool.eq_iff_iff.mpr
    ⟨carry f a e,carry f a (fun j m => (e j m).symm)⟩)

theorem cause {s t : State} {i : Nat} (k : advance x f a s i ≠ advance x f a t i) :
    ∃ j, Edge f j i ∧ s j ≠ t j := by
  apply Classical.byContradiction
  intro no
  have e : ∀ j, Edge f j i → s j = t j := by
    intro j h
    exact Classical.byContradiction (fun ne => no ⟨j,h,ne⟩)
  exact k (congrArg (fun r => r == some Certified.CaseAssignment.Role.object)
    (local_role x f a e))

def gap (n i : Nat) :=
  (bounds x f a n).1.contains i ≠ (bounds x f a n).2.contains i

theorem chain (n i : Nat) (m : i ∈ f.participants) (h : gap x f a n i) :
    ∃ js, Walk f (i :: js) ∧ js.length = n := by
  induction n generalizing i with
  | zero => exact ⟨[],m,rfl⟩
  | succ n ih =>
    have d : advance x f a (bounds x f a n).2.contains i ≠
        advance x f a (bounds x f a n).1.contains i := by
      intro eq
      apply h
      apply Bool.eq_iff_iff.mpr
      simp only [bounds,step,DeclEquilibria.mask,List.contains_iff_mem,List.mem_filter,eq]
    obtain ⟨j,e,k⟩ := cause x f a d
    obtain ⟨js,v,len⟩ := ih j e.1 (Ne.symm k)
    exact ⟨j :: js,⟨m,e,v⟩,by rw [List.length_cons,len]⟩

theorem closes (ac : Acyclic f) {n : Nat} (l : f.participants.length ≤ n)
    (i : Nat) (m : i ∈ f.participants) : ¬gap x f a n i := by
  intro h
  obtain ⟨js,w,e⟩ := chain x f a n i m h
  have r := bounded f ac _ w
  rw [List.length_cons,e] at r
  omega

theorem shrinks (n : Nat) :
    (bounds x f a n).1 ⊆ (bounds x f a (n+1)).1 ∧
    (bounds x f a (n+1)).2 ⊆ (bounds x f a n).2 := by
  induction n with
  | zero => exact ⟨List.nil_subset _,fun _ m => (List.mem_filter.mp m).1⟩
  | succ n ih =>
    exact ⟨DeclEquilibria.anti x f a ih.2,DeclEquilibria.anti x f a ih.1⟩

def canonical (ys : List Nat) := f.participants.filter ys.contains = ys

theorem shape (n : Nat) : canonical f (bounds x f a n).1 ∧ canonical f (bounds x f a n).2 := by
  cases n with
  | zero =>
    constructor
    · simp [canonical,bounds]
    · exact List.filter_eq_self.mpr fun _ m => List.contains_iff_mem.mpr m
  | succ n => exact ⟨DeclEquilibria.restore f _,DeclEquilibria.restore f _⟩

theorem equal {ys zs : List Nat} (u : canonical f ys) (v : canonical f zs)
    (e : ∀ i ∈ f.participants, ys.contains i = zs.contains i) : ys = zs :=
  u.symm.trans ((List.filter_congr e).trans v)

theorem meet (ac : Acyclic f) {n : Nat} (l : f.participants.length ≤ n) :
    (bounds x f a n).1 = (bounds x f a n).2 :=
  equal f (shape x f a n).1 (shape x f a n).2 fun i m =>
    Classical.byContradiction (closes x f a ac l i m)

theorem settled {n : Nat} (e : (bounds x f a n).1 = (bounds x f a n).2) :
    step x f a (bounds x f a n).1 = (bounds x f a n).1 := by
  obtain ⟨p,r⟩ := shrinks x f a n
  change (bounds x f a n).1 ⊆ step x f a (bounds x f a n).2 at p
  change step x f a (bounds x f a n).1 ⊆ (bounds x f a n).2 at r
  rw [← e] at p r
  apply equal f (DeclEquilibria.restore ..) (shape x f a n).1
  intro i _
  rw [Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem]
  exact ⟨fun h => r h,fun h => p h⟩

theorem once (is ys : List Nat) :
    DeclEquilibria.choices ys ys is = [is.filter ys.contains] := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases m : i ∈ ys <;>
      simp [DeclEquilibria.choices,ih,m,List.filter_cons,List.contains_iff_mem]

/-- On acyclic data the remaining enumeration is a singleton,
and the candidate actually satisfies the simultaneous equations. -/
theorem single (ac : Acyclic f) {n : Nat} (l : f.participants.length ≤ n) :
    DeclEquilibria.solve x f a n = [(bounds x f a n).1] := by
  have e := meet x f a ac l
  have c := (shape x f a n).1
  unfold canonical at c
  simp only [DeclEquilibria.solve,← e,once,c,List.filter_cons,settled x f a e,
    beq_self_eq_true,if_true,List.filter_nil]
  rfl

end Panini.Whole.DeclDependency
