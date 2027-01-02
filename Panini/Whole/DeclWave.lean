import Panini.Whole.DeclFiniteChanges
import Panini.Whole.DeclCoupled

/-!
# No fixed number of complete passes works for all acyclic inputs

An actor controls n people. Each has a desired-object proposal.
Person i supports person i+1 as a location exactly when i wins as
an object. Put location first, start blank, and visit in descending
order. Information travels one edge per pass.
-/

namespace Panini.Whole.DeclWave
open DeclDependency (Acyclic Edge Walk)
open DeclGround (Facts Principal)
open DeclCoupled (high)
open DeclCycle (finalRole)
open DeclFeedback (State site advance)
open DeclSettle (Labels objects visit pass)

def line (n : Nat) : Facts where
  participants := List.range (n+1)
  controls := (List.range n).map fun i => (0,i+1)
  locations := (List.range (n-1)).map fun i => (i+1,i+2)
  goals := fun _ _ => 1

variable (n : Nat)

theorem actor : Principal (line n) 0 := by
  simp [Principal,line,List.mem_map]

theorem link {i j : Nat} (h : (j,i) ∈ (line n).locations) :
    0 < j ∧ j+1 = i := by
  obtain ⟨k,_,e⟩ := List.mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨Nat.succ_pos _,rfl⟩

theorem earlier (js : List Nat) (i : Nat) (w : Walk (line n) (i :: js)) :
    (∀ j ∈ js, j < i) ∧ (i :: js).Nodup := by
  induction js generalizing i with
  | nil => simp
  | cons j js ih =>
    rw [Walk] at w
    have lt : j < i := by have e := (link n w.2.1.2.2).2; omega
    obtain ⟨l,d⟩ := ih j w.2.2
    have small (k : Nat) (m : k ∈ j :: js) : k < i := by
      rcases List.mem_cons.mp m with rfl|u
      · exact lt
      · exact Nat.lt_trans (l k u) lt
    exact ⟨small,List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (small i h),d⟩⟩

theorem acyclic : Acyclic (line n) := by
  rintro (_|⟨i,js⟩) h
  · exact List.Pairwise.nil
  · exact (earlier n js i h).2

theorem dependency (s : State) (i : Nat) (m : i < n) :
    site (line n) 0 s (i+1) = true ↔ 0 < i ∧ s i = true := by
  rw [DeclFeedback.site_iff]
  constructor
  · rintro ⟨_,_,_,j,k,e⟩
    obtain ⟨p,l⟩ := link n e
    obtain rfl := Nat.succ.inj l
    refine ⟨p,?_⟩
    rcases k with h|v
    · exact False.elim (h.2 0 (List.mem_map.mpr
        ⟨j-1,List.mem_range.mpr (by omega),Prod.ext rfl (by simp; omega)⟩))
    · exact v.2
  · rintro ⟨p,k⟩
    exact ⟨actor n,List.mem_range.mpr (by omega),by omega,i,
      Or.inr ⟨List.mem_range.mpr (by omega),k⟩,List.mem_map.mpr
        ⟨i-1,List.mem_range.mpr (by omega),by simp only [Prod.mk.injEq]; omega⟩⟩

theorem object (s : State) (i : Nat) (m : i < n) :
    advance high (line n) 0 s (i+1) = !(site (line n) 0 s (i+1)) := by
  have win : ∀ p ∈ DeclPriority.profiles, p.desired = true →
      (DeclOrders.winner high p == some Certified.CaseAssignment.Role.object) = !p.locus := by
    decide +kernel
  apply win _ ((DeclPriority.mem _).mpr (DeclFeedback.proper ..))
  change (DeclProfile.profile (line n) 0 (i+1)).desired = true
  rw [DeclProfile.desired_iff]
  exact ⟨actor n,List.mem_range.mpr (by omega),by omega,Nat.succ_pos 0,fun _ _ => Nat.le_refl _⟩

def order (k : Nat) := (List.range k).reverse

theorem covers : DeclSettle.Covers (line n) (order (n+1)) := by
  intro j h
  exact List.mem_reverse.mpr h

theorem sweep (k : Nat) (m : Labels) (i : Nat) (b : i < k) :
    pass high (line n) 0 m (order k) i = finalRole high (line n) 0 (objects m) i := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    rw [show order (k+1) = k :: order k by simp [order,List.range_succ]]
    change pass high (line n) 0 (visit high (line n) 0 m k) (order k) i = _
    by_cases e : i = k
    · subst i
      rw [DeclRevisit.untouched high (line n) 0 _ _ (by simp [order]),visit,if_pos rfl]
    · rw [ih _ (by omega)]
      apply DeclDependency.local_role
      intro j u
      have dj := (link n u.2.2).2
      rw [objects,objects,visit,if_neg (by omega)]

def afterPass : Nat → Labels
  | 0 => DeclChanges.blank
  | k+1 => pass high (line n) 0 (afterPass k) (order (n+1))

def flip : Nat → Bool
  | 0 => false
  | n+1 => !flip n

theorem bit (k i : Nat) (h : i < n) :
    objects (afterPass n k) (i+1) = flip (min k (i+1)) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [objects,afterPass,sweep n _ _ _ (by omega)]
    change advance high (line n) 0 (objects (afterPass n k)) (i+1) = _
    rw [object n _ i h,show min (k+1) (i+1) = min k i + 1 by omega,flip]
    apply congrArg Bool.not
    apply Bool.eq_iff_iff.mpr
    rw [dependency n _ i h]
    cases i with
    | zero => simp [flip]
    | succ j => rw [ih j (by omega)]; simp

theorem after (k : Nat) :
    afterPass n k = pass high (line n) 0 DeclChanges.blank
      (List.replicate k (order (n+1))).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have rep : List.replicate (k+1) (order (n+1)) =
        List.replicate k (order (n+1)) ++ [order (n+1)] := by
      clear ih
      induction k with
      | zero => rfl
      | succ k recHyp =>
        rw [List.replicate_succ]
        exact congrArg (order (n+1) :: ·) recHyp
    rw [afterPass,ih,rep,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
    simp only [pass,List.foldl_append]

-- connects: Panini.Whole.DeclRevisit | Panini.Whole.DeclCoupled | unbounded | Reverse visits at location priority transmit one dependency per pass, even without a cycle.
theorem unbounded (k : Nat) (h : k < n) :
    Acyclic (line n) ∧ DeclSettle.Covers (line n) (order (n+1)) ∧
      ¬DeclChanges.Normal high (line n) 0 (afterPass n k) := by
  refine ⟨acyclic n,covers n,?_⟩
  intro normal
  have sub : order (n+1) ⊆ (line n).participants :=
    fun _ m => List.mem_reverse.mp m
  have eq : afterPass n (k+1) = afterPass n k :=
    DeclFiniteChanges.stationary high (line n) 0 _ normal _ sub
  have diff := bit n (k+1) k h
  rw [eq,bit n k k h,Nat.min_self,Nat.min_eq_left (by omega),flip] at diff
  cases e : flip k <;> simp [e] at diff

/-- With at least one controlled person, exactly n complete reverse
passes are necessary and sufficient, counting the actor separately. -/
theorem sharp (pos : 0 < n) (k : Nat) :
    DeclChanges.Normal high (line n) 0 (afterPass n k) ↔ n ≤ k := by
  constructor
  · intro h
    exact Nat.le_of_not_lt fun lt => (unbounded n k lt).2.2 h
  · intro h
    cases k with
    | zero => omega
    | succ k =>
      rintro i ⟨m,ne⟩
      have p : i < n+1 := List.mem_range.mp m
      apply ne
      rw [afterPass,sweep n _ _ _ p]
      apply DeclDependency.local_role
      intro j u
      obtain ⟨l,e⟩ := link n u.2.2
      cases j with
      | zero => omega
      | succ j =>
        change objects (afterPass n k) (j+1) = objects (afterPass n (k+1)) (j+1)
        rw [bit n k j (by omega),bit n (k+1) j (by omega),
          Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]

end Panini.Whole.DeclWave
