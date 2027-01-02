import Panini.Whole.VowelChain
import Panini.Whole.DistinctForests
import Panini.Whole.IkChainCount

/-!
# Sharp count of complete ordinary vowel histories

Count histories in VowelChain, including the choice of boundary and the
whole state after each step. Several histories can give the same final
pronunciation. The closed form counts up to two alternatives at each
remaining boundary. Whether this bound is attained depends on the
contacts exposed after *every* legal prefix.

For sharpness take blocks of the form i … u. In the ordinary table of
VowelReader each u + i contact gives vi or u i. The two outer vowels
of the resulting block survive either choice. The interiors are never
rescanned. These are formal blocks in the untagged scheduling experiment.
-/

namespace Panini.Whole.VowelBound
open Batch.B126 (Form)
open Integration VowelChain
open Line (factorial)

private theorem table_distinct (x z : Initial.Vowel) :
    (VowelReader.table (x,z)).Nodup := by
  cases x <;> cases z <;> decide

theorem edge_distinct (l r : Form) : (edge l r).Nodup := by
  unfold edge
  split
  · refine List.pairwise_map.mpr ((table_distinct ..).imp ?_)
    intro a b h e
    exact h (List.append_cancel_left (List.append_cancel_right e))
  · exact List.nodup_nil

theorem moves_distinct (s : State) : (moves s).Nodup := by
  induction s with
  | nil => simp [moves]
  | cons l s ih =>
    cases s with
    | nil => simp [moves]
    | cons r q =>
      rw [moves]
      refine List.pairwise_append.mpr ⟨?_,?_,?_⟩
      · refine List.pairwise_map.mpr ((edge_distinct l r).imp ?_)
        intro a b ne e
        exact ne (List.cons.inj (Prod.mk.inj e).2).1
      · refine List.pairwise_map.mpr (ih.imp ?_)
        intro a b ne e
        obtain ⟨p,q⟩ := Prod.mk.inj e
        exact ne (Prod.ext (Nat.succ.inj p) (List.cons.inj q).2)
      · intro a p b q
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp p
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp q
        simp

-- connects: Panini.Whole.DistinctForests | Panini.Whole.VowelChain | distinct | Distinct boundary labels and distinct inserted spans exclude repeated complete runs.
theorem distinct (s : State) : (run s).Nodup :=
  distinct_runs system moves_distinct s

private theorem endpoint {s t u : State} {h : History}
    (x : rules.Complete s h t) (y : rules.Complete s h u) : t = u := by
  induction x generalizing u with
  | done => cases y; rfl
  | cons _ _ ih => cases y with | cons _ k => exact ih k

theorem histories (s : State) : ((run s).map Prod.fst).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ (distinct s)
  rintro ⟨h,t⟩ ⟨k,u⟩ p q ne e
  change h = k at e
  subst k
  exact ne (Prod.ext rfl (endpoint ((VowelChain.exact ..).mp p) ((VowelChain.exact ..).mp q)))

theorem edge_bound (l r : Form) : (edge l r).length ≤ 2 := by
  unfold edge
  split
  · rw [List.length_map,VowelReader.table]
    dsimp only
    split <;> simp
  · decide

theorem branching (s : State) : (moves s).length ≤ 2 * (s.length - 1) := by
  induction s with
  | nil => simp [moves]
  | cons l s ih =>
    cases s with
    | nil => simp [moves]
    | cons r q =>
      rw [moves,List.length_append,List.length_map,List.length_map]
      have := edge_bound l r
      simp only [List.length_cons] at ih ⊢
      omega

/-- Budget for k remaining divisions, including the empty schedule at zero. -/
def budget (k : Nat) := 2 ^ k * factorial k

private theorem next_budget (k : Nat) :
    budget (k + 1) = 2 * (k + 1) * budget k := by
  rw [budget,Nat.pow_succ,factorial,budget]
  ac_rfl

private theorem positive (k : Nat) : 1 ≤ budget k :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (IkChain.positive k)

private theorem expand {s : State} (e : moves s ≠ []) :
    run s = (moves s).flatMap fun m =>
      (run m.2).map fun p => (m :: p.1,p.2) := by
  change system.next s ≠ [] at e
  rw [run,Engine.runs_eq,if_neg (mt List.isEmpty_iff.mp e)]
  rfl

private theorem halted {s : State} (e : moves s = []) : (run s).length = 1 := by
  change system.next s = [] at e
  rw [run,Engine.runs_eq,if_pos (List.isEmpty_iff.mpr e)]
  rfl

-- connects: Panini.Whole.VowelChain | Panini.Whole.IkChainCount | upper | The two alternatives per contact and loss of one division per step bound all complete histories.
theorem upper (s : State) : (run s).length ≤ 2 ^ (s.length - 1) * factorial (s.length - 1) := by
  change (run s).length ≤ budget (s.length - 1)
  induction s using (measure (fun s : State => s.length)).wf.induction with
  | h s ih =>
    by_cases e : moves s = []
    · rw [halted e]
      exact positive _
    have k := List.length_pos_iff.mpr e
    have b := branching s
    rw [expand e,show s.length - 1 = s.length - 2 + 1 by omega,next_budget]
    apply Nat.le_trans (IkChain.total_le _ _ (budget (s.length - 2)) ?_)
    · exact Nat.mul_le_mul_right _ (by omega)
    rintro ⟨i,t⟩ m
    obtain ⟨a,_⟩ := removes_one ((moves_iff ..).mp m)
    rw [List.length_map,← show t.length - 1 = s.length - 2 by omega]
    exact ih t (show t.length < s.length by omega)

/-- Two distinct licensed replacements at the exposed contact. -/
def Two (l r : Form) := ∃ v w, License l r v ∧ License l r w ∧ v ≠ w

theorem two_iff (l r : Form) : Two l r ↔ (edge l r).length = 2 := by
  have b := edge_bound l r
  have d := edge_distinct l r
  simp only [Two,← edge_iff]
  cases e : edge l r with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [e] at b d
      simp only [List.length_cons] at b
      have : ys = [] := List.length_eq_zero_iff.mp (by omega)
      subst ys
      have ne : x ≠ y := by simpa using d
      exact iff_of_true ⟨x,y,by simp,by simp,ne⟩ rfl

def Paired : State → Prop
  | [] | [_] => True
  | l :: r :: q => Two l r ∧ Paired (r :: q)

theorem paired_iff (s : State) :
    Paired s ↔ (moves s).length = 2 * (s.length - 1) := by
  induction s with
  | nil => simp [moves,Paired]
  | cons l s ih =>
    cases s with
    | nil => simp [moves,Paired]
    | cons r q =>
      rw [Paired,two_iff,ih,moves,List.length_append,List.length_map,List.length_map]
      have := edge_bound l r
      have k := branching (r :: q)
      simp only [List.length_cons] at k ⊢
      omega

/-- Test every division at every state reachable by a legal prefix,
including the empty prefix. -/
def Full (s : State) := ∀ h t, rules.Prefix s h t → Paired t

private theorem full_step (s : State) : Full s ↔
    (moves s).length = 2 * (s.length - 1) ∧ ∀ e ∈ moves s, Full e.2 := by
  rw [← paired_iff]
  constructor
  · intro f
    refine ⟨f _ _ .nil,?_⟩
    rintro ⟨i,t⟩ h k u d
    exact f _ _ (.cons ((moves_iff s i t).mp h) d)
  · rintro ⟨p,f⟩ h t d
    cases d with
    | nil => exact p
    | @cons _ i u _ _ e k => exact f (i,u) ((moves_iff ..).mpr e) _ _ k

private theorem all_equal {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ k)
    (e : (xs.flatMap f).length = xs.length * k) : ∀ x ∈ xs, (f x).length = k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x List.mem_cons_self
    have b : ∀ y ∈ xs, (f y).length ≤ k := fun y p => h y (List.mem_cons_of_mem _ p)
    have c := IkChain.total_le xs f k b
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul] at e
    intro y p
    rcases List.mem_cons.mp p with rfl|m
    · omega
    · exact ih b (by omega) y m

private theorem budget_one (k : Nat) : budget k = 1 ↔ k = 0 := by
  cases k with
  | zero => decide
  | succ k => rw [next_budget,Nat.mul_assoc]; omega

-- connects: Panini.Whole.VowelChain | Panini.Whole.LineFactorial | maximal_iff | Equality holds exactly when every remaining boundary admits two distinct licensed replacements after every legal prefix.
theorem maximal_iff (s : State) :
    (run s).length = budget (s.length - 1) ↔ Full s := by
  induction s using (measure (fun s : State => s.length)).wf.induction with
  | h s ih =>
    rw [full_step]
    by_cases e : moves s = []
    · rw [halted e,eq_comm,budget_one,e]
      simp
      omega
    have k := List.length_pos_iff.mpr e
    have b := branching s
    let f (m : Nat × State) := (run m.2).map fun p => (m :: p.1,p.2)
    have le : ∀ m ∈ moves s, (f m).length ≤ budget (s.length - 2) := by
      rintro ⟨i,t⟩ h
      have a := removes_one ((moves_iff ..).mp h)
      rw [show s.length - 2 = t.length - 1 by omega]
      unfold f
      rw [List.length_map]
      exact upper t
    have eq : ∀ m ∈ moves s, (f m).length = budget (s.length - 2) ↔ Full m.2 := by
      rintro ⟨i,t⟩ h
      have a := removes_one ((moves_iff ..).mp h)
      rw [show s.length - 2 = t.length - 1 by omega]
      unfold f
      rw [List.length_map]
      exact ih t (show t.length < s.length by omega)
    have step : budget (s.length - 1) = 2 * (s.length - 1) * budget (s.length - 2) := by
      rw [show s.length - 1 = s.length - 2 + 1 by omega,next_budget]
    rw [expand e,step]
    constructor
    · intro sat
      have n : (moves s).length = 2 * (s.length - 1) := by
        refine Nat.le_antisymm b (Nat.le_of_mul_le_mul_right ?_ (positive (s.length - 2)))
        rw [← sat]
        exact IkChain.total_le _ f _ le
      refine ⟨n,fun m p => (eq m p).mp (all_equal _ f _ le ?_ m p)⟩
      rw [n]
      exact sat
    · rintro ⟨n,h⟩
      rw [← n]
      exact Line.total_length _ f _ (fun m p => (eq m p).mpr (h m p))

def block (xs : Form) : Form := (.p .i :: xs) ++ [.p .u]

theorem crossing (xs ys : Form) : edge (block xs) (block ys) =
    [block (xs ++ [.p .v,.p .i] ++ ys),block (xs ++ [.p .u,.p .i] ++ ys)] := by
  have last : (block xs).getLast?.bind IkChain.vowel? = some .u := by
    apply (expose ..).mpr
    rw [block,List.getLast?_append]
    rfl
  have first : (block ys).head?.bind IkChain.vowel? = some .i := rfl
  have front : (block xs).dropLast = .p .i :: xs := by
    rw [block,List.dropLast_append_cons]
    simp
  have back : (block ys).tail = ys ++ [.p .u] := rfl
  rw [edge,last,first]
  have spans : VowelReader.table (.u,.i) = [[.p .v,.p .i],[.p .u,.p .i]] := by decide
  simp only [front,back,spans,List.map_cons,List.map_nil]
  simp [block]

def Bordered (s : State) := ∀ v ∈ s, ∃ xs, v = block xs

theorem paired {s : State} (h : Bordered s) : Paired s := by
  induction s with
  | nil => trivial
  | cons l s ih =>
    cases s with
    | nil => trivial
    | cons r q =>
      obtain ⟨xs,rfl⟩ := h l (by simp)
      obtain ⟨ys,rfl⟩ := h r (by simp)
      rw [Paired,two_iff,crossing]
      exact ⟨rfl,ih (fun v m => h v (List.mem_cons_of_mem _ m))⟩

theorem closed {s t : State} {i : Nat} (h : Bordered s) (e : Step s i t) : Bordered t := by
  obtain ⟨p,l,r,q,v,rfl,rfl,rfl,hv⟩ := e
  obtain ⟨xs,rfl⟩ := h l (by simp)
  obtain ⟨ys,rfl⟩ := h r (by simp)
  rw [← edge_iff,crossing] at hv
  intro w m
  simp only [List.mem_append,List.mem_cons] at m
  rcases m with k|rfl|k
  · exact h w (by simp [k])
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with e|e <;> exact ⟨_,e⟩
  · exact h w (by simp [k])

theorem maximal (s : State) (h : Bordered s) :
    (run s).length = 2 ^ (s.length - 1) * factorial (s.length - 1) := by
  apply (maximal_iff s).mpr
  intro _ _ p
  induction p with
  | nil => exact paired h
  | cons e _ ih => exact ih (closed h e)

/-- Repeating the block iṣu realizes the bound at every size,
including zero or one block. -/
theorem sharp (n : Nat) :
    (run (List.replicate n (block [.p .«ṣ»]))).length = 2 ^ (n - 1) * factorial (n - 1) := by
  rw [maximal,List.length_replicate]
  intro v h
  exact ⟨_,(List.mem_replicate.mp h).2⟩

/-- Both initial contacts of ṛ | ṛ | ṛ offer two results. Contracting
the last two exposes ṛ | ṝ, with just one result, so we get seven
complete histories where three copies of iṣu have eight. -/
theorem short_liquids :
    let r : Form := [.p .«ṛ»]
    (moves [r,r,r]).length = 4 ∧ edge r [.rr] = [[.rr]] ∧
    (run [r,r,r]).length = 7 ∧ budget 2 = 8 := by
  decide

end Panini.Whole.VowelBound
