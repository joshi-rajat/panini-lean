import Panini.Whole.VowelChain

/-!
# A shift/reduce search for the vowel-chain language

Use the untagged ordinary contacts of VowelChain and the local
readings of VowelReader. Each contraction substitutes one whole
block. This includes a licensed hiatus inside the new block. No
contact inside that block is reconsidered. Empty blocks are leaves
and remain separators.

A stack holds the resolved blocks of a prefix, rightmost first.
Shifting another input block is possible even with a live contact on
the stack. Reducing the top pair uses its current exposed phones.
This gives both associations of overlapping contacts and all the
licensed spellings at each node. For disjoint subtrees we can always
complete the left one first. The output language forgets schedules,
but retains the divisions between surviving blocks.

The proof below recovers the contiguous input spans from arbitrary
histories without assuming that independent moves occurred together.
There may still be exponentially many distinct trees. The comparison
is of possible terminal block lists, with no schedule multiplicities.
-/

namespace Panini.Whole.VowelOrders
open Batch.B126 (Form)
open VowelChain

/-! ## How an arbitrarily interleaved history groups its input -/

inductive Tree : State → Form → Prop where
  | leaf (a : Form) : Tree [a] a
  | join {x y : State} {a b v : Form} :
      Tree x a → Tree y b → License a b v → Tree (x ++ y) v

inductive Forest : State → State → Prop where
  | nil : Forest [] []
  | cons {x y z : State} {a : Form} :
      Tree x a → Forest y z → Forest (x ++ y) (a :: z)

theorem leaves (x : State) : Forest x x := by
  induction x with
  | nil => exact .nil
  | cons a x ih => exact .cons (.leaf a) ih

/-- A current adjacent pair always comes from two contiguous trees.
The witness for the contact is on their outputs, even when these
phones were produced by earlier contractions. -/
theorem graft {x : State} (p : State) {a b v : Form} {q : State}
    (f : Forest x (p ++ a :: b :: q)) (h : License a b v) :
    Forest x (p ++ v :: q) := by
  induction p generalizing x with
  | nil =>
    cases f with
    | cons left rest =>
      cases rest with
      | cons right tail =>
        rw [← List.append_assoc]
        exact .cons (.join left right h) tail
  | cons a p ih =>
    cases f with
    | cons head tail => exact .cons head (ih tail)

theorem advance {x s t : State} {k : Nat} (f : Forest x s) (m : Step s k t) :
    Forest x t := by
  obtain ⟨p,_,_,_,_,rfl,_,rfl,h⟩ := m
  exact graft p f h

theorem follows {x s t : State} {h : History}
    (m : rules.Prefix s h t) (f : Forest x s) : Forest x t := by
  induction m with
  | nil => exact f
  | cons e _ ih => exact ih (advance f e)

theorem group {x y : State} {h : History} (k : (h,y) ∈ run x) :
    Forest x y ∧ Finished y := by
  obtain ⟨m,f⟩ := ((VowelChain.exact ..).mp k).ends
  exact ⟨follows m (leaves _),f⟩

/-! ## Stack search

A shift consumes one unread block and grows the stack by one.
A reduction consumes no input and shortens the stack by one. Both
strictly decrease the same measure, even when a spelling lengthens.
A dead branch with a buried unresolved contact emits nothing.
-/

def scan (stack unread : State) : List State :=
  (match unread with
   | [] => if (moves stack.reverse).isEmpty then [stack.reverse] else []
   | a :: rest => scan (a :: stack) rest) ++
  (match stack with
   | b :: a :: lower => (edge a b).flatMap fun v => scan (v :: lower) unread
   | _ => [])
termination_by stack.length + 2 * unread.length
decreasing_by all_goals simp only [List.length_cons]; omega

theorem shift {stack unread out : State} {a : Form}
    (h : out ∈ scan (a :: stack) unread) : out ∈ scan stack (a :: unread) := by
  rw [scan.eq_def,List.mem_append]
  exact .inl h

theorem reduce {stack unread out : State} {a b v : Form}
    (k : License a b v) (h : out ∈ scan (v :: stack) unread) :
    out ∈ scan (b :: a :: stack) unread := by
  rw [scan.eq_def,List.mem_append]
  exact .inr (List.mem_flatMap.mpr ⟨v,(edge_iff ..).mpr k,h⟩)

theorem finish {y : State} (h : Finished y) : y ∈ scan y.reverse [] := by
  rw [scan.eq_def,List.mem_append]
  left
  simp [List.isEmpty_iff,stopped,h]

/-- Replay a successful branch as actual steps on the full, changing
list. A shift keeps that list unchanged. A reduction has the position
of the reversed lower stack, independent of the length of its phones. -/
theorem sound (stack unread out : State) (h : out ∈ scan stack unread) :
    ∃ tr, rules.Complete (stack.reverse ++ unread) tr out := by
  rw [scan.eq_def,List.mem_append] at h
  rcases h with h | h
  · cases er : unread with
    | nil =>
      rw [er] at h
      simp only [List.mem_ite_nil_right,List.isEmpty_iff,stopped,List.mem_singleton] at h
      rw [List.append_nil,h.2]
      exact ⟨[],.done h.1⟩
    | cons a rest =>
      rw [er] at h
      have g := sound (a :: stack) rest out h
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using g
  · cases es : stack with
    | nil =>
      rw [es] at h
      contradiction
    | cons b tail =>
      rw [es] at h
      cases et : tail with
      | nil =>
        rw [et] at h
        contradiction
      | cons a lower =>
        rw [et] at h
        obtain ⟨v,k,m⟩ := List.mem_flatMap.mp h
        obtain ⟨tr,hist⟩ := sound (v :: lower) unread out m
        have e : Step ((b :: a :: lower).reverse ++ unread) lower.reverse.length
            ((v :: lower).reverse ++ unread) :=
          ⟨lower.reverse,a,b,unread,v,by simp [List.append_assoc],rfl,
            by simp [List.append_assoc],(edge_iff ..).mp k⟩
        exact ⟨_,.cons e hist⟩
termination_by stack.length + 2 * unread.length
decreasing_by all_goals subst_vars; simp only [List.length_cons]; omega

/-- Read one tree in postorder, before any chosen continuation on
the remaining input. Arbitrary stack material underneath is preserved. -/
theorem load_tree {x : State} {a : Form} (g : Tree x a)
    {stack unread out : State} (h : out ∈ scan (a :: stack) unread) :
    out ∈ scan stack (x ++ unread) := by
  induction g generalizing stack unread with
  | leaf => exact shift h
  | join _ _ k left right =>
    rw [List.append_assoc]
    exact left (right (reduce k h))

theorem load_forest {x y : State} (f : Forest x y)
    {stack unread out : State} (h : out ∈ scan (y.reverse ++ stack) unread) :
    out ∈ scan stack (x ++ unread) := by
  induction f generalizing stack unread with
  | nil => exact h
  | cons a _ ih =>
    rw [List.append_assoc]
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    exact load_tree a (ih h)

def outputs (x : State) := Unknown.unique (scan [] x)

theorem no_duplicates (x : State) : (outputs x).Nodup := Unknown.nodup _

theorem forest_iff (x y : State) : y ∈ outputs x ↔ Forest x y ∧ Finished y := by
  rw [outputs,Unknown.mem_unique]
  constructor
  · intro h
    obtain ⟨tr,m⟩ := sound [] x y h
    exact group ((VowelChain.exact x tr y).mpr m)
  · rintro ⟨f,k⟩
    have h := load_forest f (stack := []) (unread := []) (out := y)
      (by simpa only [List.append_nil] using finish k)
    simpa only [List.append_nil] using h

-- connects: Panini.Whole.VowelChain | Panini.Whole.VowelReader | language | Shift and reduce only at the exposed phones of the top two blocks and recover every terminal list of the full chain.
theorem language (x y : State) :
    y ∈ outputs x ↔ ∃ h, (h,y) ∈ run x := by
  constructor
  · intro k
    obtain ⟨tr,m⟩ := sound [] x y ((Unknown.mem_unique ..).mp k)
    exact ⟨tr,(VowelChain.exact ..).mpr m⟩
  · rintro ⟨h,m⟩
    exact (forest_iff ..).mpr (group m)

/-! ## Factoring at any surviving boundary -/

theorem Tree.nonempty {x : State} {a : Form} (h : Tree x a) : x ≠ [] := by
  induction h with
  | leaf => simp
  | join _ _ _ left _ => simp [left]

theorem Forest.append {x y a b : State} (l : Forest x a) (r : Forest y b) :
    Forest (x ++ y) (a ++ b) := by
  induction l with
  | nil => exact r
  | cons t _ ih =>
    rw [List.append_assoc,List.cons_append]
    exact .cons t ih

theorem partition (x a b : State) :
    Forest x (a ++ b) ↔ ∃ u v, x = u ++ v ∧ Forest u a ∧ Forest v b := by
  constructor
  · intro h
    induction a generalizing x with
    | nil => exact ⟨[],x,rfl,.nil,h⟩
    | cons t a ih =>
      cases h with
      | @cons p q _ _ head tail =>
        obtain ⟨u,v,rfl,l,r⟩ := ih _ tail
        exact ⟨p ++ u,v,(List.append_assoc ..).symm,.cons head l,r⟩
  · rintro ⟨u,v,rfl,l,r⟩
    exact l.append r

def Closed (a b : State) :=
  ∀ l r, a.getLast? = some l → b.head? = some r → ¬Can l r

theorem stopped_nil : Finished [] := (stopped _).mp rfl

theorem stopped_one (x : Form) : Finished [x] := (stopped _).mp rfl

theorem stopped_cons (l r : Form) (xs : State) :
    Finished (l :: r :: xs) ↔ ¬Can l r ∧ Finished (r :: xs) := by
  constructor
  · intro h
    exact ⟨h [] l r xs rfl,fun p a b q e => h (l :: p) a b q (congrArg (l :: ·) e)⟩
  · rintro ⟨h,k⟩ p a b q e
    cases p with
    | nil =>
      cases e
      exact h
    | cons t p => exact k p a b q (List.cons.inj e).2

theorem stopped_append (a b : State) :
    Finished (a ++ b) ↔ Finished a ∧ Finished b ∧ Closed a b := by
  induction a with
  | nil => simp [stopped_nil,Closed]
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => simp [stopped_nil,stopped_one,Closed]
      | cons r rest => simp [stopped_one,stopped_cons,Closed,and_comm]
    | cons c cs =>
      rw [List.cons_append] at ih
      rw [List.cons_append,List.cons_append,stopped_cons,ih,stopped_cons a c cs]
      simp [Closed,and_assoc]

/-- Choose any cut in the *output*. Both resulting pieces can be
completed separately on a corresponding division of the input.
Conversely two such completed pieces coexist exactly when the new
exposed pair at their junction cannot contract. -/
theorem split_output (x a b : State) :
    a ++ b ∈ outputs x ↔
      Closed a b ∧ ∃ u v, x = u ++ v ∧ a ∈ outputs u ∧ b ∈ outputs v := by
  simp only [forest_iff,partition x a b,stopped_append]
  exact ⟨fun ⟨⟨u,v,e,l,r⟩,f,g,c⟩ => ⟨c,u,v,e,⟨l,f⟩,r,g⟩,
    fun ⟨c,u,v,e,⟨l,f⟩,r,g⟩ => ⟨⟨u,v,e,l,r⟩,f,g,c⟩⟩

theorem independent (x a b : State) :
    (∃ h, (h,a ++ b) ∈ run x) ↔
      Closed a b ∧ ∃ u v, x = u ++ v ∧
        (∃ h, (h,a) ∈ run u) ∧ (∃ k, (k,b) ∈ run v) := by
  simp only [← language,split_output x a b]

theorem single (x : State) (a : Form) : [a] ∈ outputs x ↔ Tree x a := by
  rw [forest_iff,and_iff_left (stopped_one _)]
  constructor
  · intro h
    cases h with
    | cons g f =>
      cases f
      simpa only [List.append_nil] using g
  · intro g
    simpa only [List.append_nil] using Forest.cons g .nil

/-- A single surviving block is either the original leaf or the
last edit joining two strictly shorter inputs. Both child outcomes
can be chosen separately before testing their current edge. -/
theorem last_edit (x : State) (z : Form) :
    [z] ∈ outputs x ↔
      x = [z] ∨ ∃ u v a b, x = u ++ v ∧ u.length < x.length ∧ v.length < x.length ∧
        [a] ∈ outputs u ∧ [b] ∈ outputs v ∧ z ∈ edge a b := by
  simp only [single,edge_iff]
  constructor
  · intro g
    cases g with
    | leaf => exact .inl rfl
    | @join u v a b _ l r h =>
      have left := List.length_pos_iff.mpr l.nonempty
      have right := List.length_pos_iff.mpr r.nonempty
      rw [List.length_append]
      exact .inr ⟨u,v,a,b,rfl,by omega,by omega,l,r,h⟩
  · rintro (rfl | ⟨u,v,a,b,rfl,_,_,l,r,h⟩)
    · exact .leaf z
    · exact .join l r h

end Panini.Whole.VowelOrders
