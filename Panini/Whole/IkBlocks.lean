import Panini.Whole.IkOutputs

/-!
# Exponentially many different finished forms

Within the locally retimed two-rule system of IkChain, a leading i i a
offers two independent extensions of every finished continuation. The
last a is itself part of the input and cannot start either operation.
No extra separator is used. The two leading results are iya (the right
pair glides) and ya (contraction, then glide).

The proof preserves even the order of the deduplicated output list.
Membership is also related to arbitrary finished histories, without
assuming that all histories agree or prescribing an order in Sanskrit.
-/

namespace Panini.Whole.IkBlocks
open Batch.B126
open IkOutputs (outputs)
open IkChain (sameStart leftFirst rightFirst)

private def finished (w : Form) := (IkChain.choices w).isEmpty

private theorem finished_iff (w : Form) : finished w = true ↔ IkChain.Final w := by
  rw [finished,List.isEmpty_iff,IkChain.stopped]

private theorem at_head (a b : Phone) (w : Form) :
    finished (a :: b :: w) = ((IkChain.offer? a b).isNone && finished (b :: w)) := by
  rw [Bool.eq_iff_iff,finished_iff,Bool.and_eq_true,Option.isNone_iff_eq_none,finished_iff]
  constructor
  · intro h
    constructor
    · cases e : IkChain.offer? a b with
      | none => rfl
      | some k =>
        exact (h ⟨([],a,b,w),k⟩ ⟨rfl,(IkChain.offer_iff ..).mp e⟩).elim
    · rintro ⟨⟨p,x,y,q⟩,k⟩ ⟨e,t⟩
      exact h ⟨(a :: p,x,y,q),k⟩ ⟨congrArg (a :: ·) e,t⟩
  · rintro ⟨n,h⟩ ⟨⟨p,x,y,q⟩,k⟩ ⟨e,t⟩
    change a :: b :: w = p ++ x :: y :: q at e
    cases p with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      exact Option.noConfusion (n.symm.trans ((IkChain.offer_iff ..).mpr t))
    | cons c p => exact h ⟨(p,x,y,q),k⟩ ⟨(List.cons.inj e).2,t⟩

private theorem after_a (w : Form) : finished (.p .a :: w) = finished w := by
  cases w with
  | nil => rfl
  | cons b w => rw [at_head]; rfl

private theorem survives (w : Form) :
    finished (rightFirst ++ w) = finished w ∧ finished (leftFirst ++ w) = finished w := by
  have y : finished (.p .y :: .p .a :: w) = finished w := by
    rw [at_head,after_a]
    rfl
  refine ⟨?_,y⟩
  change finished (.p .i :: .p .y :: .p .a :: w) = _
  rw [at_head,y]
  rfl

private theorem unfinished (w : Form) :
    finished (sameStart ++ w) = false ∧ finished (.ii :: .p .a :: w) = false := by
  change finished (.p .i :: .p .i :: .p .a :: w) = false ∧ _
  rw [at_head,at_head .ii]
  exact ⟨rfl,rfl⟩

/-! ## Passing through the two scanners -/

private theorem a_merge (w : Form) :
    IkMergeScan.scan (.p .a :: w) = (IkMergeScan.scan w).map (.p .a :: ·) := by
  cases w with
  | nil => rfl
  | cons b w =>
    have no : IkMergeScan.merge? (.p .a) b = none := by
      unfold IkMergeScan.merge?
      split <;> rfl
    rw [IkMergeScan.scan_step]
    simp only [no]

private theorem merges (w : Form) :
    IkMergeScan.scan (sameStart ++ w) =
      (IkMergeScan.scan w).map (sameStart ++ ·) ++
      (IkMergeScan.scan w).map (fun u => .ii :: .p .a :: u) := by
  change IkMergeScan.scan (.p .i :: .p .i :: .p .a :: w) = _
  rw [IkMergeScan.scan_step]
  simp only [show IkMergeScan.merge? (.p .i) (.p .i) = some .ii from rfl,
    IkMergeScan.scan_step (.p .i) (.p .a),IkMergeScan.scan_step .ii (.p .a),
    show IkMergeScan.merge? (.p .i) (.p .a) = none from rfl,
    show IkMergeScan.merge? .ii (.p .a) = none from rfl,a_merge,List.map_map,
    Function.comp_def,IkMergeScan.combine]
  rw [List.filter_eq_self.mpr]
  · rfl
  · intro u h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    simp

private theorem a_slide (w : Form) :
    IkSlideScan.scan (.p .a :: w) = (IkSlideScan.scan w).map (.p .a :: ·) := by
  have no : IkSlideScan.glide? (.p .a) w = none := by cases w <;> rfl
  rw [IkSlideScan.scan]
  simp [no]

private theorem intact (w : Form) :
    IkSlideScan.scan (sameStart ++ w) =
      (IkSlideScan.scan w).map (sameStart ++ ·) ++
      (IkSlideScan.scan w).map (rightFirst ++ ·) := by
  change IkSlideScan.scan (.p .i :: .p .i :: .p .a :: w) = _
  rw [IkSlideScan.scan,IkSlideScan.scan,a_slide]
  simp only [show IkSlideScan.glide? (.p .i) (.p .i :: .p .a :: w) = none from rfl,
    show IkSlideScan.glide? (.p .i) (.p .a :: w) = some (.p .y) from rfl,
    Option.toList_none,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_append,List.map_map]
  rfl

private theorem shortened (w : Form) :
    IkSlideScan.scan (.ii :: .p .a :: w) =
      (IkSlideScan.scan w).map (fun u => .ii :: .p .a :: u) ++
      (IkSlideScan.scan w).map (leftFirst ++ ·) := by
  rw [IkSlideScan.scan,a_slide]
  simp only [show IkSlideScan.glide? .ii (.p .a :: w) = some (.p .y) from rfl,
    Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_map]
  rfl

private theorem reject_all (ws : List Form) : ws.filter (fun _ => false) = [] := by simp

private theorem keep_ordinary (w : Form) :
    (IkSlideScan.scan (sameStart ++ w)).filter finished =
      ((IkSlideScan.scan w).filter finished).map (rightFirst ++ ·) := by
  simp only [intact,List.filter_append,List.filter_map,Function.comp_def,
    fun x => (unfinished x).1,fun x => (survives x).1,reject_all,List.map_nil,List.nil_append]

private theorem keep_contracted (w : Form) :
    (IkSlideScan.scan (.ii :: .p .a :: w)).filter finished =
      ((IkSlideScan.scan w).filter finished).map (leftFirst ++ ·) := by
  simp only [shortened,List.filter_append,List.filter_map,Function.comp_def,
    fun x => (unfinished x).2,fun x => (survives x).2,reject_all,List.map_nil,List.nil_append]

def extend (xs : List Form) := xs.map (rightFirst ++ ·) ++ xs.map (leftFirst ++ ·)

private def raw (w : Form) := (IkOutputs.candidates w).filter finished

private theorem raw_block (w : Form) : raw (sameStart ++ w) = extend (raw w) := by
  simp only [raw,IkOutputs.candidates,merges w,List.flatMap_append,List.flatMap_map,
    List.filter_append,List.filter_flatMap,keep_ordinary,keep_contracted,extend,List.map_flatMap]

private theorem prefixed (p : Form) (xs : List Form) :
    Unknown.unique (xs.map (p ++ ·)) = (Unknown.unique xs).map (p ++ ·) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,Unknown.unique,List.mem_map,List.append_cancel_left_eq,ih]
    split <;> simp_all

private theorem disjoint (l r : List Form) (h : ∀ u ∈ l, u ∉ r) :
    Unknown.unique (l ++ r) = Unknown.unique l ++ Unknown.unique r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have t := ih (fun w e => h w (List.mem_cons_of_mem a e))
    have n := h a List.mem_cons_self
    simp only [List.cons_append,Unknown.unique,List.mem_append,n,or_false,t]
    split <;> rfl

/-- A complete i i a block doubles the outputs of an arbitrary
continuation, preserving the enumeration order within each branch. -/
theorem factor (w : Form) : outputs (sameStart ++ w) = extend (outputs w) := by
  change Unknown.unique (raw (sameStart ++ w)) = extend (Unknown.unique (raw w))
  rw [raw_block,extend,extend,disjoint,prefixed,prefixed]
  intro u m n
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨t,_,e⟩ := List.mem_map.mp n
  simp [leftFirst,rightFirst] at e

/-! ## Independent binary choices

A true bit keeps the initial i by taking the glide on the right.
A false bit contracts the two i's before taking the glide. -/

def line (k : Nat) : Form := (List.replicate k sameStart).flatten

theorem line_succ (k : Nat) : line (k+1) = sameStart ++ line k := by
  rw [line,List.replicate_succ,List.flatten_cons]
  rfl

def codes : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (codes k).map (true :: ·) ++ (codes k).map (false :: ·)

def render : List Bool → Form
  | [] => []
  | true :: bs => rightFirst ++ render bs
  | false :: bs => leftFirst ++ render bs

theorem codes_iff (k : Nat) (bs : List Bool) : bs ∈ codes k ↔ bs.length = k := by
  induction k generalizing bs with
  | zero => simp [codes]
  | succ k ih =>
    cases bs with
    | nil => simp [codes]
    | cons b bs => cases b <;> simp [codes,ih]

theorem decodable (xs ys : List Bool) : render xs = render ys ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons b bs => cases b <;> simp [render,rightFirst,leftFirst]
  | cons a xs ih =>
    cases ys with
    | nil => cases a <;> simp [render,rightFirst,leftFirst]
    | cons b ys => cases a <;> cases b <;> simp [render,rightFirst,leftFirst,ih]

theorem enumeration (k : Nat) : outputs (line k) = (codes k).map render := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [line_succ,factor,ih,extend,codes,List.map_append,List.map_map,List.map_map,
      List.map_map,List.map_map]
    rfl

theorem language (k : Nat) (z : Form) :
    z ∈ outputs (line k) ↔ ∃ bs, bs.length = k ∧ render bs = z := by
  simp only [enumeration,List.mem_map,codes_iff]

-- connects: Panini.Whole.IkOutputs | Panini.Whole.IkChainSearch | histories | Every sequence of block readings, and no other spelling, is realized by a complete schedule.
theorem histories (k : Nat) (z : Form) :
    (∃ ms, IkChain.Derivation (line k) ms z) ↔ ∃ bs, bs.length = k ∧ render bs = z :=
  (IkOutputs.sound_complete ..).symm.trans (language k z)

theorem count (k : Nat) : (outputs (line k)).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [line_succ,factor,extend,List.length_append,List.length_map,List.length_map,ih,
      Nat.pow_succ,Nat.mul_two]

theorem growth (k : Nat) :
    (line k).length = 3*k ∧ (outputs (line k)).Nodup ∧
    (outputs (line k)).length = 2 ^ k := by
  refine ⟨?_,IkOutputs.distinct _,count k⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [line_succ,List.length_append,ih,Nat.mul_succ,Nat.add_comm]
    rfl

private theorem input_vowels (k : Nat) : IkChain.vowels (line k) = 3*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [line_succ,IkChain.vowels,List.countP_append,← IkChain.vowels,← IkChain.vowels,ih,
      Nat.mul_succ,Nat.add_comm]
    rfl

private theorem output_vowels (bs : List Bool) :
    IkChain.vowels (render bs) + bs.count false = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold IkChain.vowels at *
    cases b <;> simp only [render,List.countP_append,List.length_cons,List.count_cons,
      show rightFirst.countP Phone.vowel = 2 from rfl,show leftFirst.countP Phone.vowel = 1 from rfl] <;>
      simp <;> omega

/-- A right-first block costs one edit. Each contraction adds one
more edit, regardless of how the edits in distinct blocks interleave. -/
theorem steps {bs : List Bool} {ms : List IkChain.Move}
    (h : IkChain.Derivation (line bs.length) ms (render bs)) :
    ms.length = bs.length + bs.count false := by
  have a := (IkChain.accounting h).1
  rw [input_vowels] at a
  have b := output_vowels bs
  omega

theorem summary (k n : Nat) (z : Form) :
    (n,z) ∈ IkOutputs.summary (line k) ↔
      ∃ bs, bs.length = k ∧ render bs = z ∧ n = k + bs.count false := by
  rw [IkOutputs.summary_iff,IkChain.summaries_iff]
  constructor
  · rintro ⟨ms,d,rfl⟩
    obtain ⟨bs,rfl,rfl⟩ := (histories ..).mp ⟨ms,d⟩
    exact ⟨bs,rfl,rfl,steps d⟩
  · rintro ⟨bs,rfl,rfl,rfl⟩
    obtain ⟨ms,d⟩ := (histories ..).mpr ⟨bs,rfl,rfl⟩
    exact ⟨ms,d,steps d⟩

theorem two_blocks :
    outputs (line 2) =
      [rightFirst ++ rightFirst,rightFirst ++ leftFirst,
       leftFirst ++ rightFirst,leftFirst ++ leftFirst] ∧
    (3,leftFirst ++ rightFirst) ∈ IkOutputs.summary (line 2) ∧
    (4,leftFirst ++ rightFirst) ∉ IkOutputs.summary (line 2) ∧
    [.p .y,.p .a,.ii,.p .a] ∉ outputs (line 2) := by
  simp only [IkOutputs.summary,enumeration]
  decide +kernel

end Panini.Whole.IkBlocks
