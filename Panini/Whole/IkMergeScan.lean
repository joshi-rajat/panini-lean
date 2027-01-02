import Panini.Whole.IkPhases

/-!
# Segmenting a chain of homogeneous ik contacts

Use the locally retimed junctions of IkChain and allow only the length
outcome of TimedIk. A block can end at any point, even if the next
phone would permit another contraction. Thus every intermediate form
matters. At each original gap the scanner either closes the current
block or absorbs the next phone into it. It never schedules edits in
distinct blocks against one another.

The proof derives the block test from the licensed proposals, including
the common long result for ṛ and ḷ. For completeness we pull one
arbitrarily placed contraction back through the scan. Only an overlap
of three phones needs a change of bracketing.
-/

namespace Panini.Whole.IkMergeScan
open Batch B126 TimedIk IkChain IkPhases

/-- Each eligible phone is indexed by the long vowel it can produce. -/
def family (a : Phone) := (left? a).map stretch

def merge? (a b : Phone) : Option Phone :=
  if family a = family b then family a else none

theorem merge_iff (a b c : Phone) :
    merge? a b = some c ↔ family a = some c ∧ family b = some c := by
  unfold merge?
  split
  · rename_i h
    rw [h, and_self]
  · rename_i h
    exact ⟨(fun e => nomatch e),fun ⟨p,q⟩ => (h (p.trans q.symm)).elim⟩

private theorem from_left (x : Left) :
    family (actual x.vowel) = some (stretch x) := by cases x <;> rfl

private theorem from_right (x : Left) (z : Initial.Vowel) :
    family (actual z) = some (stretch x) ↔ together x z = true := by
  cases x <;> cases z <;> decide

private theorem source {a c : Phone} (h : family a = some c) :
    ∃ x : Left, a = actual x.vowel ∧ stretch x = c := by
  obtain ⟨x,e,rfl⟩ := Option.map_eq_some'.mp h
  exact ⟨x,(left_iff ..).mp e,rfl⟩

private theorem stable {a c : Phone} (h : family a = some c) :
    family c = some c := by
  obtain ⟨x,_,rfl⟩ := source h
  cases x <;> rfl

theorem overlap {a b c d e : Phone} (right : merge? b c = some d)
    (outer : merge? a d = some e) :
    merge? a b = some d ∧ merge? d c = some e := by
  obtain ⟨p,q⟩ := (merge_iff ..).mp right
  obtain ⟨r,s⟩ := (merge_iff ..).mp outer
  have : d = e := Option.some.inj ((stable p).symm.trans s)
  subst e
  exact ⟨(merge_iff ..).mpr ⟨r,p⟩,(merge_iff ..).mpr ⟨s,q⟩⟩

theorem proposal_iff (a b : Phone) (w : Form) :
    (∃ h, Proposal a b h ∧ h.cause = .length ∧ h.emitted = w) ↔
      ∃ c, merge? a b = some c ∧ w = [c] := by
  constructor
  · rintro ⟨⟨dst,d,u⟩,⟨x,z,t,rfl,rfl,ok⟩,rfl,rfl⟩
    obtain ⟨p,q⟩ := (stretch_iff ..).mp ok.2.1.2
    exact ⟨_,(merge_iff ..).mpr ⟨from_left x,(from_right ..).mpr p⟩,q⟩
  · rintro ⟨c,h,rfl⟩
    obtain ⟨p,q⟩ := (merge_iff ..).mp h
    obtain ⟨x,rfl,rfl⟩ := source p
    obtain ⟨y,rfl,_⟩ := source q
    have together' := (from_right ..).mp q
    have permit : Permit (clockFor x) x y.vowel .length [stretch x] :=
      ⟨by simp [Touch,clockFor,ticks],(stretch_iff ..).mpr ⟨together',rfl⟩⟩
    exact ⟨⟨winning x,.length,[stretch x]⟩,
      ⟨x,y.vowel,clockFor x,rfl,rfl,(offer ..).mpr rfl,permit,decides permit⟩,rfl,rfl⟩

theorem contract_iff (w u : Form) :
    Contract w u ↔ ∃ p a b c q, merge? a b = some c ∧
      w = p ++ a :: b :: q ∧ u = p ++ c :: q := by
  constructor
  · rintro ⟨⟨⟨p,a,b,q⟩,h⟩,⟨rfl,k⟩,e,rfl⟩
    obtain ⟨c,hc,out⟩ := (proposal_iff a b h.emitted).mp ⟨h,k,e,rfl⟩
    exact ⟨p,a,b,c,q,hc,rfl,by simp [Move.target,out]⟩
  · rintro ⟨p,a,b,c,q,k,rfl,rfl⟩
    obtain ⟨h,hp,e,out⟩ := (proposal_iff a b [c]).mpr ⟨c,k,rfl⟩
    exact ⟨⟨(p,a,b,q),h⟩,⟨rfl,hp⟩,e,by simp [Move.target,out]⟩

/-- Keep the first occurrence when two branches yield the same form. -/
def combine (l r : List Form) := l ++ r.filter (fun u => u ∉ l)

theorem mem_combine (u : Form) (l r : List Form) :
    u ∈ combine l r ↔ u ∈ l ∨ u ∈ r := by
  by_cases h : u ∈ l <;> simp [combine,h]

private theorem unique_combine {l r : List Form} (hl : l.Nodup) (hr : r.Nodup) :
    (combine l r).Nodup := by
  refine List.pairwise_append.mpr ⟨hl,hr.filter _,?_⟩
  rintro a p b q rfl
  exact (of_decide_eq_true (List.mem_filter.mp q).2) p

/-- The last argument is the current block's single output phone.
When the next phone is already the long result, both choices can
share a suffix computation. -/
private def walk : Form → Phone → List Form
  | [], a => [[a]]
  | b :: bs, a =>
    let next := walk bs b
    let keep := next.map (a :: ·)
    match merge? a b with
    | none => keep
    | some c => combine keep (if b = c then next else walk bs c)

def scan : Form → List Form
  | [] => [[]]
  | a :: rest => walk rest a

theorem scan_nil : scan [] = [[]] := rfl

theorem scan_singleton (a : Phone) : scan [a] = [[a]] := rfl

theorem scan_step (a b : Phone) (rest : Form) :
    scan (a :: b :: rest) =
      let keep := (scan (b :: rest)).map (a :: ·)
      match merge? a b with
      | none => keep
      | some c => combine keep (scan (c :: rest)) := by
  cases e : merge? a b with
  | none => simp [scan,walk,e]
  | some c =>
    by_cases h : b = c
    · subst c
      simp [scan,walk,e]
    · simp [scan,walk,e,h]

theorem split_scan (a b : Phone) (rest u : Form) :
    u ∈ scan (a :: b :: rest) ↔
      (∃ v, v ∈ scan (b :: rest) ∧ a :: v = u) ∨
      ∃ c, merge? a b = some c ∧ u ∈ scan (c :: rest) := by
  rw [scan_step]
  cases e : merge? a b <;> simp [mem_combine]

theorem distinct (w : Form) : (scan w).Nodup := by
  cases w with
  | nil => simp [scan]
  | cons a rest =>
    induction rest generalizing a with
    | nil => simp [scan,walk]
    | cons b rest ih =>
      have k : ((scan (b :: rest)).map (a :: ·)).Nodup :=
        List.pairwise_map.mpr (List.Pairwise.imp (fun ne h => ne (List.cons.inj h).2) (ih b))
      rw [scan_step]
      cases merge? a b with
      | none => exact k
      | some c => exact unique_combine k (ih c)

/-- At most two choices per original gap, independently of the
number of schedules for each result. -/
theorem bound (w : Form) : (scan w).length ≤ 2 ^ (w.length - 1) := by
  cases w with
  | nil => decide
  | cons a rest =>
    simp only [List.length_cons,Nat.add_sub_cancel]
    induction rest generalizing a with
    | nil => simp [scan,walk]
    | cons b rest ih =>
      rw [scan_step,List.length_cons,Nat.pow_succ]
      cases merge? a b with
      | none =>
        simp only [List.length_map]
        have := ih b
        omega
      | some c =>
        simp only [combine,List.length_append,List.length_map]
        exact Nat.le_trans (Nat.add_le_add (ih b)
          (Nat.le_trans (List.length_filter_le ..) (ih c))) (by omega)

private theorem under_head (a : Phone) {w u : Form} (h : Steps .length w u) :
    Steps .length (a :: w) (a :: u) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih =>
    apply Steps.cons _ ih
    obtain ⟨p,x,y,z,q,k,rfl,rfl⟩ := (contract_iff ..).mp e
    exact (contract_iff ..).mpr ⟨a :: p,x,y,z,q,k,rfl,rfl⟩

theorem sound (w u : Form) (h : u ∈ scan w) : Steps .length w u := by
  cases w with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    exact .nil _
  | cons a rest =>
    induction rest generalizing a u with
    | nil =>
      obtain rfl := List.mem_singleton.mp h
      exact .nil _
    | cons b rest ih =>
      rcases (split_scan ..).mp h with ⟨v,hv,rfl⟩ | ⟨c,k,hc⟩
      · exact under_head a (ih v b hv)
      · exact .cons ((contract_iff ..).mpr ⟨[],a,b,c,rest,k,rfl,rfl⟩) (ih u c hc)

private theorem keep (a : Phone) {w u : Form} (h : u ∈ scan w) :
    a :: u ∈ scan (a :: w) := by
  cases w with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    exact List.mem_singleton.mpr rfl
  | cons b rest => exact (split_scan ..).mpr (.inl ⟨u,h,rfl⟩)

private theorem absorb {a b c : Phone} {q u : Form}
    (k : merge? a b = some c) (h : u ∈ scan (c :: q)) :
    u ∈ scan (a :: b :: q) :=
  (split_scan ..).mpr (.inr ⟨c,k,h⟩)

theorem unchanged (w : Form) : w ∈ scan w := by
  induction w with
  | nil => exact List.mem_singleton.mpr rfl
  | cons a _ ih => exact keep a ih

/-- A contraction may have occurred before we arrive at its site.
If the scanning block has absorbed the contracted phone, reassociate
the two merges so that its original constituents enter in order. -/
theorem pull (p : Form) {x y z : Phone} (k : merge? x y = some z)
    (q u : Form) (h : u ∈ scan (p ++ z :: q)) :
    u ∈ scan (p ++ x :: y :: q) := by
  cases p with
  | nil => exact absorb k h
  | cons a p =>
    induction p generalizing a u with
    | nil =>
      rcases (split_scan a z q u).mp h with ⟨v,hv,rfl⟩ | ⟨c,e,hc⟩
      · exact keep a (absorb k hv)
      · obtain ⟨first,second⟩ := overlap k e
        exact absorb first (absorb second hc)
    | cons b p ih =>
      rcases (split_scan a b (p ++ z :: q) u).mp h with ⟨v,hv,rfl⟩ | ⟨c,e,hc⟩
      · exact keep a (ih v b hv)
      · exact absorb e (ih u c hc)

theorem complete {w u : Form} (h : Steps .length w u) : u ∈ scan w := by
  induction h with
  | nil => exact unchanged _
  | cons e _ ih =>
    obtain ⟨p,a,b,c,q,k,rfl,rfl⟩ := (contract_iff ..).mp e
    exact pull p k q _ ih

-- connects: Panini.Whole.IkPhases | Panini.Whole.TimedIkLaws | scan_iff | Segmenting homogeneous blocks gives precisely all endpoints of arbitrary lengthening schedules, even before finality.
theorem scan_iff (w u : Form) : u ∈ scan w ↔ IkPhases.Steps .length w u :=
  ⟨sound w u,complete⟩

/-- Either pair can contract without the other. The i/u boundary
remains untouched, even when both sides have been lengthened. -/
theorem separate_pairs :
    scan [.p .i,.p .i,.p .u,.uu] =
      [[.p .i,.p .i,.p .u,.uu],[.p .i,.p .i,.uu],[.ii,.p .u,.uu],[.ii,.uu]] := by
  decide

/-- A three-phone liquid block has two different partial contractions.
For ī i ī both partial contractions instead give the same form. -/
theorem overlapping_pairs :
    scan [.p .«ḷ»,.p .«ṛ»,.p .«ḷ»] =
      [[.p .«ḷ»,.p .«ṛ»,.p .«ḷ»],[.p .«ḷ»,.rr],[.rr,.p .«ḷ»],[.rr]] ∧
    scan [.ii,.p .i,.ii] = [[.ii,.p .i,.ii],[.ii,.ii],[.ii]] := by
  decide

theorem no_contraction :
    scan [.p .i,.p .a] = [[.p .i,.p .a]] ∧
    scan [.p .i,.p .k,.p .i] = [[.p .i,.p .k,.p .i]] ∧
    scan [.p .a,.aa] = [[.p .a,.aa]] := by
  decide

end Panini.Whole.IkMergeScan
