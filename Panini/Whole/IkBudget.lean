import Panini.Whole.IkMergeScan
import Panini.Whole.IkSlideScan

/-!
# Counting the two phases together

Use the single retimed block of IkChainSites. The number of glide sites
is preserved by every homogeneous contraction. The possible glide phone
itself can change when ḷ is contracted to ṝ. Thus we compare eligibility
at the two neighbouring gaps, without identifying outputs.

In the composed scans, each original gap supplies at most one binary
choice. A mergeable gap is already unavailable for a glide under the
priority of 6.1.101 over 6.1.77 used in TimedIkChoice. We count the
intermediate and unedited forms too, before any test of finality.
-/

namespace Panini.Whole.IkBudget
open Batch.B126 TimedIk
open IkMergeScan (family merge? merge_iff scan)
open IkSlideScan (eligible glide?)

private theorem typed {a c : Phone} (h : family a = some c) :
    ∃ x : Left, a = actual x.vowel ∧ c = stretch x := by
  obtain ⟨x,k,rfl⟩ := Option.map_eq_some'.mp h
  exact ⟨x,(IkChain.left_iff ..).mp k,rfl⟩

private theorem member {a c : Phone} (h : family a = some c) :
    family c = some c ∧ a.vowel = true ∧ c.vowel = true := by
  obtain ⟨x,rfl,rfl⟩ := typed h
  exact ⟨by cases x <;> rfl,IkChain.vowel _,by cases x <;> decide⟩

/-- A right vowel outside ik is allowed, so the family comparison
alone would not distinguish that case from a right consonant. -/
theorem gap (a b : Phone) (q : Form) :
    (glide? a (b :: q)).isSome =
      ((family a).isSome && b.vowel && family a != family b) := by
  have right (x : Left) (z : Initial.Vowel) :
      family (actual z) = some (stretch x) ↔ together x z = true := by
    cases x <;> cases z <;> decide
  have left (x : Left) : family (actual x.vowel) = some (stretch x) := by
    cases x <;> rfl
  have voiced : (IkChain.vowel? b).isSome = b.vowel := by
    cases b with
    | p sym => cases sym <;> decide
    | _ => decide
  rw [Bool.eq_iff_iff,Option.isSome_iff_exists]
  simp only [IkSlideScan.pair_iff,Bool.and_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨c,x,z,rfl,rfl,ne,_⟩
    rw [left x]
    exact ⟨⟨rfl,IkChain.vowel z⟩,fun e => Bool.noConfusion
      (ne.symm.trans ((right x z).mp e.symm))⟩
  · rintro ⟨⟨ha,hb⟩,ne⟩
    obtain ⟨c,fc⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨x,rfl,rfl⟩ := typed fc
    obtain ⟨z,e⟩ := Option.isSome_iff_exists.mp (voiced.trans hb)
    obtain rfl := (IkChain.vowel_iff ..).mp e
    refine ⟨_,x,z,rfl,rfl,?_,rfl⟩
    rw [← Bool.not_eq_true]
    exact fun h => ne (fc.trans ((right x z).mpr h).symm)

theorem closed {a b c : Phone} (m : merge? a b = some c) (q : Form) :
    eligible (a :: b :: q) = eligible (b :: q) := by
  obtain ⟨ha,hb⟩ := (merge_iff ..).mp m
  rw [eligible,gap,ha,hb]
  simp

private theorem tail {b c : Phone} (h : family b = some c) (q : Form) :
    eligible (c :: q) = eligible (b :: q) := by
  have eq : (glide? c q).isSome = (glide? b q).isSome := by
    cases q with
    | nil => rfl
    | cons d t => rw [gap,gap,h,(member h).1]
  rw [eligible,eligible,eq]

theorem merge {a b c : Phone} (m : merge? a b = some c) (p q : Form) :
    eligible (p ++ c :: q) = eligible (p ++ a :: b :: q) := by
  obtain ⟨ha,hb⟩ := (merge_iff ..).mp m
  induction p with
  | nil => exact (tail hb q).trans (closed m q).symm
  | cons d p ih =>
    have test : (glide? d (p ++ c :: q)).isSome =
        (glide? d (p ++ a :: b :: q)).isSome := by
      cases p with
      | cons => rfl
      | nil =>
        have hc := member ha
        simp only [List.nil_append,gap,hc.1,hc.2.1,hc.2.2,ha]
    rw [List.cons_append,List.cons_append,eligible,eligible,test,ih]

-- connects: Panini.Whole.IkMergeScan | Panini.Whole.IkSlideScan | invariant | Contraction removes an ineligible gap and preserves glide eligibility on both sides.
theorem invariant {w v : Form} (h : IkPhases.Steps .length w v) :
    IkSlideScan.eligible v = IkSlideScan.eligible w := by
  induction h with
  | nil => rfl
  | cons e _ ih =>
    obtain ⟨p,a,b,c,q,m,rfl,rfl⟩ := (IkMergeScan.contract_iff ..).mp e
    exact ih.trans (merge m p q)

private theorem sum (vs : List Form) (n : Nat)
    (h : ∀ v ∈ vs, eligible v = n) :
    (vs.flatMap IkSlideScan.scan).length = vs.length * 2 ^ n := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatMap_cons,List.length_append,IkSlideScan.size,h v (by simp),
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu)),List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem size (w : Form) :
    ((IkMergeScan.scan w).flatMap IkSlideScan.scan).length =
      (IkMergeScan.scan w).length * 2 ^ IkSlideScan.eligible w :=
  sum _ _ fun v hv => invariant (IkMergeScan.sound w v hv)

theorem bound (w : Form) :
    (IkMergeScan.scan w).length * 2 ^ IkSlideScan.eligible w ≤ 2 ^ (w.length - 1) := by
  cases w with
  | nil => decide
  | cons a rest =>
    simp only [List.length_cons,Nat.add_sub_cancel]
    induction rest generalizing a with
    | nil => rw [IkMergeScan.scan_singleton]; exact Nat.le_refl 1
    | cons b q ih =>
      rw [IkMergeScan.scan_step,List.length_cons,Nat.pow_succ]
      cases m : merge? a b with
      | none =>
        simp only [List.length_map]
        rw [eligible]
        split
        · rw [Nat.pow_succ,← Nat.mul_assoc]
          exact Nat.mul_le_mul_right 2 (ih b)
        · exact Nat.le_trans (ih b) (by omega)
      | some c =>
        have keep := closed m q
        have take : eligible (a :: b :: q) = eligible (c :: q) := (merge m [] q).symm
        simp only [IkMergeScan.combine,List.length_append,List.length_map,Nat.add_mul]
        rw [Nat.mul_two]
        apply Nat.add_le_add
        · rw [keep]
          exact ih b
        · rw [take]
          exact Nat.le_trans (Nat.mul_le_mul_right _ (List.length_filter_le ..)) (ih c)

theorem total (w : Form) :
    ((IkMergeScan.scan w).flatMap IkSlideScan.scan).length ≤ 2 ^ (w.length - 1) :=
  Nat.le_trans (Nat.le_of_eq (size w)) (bound w)

/-- One mergeable gap between two glide sites attains the bound.
The second glide is l before merging and r afterwards. -/
private def liquid : Form := [.p .i,.p .«ṛ»,.p .«ḷ»,.p .a]

example :
    scan liquid = [liquid,[.p .i,.rr,.p .a]] ∧
    eligible liquid = 2 ∧ eligible [.p .i,.rr,.p .a] = 2 ∧
    glide? (.p .«ḷ») [.p .a] = some (.p .l) ∧ glide? .rr [.p .a] = some (.p .r) ∧
    ((scan liquid).flatMap IkSlideScan.scan).length = 8 := by decide

/-- Different cuts of a long homogeneous block may yield the same form.
The bound also allows ineligible gaps at consonants. -/
example :
    (scan [.ii,.ii,.ii]).length * 2 ^ eligible [.ii,.ii,.ii] = 3 ∧
    (scan [.p .i,.p .k,.p .a]).length * 2 ^ eligible [.p .i,.p .k,.p .a] = 1 := by decide

end Panini.Whole.IkBudget
