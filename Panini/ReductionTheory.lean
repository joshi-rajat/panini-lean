import Panini.ReductionCheck

/-!
# Characterizing all reductions of a source graph

Paths are reflexive. A competitor may insert edges, repeat them, even
insert loops or change the order of edges. We impose only equality of
reachability from all 3,983 starting rows. Under that condition every
edge certified essential below must appear as a direct link.
-/

namespace Panini.Reduction
open ReadingList Scope ScopeData Inheritance

inductive Path (g : Graph) : Nat → Nat → Prop where
  | here (i : Nat) : Path g i i
  | next {i j k} : j ∈ g i → Path g j k → Path g i k

def Equivalent (g : Graph) : Prop :=
  ∀ i, i < 3983 → ∀ j, Path g i j ↔ Path earlier i j

def Sound : Prop := ∀ i, i < 3983 → check i = true

variable {g : Graph} {i j k : Nat}

theorem Path.trans (h : Path g i j) (p : Path g j k) : Path g i k := by
  induction h with
  | here => exact p
  | next he _ ih => exact .next he (ih p)

theorem Path.first (h : Path g i j) (ne : i ≠ j) :
    ∃ k ∈ g i, i ≠ k ∧ Path g k j := by
  induction h with
  | here => contradiction
  | @next a b c he rest ih =>
    by_cases e : a = b
    · subst b
      exact ih ne
    · exact ⟨b,he,e,rest⟩

theorem decreases (p : Path earlier i j) (hi : i < 3983) :
    j ≤ i ∧ depth j ≤ depth i ∧ (i ≠ j → depth j < depth i) := by
  induction p with
  | here => exact ⟨Nat.le_refl _, Nat.le_refl _, by simp⟩
  | next he _ ih =>
    obtain ⟨lt,drop⟩ := backward certified hi he
    obtain ⟨_,_,_⟩ := ih (by omega)
    omega

theorem separated {fuel : Nat} (hi : i < 3983)
    (h : apart i j fuel = true) (p : Path earlier i j) : False := by
  obtain ⟨le,_,less⟩ := decreases p hi
  induction fuel generalizing i with
  | zero =>
    simp [apart,Nat.not_lt.mpr le] at h
    exact Nat.not_le.mpr (less h.1) h.2
  | succ d ih =>
    simp only [apart,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,
      List.all_eq_true] at h
    rcases h with lt | ⟨ne,weak|children⟩
    · omega
    · exact Nat.not_le.mpr (less ne) weak
    · obtain ⟨t,ht,_,rest⟩ := p.first ne
      have hti := (backward certified hi ht).1
      have bound : t < 3983 := by omega
      have h' := decreases rest bound
      exact ih bound (children t ht) rest h'.1 h'.2.1 h'.2.2

theorem covers_path (h : covers i j = true) : Path earlier i j := by
  simp only [covers, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem,List.any_eq_true] at h
  rcases h with ((rfl|e)|⟨a,ha,(e|⟨b,hb,e⟩)⟩)
  · exact .here _
  · exact .next e (.here _)
  · exact .next ha (.next e (.here _))
  · exact .next ha (.next hb (.next e (.here _)))

theorem rowFacts (verified : Sound) (hi : i < 3983) :
    (kept i).Nodup ∧ kept i ⊆ earlier i ∧
    (∀ j ∈ earlier i, ∃ a ∈ kept i, Path earlier a j) ∧
    (∀ j ∈ kept i, ∀ a ∈ earlier i, a = j ∨ ¬ Path earlier a j) := by
  have cert := verified i hi
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem,List.any_eq_true,Bool.or_eq_true,beq_iff_eq] at cert
  obtain ⟨⟨⟨nd,sub⟩,reach⟩,essential⟩ := cert
  refine ⟨nd,fun _ h => sub _ h,?_,?_⟩
  · intro j hj
    obtain ⟨a,ha,h⟩ := reach j hj
    exact ⟨_,ha,covers_path h⟩
  · intro j hj a ha
    have hb := (backward certified hi ha).1
    exact (essential j hj a ha).imp_right (separated (by omega))

theorem same_paths (verified : Sound) : Equivalent kept := by
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro j
    obtain ⟨_,sub,reach,_⟩ := rowFacts verified hi
    constructor
    · intro p
      cases p with
      | here => exact .here _
      | @next _ a _ he tail =>
        have lb := (backward certified hi (sub he)).1
        exact .next (sub he) ((ih a lb (by omega) j).mp tail)
    · intro p
      cases p with
      | here => exact .here _
      | @next _ a _ he tail =>
        obtain ⟨t,ht,via⟩ := reach a he
        have lb := (backward certified hi (sub ht)).1
        exact .next ht ((ih t lb (by omega) j).mpr (via.trans tail))

/-- Even an index with shortcuts and redundant self edges cannot omit
one of these links and preserve all source destinations. -/
theorem necessary (verified : Sound) (same : Equivalent g) (hi : i < 3983) :
    kept i ⊆ g i := by
  intro j hj
  obtain ⟨_,sub,_,no⟩ := rowFacts verified hi
  have lt := (backward certified hi (sub hj)).1
  obtain ⟨a,ha,ne,rest⟩ := ((same i hi j).mpr
    (.next (sub hj) (.here j))).first (by omega)
  have path := (same i hi a).mp (.next ha (.here a))
  have bound := (decreases path hi).1
  have via := (same a (by omega) j).mp rest
  cases path with
  | here => contradiction
  | @next _ b _ he tail =>
    have be := (backward certified hi he).1
    have eq := (no j hj b he).resolve_right (fun h => h (tail.trans via))
    have pa := (decreases tail (by omega)).1
    have pb := (decreases via (by omega)).1
    exact (show a = j by omega) ▸ ha

private theorem card {a b : List Nat} (nd : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have mem := sub List.mem_cons_self
    have small : xs ⊆ b.erase x := by
      intro y hy
      have ne : y ≠ x := fun he => fresh (he ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (.tail _ hy))
    have := ih rest small
    have := List.length_pos_of_mem mem
    simp only [List.length_erase_of_mem mem,List.length_cons] at *
    omega

private theorem sums (dom : List Nat) (f h : Nat → Nat)
    (all : ∀ x ∈ dom, f x ≤ h x) :
    (dom.map f).sum ≤ (dom.map h).sum ∧
    ((dom.map f).sum = (dom.map h).sum → ∀ x ∈ dom, f x = h x) := by
  induction dom with
  | nil => simp
  | cons x xs ih =>
    have le := all x List.mem_cons_self
    obtain ⟨small,eq⟩ := ih (fun i hi => all i (.tail _ hi))
    simp only [List.map_cons,List.sum_cons]
    refine ⟨Nat.add_le_add le small,?_⟩
    intro totals i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact eq (by omega) _ hi

theorem minimal_size (verified : Sound) (same : Equivalent g) :
    size kept ≤ size g ∧ (size kept = size g →
      ∀ i, i < 3983 → ∀ j, j ∈ g i ↔ j ∈ kept i) := by
  have rows (b : Nat) := sums (block b) (fun i => (kept i).length) (fun i => (g i).length)
    (fun i h => by
      have hi := ((mem_block ..).mp h).1
      exact card (rowFacts verified hi).1 (necessary verified same hi))
  obtain ⟨le,recover⟩ := sums (List.range 63) (part kept) (part g) (fun b _ => (rows b).1)
  refine ⟨le,?_⟩
  intro equal i hi j
  have bs := recover equal (i/64) (List.mem_range.mpr (by omega))
  have eq := (rows _).2 bs i ((mem_block ..).mpr ⟨hi,rfl⟩)
  change (kept i).length = (g i).length at eq
  have sub := necessary verified same hi
  refine ⟨?_,fun h => sub h⟩
  intro mem
  apply Classical.byContradiction
  intro missing
  have nd := List.nodup_cons.mpr ⟨missing,(rowFacts verified hi).1⟩
  have h : j :: kept i ⊆ g i := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl|e
    · exact mem
    · exact sub e
  have := card nd h
  rw [List.length_cons] at this
  omega

end Panini.Reduction
