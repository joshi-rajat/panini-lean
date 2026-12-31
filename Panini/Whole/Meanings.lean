import Panini.Whole.Arcs

/-!
# Bounding structural ambiguity by the available meanings

Readings are lists of facts. The checker compares their membership,
so permuting a reading or repeating its facts cannot create a new
structure. Even a reading that strictly contains a second cannot
represent another tree over the same tokens in this model.
-/

namespace Panini.Whole.Nested
open Certified.CompoundScope

def one : Forest → Option Tree
  | [.node a b] => some (.node a b)
  | _ => none

def Compound (t : Tree) := ∃ a b, t = .node a b

theorem one_iff (fs : Forest) (t : Tree) :
    one fs = some t ↔ fs = [t] ∧ Compound t := by
  match fs with
  | [] | _ :: _ :: _ => simp [one]
  | [.leaf v] => cases t <;> simp [one,Compound]
  | [.node a b] => cases t <;> simp [one,Compound]

def compounds (u : Context) (xs : List Token) := ((grammar u).outputs xs).filterMap one

theorem compounds_iff (u : Context) (xs : List Token) (t : Tree) :
    t ∈ compounds u xs ↔ Domain xs ∧ t.tokens = xs ∧ Licensed u t ∧ Compound t := by
  simp only [compounds,List.mem_filterMap,one_iff,exact_outputs,verifies]
  have h : Spans u xs [t] ↔ t.tokens = xs ∧ Licensed u t := by simp [Spans,flatten,Valid]
  constructor
  · rintro ⟨_,⟨d,v⟩,rfl,c⟩
    exact ⟨d,(h.mp v).1,(h.mp v).2,c⟩
  · rintro ⟨d,e,v,c⟩
    exact ⟨_,⟨d,h.mpr ⟨e,v⟩⟩,rfl,c⟩

theorem unique_compounds (u : Context) (xs : List Token) : (compounds u xs).Nodup := by
  apply List.pairwise_filterMap.mpr
  refine (no_duplicates u xs).imp ?_
  intro a b ne x p y q e
  have l := (one_iff a x).mp p
  have r := (one_iff b y).mp q
  exact ne (l.1.trans (e ▸ r.1.symm))

def States (r : List Fact) (t : Tree) := ∀ f, f ∈ r ↔ f ∈ t.facts

theorem bears {u : Context} {xs : List Token} {t : Tree}
    (h : t ∈ compounds u xs) :
    ∃ r ∈ u.readings (xs.map Token.id), States r t := by
  obtain ⟨_,e,k,a,b,rfl⟩ := (compounds_iff ..).mp h
  subst xs
  cases k with
  | node _ _ m => exact m.2.2.2.2

theorem comparable {u : Context} {xs : List Token} {a b : Tree}
    (ha : a ∈ compounds u xs) (hb : b ∈ compounds u xs)
    {r s : List Fact} (h : States r a) (k : States s b) (sub : s ⊆ r) : a = b := by
  obtain ⟨d,e,_⟩ := (compounds_iff ..).mp ha
  have f := ((compounds_iff ..).mp hb).2.1
  exact recover_tree (by unfold Distinct; rw [e]; exact d.2.1) (e.trans f.symm)
    (fun x m => (h x).mp (sub ((k x).mpr m)))


/-- The bound holds for any supply of meanings that covers all
admitted trees. Duplicate readings can therefore be removed first. -/
theorem packing (u : Context) (xs : List Token) (rs : List (List Fact))
    (h : ∀ t ∈ compounds u xs, ∃ r ∈ rs, States r t) :
    (compounds u xs).length ≤ rs.length := by
  suffices aux : ∀ ts : List Tree, ts.Nodup → ts ⊆ compounds u xs →
      ∀ ys : List (List Fact), (∀ t ∈ ts, ∃ r ∈ ys, States r t) → ts.length ≤ ys.length by
    exact aux _ (unique_compounds ..) (fun _ m => m) _ h
  intro ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    intro nd sub ys give
    obtain ⟨notin,n⟩ := List.nodup_cons.mp nd
    obtain ⟨r,p,q⟩ := give t List.mem_cons_self
    have z := sub List.mem_cons_self
    have a : ts ⊆ compounds u xs := fun _ m => sub (List.mem_cons_of_mem _ m)
    have b : ∀ v ∈ ts, ∃ r' ∈ ys.erase r, States r' v := by
      intro v m
      obtain ⟨s,y,f⟩ := give v (List.mem_cons_of_mem _ m)
      have ne : s ≠ r := by
        rintro rfl
        have e := comparable z (a m) q f (fun _ w => w)
        exact notin (e.symm ▸ m)
      exact ⟨s,(List.mem_erase_of_ne ne).mpr y,f⟩
    have bound := ih n a _ b
    rw [List.length_erase_of_mem p] at bound
    have pos : ys.length ≠ 0 := mt List.length_eq_zero_iff.mp (List.ne_nil_of_mem p)
    rw [List.length_cons]
    omega

-- connects: Panini.Whole.Arcs | Panini.Whole.Grouping | ambiguity_bound | Every two distinct single-root compounds over a fixed token sequence require incomparable readings of the complete expression.
theorem ambiguity_bound (u : Context) (xs : List Token) :
    (compounds u xs).length ≤ (u.readings (xs.map Token.id)).length :=
  packing u xs _ (fun _ m => bears m)

theorem cannot_pool {u : Context} {xs : List Token}
    (missing : ∀ r ∈ u.readings (xs.map Token.id),
      ∃ x ∈ xs, lexical x ∉ r) : compounds u xs = [] := by
  have contains (t : Tree) : ∀ x ∈ t.tokens, lexical x ∈ t.facts := by
    induction t with
    | leaf v => simp [Tree.tokens,Tree.facts]
    | node a b l r =>
      intro x e
      rw [Tree.facts]
      apply List.mem_cons_of_mem
      exact List.mem_append.mpr ((List.mem_append.mp e).imp (l _) (r _))
  apply Classical.byContradiction
  intro ne
  obtain ⟨t,p⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨r,m,e⟩ := bears p
  obtain ⟨v,x,k⟩ := missing _ m
  have f := ((compounds_iff ..).mp p).2.1
  exact k ((e _).mpr (contains t _ (f.symm ▸ x)))

end Panini.Whole.Nested
