import Panini.Whole.Unknown

/-!
# Reading a joined spelling from a finite inventory of right edges

A rule branch may rewrite several sounds at the boundary. If its
effect depends on the base only via the retroflexion scan, a table
of possible tails suffices. Recover a proposed stem by a cut, then
validate the stem and rerun the scan. Completeness requires no
bound on the length of the input and no uniqueness assumption.
-/

namespace Panini.Whole

structure Reader (K : Type) where
  keys : List K
  covered : ∀ k, k ∈ keys
  table : Bool → K → List String

namespace Reader
open Nominal Integration
variable {K : Type} (p : Reader K)

def choices (u : K) :=
  Unknown.unique ([false,true].flatMap (fun x => p.table x u))

def index := p.keys.flatMap fun u => (p.choices u).map (u,·)

theorem included (u : K) (x : Bool) {t : String} (h : t ∈ p.table x u) :
    (u,t) ∈ p.index := by
  refine List.mem_flatMap.mpr ⟨u,p.covered u,List.mem_map.mpr ⟨t,?_,rfl⟩⟩
  rw [choices,Unknown.mem_unique]
  exact List.mem_flatMap.mpr ⟨x,by cases x <;> decide,h⟩

def writes (b : String) (u : K) := (p.table (scan b) u).map (b ++ ·)

def cut (w : String) (u : K) (t : String) : Option (String × K) :=
  if t.data.isSuffixOf w.data then
    let s := Unknown.restore w t.data.length
    match Retroflex.base? s with
    | none => none
    | some b => if w ∈ p.writes b u then some (s,u) else none
  else none

variable [DecidableEq K]

def parse (w : String) :=
  Unknown.unique (p.index.filterMap fun x => p.cut w x.1 x.2)

def Analysis (w stem : String) (u : K) :=
  ∃ b, BaseOf stem b ∧ w ∈ p.writes b u

theorem parse_iff (w stem : String) (u : K) :
    (stem,u) ∈ p.parse w ↔ p.Analysis w stem u := by
  rw [parse,Unknown.mem_unique,List.mem_filterMap]
  constructor
  · rintro ⟨⟨k,t⟩,_,h⟩
    change p.cut w k t = _ at h
    unfold cut at h
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    rename_i b e
    split at h <;> try contradiction
    rename_i m
    cases h
    exact ⟨b,(Nominal.parse_iff ..).mp e,m⟩
  · rintro ⟨b,h,m⟩
    obtain ⟨t,q,rfl⟩ := List.mem_map.mp m
    have v := (Nominal.parse_iff ..).mpr h
    have r := Unknown.restores v t
    refine ⟨(u,t),p.included u (scan b) q,?_⟩
    simp [cut,r,v,List.isSuffixOf_iff_suffix,String.data_append,m]

theorem distinct (w : String) : (p.parse w).Nodup := Unknown.nodup _

def Separated (r : K → K → Prop) :=
  ∀ a ∈ p.index, ∀ b ∈ p.index, a.2.data.isSuffixOf b.2.data = true →
    a.2 = b.2 ∧ r a.1 b.1

omit [DecidableEq K] in
theorem separate {r : K → K → Prop} (rel : ∀ u v, r u v → r v u)
    (h : p.Separated r) {w s t : String} {u v : K}
    (a : p.Analysis w s u) (b : p.Analysis w t v) : s = t ∧ r u v := by
  obtain ⟨d,hd,m⟩ := a
  obtain ⟨f,hf,q⟩ := b
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  obtain ⟨y,hy,e⟩ := List.mem_map.mp q
  have i := p.included u (scan d) hx
  have j := p.included v (scan f) hy
  have g := congrArg String.data e
  simp only [String.data_append] at g
  have l : y.data <:+ d.data ++ x.data := ⟨f.data,g⟩
  have eq : x = y ∧ r u v := by
    rcases List.suffix_or_suffix_of_suffix l (List.suffix_append _ _) with z|z
    · obtain ⟨k,p⟩ := h _ j _ i (List.isSuffixOf_iff_suffix.mpr z)
      exact ⟨k.symm,rel _ _ p⟩
    · exact h _ i _ j (List.isSuffixOf_iff_suffix.mpr z)
  obtain ⟨rfl,k⟩ := eq
  obtain rfl := String.ext (List.append_cancel_right g.symm)
  exact ⟨String.ext (hd.1.trans hf.1.symm),k⟩

end Reader
end Panini.Whole
