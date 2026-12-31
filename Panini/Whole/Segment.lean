import Panini.Whole.CompoundText

/-!
# Recovering lexical boundaries

The resource is an unordered list of possible word occurrences.
Homographs may have different senses, IDs or numbers. Each proposed
piece has to pass the lexical check. Reuse of an ID will be checked
separately when we build the grammatical structures.
-/

namespace Panini.Whole.CompoundText
open Nested

structure Bank where
  lexicon : Lexicon
  entries : List Token

def segments (b : Bank) (s : List Char) : List (List Token) :=
  if _z : s = [] then [[]] else
    b.entries.flatMap fun v =>
      if _ : good (word b.lexicon v) = true ∧ 0 < v.stem.data.length ∧
          v.stem.data.isPrefixOf s = true then
        (segments b (s.drop v.stem.data.length)).map (v :: ·)
      else []
termination_by s.length
decreasing_by
  rw [List.length_drop]
  have := List.length_pos_iff.mpr _z
  omega

def Known (b : Bank) (ts : List Token) := ∀ v ∈ ts, v ∈ b.entries

def letters (ts : List Token) := ts.flatMap fun v => v.stem.data

theorem width_two {l : Lexicon} {v : Token} (e : Good (word l v)) :
    2 ≤ v.stem.data.length := by
  obtain ⟨w,m,n,_⟩ := e.2.1
  change v.stem.data = _ at m
  rw [m,List.length_append,List.length_singleton]
  have := List.length_pos_iff.mpr n
  omega

theorem piece_bound {l : Lexicon} {ts : List Token} (h : Vocabulary l ts) :
    2 * ts.length ≤ (letters ts).length := by
  induction ts with
  | nil => simp
  | cons v ts ih =>
    have a := width_two (h v List.mem_cons_self)
    have d := ih (fun t m => h t (List.mem_cons_of_mem _ m))
    simp only [letters,List.flatMap_cons,List.length_append,List.length_cons] at d ⊢
    omega

theorem start (b : Bank) (s : List Char) :
    [] ∈ segments b s ↔ s = [] := by
  rw [segments]
  split
  · simp_all
  · rename_i z
    rw [iff_false_intro z,iff_false]
    intro k
    obtain ⟨v,_,m⟩ := List.mem_flatMap.mp k
    split at m <;> simp at m

theorem step (b : Bank) (s : List Char) (v : Token) (vs : List Token) :
    v :: vs ∈ segments b s ↔ v ∈ b.entries ∧ Good (word b.lexicon v) ∧
      ∃ r, v.stem.data ++ r = s ∧ vs ∈ segments b r := by
  rw [segments]
  constructor
  · intro m
    split at m
    · simp at m
    · obtain ⟨a,k,q⟩ := List.mem_flatMap.mp m
      split at q
      · rename_i h
        obtain ⟨ts,mt,e⟩ := List.mem_map.mp q
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        exact ⟨k,(good_iff _).mp h.1,_,List.prefix_iff_eq_append.mp
          (List.isPrefixOf_iff_prefix.mp h.2.2),mt⟩
      · simp at q
  · rintro ⟨k,h,r,rfl,m⟩
    have a := width_two h
    have nz : v.stem.data ++ r ≠ [] := List.length_pos_iff.mp (by
      rw [List.length_append]; omega)
    rw [dif_neg nz]
    apply List.mem_flatMap.mpr
    refine ⟨v,k,?_⟩
    rw [dif_pos ⟨(good_iff _).mpr h,by omega,List.isPrefixOf_iff_prefix.mpr
      (List.prefix_append _ _)⟩,List.drop_left]
    exact List.mem_map_of_mem m

theorem segments_iff (b : Bank) (s : List Char) (ts : List Token) :
    ts ∈ segments b s ↔ Known b ts ∧ Vocabulary b.lexicon ts ∧ letters ts = s := by
  induction ts generalizing s with
  | nil => simp [start,Known,Vocabulary,letters,eq_comm]
  | cons v ts ih =>
    rw [step]
    simp only [ih,Known,Vocabulary,List.forall_mem_cons,letters,List.flatMap_cons]
    constructor
    · rintro ⟨k,h,_,rfl,k',h',rfl⟩
      exact ⟨⟨k,k'⟩,⟨h,h'⟩,rfl⟩
    · rintro ⟨⟨k,k'⟩,⟨h,h'⟩,rfl⟩
      exact ⟨k,h,_,rfl,k',h',rfl⟩

end Panini.Whole.CompoundText
