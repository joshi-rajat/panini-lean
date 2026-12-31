import Panini.Whole.Capacity

/-!
# A sharp bound across both lexical families

For a word with an alternating analysis, first list its lexical cells
from the finite table. Add the compatible ordinary cells for each
ending that actually occurs as a suffix of the proposed word.
-/

namespace Panini.Whole.Capacity
open Batch Grammar Integration Nouns Unknown
open Derivation.StemAlternation (forms Lexeme)
open B063 (Case Count)

def grid : List (String × Reading) :=
  six.flatMap fun r => B063.allCells.flatMap fun cn =>
    (forms r cn.1 cn.2).map fun w => (w,.alternating r,cn)

def known (w : String) :=
  (grid.filter fun e => e.1 == w).map Prod.snd

def refineCodes (t : String) : List Code :=
  if t = "aḥ" then [(2,.masc,.nom,.sg)]
  else if t = "ebhyaḥ" then both 6 .dat .pl ++ both 6 .abl .pl
  else codes t

def extra (w : String) :=
  (Collision.inventory.filter fun t => t.data.isSuffixOf w.data).flatMap fun t =>
    (refineCodes t).map (read w)

def envelope (w : String) := known w ++ extra w

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem check_grid :
    ∀ x ∈ grid, (envelope x.1).length < 6 := by decide +kernel

theorem alternating {w : String} {r : Lexeme} {c : Case} {n : Count}
    (h : (Entry.alternating r,c,n) ∈ identify w) :
    (w,Entry.alternating r,c,n) ∈ grid := by
  rw [identify_iff] at h
  have k : (c,n) ∈ B063.allCells ∧ w ∈ forms r c n :=
    by simpa [analyze,Derivation.StemAlternation.analyse] using h
  have hr : r ∈ six := by cases r <;> rename_i r <;> cases r <;> decide
  exact List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr
    ⟨(c,n),k.1,List.mem_map.mpr ⟨w,k.2,rfl⟩⟩⟩

theorem refined (g : Paradigm.Gender) (live : Bool) (c : Case) (n : Count) :
    ∀ t ∈ Paradigm.tails g live c n, (t.data.length,g,c,n) ∈ refineCodes t := by
  cases g <;> cases live <;> cases c <;> cases n <;> decide +kernel

theorem cover (w : String) : identify w ⊆ envelope w := by
  rintro ⟨e,c,n⟩ h
  cases e with
  | alternating r =>
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨alternating h,by simp⟩,rfl⟩
  | ordinary s g =>
    apply List.mem_append_right
    cases hs : Retroflex.base? s with
    | none => simp [identify_iff,analyze,Paradigm.analyze,hs] at h
    | some b =>
      rw [Collision.inverse_form hs] at h
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      have suff : t.data <:+ (b ++ t).data := ⟨b.data,(String.data_append _ _).symm⟩
      exact List.mem_flatMap.mpr ⟨t,List.mem_filter.mpr
        ⟨Collision.covers g _ c n _ ht,List.isSuffixOf_iff_suffix.mpr suff⟩,
        List.mem_map.mpr ⟨_,refined g _ c n _ ht,by simp [read,restores hs]⟩⟩

theorem maximum (w : String) :
    (identify w).length ≤ 6 ∧
    ((identify w).length = 6 → ∃ s b, Retroflex.base? s = some b ∧ w = b ++ "ābhyām") := by
  by_cases h : ∃ r c n, (Entry.alternating r,c,n) ∈ identify w
  · obtain ⟨r,c,n,h⟩ := h
    have lt : (envelope w).length < 6 := check_grid _ (alternating h)
    have bd := bound_by_cover (l := identify w) (nodup _) _ (cover w)
    exact ⟨by omega,fun eq => by omega⟩
  · exact open_bound w (fun r c n k => h ⟨r,c,n,k⟩)

-- connects: Panini.Whole.Unknown | Panini.Whole.Capacity | sharp | Every input in the open inverse has at most six distinct analyses. The bound is attained exactly at the supported ordinary dual in ābhyām.
theorem sharp (w : String) :
    (identify w).length ≤ 6 ∧ ((identify w).length = 6 ↔
      ∃ s b, Retroflex.base? s = some b ∧ w = b ++ "ābhyām") := by
  obtain ⟨bound,eq⟩ := maximum w
  refine ⟨bound,eq,?_⟩
  rintro ⟨s,b,h,rfl⟩
  exact Nat.le_antisymm bound (six_obliques h)

theorem attained : (identify "rāmābhyām").length = 6 :=
  (sharp _).2.mpr ⟨"rāma","rām",rfl,rfl⟩

end Panini.Whole.Capacity
