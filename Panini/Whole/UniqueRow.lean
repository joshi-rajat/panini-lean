/-!
# Recover one row from its entire output table

Rows may have many spellings. No spelling occurs twice in the combined
table. Under that condition filtering by a recognized word recovers
its unique originating row.
-/

namespace Panini.Whole.UniqueRow
variable {α : Type}

theorem singleton {l : List α} {c : α} (u : l.Nodup)
    (h : ∀ x, x ∈ l ↔ x = c) : l = [c] := by
  cases l with
  | nil => exact False.elim (List.not_mem_nil ((h c).mpr rfl))
  | cons b xs =>
    have e := (h b).mp List.mem_cons_self
    cases xs with
    | nil => rw [e]
    | cons y ys =>
      have f := (h y).mp (by simp)
      exact False.elim ((List.nodup_cons.mp u).1 (by simp [e,f]))

theorem recover (rows : List α) (spell : α → List String)
    (distinct : (rows.flatMap spell).Nodup) (w : String) (r : α) (listed : r ∈ rows) :
    rows.filter (fun x => (spell x).contains w) = [r] ↔ w ∈ spell r := by
  let hits := rows.filter fun x => (spell x).contains w
  have hp := (List.pairwise_flatMap.mp distinct).2.filter (fun x => (spell x).contains w)
  have mem (x : α) : x ∈ hits → w ∈ spell x :=
    fun h => List.contains_iff.mp (List.mem_filter.mp h).2
  have back : r ∈ hits ↔ w ∈ spell r := by simp [hits,listed]
  change hits = [r] ↔ _
  rw [← back]
  change List.Pairwise _ hits at hp
  cases e : hits with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp [eq_comm]
    | cons y ys =>
      rw [e,List.pairwise_cons] at hp
      exact False.elim (hp.1 y (by simp) w (mem _ (by simp [e])) w (mem _ (by simp [e])) rfl)

end Panini.Whole.UniqueRow
