import Panini.Whole.IkChainSearch
import Panini.Whole.LineFactorial

/-!
# Accounting for every schedule once

Count full histories, not just results. Bound the branching by the
number of vowels minus one. Adjacency of consonants cannot contribute
any additional move. Each continuation has one fewer vowel.
-/

namespace Panini.Whole.IkChain
open Batch B126 TimedIk
open Line (factorial)

theorem separate (w : Form) : (sites w).Nodup := by
  induction w with
  | nil => simp [sites]
  | cons a rest ih =>
    cases rest with
    | nil => simp [sites]
    | cons b t =>
      rw [sites,List.nodup_cons]
      constructor
      · simp
      · rw [List.Nodup,List.pairwise_map]
        apply List.Pairwise.imp _ ih
        rintro ⟨p,u⟩ ⟨q,v⟩ ne eq
        simp at eq
        exact ne (Prod.ext eq.1 eq.2)

theorem origin {r : Site} {m : Move} (e : m ∈ assess r) : m.site = r := by
  simp [assess] at e
  obtain ⟨_,_,rfl⟩ := e
  rfl

theorem distinct (w : Form) : (choices w).Nodup := by
  rw [choices,List.Nodup,List.pairwise_filterMap]
  refine (separate w).imp ?_
  rintro a b ne x p y q rfl
  exact ne ((origin p).symm.trans (origin q))

theorem unfold_run {w : Form} (e : choices w ≠ []) :
    search w = (choices w).flatMap fun m => (search m.target).map (prepend m) := by
  rw [search,if_neg e,List.flatMap_def,List.flatMap_def,
    List.attach_map_val (f := fun m => (search m.target).map (prepend m))]

theorem no_duplicates (w : Form) : (search w).Nodup := by
  induction w using termination.induction with
  | h w ih =>
    by_cases k : choices w = []
    · rw [search,if_pos k]
      simp
    rw [unfold_run k,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro m hm
      rw [List.pairwise_map]
      refine (ih _ ⟨m,(step_iff ..).mp hm,rfl⟩).imp ?_
      rintro ⟨l,a⟩ ⟨r,b⟩ ne e
      apply ne
      simpa [prepend] using e
    · refine (distinct w).imp ?_
      intro m n ne u hu v hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      exact fun e => ne (List.cons.inj (Prod.mk.inj e).1).1

theorem size_step (a b : Phone) (w : Form) :
    (choices (a :: b :: w)).length =
      (choices (b :: w)).length + (if (offer? a b).isSome then 1 else 0) := by
  let lift (r : Site) : Site := (a :: r.1,r.2)
  let change (m : Move) : Move := ⟨lift m.site,m.history⟩
  have e : ((sites (b :: w)).map lift).filterMap assess =
      (choices (b :: w)).map change := by
    rw [List.filterMap_map,choices,List.map_filterMap]
    congr 1
    funext r
    unfold Function.comp assess
    simp [change,lift,Function.comp_def]
  rw [choices,sites,List.filterMap_cons]
  dsimp only [lift] at e
  rw [e]
  cases h : offer? a b <;> simp [assess,h]

theorem count_bound (w : Form) : (choices w).length ≤ vowels w - 1 := by
  induction w with
  | nil => simp [choices,sites]
  | cons a rest ih =>
    cases rest with
    | nil => simp [choices,sites]
    | cons b w =>
      rw [size_step]
      cases e : offer? a b with
      | none =>
        simp [vowels,List.countP_cons] at ih ⊢
        omega
      | some h =>
        obtain ⟨x,z,_,rfl,rfl,_⟩ := (offer_iff ..).mp e
        simp [vowels,List.countP_cons,vowel] at ih ⊢
        omega

end Panini.Whole.IkChain
