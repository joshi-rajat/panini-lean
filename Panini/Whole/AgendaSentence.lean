import Panini.Whole.AgendaUnique

/-!
# Substitution of a scheduler in the complete sentence

A change to the evaluation strategy can permute results. Prove
that even their multiplicities are preserved, for every input.
The strategy may be chosen afresh from the earlier suffix history.
-/

namespace Panini.Whole.Agenda
open Integration

private theorem count {α : Type} [DecidableEq α] (x : α) (l : List α)
    (h : l.Nodup) : l.count x = if x ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨q,t⟩ := List.nodup_cons.mp h
    by_cases k : y = x
    · subst y
      simp [List.count_cons,q,List.count_eq_zero.mpr q]
    · simp [List.count_cons,k,Ne.symm k,ih t]

theorem permutation (p : Strategy) (r : Bhuj.Scene) : (run p r).Perm (Bhuj.run r) := by
  have d : (Bhuj.run r).Nodup := by
    rw [Bhuj.run,List.Nodup,List.pairwise_map]
    exact (Bhuj.once ..).imp fun h e => h (Prod.mk.inj e).1
  apply List.perm_iff_count.mpr
  rintro ⟨cs,w⟩
  rw [count _ _ (once ..),count _ _ d]
  by_cases h : Bhuj.Derives r.main r.blocks cs w
  · rw [if_pos ((exact ..).mpr h),if_pos ((Bhuj.exact ..).mpr h)]
  · rw [if_neg (mt (exact ..).mp h),if_neg (mt (Bhuj.exact ..).mp h)]

abbrev Policy := Carrier.Trace → Strategy

def sentences (p : Policy) (x : Trip.Request) :=
  (Carrier.run x.lead).flatMap fun a =>
    (run (p a.1) (Trip.onward x)).map (Trip.join a)

-- connects: Panini.Whole.AgendaUnique | Panini.Whole.TripClause | exchange | A choice of adaptive schedule after the initial clause does not alter trace or spelling multiplicities.
theorem exchange (p : Policy) (x : Trip.Request) : (sentences p x).Perm (Trip.run x) := by
  unfold sentences Trip.run
  induction Carrier.run x.lead with
  | nil => exact .refl _
  | cons a s ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact ((permutation ..).map _).append ih

theorem derives (p : Policy) (x : Trip.Request) (t : Trip.Trace) (w : String) :
    (t,w) ∈ sentences p x ↔ Trip.Derives x t w :=
  (exchange p x).mem_iff.trans (Trip.exact ..)

theorem number (p : Policy) (x : Trip.Request) (h : Trip.Eligible x) :
    ((sentences p x).map Prod.snd).Nodup ∧
    (sentences p x).length = Trip.factor x * 5 ^ Bhuj.repetitions x.blocks := by
  have d := Trip.count x h
  have e := (exchange p x).map Prod.snd
  exact ⟨e.nodup_iff.mpr d.1,(List.length_map ..).symm.trans (e.length_eq.trans d.2)⟩

theorem steps (p : Strategy) (r : Bhuj.Scene) (a : Bhuj.Accepts r.main r.blocks)
    (tr : History) (s : State)
    (m : (tr,s) ∈ Engine.runs (system r.main p) (initial r.blocks)) :
    tr.length = r.blocks.length := by
  have e (bs : List Bhuj.Block) : rank (initial bs) = bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      change rank ((b,none)::initial bs) = _
      simp [rank,ih,Nat.add_comm]
  exact (finishes (Engine.mem_runs.mp m) ((ready ..).mpr a)).1.trans (e _)

end Panini.Whole.Agenda
