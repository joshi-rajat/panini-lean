import Panini.Whole.CarrierClause

/-!
# Exact cardinality, including hidden histories

The possessive pass may issue several different suffixes. Only one
is matup. Even repeated observations therefore cannot duplicate a
sentence. Do not deduplicate predicted sentences after the fact.
-/

namespace Panini.Whole.Carrier

theorem once (x : Gomati.Claim) : (Gomati.words x).Nodup := by
  unfold Gomati.words Gomati.generate
  rw [Possess.outputs_eq,List.filterMap_map]
  refine List.Pairwise.filterMap _ ?_ (Possess.finite_choices _).2
  intro a b h s ha t hb
  simp only [Function.comp_apply,Option.mem_def,Option.ite_none_right_eq_some,
    Bool.and_eq_true,beq_iff_eq,Possess.prepare] at ha hb
  exact (h (ha.1.1.trans hb.1.1.symm)).elim

theorem single (x : Gomati.Claim) (h : Gomati.Holds x) :
    Gomati.words x = [x.item.expected] := by
  have n := once x
  have z := (Gomati.exact x _).mpr ⟨h,rfl⟩
  cases e : Gomati.words x with
  | nil => simp [e] at z
  | cons w rest =>
    have y := ((Gomati.exact x w).mp (by simp [e])).2
    rw [e,List.nodup_cons] at n
    have r : rest = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro k m
      have v := ((Gomati.exact x k).mp (by simp [e,m])).2.trans y.symm
      exact n.1 (v ▸ m)
    rw [r,y]

def pack (x : Input) (k : Lyap.Suffix) : Trace × String :=
  ((k,x.owner.item.expected,phrase k),text x.owner.item.expected (phrase k))

theorem predict (x : Input) (h : Eligible x) :
    run x = if x.vedic then [pack x .ktva,pack x .lyap] else [pack x .lyap] := by
  obtain ⟨r,d,a,j⟩ := h
  rw [run,if_pos ((permits x j).mpr ⟨d,a⟩),Prakrtya.words _ _ _ j,single _ r]
  cases x.vedic <;> rfl

theorem rejects (x : Input) (h : ¬ Eligible x) : run x = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨t,w⟩ b
  exact h ((exact _ _ _).mp b).1

theorem counts (x : Input) :
    (grammar.outputs x).Nodup ∧ (run x).length ≤ 2 ∧
    ((run x).length = 2 ↔ Eligible x ∧ x.vedic = true) ∧
    ((run x).length = 1 ↔ Eligible x ∧ x.vedic = false) := by
  change ((run x).map Prod.snd).Nodup ∧ _
  by_cases h : Eligible x
  · rw [predict x h]
    cases v : x.vedic <;> simp [h,pack,phrase,text]
    cases x.owner.item <;> decide
  · simp [rejects x h,h]

end Panini.Whole.Carrier
