import Panini.Whole.VisargaStemExplain

/-!
# The sharp six-reading bound survives the enlarged alphabet

If a word previously had any reading we can transport the earlier
bound. Otherwise every reading is ordinary and is constrained by
one of the previously checked ending classes.
-/

namespace Panini.Whole.VisargaStem
open Batch Grammar Integration
open Capacity (Fits key codes bound_by_cover obliques)
open Unknown (Reading)

theorem representation (w : String) (old : Unknown.identify w = [])
    (r : Reading) (a : r ∈ identify w) :
    ∃ s b t, Base s b ∧ w = b ++ t ∧ Fits w t ∧
      r ∈ (codes (key t)).map (Capacity.read w) := by
  obtain ⟨e,c,n⟩ := r
  rw [readings] at a
  cases e with
  | alternating r =>
    have h := (Unknown.identify_iff (.alternating r) c n w).mpr a
    rw [old] at h
    contradiction
  | ordinary s g =>
    obtain ⟨b,k,h⟩ := (form s g c n w).mp a
    obtain ⟨t,l,rfl⟩ := List.mem_map.mp h
    refine ⟨s,b,t,k,rfl,⟨Collision.covers _ _ _ _ _ l,?_⟩,List.mem_map.mpr ⟨_,Capacity.covers _ _ _ _ _ l,?_⟩⟩
    · exact ⟨b.data,(String.data_append _ _).symm⟩
    · simp [Capacity.read,Unknown.restore,String.data_append,List.take_left,← k.1]

theorem maximum (w : String) :
    (identify w).length ≤ 6 ∧
    ((identify w).length = 6 → ∃ s b, Base s b ∧ w = b ++ "ābhyām") := by
  by_cases old : Unknown.identify w = []
  · by_cases h : identify w = []
    · simp [h]
    obtain ⟨r,k⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨s,b,t,a,e,f,_⟩ := representation w old r k
    have subset : identify w ⊆ (codes (key t)).map (Capacity.read w) := by
      intro u j
      obtain ⟨_,_,_,_,_,g,p⟩ := representation w old u j
      rw [Capacity.same f g]
      exact p
    have le := bound_by_cover (distinct w) _ subset
    rw [List.length_map] at le
    obtain ⟨cap,only⟩ := Capacity.limit _ f.1
    exact ⟨Nat.le_trans le cap,fun m => ⟨s,b,a,by rw [e,only (by omega)]⟩⟩
  · rw [conservative w old]
    obtain ⟨p,q⟩ := Capacity.maximum w
    refine ⟨p,fun h => ?_⟩
    obtain ⟨s,b,j,e⟩ := q h
    exact ⟨s,b,((ordinary ..).mp ((Nominal.parse_iff ..).mp j)).1,e⟩

theorem sharp (w : String) :
    (explain w).length ≤ 6 ∧
    ((explain w).length = 6 ↔ ∃ s b, Base s b ∧ w = b ++ "ābhyām") := by
  rw [← List.length_map (f := Prod.fst), project]
  obtain ⟨u,v⟩ := maximum w
  refine ⟨u,v,?_⟩
  rintro ⟨s,b,k,rfl⟩
  have subset : obliques s ⊆ identify (b ++ "ābhyām") := by
    intro r hr
    simp only [obliques,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at hr
    obtain ⟨g,_,rfl|rfl|rfl⟩ := hr
    all_goals
      rw [readings,analyze,form]
      refine ⟨b,k,?_⟩
      simp only [Paradigm.forms,Paradigm.tails,Paradigm.endings,Nominal.table_agrees]
      cases g <;> cases (Retroflex.nasalAfter b == 'R') <;> exact List.mem_cons_self
  have nd : (obliques s).Nodup := by simp [obliques]
  exact Nat.le_antisymm u (bound_by_cover nd _ subset)

theorem attained : (explain "duḥkhābhyām").length = 6 :=
  (sharp _).2.mpr ⟨"duḥkha","duḥkh",(reads ..).mp rfl,rfl⟩

end Panini.Whole.VisargaStem
