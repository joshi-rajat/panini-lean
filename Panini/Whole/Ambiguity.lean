import Panini.Whole.CaseSets

/-!
# Which case distinctions can survive unknown vocabulary?
-/

namespace Panini.Whole.CaseSets
open Batch
open B063 (Case)

def Maximal (cs : List Case) := (∃ w, labels w = cs) ∧
  ∀ w, cs ⊆ labels w → labels w ⊆ cs

theorem sample {w : String} {cs : List Case} (h : (w,cs) ∈ examples) :
    labels w = cs := witnessed (w,cs) h

-- connects: Panini.Whole.CaseSets | Panini.Whole.Unknown | classification | Classify all maximal sets of simultaneous case labels on arbitrary input words in the spelling model.
theorem classification (cs : List Case) :
    Maximal cs ↔ ∃ w, (w,cs) ∈ examples := by
  constructor
  · rintro ⟨⟨w,rfl⟩,m⟩
    obtain ⟨⟨v,l⟩,h,k⟩ := cover_cases w
    have e := sample h
    have f : labels w ⊆ labels v := by rw [e]; exact k
    have g := m v f
    have same : labels v = labels w := by
      apply List.filter_congr
      intro c hc
      rw [Bool.eq_iff_iff]
      exact ⟨fun a => (List.mem_filter.mp (g (List.mem_filter.mpr ⟨hc,a⟩))).2,
        fun a => (List.mem_filter.mp (f (List.mem_filter.mpr ⟨hc,a⟩))).2⟩
    exact ⟨v,by rw [← same,e]; exact h⟩
  · rintro ⟨w,h⟩
    refine ⟨⟨w,sample h⟩,?_⟩
    intro v k
    obtain ⟨p,m,q⟩ := cover_cases v
    have co := incomparable (w,cs) h p m (fun _ a => q (k a))
    rw [← co] at q
    exact q

def coexist (c d : Case) :=
  examples.any fun p => p.2.contains c && p.2.contains d

theorem coexist_iff (c d : Case) :
    coexist c d = true ↔ ∃ w, possible w c ∧ possible w d := by
  simp only [coexist,List.any_eq_true,Bool.and_eq_true,List.contains_iff,← labels_iff]
  constructor
  · rintro ⟨⟨w,l⟩,h,a,b⟩
    exact ⟨w,by rw [sample h]; exact ⟨a,b⟩⟩
  · rintro ⟨w,a,b⟩
    obtain ⟨p,m,h⟩ := cover_cases w
    exact ⟨p,m,h a,h b⟩

def forbidden : List (Case × Case) := [
  (.nom,.instr),(.acc,.instr),(.instr,.gen),(.instr,.loc),(.dat,.gen),(.abl,.loc)]

theorem excluded (c d : Case) :
    (¬∃ w, possible w c ∧ possible w d) ↔
      (c,d) ∈ forbidden ∨ (d,c) ∈ forbidden := by
  rw [← coexist_iff]
  cases c <;> cases d <;> decide +kernel

theorem separates {w : String} (a : possible w .acc) (b : possible w .instr) : False :=
  ((excluded .acc .instr).mpr (by decide)) ⟨w,a,b⟩

theorem ceiling (w : String) : (labels w).length ≤ 4 := by
  obtain ⟨p,m,h⟩ := cover_cases w
  have nd : (labels w).Nodup := (show Cases.allCases.Nodup by decide).filter _
  have lim : ∀ p ∈ examples, p.2.length ≤ 4 := by decide
  exact Nat.le_trans (Capacity.bound_by_cover nd _ h) (lim p m)

theorem attained : (labels "rājñaḥ").length = 4 := by
  rw [sample (cs := [.nom,.acc,.abl,.gen]) (by decide)]
  rfl

end Panini.Whole.CaseSets
