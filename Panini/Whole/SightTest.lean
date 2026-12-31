import Panini.Whole.SightCriterion

/-!
# From existence of a reversal to a test for every sentence

For these two direct cases the forms are single-valued. Combine this
with the independent controller test to eliminate existential search.
-/

namespace Panini.Whole.Sight
open Batch Grammar Derivation
open B063 (Case Count)

private theorem singleton {l : List String} {u v : String} (h : l.length = 1)
    (a : u ∈ l) (b : v ∈ l) : u = v := by
  obtain ⟨s,rfl⟩ := List.length_eq_one_iff.mp h
  exact (List.mem_singleton.mp a).trans (List.mem_singleton.mp b).symm

theorem single (p : Participant) (c : Case) (d : c = .nom ∨ c = .acc)
    {u v : String} (a : Names p c u) (b : Names p c v) : u = v := by
  obtain ⟨n,h,f⟩ := a
  obtain ⟨m,k,g⟩ := b
  obtain rfl := Construction.number_unique h k
  cases e : p.noun with
  | ordinary stem sex =>
    rw [e] at f g
    cases r : Integration.Retroflex.base? stem with
    | none => simp [Nouns.analyze,Paradigm.analyze,r] at f
    | some base =>
      simp only [Nouns.analyze,Paradigm.analyze,r,Paradigm.mem_search_iff] at f g
      refine singleton ?_ f g
      rcases d with rfl|rfl <;> simp [Paradigm.alternatives]
  | alternating r =>
    rw [e] at f g
    have all : (c,n) ∈ B063.allCells := by cases c <;> cases n <;> decide
    simp [Nouns.analyze,StemAlternation.analyse,all] at f g
    refine singleton ?_ f g
    rcases d with rfl|rfl <;> simp [StemAlternation.form_count]

theorem unique (x : Scene) (a : Side) {w u : Sentence}
    (h : w ∈ run x a) (g : u ∈ run x a) : w = u := by
  obtain ⟨_,⟨_,n,k,e⟩,t,b⟩ := (exact ..).mp h
  obtain ⟨_,⟨_,m,l,f⟩,v,s⟩ := (exact ..).mp g
  obtain rfl := Construction.number_unique k l
  exact Prod.ext (single x.first _ (by cases a <;> decide) t v)
    (Prod.ext (single x.second _ (by cases a <;> decide) b s) (e.trans f.symm))

def reversible (x : Scene) :=
  x.first.count == 2 && x.second.count == 2 ||
    (match x.first.noun,x.second.noun with
    | .ordinary _ .neuter,.ordinary _ .neuter =>
      (x.first.count == 1 && x.second.count == 1) ||
        (decide (3 ≤ x.first.count) && decide (3 ≤ x.second.count))
    | _,_ => false)

theorem condition (x : Scene) :
    reversible x = true ↔
      x.first.count = 2 ∧ x.second.count = 2 ∨
      Neuter x.first.noun ∧ Neuter x.second.noun ∧ SameNumber x.first x.second := by
  rw [numbers]
  unfold reversible
  cases x.first.noun with
  | alternating => simp [Neuter]
  | ordinary s g =>
    cases g with
    | masc => simp [Neuter]
    | neuter =>
      cases x.second.noun with
      | alternating => simp [Neuter]
      | ordinary t k =>
        cases k <;> simp [Neuter]
        omega

-- connects: Panini.Whole.SightCriterion | Panini.Whole.SightSentence | every | Eliminate all three spellings from the ambiguity test once a valid analysis is known.
theorem every (x : Scene) (w : Sentence) (a : Side) (h : w ∈ run x a) :
    analyses x w = [.first,.second] ↔ reversible x = true := by
  rw [condition]
  constructor
  · intro d
    exact ((criterion x).mp ⟨w,d⟩).2
  · intro d
    obtain ⟨u,b⟩ := (criterion x).mpr ⟨(progress x a).mpr ⟨w,h⟩,d⟩
    have k : a ∈ analyses x u := by rw [b]; cases a <;> decide
    have e := unique x a h ((exact ..).mpr ((reads ..).mp k))
    rwa [e]

end Panini.Whole.Sight
