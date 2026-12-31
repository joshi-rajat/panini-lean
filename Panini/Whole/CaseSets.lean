import Panini.Whole.Lexical

/-!
# The maximal sets of cases compatible with a spelling

Forget the stem, the gender and the number. Retain the full set of case
labels, including hypothetical short-a candidates. In this deliberately
open spelling model five examples suffice to witness every possible
co-occurrence of cases.
-/

namespace Panini.Whole.CaseSets
open Batch Grammar Integration Unknown Nouns Capacity
open B063 (Case Count)

def examples : List (String × List Case) := [
  ("rājñaḥ",[.nom,.acc,.abl,.gen]),
  ("rājabhyām",[.instr,.dat,.abl]),
  ("rājñe",[.nom,.acc,.dat,.loc]),
  ("rājabhyaḥ",[.nom,.dat,.abl]),
  ("rājñoḥ",[.gen,.loc])]

def possible (w : String) (c : Case) :=
  ∃ e n, (e,c,n) ∈ identify w

def labels (w : String) :=
  Cases.allCases.filter fun c => (identify w).any fun r => r.2.1 == c

theorem labels_iff (w : String) (c : Case) : c ∈ labels w ↔ possible w c := by
  simp [labels,Cases.all,List.any_eq_true,Prod.exists,possible]

def coversAll (xs : List Case) :=
  examples.any fun b => xs.all (fun c => b.2.contains c)

theorem covers_iff (xs : List Case) :
    coversAll xs = true ↔ ∃ p ∈ examples, xs ⊆ p.2 := by
  simp [coversAll,List.any_eq_true,List.all_eq_true,List.subset_def]

theorem ordinary :
    ∀ t ∈ Collision.inventory, coversAll ((codes (key t)).map (·.2.2.1)) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
theorem with_alternation :
    ∀ g ∈ grid, coversAll ((envelope g.1).map (·.2.1)) = true := by
  decide +kernel

theorem cover_cases (w : String) : ∃ p ∈ examples, labels w ⊆ p.2 := by
  by_cases alt : ∃ r c n, (Entry.alternating r,c,n) ∈ identify w
  · obtain ⟨r,c,n,h⟩ := alt
    obtain ⟨p,m,k⟩ := (covers_iff _).mp (with_alternation _ (alternating h))
    refine ⟨p,m,?_⟩
    intro d hd
    obtain ⟨e,t,v⟩ := (labels_iff _ _).mp hd
    exact k (List.mem_map.mpr ⟨_,cover w v,rfl⟩)
  by_cases nil : identify w = []
  · exact ⟨_,List.mem_cons_self,by simp [labels,nil,Cases.allCases]⟩
  obtain ⟨⟨e,c,n⟩,h⟩ := List.exists_mem_of_ne_nil _ nil
  cases e with
  | alternating r => exact (alt ⟨r,c,n,h⟩).elim
  | ordinary stem g =>
    obtain ⟨u,f,_⟩ := represent h
    obtain ⟨p,m,k⟩ := (covers_iff _).mp (ordinary u f.1)
    refine ⟨p,m,?_⟩
    intro d hd
    obtain ⟨e,t,v⟩ := (labels_iff _ _).mp hd
    cases e with
    | alternating r => exact (alt ⟨r,d,t,v⟩).elim
    | ordinary y j =>
      obtain ⟨a,fa,ma⟩ := represent v
      rw [same fa f] at ma
      obtain ⟨⟨l,g',d',t'⟩,mi,eq⟩ := List.mem_map.mp ma
      exact k (List.mem_map.mpr ⟨_,mi,congrArg (fun r : Reading => r.2.1) eq⟩)


set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem witnessed : ∀ p ∈ examples, labels p.1 = p.2 := by decide +kernel

theorem incomparable : ∀ p ∈ examples, ∀ q ∈ examples, p.2 ⊆ q.2 → p = q := by
  simp only [List.subset_def]
  decide +kernel

end Panini.Whole.CaseSets
