import Panini.Whole.RuArguments

/-!
# Exactly zero, one or five answers for an unknown ordinary noun

An unrestricted plural analysis always brings along all four
plural readings and the longer hypothetical singular stem.
-/

namespace Panini.Whole.Ru.Noun
open Batch Nominal Construction
open B063 (Case Count)
open Grammar.Paradigm (Gender)

open Integration Certified.CaseAssignment

def Plural (a : Policy) (r : Right) (w : String) :=
  ∃ s g c, (s,g,c,Count.pl) ∈ bare a r w

theorem longer {s b : String} (v : BaseOf s b) :
    BaseOf (b ++ "ebhya") (b ++ "ebhy") := by
  obtain ⟨_,k,l⟩ := v
  refine ⟨by simp [String.data_append],by simp [String.data_append],?_⟩
  intro y h
  rw [String.data_append] at h
  have ok : ∀ x ∈ "ebhy".data, x ∈ Retroflex.alphabet := by decide
  exact (List.mem_append.mp h).elim (l y) (ok y)

def five (b s : String) : List Analysis :=
  [(b ++ "ebhya",.masc,.nom,.sg),(s,.masc,.dat,.pl),(s,.neuter,.dat,.pl),
   (s,.masc,.abl,.pl),(s,.neuter,.abl,.pl)]

theorem together {a r w} (p : Plural a r w) : (bare a r w).length = 5 := by
  obtain ⟨s,g,c,m⟩ := p
  obtain ⟨b,h,_,_,k⟩ := (entry ..).mp m
  have nom : (b ++ "ebhya",Gender.masc,Case.nom,Count.sg) ∈ bare a r w :=
    (entry ..).mpr ⟨b ++ "ebhy",longer h,trivial,.inl ⟨rfl,rfl,rfl⟩,k⟩
  have both (g : Gender) (c : Case) (q : c = .dat ∨ c = .abl) :
      (s,g,c,Count.pl) ∈ bare a r w :=
    (entry ..).mpr ⟨b,h,trivial,.inr ⟨q,rfl⟩,k⟩
  have m5 : (five b s).Nodup := by simp [five]
  apply Nat.le_antisymm (budget ..)
  change (five b s).length ≤ _
  apply Capacity.bound_by_cover m5
  simp only [five,List.cons_subset,List.nil_subset,and_true]
  exact ⟨nom,both _ _ (.inl rfl),both _ _ (.inl rfl),both _ _ (.inr rfl),both _ _ (.inr rfl)⟩

theorem few {a r w} (h : ¬Plural a r w) : (bare a r w).length ≤ 1 := by
  let ys : List Analysis := [(restore (extract r.sounds w) .sg,.masc,.nom,.sg)]
  change _ ≤ ys.length
  apply Capacity.bound_by_cover (distinct ..)
  rintro ⟨s,g,c,n⟩ j
  obtain ⟨_,_,_,z,_⟩ := (entry ..).mp j
  rcases z with ⟨rfl,rfl,rfl⟩ | ⟨_,rfl⟩
  · rw [lexical j]
    exact List.mem_singleton_self _
  · exact (h ⟨s,g,c,j⟩).elim

theorem counts (a : Policy) (r : Right) (w : String) :
    let k := (bare a r w).length
    (k = 5 ↔ Plural a r w) ∧ (k = 0 ∨ k = 1 ∨ k = 5) := by
  dsimp only
  by_cases h : Plural a r w
  · simp [together h,h]
  · have m := few h
    exact ⟨iff_of_false (by omega) h,by omega⟩

theorem pending_count {a r x w} (m : lookup a r x w ≠ []) :
    (lookup a r x w).length = if pending x then 2 else 1 := by
  apply Nat.le_antisymm (limit ..)
  obtain ⟨⟨s,g,c,n⟩,k⟩ := List.exists_mem_of_ne_nil _ m
  split
  · have j := (exactScope.iff_spec x).mp ‹_›
    obtain ⟨_,_,rfl⟩ := (fixed k).resolve_left (fun z => z.1 j)
    obtain ⟨b,y,f,v,h⟩ := (entry ..).mp k
    have other (u : Gender) : (s,u,c,Count.pl) ∈ lookup a r x w :=
      (entry ..).mpr ⟨b,y,f,.inr (v.resolve_left (fun p => Count.noConfusion p.2.2)),h⟩
    let ys : List Analysis := [(s,.masc,c,.pl),(s,.neuter,c,.pl)]
    change ys.length ≤ _
    apply Capacity.bound_by_cover (show ys.Nodup by simp [ys])
    exact List.cons_subset.mpr ⟨other _,List.cons_subset.mpr ⟨other _,List.nil_subset _⟩⟩
  · exact List.length_pos_of_mem k

end Panini.Whole.Ru.Noun
