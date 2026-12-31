import Panini.Whole.PariAmbiguity

/-!
# What goes wrong if the two choices are made independently?

At fixed entry and raw count compare the actual joint observations
with the Cartesian product of the two projections of that set.
-/

namespace Panini.Whole.Pari
open Batch Certified.CaseAssignment Nouns Particles
open B063 (Case Count)

abbrev Spells (s : Bool) (i : Input) := Stake.Form s i.noun i.number

theorem outputs (s : Bool) (i : Input) (d : Bool) (w : String) :
    (d,w) ∈ (grammar s).outputs i ↔
      (Related i.edges Excludes ∧ Spells s i .abl w) ∨
      (Related i.edges Refers ∧ d = false ∧ Spells s i .acc w) := by
  simp only [generates,parses,Reading,Related,Spells,Stake.form_iff,Supports]
  constructor
  · rintro ⟨x,c,n,⟨v,⟨a,rfl⟩|⟨a,j,rfl⟩,p⟩,k⟩
    · exact .inl ⟨⟨x,v,a⟩,n,k,p⟩
    · exact .inr ⟨⟨x,v,a⟩,j,n,k,p⟩
  · rintro (⟨⟨x,v,a⟩,n,k,p⟩|⟨⟨x,v,a⟩,j,n,k,p⟩)
    · exact ⟨x,.abl,n,⟨v,.inl ⟨a,rfl⟩,p⟩,k⟩
    · exact ⟨x,.acc,n,⟨v,.inr ⟨a,j,rfl⟩,p⟩,k⟩

theorem distinct_cases {s t i w} (h : Spells s i .abl w) (j : Spells t i .acc w) :
    False := by
  obtain ⟨n,a,b⟩ := (Stake.form_iff ..).mp h
  obtain ⟨m,c,d⟩ := (Stake.form_iff ..).mp j
  obtain ⟨_,rfl,rfl,_⟩ := (Dependent.ablative_clashes ..).mp ⟨b,d⟩
  exact Count.noConfusion (Construction.number_unique a c)

theorem exists_word (s : Bool) (i : Input) (c : Case) :
    (∃ w, Spells s i c w) ↔ i.noun.Available ∧ 0 < i.number := by
  change (∃ w, w ∈ (inflect s).outputs ⟨i.noun,c,i.number⟩) ↔
    (inflect s).accepts ⟨i.noun,c,i.number⟩
  rw [Pass.progress]
  simp only [Pass.realizes]
  exact exists_comm

def extra (s : Bool) (i : Input) (d : Bool) (w : String) :=
  let ys := (grammar s).outputs i
  (∃ a, (d,a) ∈ ys) ∧ (∃ b, (b,w) ∈ ys) ∧ (d,w) ∉ ys

-- connects: Panini.Whole.PariInverse | Panini.Whole.AccAbl | spurious | Recombination adds precisely the doubled accusatives when both semantic readings are available.
theorem spurious (s : Bool) (i : Input) (d : Bool) (w : String) :
    extra s i d w ↔ Mixed i.edges ∧ d = true ∧ Spells s i .acc w := by
  simp only [extra,outputs]
  constructor
  · rintro ⟨⟨a,v⟩,⟨b,⟨x,u⟩|⟨y,h,k⟩⟩,f⟩
    · exact (f (.inl ⟨x,u⟩)).elim
    · have z : d = true := by
        cases d
        · exact (f (.inr ⟨y,rfl,k⟩)).elim
        · rfl
      subst d
      exact ⟨⟨(v.resolve_right (fun l => Bool.noConfusion l.2.1)).1,y⟩,rfl,k⟩
  · rintro ⟨⟨x,y⟩,rfl,k⟩
    obtain ⟨a,j⟩ := (exists_word s i .abl).mpr ((exists_word s i .acc).mp ⟨w,k⟩)
    refine ⟨⟨a,.inl ⟨x,j⟩⟩,⟨false,.inr ⟨y,rfl,k⟩⟩,?_⟩
    exact fun u => u.elim (fun l => distinct_cases l.2 k) (fun l => Bool.noConfusion l.2.1)

theorem unsafe_iff (s : Bool) (i : Input) :
    (∃ d w, extra s i d w) ↔ Mixed i.edges ∧ i.noun.Available ∧ 0 < i.number := by
  simp only [spurious,← exists_word s i .acc]
  exact ⟨fun ⟨_,w,m,_,r⟩ => ⟨m,w,r⟩,fun ⟨m,w,r⟩ => ⟨true,w,m,rfl,r⟩⟩

end Panini.Whole.Pari
