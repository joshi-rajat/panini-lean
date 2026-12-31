import Panini.Whole.GroupContrast

namespace Panini.Whole.VerbalGroup
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

/-!
# Can a later rule hide the difference between two priorities?

Compare sets, retaining each stem and ending separately. Either
policy may allow several histories with the same output.
-/

def original (i : Input) := Tin.resolve i.external.analysis (Tin.actual (inner i))
  (i.stem ++ i.ending)

def rival (i : Input) := Tin.alternative i.external.analysis (Tin.actual (inner i))
  (i.stem ++ i.ending)

def Conflict (i : Input) := Tin.Dispute i.external.analysis (Tin.actual (inner i))
  (i.stem ++ i.ending)

def Finished (i : Input) (bs : List Bool) (p : Pitches) :=
  ∃ b ∈ bs, ∃ k, second i k ∧ give i b k = p

theorem finished (i : Input) (h : Valid i) (p : Pitches) :
    p ∈ grammar.outputs i ↔ Finished i (original i) p := by
  have e (b : Bool) : b ∈ original i ↔ first i b := by
    rw [original,Tin.resolution,first,Tin.Derives,finite_pitch,
      and_iff_right (show Tin.Valid (inner i) from h),and_iff_right rfl,Tin.visibility (i := inner i) h]
    rfl
  simp only [complete,Prod.exists,factor,Finished,e]
  exact ⟨fun ⟨b,k,a,d,l⟩ => ⟨b,a,k,d,l.symm⟩,fun ⟨b,a,k,d,l⟩ => ⟨b,k,a,d,l.symm⟩⟩

def Matches (i : Input) :=
  ∀ p, p ∈ grammar.outputs i ↔ Finished i (rival i) p

def LastProminent (i : Input) :=
  ∃ p, (i.prefixes.map Prod.snd).getLast? = some p ∧ Prominent p

def Audible (i : Input) :=
  Conflict i ∧ Prominent (i.stem ++ i.ending) ∧ second i true ∧
    (true ∉ rival i ∨ ¬ second i false ∨ LastProminent i)

theorem audibleVerb (i : Input) (h : Prominent (i.stem ++ i.ending)) :
    give i true true ≠ low i := by
  intro e
  rw [preserve] at e
  have a : i.stem = nighata i.stem := congrArg Pitches.stem e
  have b : i.ending = nighata i.ending := congrArg Pitches.ending e
  have d : incoming i true = incoming i false := by
    simp [incoming,Tin.pitch]
    exact ⟨a,b⟩
  apply (verb_changes i).mpr h
  rw [preserve,preserve,d]


theorem intact {i : Input} (h : Valid i) (a : ¬ Conflict i) : Matches i := by
  have e : original i = rival i := Tin.agreement _ _ _ a
  intro u
  rw [finished i h,e]

theorem rivals {i : Input} (a : Conflict i) :
    original i = [true] ∧ false ∈ rival i := Tin.disagreement _ _ _ a

theorem visible {i : Input} (h : Valid i) (a : Audible i) : ¬ Matches i := by
  obtain ⟨x,m,k,d⟩ := a
  obtain ⟨e,f⟩ := rivals x
  intro g
  have q (u : Pitches) : u ∈ grammar.outputs i ↔ ∃ c, second i c ∧ give i true c = u := by
    rw [finished i h,e]
    simp only [Finished,List.mem_singleton,exists_eq_left]
  have r := (g (give i false true)).mpr ⟨false,f,true,k,rfl⟩
  obtain ⟨c,v,t⟩ := (q _).mp r
  cases c
  · rw [erase] at t
    rcases d with d|d|d
    · obtain ⟨b,j,l,_,w⟩ := (g _).mp ((q _).mpr ⟨true,k,rfl⟩)
      cases l
      · rw [erase] at w
        exact audibleVerb i m w.symm
      · cases b
        · exact (verb_changes _).mpr m w.symm
        · exact d j
    · exact d v
    · have o := ((group_option i).mp ⟨k,v⟩).2.1.2.1
      exact (last_changes i o).mpr d t.symm
  · exact (verb_changes _).mpr m t

theorem flattened {i : Input} (h : Valid i) (a : Conflict i)
    (m : ¬ Prominent (i.stem ++ i.ending) ∨ ¬ second i true) : Matches i := by
  have u (b : Bool) (c : Bool) (k : second i c) : give i b c = give i true c := by
    cases c
    · rw [erase,erase]
    · cases b
      · exact Eq.symm (Classical.byContradiction fun j =>
          (m.resolve_right (fun q => q k)) ((verb_changes ..).mp j))
      · rfl
  obtain ⟨e,l⟩ := rivals a
  intro p
  rw [finished i h,e]
  constructor
  · rintro ⟨b,_,c,k,rfl⟩
    exact ⟨false,l,c,k,(u _ _ k).trans (u _ _ k).symm⟩
  · rintro ⟨b,_,c,k,rfl⟩
    exact ⟨true,by simp,c,k,(u _ _ k).symm⟩

theorem merged {i : Input} (h : Valid i) (a : Conflict i)
    (t : true ∈ rival i) (k : second i true) (d : second i false)
    (l : ¬ LastProminent i) : Matches i := by
  have e := (rivals a).1
  have o := ((group_option i).mp ⟨k,d⟩).2.1.2.1
  have u : give i false true = low i :=
    Classical.byContradiction fun m => l ((last_changes i o).mp m)
  intro p
  rw [finished i h,e]
  constructor
  · rintro ⟨b,z,c,v,w⟩
    obtain rfl := List.mem_singleton.mp z
    exact ⟨true,t,c,v,w⟩
  · rintro ⟨b,_,c,v,rfl⟩
    refine ⟨true,by simp,?_⟩
    cases b
    · exact ⟨false,d,by cases c <;> simp [erase,u]⟩
    · exact ⟨c,v,rfl⟩

theorem audible_iff (i : Input) (h : Valid i) : ¬ Matches i ↔ Audible i := by
  refine ⟨fun z => ?_,visible h⟩
  have a : Conflict i := Classical.byContradiction fun t => z (intact h t)
  have m : Prominent (i.stem ++ i.ending) :=
    Classical.byContradiction fun t => z (flattened h a (.inl t))
  have k : second i true := Classical.byContradiction fun t => z (flattened h a (.inr t))
  refine ⟨a,m,k,?_⟩
  by_cases t : true ∈ rival i
  · by_cases d : second i false
    · exact .inr (.inr (Classical.byContradiction fun l => z (merged h a t k d l)))
    · exact .inr (.inl d)
  · exact .inl t

end Panini.Whole.VerbalGroup
