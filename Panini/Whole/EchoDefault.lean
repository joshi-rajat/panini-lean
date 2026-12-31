import Panini.Whole.EchoDuration

/-!
# Compare the two-copy utterance with the inherited sentence rule

Assume the pair is the entire sentence. The local override of
location under 8.2.95 matters even when tone remains high.
-/

namespace Panini.Whole.Echo
open Certified WordEndings ConsonantChoice
open Pluta (Beat line note)

def defaultTest (b : Bool) (t : Tracks) (o : Spoken) :=
  defaultPitch ⟨if b then ⟨3783,by decide⟩ else ⟨3791,by decide⟩,
    ⟨line t.1 ++ line t.2,o.1 ++ o.2⟩⟩

theorem inherited (b : Bool) (t : Tracks) (o : Spoken) :
    defaultTest b t o = true ↔ Last ⟨line t.1 ++ line t.2,o.1 ++ o.2⟩ .high := by
  cases b <;> simp [defaultTest,exactDefaultPitch.iff_spec,DefaultPitchSpec] <;>
    rw [and_iff_right (by decide),and_iff_right (by decide)]

theorem unchanged_last (a u : Line) (xs : List Beat) (v : xs ≠ []) :
    ¬ Last ⟨a ++ line xs,u ++ line xs⟩ .high := by
  obtain ⟨l,x,rfl⟩ := Pluta.terminal v
  rintro ⟨m,z,_,e⟩
  have d := congrArg List.getLast? e
  simp [line,note] at d

theorem default_iff (b : Bool) (t : Tracks) (v : t.2 ≠ []) (o : Spoken)
    (m : o ∈ options b t) :
    defaultTest b t o = true ↔ Pluta.prolonged o.2 = 1 := by
  rw [inherited]
  have k : Last ⟨line t.1 ++ line t.2,line t.1 ++ raised .high t.2⟩ .high := by
    obtain ⟨a,x,e⟩ := Pluta.terminal v
    rw [e,at_end]
    exact ⟨line t.1 ++ line a,note x,by simp [line],by simp [rise,prolong]⟩
  cases b <;> simp [options] at m <;> rcases m with rfl|rfl <;>
    simp [firstHigh,otherHigh,firstFall,unchanged,unchanged_last _ _ _ v,
      Pluta.original,k,count _ _ v]

theorem sentence {q : Request} {k : History} {o : Output} (a : (k,o) ∈ run q) :
    defaultTest (threatens q) k.2.2 o.2 = true ↔
      threatens q = true ∧ counts o.2 = (0,1) := by
  obtain ⟨d,b,l⟩ := (derivation ..).mp a
  obtain ⟨_,u,v⟩ := common b
  have e := (precise d b _).mp l
  rw [default_iff _ _ v _ e]
  change (counts o.2).2 = 1 ↔ _
  have j := List.mem_map_of_mem (f := counts) e
  rw [lengths _ u v] at j
  cases h : threatens q <;> simp [h] at j <;> rcases j with t|t <;> simp [t]

end Panini.Whole.Echo
