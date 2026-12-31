import Panini.Whole.RuGrammar

/-!
# Which distinctions survive in writing?

One letter beyond the unchanged body is enough to distinguish u
from y at every competition, including cases where y is deleted
or the o absorbs a following vowel.
-/

namespace Panini.Whole.Ru
open Batch Certified
open B126 (Phone)
open ConsonantChoice (PlaceInText Seen)

def usesO (a : Access) : Zone → Bool
  | .shortA => a.a
  | .hash => a.hash
  | _ => false

def vowel (i : Site) (w : String) :=
  (w.data.drop i.body.data.length).head? == some 'o'

theorem observed (i : Site) (w : String) (p : Policy) (h : w ∈ (grammar p).outputs i) :
    vowel i w = usesO (effective p) (zone i.onset) := by
  obtain ⟨t,v,rfl⟩ := (sound_complete ..).mp h
  have j (f : Glide i t) : vowel i (write i t) = false := by
    obtain ⟨z,rfl,_⟩ := f
    cases z <;> simp [vowel,write,String.data_append,List.drop_left]
  have k (f : Grade i t) : vowel i (write i t) = true := by
    rcases f with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [vowel,write,String.data_append,List.drop_left]
  unfold Permitted at v
  cases e : zone i.onset <;> simp only [e] at v <;> simp only [usesO,effective]
  · subst t; simp [vowel,write,String.data_append,List.drop_left]
  · subst t; simp [vowel,write,String.data_append,List.drop_left]
  · split at v
    · exact (k v).trans ((Bool.and_eq_true _ _).mpr ‹_›).symm
    · rw [j v]
      exact Eq.symm (Bool.eq_false_iff.mpr fun m => ‹¬_› ((Bool.and_eq_true _ _).mp m))
  · split at v
    · subst t
      rw [(Bool.and_eq_true _ _).mpr ‹_›]
      simp [vowel,write,String.data_append,List.drop_left]
    · rw [j v]
      exact Eq.symm (Bool.eq_false_iff.mpr fun m => ‹¬_› ((Bool.and_eq_true _ _).mp m))
  · exact j v

theorem same (p q : Policy) (i : Site)
    (h : usesO (effective p) (zone i.onset) = usesO (effective q) (zone i.onset)) :
    (grammar p).outputs i = (grammar q).outputs i := by
  rw [actual,actual,schedule,schedule]
  cases hz : zone i.onset <;> simp [hz,usesO] at h <;> simp [predicted,h]

def Common (p q : Policy) (i : Site) :=
  ∃ w, w ∈ (grammar p).outputs i ∧ w ∈ (grammar q).outputs i

theorem common (p q : Policy) (i : Site) :
    Common p q i ↔ usesO (effective p) (zone i.onset) = usesO (effective q) (zone i.onset) := by
  constructor
  · rintro ⟨w,f,g⟩
    exact (observed _ _ _ f).symm.trans (observed _ _ _ g)
  · intro h
    have e := same p q i h
    obtain ⟨t,w,v⟩ := ((grammar p).progress i).mp trivial
    have m := ((grammar p).realizes i w).mpr ⟨t,v⟩
    exact ⟨w,m,e ▸ m⟩

theorem all_or_nothing (p q : Policy) (i : Site) :
    Common p q i ↔ (grammar p).outputs i = (grammar q).outputs i := by
  refine ⟨fun h => same p q i ((common ..).mp h),?_⟩
  intro h
  obtain ⟨t,w,v⟩ := ((grammar p).progress i).mp trivial
  have m := ((grammar p).realizes i w).mpr ⟨t,v⟩
  exact ⟨w,m,h ▸ m⟩

end Panini.Whole.Ru
