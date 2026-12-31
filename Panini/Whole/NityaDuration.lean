import Panini.Whole.NityaSchedule

/-!
# Exact range of episode counts compatible with each spelling

Hold fixed the start, present tick and total duration. The two
written copies do not recover the count, even with this information.
-/

namespace Panini.Whole.Nitya

theorem length_bound (l : List Episode) : l.length ≤ duration l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons e l ih => rw [advance,width,List.length_cons]; omega

def Compatible (w : String) (t now span n : Nat) :=
  ∃ x : Request, w ∈ grammar.outputs x ∧ x.story.start = t ∧ x.story.now = now ∧
    duration x.story.episodes = span ∧ x.story.episodes.length = n

theorem compatible (w : String) (t now span n : Nat) :
    Compatible w t now span n ↔
      (∃ c, read w = some c) ∧ t ≤ now ∧ now < t + span ∧ 2 ≤ n ∧ n ≤ span := by
  constructor
  · rintro ⟨x,k,rfl,rfl,rfl,rfl⟩
    obtain ⟨⟨⟨_,n,b⟩,⟨_,a,_⟩,_⟩,p,h,rfl⟩ := (outputs ..).mp k
    obtain ⟨u,v⟩ := (range _ _ _ _ b).mp a
    exact ⟨⟨_,(reader ..).mpr ⟨supported x p h,(value ..).symm⟩⟩,
      u,v,n,length_bound _⟩
  · rintro ⟨⟨c,m⟩,a,b,u,v⟩
    obtain ⟨h,rfl⟩ := (reader ..).mp m
    let l := (span - n) :: List.replicate (n - 1) 0
    have len : l.length = n := by simp [l]; omega
    have total : l.sum + l.length = span := by
      rw [len]
      simp [l,List.sum_replicate_nat]
      omega
    have f := witness c t now l h (len.symm ▸ u) a (by rwa [total])
    obtain ⟨_,_,d,k,_⟩ := schedule (event c) t l
    refine ⟨exampleFor c t now l,?_,rfl,rfl,k.trans total,d.trans len⟩
    rw [f]
    exact .head _

theorem vocabulary (w : String) :
    (∃ x, w ∈ grammar.outputs x) ↔ w ∈ codes.map spell := by
  rw [List.mem_map]
  constructor
  · rintro ⟨x,k⟩
    obtain ⟨_,p,h,rfl⟩ := (outputs ..).mp k
    exact ⟨_,supported x p h,value ..⟩
  · rintro ⟨c,h,rfl⟩
    obtain ⟨x,g,_⟩ := (compatible (spell c) 0 0 2 2).mpr
      ⟨⟨c,inverse _ h⟩,by decide,by decide,by decide,by decide⟩
    exact ⟨x,g⟩

theorem nine : (codes.map spell).length = 9 ∧ (codes.map spell).Nodup := by decide

end Panini.Whole.Nitya
