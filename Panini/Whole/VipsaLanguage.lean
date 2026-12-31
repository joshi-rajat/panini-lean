import Panini.Whole.VipsaClause

/-!
# Productive inputs and recoverable information
-/

namespace Panini.Whole.Vipsa
open Batch Certified Integration Nominal

def Expresses (x : Query) (k : Key) (w : String) :=
  Qualifies x k ∧ ∃ b d, BaseOf x.stem b ∧ BaseOf k.predicate d ∧ w = display b d

def Valid (x : Query) :=
  (∃ b, BaseOf x.stem b) ∧ ∃ k, Qualifies x k ∧ ∃ d, BaseOf k.predicate d

theorem language (a : Bool) (x : Query) (k : Key) (w : String) :
    (∃ t, (t,w) ∈ run a x ∧ t.key = k) ↔ Expresses x k w := by
  constructor
  · rintro ⟨t,m,rfl⟩
    obtain ⟨u,j,_,v,e⟩ := (exact ..).mp m
    obtain ⟨b,g,y⟩ := last v
    exact ⟨j,t.tail.base,b,(singular u).2.2.1,g,by rw [e,y]; rfl⟩
  · rintro ⟨q,b,d,i,j,rfl⟩
    have m : (⟨b,"as"⟩ : Tail) ∈ (plain.before a).outputs (one x.stem) := by
      rw [subject a x.stem b i]
      exact List.mem_cons_self
    have n : d ++ "aḥ" ∈ (plain.derive a).outputs (one k.predicate) := by
      rw [predicate a _ _ j]
      exact List.mem_cons_self
    obtain ⟨h,v⟩ := ((plain.before a).realizes ..).mp m
    obtain ⟨t,y⟩ := ((plain.derive a).realizes ..).mp n
    exact ⟨⟨h,⟨b,"as"⟩,k,Echo.pair (unit x h),t,d ++ "aḥ"⟩,
      (exact ..).mpr ⟨v,q,rfl,y,rfl⟩,rfl⟩

def grammar (a : Bool) : Pass Query Path String where
  accepts := Valid
  allows := Permits
  run := run a
  checked := exact a
  progress x := by
    constructor
    · rintro ⟨⟨b,h⟩,k,j,d,f⟩
      obtain ⟨t,m,_⟩ := (language a x k (display b d)).mpr ⟨j,b,d,h,f,rfl⟩
      exact ⟨t,_,(exact ..).mp m⟩
    · rintro ⟨t,w,u,j,_,v,_⟩
      obtain ⟨d,g,_⟩ := last v
      exact ⟨⟨_,(singular u).2.2.1⟩,t.key,j,d,g⟩

theorem productive (a : Bool) (x : Query) : run a x ≠ [] ↔ Valid x :=
  ((grammar a).productive x).symm

theorem second {a x t w} (h : (t,w) ∈ run a x) :
    t.pair.lower = List.replicate x.tones.length .anudatta ∧
      t.pair.copies.copies = List.replicate 2
        ({key := x.stem,ending := ["su"],tones := x.tones} : Repetition.Form) := by
  obtain ⟨u,_,p,_⟩ := (exact ..).mp h
  rw [p]
  simp [Echo.pair,Repetition.repeatForm,unit,(singular u).2.1,B183.nighata]

theorem recoverable (a : Bool) (x : Query) (w : String) :
    w ∈ (grammar a).outputs x ↔ ∃ k, Expresses x k w := by
  simp only [← language a,Pass.outputs,grammar,List.mem_map]
  constructor
  · rintro ⟨⟨t,v⟩,h,f⟩
    change v = w at f
    subst v
    exact ⟨_,t,h,rfl⟩
  · rintro ⟨_,t,h,_⟩
    exact ⟨(t,w),h,rfl⟩

end Panini.Whole.Vipsa
