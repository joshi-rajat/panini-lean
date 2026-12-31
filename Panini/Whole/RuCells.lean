import Panini.Whole.RuNoun

/-!
# Every licensed inflection reaches its boundary treatments

The statement is uniform over constructions and both evaluation
orders for resolving the ordinary noun boundary.
-/

namespace Panini.Whole.Ru.Noun
open Batch Nominal Construction
open B063 (Case Count)
open Grammar.Paradigm (Gender)

variable {I : Type} (p : Construction I)

def Ready (i : Input I) (b : String) (n : Count) (c : Case) :=
  BaseOf i.stem b ∧ Numbered i.count n ∧ p.permits i.context n c ∧ Route i.gender c n

def Derives (s : Bool) (a : Policy) (r : Right) (i : Input I)
    (c : Case) (n : Count) (w : String) :=
  ∃ h, (h,w) ∈ generate p s a r i ∧ h.trace.1 = (c,n)

theorem start {i : Input I} {b n c} (k : Ready p i b n c) :
    ∃ h z, Raw p i h z ∧ h.1 = (c,n) ∧ z.base = b := by
  obtain ⟨v,j,r,_⟩ := k
  let q := i.request c
  let x := attachAt q b n
  let f := (Nominal.site c n).map Boundary.principal
  refine ⟨((c,n),q,cellIndex c n,x,f),⟨b,underlying i.gender c n⟩,
    ⟨⟨⟨b,v⟩,j,r,rfl⟩,⟨b,n,v,j,(recitations c n).1,rfl⟩,rfl,?_,rfl⟩,rfl,rfl⟩
  exact (decision_iff c n f).mpr rfl

-- connects: Panini.Whole.PrePause | Panini.Whole.RuGrammar | derives | Exactly the underlying final-as cells licensed by the construction continue through the competing external sound changes.
theorem derives (s : Bool) (a : Policy) (r : Right) (i : Input I)
    (c : Case) (n : Count) (w : String) :
    Derives p s a r i c n w ↔ ∃ b, Ready p i b n c ∧
      w ∈ (Ru.grammar a).outputs (r.site (front b n)) := by
  simp only [Derives,checked]
  constructor
  · rintro ⟨h,⟨k,j,v,m,e⟩,l⟩
    obtain ⟨_,u,f,_⟩ := k.1
    rw [l] at u f j v
    rw [v] at m e
    exact ⟨h.tail.base,⟨(routed _ k).1,u,f,j⟩,(sound_complete ..).mpr
      ⟨h.treatment,m,e⟩⟩
  · rintro ⟨b,k,d⟩
    obtain ⟨u,z,v,t,g⟩ := start p k
    obtain ⟨a,f,y⟩ := (sound_complete ..).mp d
    refine ⟨⟨u,z,front b n,a⟩,⟨v,?_,?_,f,y⟩,t⟩
    · simp only [t]
      exact k.2.2.2
    · simp [t,g]

def Domain (i : Input I) := ∃ b n c, Ready p i b n c

def grammar (s : Bool) (a : Policy) (r : Right) : Pass (Input I) History String where
  accepts := Domain p
  allows := Licenses p a r
  run := generate p s a r
  checked := checked p s a r
  progress i := by
    simp only [← checked p s]
    constructor
    · rintro ⟨b,n,c,k⟩
      obtain ⟨t,w,h⟩ := ((Ru.grammar a).progress (r.site (front b n))).mp trivial
      obtain ⟨v,f,_⟩ := (derives p s a r i c n w).mpr
        ⟨b,k,((Ru.grammar a).realizes ..).mpr ⟨t,h⟩⟩
      exact ⟨v,w,f⟩
    · rintro ⟨h,w,u⟩
      obtain ⟨b,k,_⟩ := (derives p s a r i h.trace.1.1 h.trace.1.2 w).mp ⟨h,u,rfl⟩
      exact ⟨b,_,_,k⟩

theorem outputs (s : Bool) (a : Policy) (r : Right) (i : Input I) (w : String) :
    w ∈ (grammar p s a r).outputs i ↔ ∃ c n, Derives p s a r i c n w := by
  constructor
  · intro h
    obtain ⟨⟨v,_⟩,k,rfl⟩ := List.mem_map.mp h
    exact ⟨v.trace.1.1,v.trace.1.2,v,k,rfl⟩
  · rintro ⟨c,n,h,k,_⟩
    exact List.mem_map.mpr ⟨_,k,rfl⟩

end Panini.Whole.Ru.Noun
