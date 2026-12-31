import Panini.Whole.PariInverse

/-!
# Exactly when both cases survive a single observation
-/

namespace Panini.Whole.Pari
open Batch Certified.CaseAssignment Nouns Particles
open B063 (Case Count)

def Mixed (g : Graph Edge) := Related g Excludes ∧ Related g Refers

theorem abl (g : Graph Edge) (t : Pitch) (d : Bool) (w : String) (x : Edge) (e : Entry) (n : Count) :
    (x,e,.abl,n) ∈ parse g t (d,w) ↔
      Supports g x ∧ Excludes x ∧ (e,.abl,n) ∈ Unknown.identify w := by
  simp [parses,Reading]

theorem acc (g : Graph Edge) (t : Pitch) (d : Bool) (w : String) (x : Edge) (e : Entry) (n : Count) :
    (x,e,.acc,n) ∈ parse g t (d,w) ↔
      Supports g x ∧ Refers x ∧ d = false ∧ (e,.acc,n) ∈ Unknown.identify w := by
  simp [parses,Reading,and_assoc]

-- connects: Panini.Whole.PariInverse | Panini.Whole.AccAbl | overlap | Opposite case analyses of a single observation force singular exclusion and plural reference on the same entry.
theorem overlap (g : Graph Edge) (t : Pitch) (d : Bool) (w : String) (x y : Edge)
    (e f : Entry) (n m : Count) :
    ((x,e,.abl,n) ∈ parse g t (d,w) ∧ (y,f,.acc,m) ∈ parse g t (d,w)) ↔
      Supports g x ∧ Excludes x ∧ Supports g y ∧ Refers y ∧ d = false ∧
      e = f ∧ n = .sg ∧ m = .pl ∧ (w,e) ∈ Dependent.clashes := by
  rw [abl,acc,← Dependent.ablative_clashes]
  exact ⟨fun ⟨⟨v,i,b⟩,u,j,k,a⟩ => ⟨v,i,u,j,k,b,a⟩,
    fun ⟨v,i,u,j,k,b,a⟩ => ⟨⟨v,i,b⟩,u,j,k,a⟩⟩

def Ambiguous (g : Graph Edge) (t : Pitch) (o : Output) :=
  ∃ x y e f c b n m, (x,e,c,n) ∈ parse g t o ∧ (y,f,b,m) ∈ parse g t o ∧ c ≠ b

theorem rows {g t o x e c n} (r : (x,e,c,n) ∈ parse g t o) :
    c = .abl ∨ c = .acc := by
  cases o
  exact ((parses ..).mp r).2.1.imp And.right (fun a => a.2.2)

theorem ambiguity (g : Graph Edge) (t : Pitch) (d : Bool) (w : String) :
    Ambiguous g t (d,w) ↔ Mixed g ∧ d = false ∧ w ∈ Dependent.clashes.map Prod.fst := by
  constructor
  · rintro ⟨x,y,e,f,c,b,n,m,p,q,h⟩
    have both {x e n y f m} (u : (x,e,.abl,n) ∈ parse g t (d,w))
        (v : (y,f,.acc,m) ∈ parse g t (d,w)) :
        Mixed g ∧ d = false ∧ w ∈ Dependent.clashes.map Prod.fst := by
      obtain ⟨a,j,b,k,z,_,_,_,l⟩ := (overlap ..).mp ⟨u,v⟩
      exact ⟨⟨⟨x,a,j⟩,y,b,k⟩,z,List.mem_map.mpr ⟨_,l,rfl⟩⟩
    rcases rows p with rfl|rfl <;> rcases rows q with rfl|rfl
    · contradiction
    · exact both p q
    · exact both q p
    · contradiction
  · rintro ⟨⟨⟨x,v,i⟩,y,u,j⟩,k,h⟩
    obtain ⟨⟨_,e⟩,z,rfl⟩ := List.mem_map.mp h
    obtain ⟨p,q⟩ := (overlap g t d _ x y e e .sg .pl).mpr
      ⟨v,i,u,j,k,rfl,rfl,rfl,z⟩
    exact ⟨x,y,e,e,.abl,.acc,.sg,.pl,p,q,by decide⟩

theorem fixed {g t o x e c n y f b m k}
    (p : (x,e,c,n) ∈ parse g t o) (q : (y,f,b,m) ∈ parse g t o)
    (a : Nominal.Numbered k n) (z : Nominal.Numbered k m) : c = b := by
  obtain rfl := Construction.number_unique a z
  cases o
  rcases rows p with rfl|rfl <;> rcases rows q with rfl|rfl
  · rfl
  · obtain ⟨_,_,_,_,_,_,rfl,j,_⟩ := (overlap ..).mp ⟨p,q⟩
    contradiction
  · obtain ⟨_,_,_,_,_,_,rfl,j,_⟩ := (overlap ..).mp ⟨q,p⟩
    contradiction
  · rfl

end Panini.Whole.Pari
