import Panini.Whole.PariBoundary

/-!
# Full classification of competing boundary choices
-/

namespace Panini.Whole.Pari
open Batch Certified.CaseAssignment Nouns Particles
open B063 (Case Count)

open Capacity

private theorem match_code :
    ∀ t ∈ Collision.inventory, ∀ a ∈ codes (key t), ∀ b ∈ codes (key t),
      a.2.2.1 = .abl → (b.2.2.1 = .acc ∨ b.2.2.1 = .abl) →
      a.1 = b.1 ∧ b.2.2.1 = .abl ∧ b.2.2.2 = a.2.2.2 := by decide +kernel

private theorem no_first :
    ∀ v ∈ grid, "pari".data.isPrefixOf v.1.data = false := by decide +kernel

theorem agree {s t g f n m c w}
    (a : (Entry.ordinary s g,.abl,n) ∈ Unknown.identify w)
    (b : (Entry.ordinary t f,c,m) ∈ Unknown.identify w)
    (h : c = .acc ∨ c = .abl) : t = s ∧ c = .abl ∧ m = n := by
  obtain ⟨u,p,j⟩ := represent a
  obtain ⟨v,q,k⟩ := represent b
  rw [same q p] at k
  obtain ⟨⟨l,g',c',n'⟩,i,y⟩ := List.mem_map.mp j
  obtain ⟨⟨z,f',b',m'⟩,r,o⟩ := List.mem_map.mp k
  simp only [Capacity.read,Prod.mk.injEq,Entry.ordinary.injEq] at y o
  obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := y
  obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := o
  obtain ⟨e,d,u⟩ := match_code _ p.1 _ i _ r rfl h
  exact ⟨congrArg (Unknown.restore w) e.symm,d,u⟩

theorem cuts (g : Graph Edge) (t : Pitch) (w : String)
    (x y : Edge) (e f : Entry) (c b : Case) (n m : Count) :
    ((x,e,c,n) ∈ parse g t (true,w) ∧ (y,f,b,m) ∈ parse g t (false,"pari" ++ w)) ↔
      Supports g x ∧ Excludes x ∧ Supports g y ∧ Excludes y ∧
      c = .abl ∧ b = .abl ∧ m = n ∧ (e,.abl,n) ∈ Unknown.identify w ∧
      ∃ s j k, e = .ordinary s j ∧ f = .ordinary ("pari" ++ s) k := by
  constructor
  · rintro ⟨a,l⟩
    obtain ⟨v,p,h⟩ := (parses ..).mp a
    obtain ⟨j,rfl⟩ := p.resolve_right fun u => Bool.noConfusion u.2.1
    obtain ⟨u,q,r⟩ := (parses ..).mp l
    obtain ⟨s,i,rfl⟩ := open_only h r (rows l).symm
    cases f with
    | alternating _ =>
      have z := no_first _ (alternating r)
      have yes : "pari".data.isPrefixOf ("pari" ++ w).data = true := by
        rw [String.data_append]
        exact List.isPrefixOf_iff_prefix.mpr (List.prefix_append ..)
      exact (Bool.noConfusion (yes.symm.trans z))
    | ordinary a k =>
      obtain ⟨rfl,rfl,rfl⟩ := agree (prefix_abl h i) r (rows l).symm
      exact ⟨v,j,u,((abl ..).mp l).2.1,rfl,rfl,rfl,h,s,i,k,rfl,rfl⟩
  · rintro ⟨v,j,u,p,rfl,rfl,rfl,h,s,i,k,rfl,rfl⟩
    exact ⟨(abl ..).mpr ⟨v,j,h⟩,(abl ..).mpr ⟨u,p,prefix_abl h k⟩⟩

end Panini.Whole.Pari
