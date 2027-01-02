import Panini.Whole.DeclFew
import Panini.Whole.DeclRefer
import Panini.Whole.DeclRosterExact

/-!
# A bound on complete reference assignments

Assume the 28-headword convention, no name attached to two different
identities, and exactly one overt agent and one overt object. Any
number of additional mentions can be present. They draw on the same
facts as the first two. The restriction to the roles inferred by
DeclGround is essential. It removes source and recipient readings.
-/

namespace Panini.Whole.DeclTwo
open Batch Certified
open DeclRoster (Context Analysis Route tags)
open DeclRefer (Disjoint Within)
open DeclRosterRank (count)
open DeclSpans (Line Fits)
open DrinkGrade (Cue)
open Sight (Event)
open B063 (Count)

variable {r : Context} {w u : String} {q : Cue} {e : Event} {m : Count} {xs : Line}

theorem cuts (b : Within r) (h : 0 < count r w) :
    ∃ u q e m xs, DeclListen.header w = some (u,q,e,m) ∧ u ≠ "" ∧ Fits m true u xs := by
  rw [DeclRosterRank.exact] at h
  obtain ⟨⟨a,ys⟩,t⟩ := List.length_pos_iff_exists_mem.mp h
  obtain ⟨q,e,m,k⟩ := DeclRefer.project b ((DeclRosterExact.mem ..).mp t)
  obtain ⟨_,u,xs,header,n,g,_⟩ := (DeclSpans.read_iff ..).mp k
  exact ⟨u,q,e,m,xs,header,n,g⟩

theorem bound (b : Within r) (d : Disjoint r) (p : r.plan = .core)
    (header : DeclListen.header w = some (u,q,e,m)) (ne : u ≠ "") (h : Fits m true u xs) :
    count r w ≤ (DeclCore.selected (DeclFew.reduced m xs)).length := by
  rw [DeclRosterRank.exact]
  apply DeclCapacity.count _ _ (fun x zs => tags x.2 = zs) (DeclRosterRank.distinct ..)
  · rintro ⟨a,ys⟩ t
    have j := (DeclRosterExact.mem ..).mp t
    obtain ⟨_,_,_,k⟩ := DeclRefer.project b j
    obtain ⟨_,y,v⟩ := (DeclGrid.reads header ne h ..).mp k
    rw [p] at v
    exact ⟨tags ys,(DeclCore.selected_iff ..).mpr
      ⟨DeclFew.restrict y (DeclRefer.roles j),v⟩,rfl⟩
  · rintro ⟨_,_⟩ f ⟨_,_⟩ g _ l k
    exact DeclRefer.injective d p ((DeclRosterExact.mem ..).mp f)
      ((DeclRosterExact.mem ..).mp g) (l.trans k.symm)

-- connects: Panini.Whole.DeclFew | Panini.Whole.DeclRefer | ceiling | With at most one referent per entry, controller recovery leaves at most the two assignments in the reduced grid.
theorem ceiling (b : Within r) (d : Disjoint r) (p : r.plan = .core) (w : String) :
    count r w ≤ 2 := by
  by_cases h : 0 < count r w
  · obtain ⟨_,_,_,m,xs,k,n,g⟩ := cuts b h
    exact Nat.le_trans (bound b d p k n g)
      (Nat.le_trans (DeclFew.bound ..) (by split <;> decide))
  · omega

theorem necessary (b : Within r) (d : Disjoint r) (p : r.plan = .core)
    (k : 1 < count r w) :
    ∃ u q e xs, DeclListen.header w = some (u,q,e,Count.du) ∧
      Fits .du true u xs ∧ (xs.map Prod.snd).count "āva" = 2 ∧
      (DeclSpans.tags xs).countP DeclFew.direct = 2 := by
  obtain ⟨u,q,e,m,xs,j,n,g⟩ := cuts b (Nat.lt_trans Nat.zero_lt_one k)
  have a := bound b d p j n g
  have v := DeclFew.bound m xs
  have eq : (DeclCore.selected (DeclFew.reduced m xs)).length = 2 := by
    split at v <;> omega
  obtain ⟨rfl,l⟩ := DeclFew.dual_positions g eq
  exact ⟨u,q,e,xs,j,g,((DeclFew.two_iff ..).mp eq).2.1,l⟩

end Panini.Whole.DeclTwo
