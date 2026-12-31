import Panini.Whole.GroupIndex

/-!
# Recover an actual timed input, not just a list of part sizes
-/

namespace Panini.Whole.Group
open Bhuj

def timing (ps : List Part) : Scene :=
  ⟨journey ((flatten ps).length+1),place 0 ps⟩

def Justifies (w : String) (ps : List Part) (r : Scene) :=
  r.blocks.map part = ps ∧ tally w = (heard r.blocks).length + 1 ∧
  ∃ cs, read r w = some cs

theorem witnesses (w : String) (ps : List Part) :
    Full w ps ↔ Justifies w ps (timing ps) := by
  constructor
  · intro g
    obtain ⟨as,e,m⟩ := (full_iff ..).mp g
    obtain ⟨rfl,v⟩ := (lists ..).mp m
    rw [(parse_iff ..).mp e]
    have j := placement 0 ((flatten ps).length + 1) ps v (by omega)
    have k : heard (timing ps).blocks = flatten ps :=
      (forget j.2).trans (congrArg flatten j.1)
    refine ⟨j.1,by rw [visible,k],_,(reader ..).mpr ((Bhuj.exact ..).mpr
      ((normal ..).mpr ⟨continues _ _ j.2,?_⟩))⟩
    rw [says _ (j.1.symm ▸ v)]
    exact congrArg heardText (congrArg flatten j.1.symm)
  · rintro ⟨a,b,c,h⟩
    exact ⟨_,⟨_,_,_,rfl,a,(Bhuj.exact ..).mp ((reader ..).mp h)⟩,b⟩

def request (w : String) (i : Nat) := (get w i).map timing

theorem replays (w : String) (i : Nat) (ps : List Part) (h : get w i = some ps) :
    request w i = some (timing ps) ∧ Justifies w ps (timing ps) := by
  rw [request,h]
  have k : ps ∈ recover w := List.mem_iff_getElem?.mpr ⟨i,(access w i).symm.trans h⟩
  exact ⟨rfl,(witnesses ..).mp ((sound_complete ..).mp k)⟩

theorem index_iff (w : String) (ps : List Part) :
    (∃ r, Justifies w ps r) ↔
      ∃ i, i < amount w ∧ get w i = some ps ∧ ∀ j, get w j = some ps → j = i := by
  rw [← complete]
  constructor
  · rintro ⟨r,a,b,c,h⟩
    exact ⟨_,⟨_,_,_,rfl,a,(Bhuj.exact ..).mp ((reader ..).mp h)⟩,b⟩
  · exact fun h => ⟨_,(witnesses ..).mp h⟩

end Panini.Whole.Group
