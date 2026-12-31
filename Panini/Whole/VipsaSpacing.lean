import Panini.Whole.VipsaWitness

/-!
# A spacing constraint on two proposed cuts

The next copy must start with a haś sound, whereas the previous
one must end in o. Cuts one letter apart disagree at that letter.
Equal cuts give the very same stem, including the thematic a.
-/

namespace Panini.Whole.Vipsa
open Nominal

def Cut (s w : String) :=
  ∃ b d, BaseOf s b ∧ d.data ≠ [] ∧ Near.Soft s ∧ w = display b d

theorem feasible {s w x} (a : s ∈ subjects x w) : Cut s w := by
  obtain ⟨_,_,⟨_,_,_,j,_⟩,b,d,h,t,e⟩ := (proposed ..).mp a
  exact ⟨b,d,h,t.2.1,j,e⟩

def restOnset (w : String) (i : Nat) := Near.first (String.mk (w.data.drop i))

theorem starts {s w} (a : Cut s w) :
    (restOnset w s.data.length).isSome = true := by
  obtain ⟨b,d,u,_,j,rfl⟩ := a
  have e : (b ++ "o").data.length = s.data.length := by
    simp [String.data_append,u.1]
  unfold restOnset
  rw [display,String.data_append,List.drop_left' e]
  change (Near.first (b ++ "o" ++ (d ++ "aḥ"))).isSome = true
  rw [String.append_assoc,onset u]
  exact j

theorem ends {s w} (a : Cut s w) :
    restOnset w (s.data.length - 1) = none := by
  obtain ⟨b,d,u,_,_,rfl⟩ := a
  simp only [restOnset,display,u.1,String.data_append,List.length_append,
    List.length_singleton,Nat.add_sub_cancel,List.append_assoc,List.drop_left]
  rfl

theorem apart {s t w} (a : Cut s w) (b : Cut t w) :
    s.data.length + 1 ≠ t.data.length := by
  intro h
  have j := ends b
  rw [← h,Nat.add_sub_cancel] at j
  have q := starts a
  rw [j] at q
  contradiction


theorem same {s t w} (a : Cut s w) (b : Cut t w) (h : s.data.length = t.data.length) :
    s = t := by
  obtain ⟨c,d,k,_,_,rfl⟩ := a
  obtain ⟨e,f,g,_,_,r⟩ := b
  simp only [k.1,g.1,List.length_append,Nat.add_right_cancel_iff] at h
  have j := congrArg String.data r
  simp only [display,String.data_append,List.append_assoc] at j
  have p := List.append_inj_left j h
  exact String.ext (by rw [k.1,g.1,p])

def slot (s : String) := s.data.length / 2 - 1

def capacity (w : String) := (w.data.length - 3) / 4

theorem lengths {s w} (a : Cut s w) :
    2 ≤ s.data.length ∧ 2 * s.data.length + 3 ≤ w.data.length := by
  obtain ⟨b,d,k,f,_,rfl⟩ := a
  have v := List.length_pos_iff.mpr k.2.1
  have u := List.length_pos_iff.mpr f
  rw [k.1,List.length_append,List.length_singleton,size]
  omega

theorem different {s t w} (a : Cut s w) (b : Cut t w) (h : s ≠ t) :
    slot s ≠ slot t := by
  have f := mt (same a b) h
  have u := apart a b
  have v := apart b a
  have j := (lengths a).1
  have k := (lengths b).1
  unfold slot
  omega

theorem bounded {s w} (a : Cut s w) : slot s < capacity w := by
  obtain ⟨j,k⟩ := lengths a
  unfold slot capacity
  omega

theorem maximum (x : Scene) (w : String) :
    (subjects x w).length ≤ capacity w := by
  have nd : (subjects x w).Nodup := Unknown.nodup _
  have inj : ((subjects x w).map slot).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp_of_mem
      (fun ha hb h => different (feasible ha) (feasible hb) h) nd
  have j : (subjects x w).map slot ⊆ List.range (capacity w) := by
    intro i h
    obtain ⟨_,a,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (bounded (feasible a))
  simpa using Capacity.bound_by_cover inj _ j

namespace Grid

theorem length (n : Nat) : (word n).data.length = 4 * n + 3 := by
  rw [word,String.data_append,List.length_append,(shape _).1,show "gaḥ".data.length = 3 from rfl]
  omega

theorem sharp (n : Nat) :
    (subjects (facts n) (word n)).length = n ∧ capacity (word n) = n := by
  have k : capacity (word n) = n := by unfold capacity; rw [length]; omega
  exact ⟨Nat.le_antisymm (Nat.le_trans (maximum ..) (Nat.le_of_eq k)) (lower n),k⟩

end Grid

end Panini.Whole.Vipsa
