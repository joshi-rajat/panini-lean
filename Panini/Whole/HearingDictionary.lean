import Panini.Whole.HearingReplay

/-!
# A supplied dictionary can discard accidental spellings

The ordinary class in Unknown is defined by a spelling guard. An entry
that passes it need not be a known Sanskrit noun. Restrict both positions
to a user-supplied vocabulary without suppressing any licensed reading.
-/

namespace Panini.Whole.Hearing
open Sight (Side Sentence Event Scene)

abbrev Book := List Nouns.Entry

def known (b : Book) (w : Sentence) :=
  (parse w).filter fun r => b.contains r.first.1 && b.contains r.second.1

def Within (b : Book) (x : Scene) := x.first.noun ∈ b ∧ x.second.noun ∈ b

theorem known_iff (b : Book) (w : Sentence) (r : Reading) :
    r ∈ known b w ↔ r ∈ parse w ∧ r.first.1 ∈ b ∧ r.second.1 ∈ b := by
  simp [known]

theorem vocabulary (b : Book) (w : Sentence) (x : Scene) (a : Side) :
    (Within b x ∧ w ∈ Sight.run x a) ↔
    Context x ∧ ∃ r ∈ known b w, Matches x a r := by
  rw [recover]
  constructor
  · rintro ⟨⟨f,s⟩,h,r,q,t⟩
    rw [t.2.2.1.1] at f
    rw [t.2.2.2.1] at s
    exact ⟨h,r,(known_iff ..).mpr ⟨q,f,s⟩,t⟩
  · rintro ⟨h,r,k,t⟩
    obtain ⟨q,f,s⟩ := (known_iff ..).mp k
    rw [← t.2.2.1.1] at f
    rw [← t.2.2.2.1] at s
    exact ⟨⟨f,s⟩,h,r,q,t⟩

def agents (b : Book) (w : Sentence) :=
  Unknown.unique ((known b w).map Reading.agent)

theorem agents_iff (b : Book) (w : Sentence) (a : Side) :
    a ∈ agents b w ↔ ∃ x, Within b x ∧ w ∈ Sight.run x a := by
  rw [agents,Unknown.mem_unique,List.mem_map]
  constructor
  · rintro ⟨r,h,rfl⟩
    obtain ⟨k,f,s⟩ := (known_iff ..).mp h
    exact ⟨sample r,⟨f,s⟩,sound w r k⟩
  · rintro ⟨x,h⟩
    obtain ⟨_,r,t,q⟩ := (vocabulary ..).mp h
    exact ⟨r,t,q.2.1.symm⟩

theorem monotone {b c : Book} (h : b ⊆ c) (w : Sentence) (r : Reading)
    (k : r ∈ known b w) : r ∈ known c w := by
  obtain ⟨m,a,d⟩ := (known_iff ..).mp k
  exact (known_iff ..).mpr ⟨m,h a,h d⟩

theorem no_duplicates (b : Book) (w : Sentence) :
    (known b w).Nodup ∧ (agents b w).Nodup :=
  ⟨(distinct _).filter _,Unknown.nodup _⟩

def book : Book := [.alternating (.anStem .king),.ordinary "bāla" .masc]

def dual : Sentence := ("rājānau","bālau","paśyataḥ")

set_option maxHeartbeats 800000 in
theorem contrast :
    (parse dual).length = 4 ∧ (known book dual).length = 2 ∧
    agents book dual = [.first,.second] ∧
    agents book ("rājā","bālam","paśyati") = [.first] ∧
    agents book ("rājānam","bālaḥ","paśyati") = [.second] ∧
    parse ("rājānau","bālau","paśyati") = [] := by
  decide +kernel

end Panini.Whole.Hearing
