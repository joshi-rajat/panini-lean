import Panini.Whole.HearingParse

/-!
# Every parse has an input and every such input has a parse

Only the number category and the role are observable here. Choose
any counts in the requested categories, giving different IDs to
the two participants, and choose a time inside the interval.
-/

namespace Panini.Whole.Hearing
open Batch
open Sight (Side Sentence Event Scene)
open B063 (Count)

def population : Count → Nat
  | .sg => 1
  | .du => 2
  | .pl => 3

theorem represents (n : Count) : Nominal.Numbered (population n) n := by
  cases n <;> simp [Nominal.Numbered,population]

def input (r : Reading) (m n : Nat) : Scene :=
  {event := 3,action := r.action,time := (PresentGrade.sample r.action.root).time,
   first := ⟨1,r.first.1,m⟩,second := ⟨2,r.second.1,n⟩}

theorem context (r : Reading) (m n : Nat) : Context (input r m n) := by
  refine ⟨by change 1 ≠ 2; decide,?_⟩
  simp [Certified.Tense.Present, Certified.Tense.times, Certified.Tense.finish,
    input, PresentGrade.sample]

theorem replay (w : Sentence) (r : Reading) (m n : Nat)
    (a : Nominal.Numbered m r.first.2) (b : Nominal.Numbered n r.second.2)
    (h : r ∈ parse w) :
    w ∈ Sight.run (input r m n) r.agent :=
  (recover ..).mpr ⟨context ..,r,h,rfl,rfl,⟨rfl,a⟩,rfl,b⟩

def sample (r : Reading) := input r (population r.first.2) (population r.second.2)

theorem sound (w : Sentence) (r : Reading) (h : r ∈ parse w) :
    w ∈ Sight.run (sample r) r.agent :=
  replay _ _ _ _ (represents _) (represents _) h

theorem complete (w : Sentence) :
    parse w ≠ [] ↔ ∃ x a, w ∈ Sight.run x a := by
  constructor
  · intro h
    obtain ⟨r,g⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨_,_,sound _ _ g⟩
  · rintro ⟨x,a,b⟩
    obtain ⟨_,_,m,_⟩ := (recover ..).mp b
    exact List.ne_nil_of_mem m

theorem verb (w : Sentence) (r t : Reading) (h : r ∈ parse w) (g : t ∈ parse w) :
    r.action = t.action ∧
      controller r.agent r.first r.second = controller t.agent t.first t.second :=
  (Sight.identifies ..).mp (((exact ..).mp h).2.2.symm.trans ((exact ..).mp g).2.2)

theorem numbers (w : Sentence) (a : Side) (m n : Nat) :
    (∃ x : Scene, x.first.count = m ∧ x.second.count = n ∧ w ∈ Sight.run x a) ↔
      ∃ r ∈ parse w, r.agent = a ∧ Nominal.Numbered m r.first.2 ∧ Nominal.Numbered n r.second.2 := by
  constructor
  · rintro ⟨x,rfl,rfl,h⟩
    obtain ⟨_,r,k,_,rfl,p,q⟩ := (recover ..).mp h
    exact ⟨r,k,rfl,p.2,q.2⟩
  · rintro ⟨r,k,rfl,p,q⟩
    exact ⟨_,rfl,rfl,replay w r m n p q k⟩

end Panini.Whole.Hearing
