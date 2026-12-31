import Panini.Whole.PlutaCall

/-!
# Conservation of the nucleus sequence and uniqueness of the pluta

Count both words, retaining every earlier visibility decision.
Only the eastern option without a particle can have no lengthening.
-/

namespace Panini.Whole.Pluta
open Batch Certified Grammar.Phonemes
open B163 (Phone Stem)
open WordEndings (Nucleus Vocalic Line prolong)
open ConsonantChoice (AddressSource Protraction)

def amount (o : Pair) := prolonged o.1 + prolonged o.2

def obligatory (q : Request) := q.reading = .finalOnly ∨ q.particle ≠ none

theorem target_shape (q : Request) (h : Address.History) (w : String)
    (xs : List Beat) (o : Line)
    (m : Selected q.reading (prior q) (focus q h w) xs o) :
    q.particle = none ∧ ((q.reading = .eastern ∧ o = line xs) ∨ Edit xs o) := by
  have a : q.particle = none := by
    cases e : q.particle with
    | none => rfl
    | some p => exact False.elim (excluded q p e h w xs o m)
  refine ⟨a,?_⟩
  cases b : q.reading with
  | finalOnly =>
    rw [b,Selected,distant_iff,last_iff] at m
    obtain ⟨_,u,x,rfl,rfl⟩ := m
    exact .inr ⟨u,x,[],rfl,.inl rfl,rfl⟩
  | eastern =>
    rw [b,Selected,option_iff] at m
    exact m.2.2.imp (fun k => ⟨rfl,k⟩) id

theorem one_or_zero (q : Request) (h : Address.History) (w : String)
    (xs : List Beat) (o : Pair) (m : Realizes q h w xs o) :
    o.2.map Nucleus.vowel = (line xs).map Nucleus.vowel ∧
    (amount o = 1 ∨ (q.particle = none ∧ q.reading = .eastern ∧
      o = ([],line xs) ∧ amount o = 0)) := by
  obtain ⟨a,v⟩ := o
  rcases m with ⟨c,t⟩ | ⟨p,_,g,k⟩
  · change a = [] at c
    subst a
    obtain ⟨e,(⟨j,k⟩|k)⟩ := target_shape _ _ _ _ _ t
    · change v = line xs at k
      subst v
      exact ⟨rfl,.inr ⟨e,j,rfl,by simp [amount,original]; rfl⟩⟩
    · exact ⟨(changed k).2,.inl (by simpa [amount,prolonged] using (changed k).1)⟩
  · have z : a = expected p := ((particle_iff ..).mp g).2
    change v = line xs at k
    subst v a
    exact ⟨rfl,.inl (by simp [amount,original]; rfl)⟩

theorem safe (q : Request) (h : Trace) (o : Output) (m : (h,o) ∈ generate q) :
    amount o.2 ≤ 1 ∧ (obligatory q → amount o.2 = 1) ∧
    o.2.2.length = B132.nuclei q.noun.code + 1 := by
  obtain ⟨_,a,xs,g,k⟩ := (certified ..).mp m
  obtain ⟨same,z⟩ := one_or_zero _ _ _ _ _ k
  obtain ⟨ps,_,_,j⟩ := g
  have e : o.2.2.length = h.2.length := by
    have r := congrArg List.length same
    have u := congrArg List.length j
    simp [line] at r u
    exact r.trans u
  refine ⟨?_,?_,e.trans (length_of_accent a)⟩
  · rcases z with v|⟨_,_,_,v⟩ <;> omega
  · rcases z with v|⟨n,j,_⟩
    · exact fun _ => v
    · simp [obligatory,n,j]

end Panini.Whole.Pluta
