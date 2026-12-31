import Panini.Whole.RoleReading
import Panini.Whole.UniqueRow

/-!
# Distinguishing two reasons from two cases

Root and sense are separate input fields. The type permits combinations
that a dictionary may later exclude. Characterize the only way two
specific relational prescriptions can contribute at once.
-/

namespace Panini.Whole.Related
open Batch Cases Certified.Genitives
open B063 (Case Count)

def Overlap (x : Frequency) :=
  x.event.argument.target.role = .object ∧ (x.event.root = .day ∨ x.event.root = .is) ∧
    x.event.sense = .pain ∧ x.event.agent = .stateOrEvent

set_option maxHeartbeats 700000 in
theorem pair {x : Frequency} {a b : Ground} (ha : Fits x a) (hb : Fits x b) (ne : a ≠ b) :
    Overlap x ∧ ((a = .memory ∧ b = .ailment) ∨ (a = .ailment ∧ b = .memory)) := by
  cases a <;> cases b <;>
    simp [Fits,role,Basis,Hurts,Overlap] at ha hb ne ⊢
  all_goals
    rcases ha with ⟨p,a⟩
    rcases hb with ⟨q,b⟩
    simp [p] at q
  all_goals simp_all
  all_goals cases h : x.event.root <;> simp_all

theorem simultaneous (x : Frequency) (n : Count) (c : Case) :
    (∃ a ∈ reasons (canonical x n c), ∃ b ∈ reasons (canonical x n c), a ≠ b) ↔
      Open x ∧ x.event.relational = true ∧ c = .gen ∧ Overlap x := by
  simp only [reasons_iff,Applies]
  constructor
  · rintro ⟨a,⟨⟨p,q,f⟩,r⟩,b,⟨⟨_,_,h⟩,_⟩,k⟩
    exact ⟨p,q,r,(pair f h k).1⟩
  · rintro ⟨p,q,r,k,l,m,u⟩
    refine ⟨.memory,⟨⟨p,q,k,.inr l⟩,r⟩,.ailment,⟨⟨p,q,k,m,u,?_⟩,r⟩,by decide⟩
    rcases l with h|h <;> simp [h]

theorem just_one {x : Frequency} {g : Ground} {n : Count}
    (h : g ∈ reasons (canonical x n .gen)) :
    test.plan.rows x (Grammar.Roles.nominalCount n) = [.gen] := by
  have k := ((reasons_iff ..).mp h).1
  apply UniqueRow.singleton (test.nodup ..)
  intro c
  rw [test.plan.exactRows,choice]
  have e : ∃ g, Fits x g := ⟨_,k.2.2⟩
  simp [Choice,Direct,Stake.Choice,DivObject,k.1,k.2.1,e]

end Panini.Whole.Related
