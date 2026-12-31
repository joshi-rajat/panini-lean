import Panini.Whole.Relational

/-!
# Overt role words from two construals

The directly assigned role is independent of its relational reading.
The latter needs one of the explicit grounds. A rejection here does
not decide a separate residue dependency under 2.3.50.
-/

namespace Panini.Whole.Related
open Batch Cases Certified.Genitives Certified.CaseAssignment Nouns
open B063 (Case Count)

def Domain (x : Frequency) :=
  Open x ∧ (x.event.relational = false ∨ ∃ g, Fits x g)

theorem any_choice (x : Frequency) : (∃ c, Choice x c) ↔ Domain x := by
  constructor
  · rintro ⟨c,⟨v,_,e,_⟩|⟨h,d,_⟩|⟨v,k,_⟩⟩
    · exact ⟨v,.inr e⟩
    · exact ⟨⟨d.1,h⟩,.inl d.2.2.1⟩
    · exact ⟨v,.inl k⟩
  · rintro ⟨v,w⟩
    cases e : x.event.relational
    · by_cases d : DivObject x.event
      · obtain ⟨c,h⟩ := (Stake.possible x.event .sg).mpr d
        exact ⟨c,.inr (.inl ⟨v.2,(Stake.choice ..).mp h⟩)⟩
      · exact ⟨_,.inr (.inr ⟨v,e,d,rfl⟩)⟩
    · exact ⟨.gen,.inl ⟨v,e,w.resolve_left (by simp [e]),rfl⟩⟩

theorem total (s : Bool) (x : Context Frequency) :
    (grammar test.plan s).run x ≠ [] ↔
      x.noun.Available ∧ 0 < x.count ∧ Domain x.facts := by
  rw [Nouns.total,Valid,Alternating.has_number,← any_choice]
  simp only [choice]
  exact and_congr_right' ⟨fun ⟨n,c,u,h⟩ => ⟨⟨n,u⟩,c,h⟩,fun ⟨⟨n,u⟩,c,h⟩ => ⟨n,c,u,h⟩⟩

theorem word (s : Bool) (x : Frequency) (e : Entry) (k : Nat) (c : Case) (w : String) :
    test.Realizes s x e k c w ↔ Choice x c ∧ Stake.Form s e k c w := by
  simp only [Test.realized_iff,choice,Stake.Form,Nouns.reverse]
  exact ⟨fun ⟨n,h,m,p⟩ => ⟨p,n,h,m⟩,fun ⟨p,n,h,m⟩ => ⟨n,h,m,p⟩⟩

def asRelation (x : Frequency) : Frequency := {x with event := {x.event with relational := true}}
def asRole (x : Frequency) : Frequency := {x with event := {x.event with relational := false}}

theorem fits (x : Frequency) (g : Ground) : Fits (asRelation x) g ↔ Fits x g := by
  cases g <;> rfl

theorem relational (x : Frequency) (c : Case) :
    Choice (asRelation x) c ↔ Open x ∧ (∃ g, Fits x g) ∧ c = .gen := by
  simp only [Choice,fits,Direct,Stake.Choice,DivObject]
  simp [asRelation,Open]

theorem plain (x : Frequency) (c : Case) :
    Choice (asRole x) c ↔ Direct (asRole x) c := by
  simp [Choice,asRole]

theorem no_transaction {x : Frequency} {g : Ground} (v : Fits x g) :
    ¬ DivObject (asRole x).event := by
  rintro ⟨_,a,_,b,c⟩
  change x.event.argument.target.role = .object at a
  change x.event.root = .div at b
  change x.event.sense = .wagering ∨ x.event.sense = .trade at c
  cases g <;> rcases c with e|e <;>
    simp [Fits,role,Basis,Hurts,a,b,e] at v

theorem ordinary {x : Frequency} {g : Ground} (v : Fits x g) (c : Case) :
    Choice (asRole x) c ↔ Open x ∧ c = Arguments.row (role g) := by
  rw [plain]
  simp only [Direct,Stake.Choice,no_transaction v,false_and,and_false,false_or,
    not_false_eq_true,true_and]
  change (Open x ∧ false = false ∧ c = Arguments.row x.event.argument.target.role) ↔ _
  simp [v.1]

end Panini.Whole.Related
