import Panini.Whole.Cooking
import Panini.Whole.Agreement

/-!
# Whose benefit controls the causative verb?

Test principal results for the instigator, at this event. An explicit
cue must be for that same result and participant. The finite ending
occurrence used to query the middle series has the selected number.
The ordinary transitive pac frame is fixed throughout.
-/

namespace Panini.Whole.Cooking
open Batch Grammar Certified.ActiveChoice
open B018 (Vacana)
open B012 (Fruit Pada)

def Benefits (a : Event) :=
  ∃ x, (a.token,Fact.principal x a.mover) ∈ a.benefits

def Signaled (a : Event) :=
  ∃ x, (a.token,Fact.principal x a.mover) ∈ a.benefits ∧
       (a.token,Fact.cue x a.mover) ∈ a.benefits

theorem benefits {a : Event} (h : Signaled a) : Benefits a := by
  obtain ⟨x,u,_⟩ := h
  exact ⟨x,u⟩

def check (a : Event) (n : Vacana) : Query :=
  {stem := .nic .other,actor := a.mover,event := a.token,facts := a.benefits,
   candidate := .ting (B018.selectTing .atmane .prathama n)}

theorem middle_slot (a : Event) (n : Vacana) : Middle (check a n) := by
  refine ⟨rfl,.inl ⟨_,rfl,?_⟩⟩
  cases n <;> decide

-- coverage: 1.3.77 | explicit | A cue must match the same result, event and instigator as the principal benefit.
theorem explicit (a : Event) (n : Vacana) :
    both explicitWord (check a n) = true ↔ Signaled a := by
  have nic : NicBase (check a n) := ⟨.other,rfl⟩
  rw [exactWord.iff_spec,Explicit]
  simp only [nic,middle_slot,or_true,true_or,true_and,and_true]
  rfl

-- coverage: 1.3.74 | benefit | Compute the benefit to the instigator rather than that to the earlier actor of the simple event.
theorem benefit (a : Event) (n : Vacana) :
    benefitMiddle hasNic (check a n) = true ↔ Benefits a ∧ ¬ Signaled a := by
  rw [exactNic.iff_spec,ForActor,and_iff_right (show NicBase (check a n) from ⟨.other,rfl⟩),
    and_iff_left (middle_slot _ _)]
  rfl

def fruit (a : Event) (n : Vacana) : Fruit :=
  if both explicitWord (check a n) then .byWord
  else if benefitMiddle hasNic (check a n) then .agent else .other

def series (a : Event) (n : Vacana) :=
  B012.select .agent (.nic .pac .bare ⟨.person,some .thing,false⟩) (fruit a n)

def Permits (a : Event) : Pada → Prop
  | .parasmai => ¬Benefits a ∨ Signaled a
  | .atmane => Benefits a

theorem series_eq (a : Event) (n : Vacana) :
    series a n = B012.byFruit (fruit a n) :=
  (B012.ordinaryNic .person .thing _).2

-- connects: Panini.Certified.ActiveChoice | Panini.Batch.B012 | series_iff | Evaluate the two local benefit tests and the transitive causative choice on one instigator and event.
theorem series_iff (a : Event) (n : Vacana) (p : Pada) :
    p ∈ series a n ↔ Permits a p := by
  rw [series_eq,fruit]
  split
  · rename_i w
    have h := (explicit _ _).mp w
    cases p <;> simp [B012.byFruit,Permits,h,benefits h]
  · rename_i w
    have h := mt (explicit _ _).mpr w
    split
    · rename_i q
      have u := ((benefit _ _).mp q).1
      cases p <;> simp [B012.byFruit,Permits,h,u]
    · rename_i q
      have u : ¬Benefits a := fun z => q ((benefit _ _).mpr ⟨z,h⟩)
      cases p <;> simp [B012.byFruit,Permits,h,u]

theorem two (a : Event) (n : Vacana) :
    .parasmai ∈ series a n ∧ .atmane ∈ series a n ↔ Signaled a := by
  simp only [series_iff,Permits]
  exact ⟨fun ⟨u,v⟩ => u.resolve_left (fun f => f v),fun h => ⟨.inr h,benefits h⟩⟩

def principal : Event := {sample with benefits := [(6,.principal 8 3)]}
def overt : Event := {principal with benefits := (6,.cue 8 3) :: principal.benefits}

theorem benefit_controls :
    series sample .eka = [.parasmai] ∧ series principal .eka = [.atmane] ∧
    series overt .eka = [.parasmai,.atmane] ∧
    series {sample with benefits := [(6,.principal 8 1)]} .eka = [.parasmai] ∧
    series {sample with benefits := [(6,.incidental 8 3)]} .eka = [.parasmai] ∧
    series {principal with benefits := (6,.cue 9 3) :: principal.benefits} .eka = [.atmane] ∧
    series {principal with benefits := (5,.cue 8 3) :: principal.benefits} .eka = [.atmane] := by
  decide +kernel

end Panini.Whole.Cooking
