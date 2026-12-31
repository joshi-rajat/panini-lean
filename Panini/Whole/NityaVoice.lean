import Panini.Whole.NityaRoot
import Panini.Certified.ActiveChoice

/-!
# Who benefits from the action?

We take a plain root with no independent earlier middle ground.
The input supplies result and cue facts for arbitrary event IDs.
Only an explicit cue for the same result and actor licenses both
series for the cooking entry. The talk entry has no such marker.
-/

namespace Panini.Whole.Nitya
open Batch Certified ActiveChoice Derivation
open B018 (Pada)

structure Event where
  root : Root
  actor : Nat
  id : Nat
  facts : List (Nat × Fact) := []

def Benefits (x : Event) :=
  ∃ j, (x.id,Fact.principal j x.actor) ∈ x.facts

def Spoken (x : Event) :=
  ∃ j, (x.id,Fact.principal j x.actor) ∈ x.facts ∧ (x.id,Fact.cue j x.actor) ∈ x.facts

theorem benefit {x} (h : Spoken x) : Benefits x := by
  obtain ⟨j,m,_⟩ := h
  exact ⟨j,m⟩

def ask (x : Event) : ActiveChoice.Query :=
  {stem := .plain .other,actor := x.actor,event := x.id,facts := x.facts,
   marks := if (analyze x.root).any Markers.byBenefit then [.svarita] else []}

theorem marker (x : Event) : MarkedBase (ask x) ↔ x.root = .cook := by
  simp only [MarkedBase,ask,(parsed x.root).2.2.2.2.2.2]
  split <;> simp_all

theorem chosen (x : Event) : Middle (ask x) := by
  exact ⟨rfl,.inl ⟨9,rfl,by decide⟩⟩

def byWord (x : Event) := both explicitWord (ask x)
def byVerb (x : Event) := benefitMiddle marked (ask x)

theorem choice (x : Event) :
    byWord x = true ↔ x.root = .cook ∧ Spoken x := by
  rw [byWord,exactWord.iff_spec,Explicit,marker]
  simp only [chosen,or_true,and_true]
  have f : ¬ApaVad (ask x) := by simp [ApaVad,ask]
  have g : ¬NicBase (ask x) := by simp [NicBase,ask]
  have h : ¬Control (ask x) := by simp [Control,ask]
  have j : ¬Bare (ask x) := by simp [Bare,ask]
  simp only [f,g,h,j,or_false]
  rfl

theorem must (x : Event) :
    byVerb x = true ↔ x.root = .cook ∧ Benefits x ∧ ¬Spoken x := by
  rw [byVerb,exactMarked.iff_spec,ForActor,marker,and_iff_left (chosen x)]
  rfl

def residue (x : Event) : RemainingVoices.Residual :=
  ⟨{occurrence := x.id,facts := [],
    grounds := if byVerb x then [⟨x.id,72,.atmane,[]⟩] else []},{member := .ting 0}⟩

def series (x : Event) : List Pada :=
  if byWord x then [.parasmai,.atmane]
  else if byVerb x then [.atmane]
  else if RemainingVoices.defaultRun (residue x) then [.parasmai] else []

def Permits (x : Event) : Pada → Prop
  | .parasmai => x.root ≠ .cook ∨ ¬Benefits x ∨ Spoken x
  | .atmane => x.root = .cook ∧ Benefits x

theorem default_ok (x : Event) (h : ¬ byVerb x = true) :
    RemainingVoices.defaultSpec (residue x) := by
  rw [← RemainingVoices.exactResidual.iff_spec,residue,if_neg h]
  rfl

theorem voices (x : Event) (p : Pada) : p ∈ series x ↔ Permits x p := by
  unfold series
  split
  · rename_i h
    obtain ⟨r,k⟩ := (choice _).mp h
    cases p <;> simp [Permits,k,r,benefit k]
  · split
    · rename_i h
      obtain ⟨r,b,k⟩ := (must _).mp h
      cases p <;> simp [Permits,r,b,k]
    · rename_i a b
      rw [if_pos ((RemainingVoices.exactResidual.iff_spec _).mpr (default_ok _ b))]
      rw [choice] at a
      rw [must] at b
      by_cases h : x.root = .cook
      · have n : ¬ Benefits x := fun z => b ⟨h,z,fun y => a ⟨h,y⟩⟩
        cases p <;> simp [Permits,n]
      · cases p <;> simp [Permits,h]

end Panini.Whole.Nitya
