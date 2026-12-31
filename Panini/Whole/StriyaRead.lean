import Panini.Whole.StriyaSurface

/-!
# Four cells at a pause from the analysed source

Require short a as well as a winning, audible ṭāp. A lexical base with
the same spelling on which the age prescription prevails is a control.
The program searches histories. The specification quantifies over
permissible school evidence without referring to the history list.
-/

namespace Panini.Whole.Striya
open Batch Certified

def neck (x : AgeStem.Input) := x.word.toList.dropLast

def Short (x : AgeStem.Input) := ∃ p, x.word.toList = p ++ ['a']

def Accepted (x : AgeStem.Input) :=
  Short x ∧ AgeStem.Scope x ∧ ∃ e, AgeStem.Heard x e ∧
    AgeStem.Wins x (AgeStem.stem x e) .tap

def output (x : AgeStem.Input) (k : Slot) :=
  String.mk (neck x ++ k.tail)

def words (x : AgeStem.Input) (k : Slot) : List String :=
  if B063.endsIn x.word 'a' then
    (inflections x k.caseOf k.number).filterMap fun z =>
      if z.1 == AgeStem.visible x.word .tap then realize (neck x) z.2 else none
  else []

theorem short_iff (x : AgeStem.Input) : B063.endsIn x.word 'a' = true ↔ Short x :=
  Feminines.ends_iff {word := x.word} 'a'

theorem selected (x : AgeStem.Input) (k : Slot) (u : String) :
    (AgeStem.visible x.word .tap,u) ∈ inflections x k.caseOf k.number ↔
    (AgeStem.Scope x ∧ ∃ e, AgeStem.Heard x e ∧
      AgeStem.Wins x (AgeStem.stem x e) .tap) ∧ u = k.tag := by
  rw [inflections,reflect _ _ (terminal x),AgeStem.observed]
  rfl

-- connects: Panini.Whole.StriyaResolved | Panini.Whole.StriyaSurface | spell | Resolve the age reading and school, follow the ṭāp history to su, ṭā or os and realize precisely its form at pause.
theorem spell (x : AgeStem.Input) (k : Slot) (w : String) :
    w ∈ words x k ↔ Accepted x ∧ w = output x k := by
  simp only [words,List.mem_ite_nil_right,short_iff,List.mem_filterMap,
    Option.ite_none_right_eq_some,beq_iff_eq]
  constructor
  · rintro ⟨a,⟨o,u⟩,h,rfl,z⟩
    obtain ⟨e,rfl⟩ := (selected _ _ _).mp h
    rw [realized] at z
    exact ⟨⟨a,e⟩,(Option.some.inj z).symm⟩
  · rintro ⟨⟨a,e⟩,rfl⟩
    exact ⟨a,_,(selected x k _).mpr ⟨e,rfl⟩,rfl,realized (neck x) k⟩

theorem width (x : AgeStem.Input) (k : Slot) : (words x k).length ≤ 2 := by
  unfold words
  split
  · exact Nat.le_trans (List.length_filterMap_le _ _) (atMostTwo x k.caseOf k.number)
  · decide

def slots : List Slot := [.subject,.instrument,.genitive,.locative]

def read (x : AgeStem.Input) (w : String) := slots.filter fun k => (words x k).contains w

theorem read_iff (x : AgeStem.Input) (w : String) (k : Slot) :
    k ∈ read x w ↔ Accepted x ∧ w = output x k := by
  have p : k ∈ slots := by cases k <;> decide
  simp [read,p,spell]

theorem collision (x : AgeStem.Input) (k j : Slot) :
    output x k = output x j ↔ k = j ∨
      (k = .genitive ∧ j = .locative) ∨ (k = .locative ∧ j = .genitive) := by
  have h : output x k = output x j ↔ k.tail = j.tail := by
    simp [output]
  rw [h]
  cases k <;> cases j <;> decide


theorem ambiguity (x : AgeStem.Input) (w : String) (k j : Slot) (d : k ≠ j) :
    (k ∈ read x w ∧ j ∈ read x w) ↔ Accepted x ∧ w = output x .genitive ∧
      ((k = .genitive ∧ j = .locative) ∨ (k = .locative ∧ j = .genitive)) := by
  rw [read_iff,read_iff]
  constructor
  · rintro ⟨⟨a,e⟩,_,t⟩
    rcases ((collision x k j).mp (e.symm.trans t)).resolve_left d with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨a,e,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨a,t,Or.inr ⟨rfl,rfl⟩⟩
  · rintro ⟨a,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> exact ⟨⟨a,rfl⟩,a,rfl⟩

def garland : AgeStem.Input := {word := "māla", school := some false}
def young : AgeStem.Input :=
  {word := "vadhūṭa", reading := .age (.lexical 1 3) false,school := some false}

theorem examples :
    slots.map (words garland) = [["mālā"],["mālayā"],["mālayoḥ"],["mālayoḥ"]] ∧
    read garland "mālayoḥ" = [.genitive,.locative] ∧
    read garland "mālāḥ" = [] ∧
    words young .subject = [] ∧
    words {young with reading := .age .unrelated false} .subject = ["vadhūṭā"] ∧
    words {garland with gender := .neuter} .subject = [] := by
  decide +kernel

end Panini.Whole.Striya
