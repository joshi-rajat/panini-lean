import Panini.Whole.StriyaScope

/-!
# Initial licenses before the special prohibitions

Keep each ground for ṅīp, even when the same resulting suffix has
already been licensed. Offer selection is a distinct question from
whether the derived stem can enter one of the 21 nominal slots.
-/

namespace Panini.Whole.Striya
open Catalog Batch Certified Feminines

inductive Ground where
  | aOrList | ending | marked
  deriving Repr, DecidableEq

def Ground.number : Ground → Nat
  | .aOrList => 4
  | .ending => 5
  | .marked => 6

def Ground.affix : Ground → Offer
  | .aOrList => .tap
  | _ => .ngip

def Ground.basis : Ground → Basis
  | .aOrList => .tap
  | _ => .ngip

def gate (s : Stem) (g : Ground) := applies ⟨4,1,g.number⟩ s

theorem gate_iff (s : Stem) (g : Ground) : gate s g = true ↔ Feminine s := by
  have n : 4 ≤ g.number ∧ g.number ≤ 6 := by cases g <;> decide
  have m : valid ⟨4,1,g.number⟩ := by cases g <;> decide
  rw [gate,site_iff,Required,and_iff_right m]
  have j : Inside ⟨4,1,g.number⟩ := .inl ⟨rfl,.inr (by dsimp; omega)⟩
  have f : From ⟨4,1,g.number⟩ 3 := ⟨rfl,rfl,by dsimp; omega,by dsimp; omega⟩
  have k : ¬From ⟨4,1,g.number⟩ 14 := by simp [From]; omega
  simp only [j,true_and,k,f,true_implies,false_implies,and_true]
  exact and_iff_right_of_imp fun h => Or.inl h.1

def introduce (s : Stem) (g : Ground) :=
  gate s g && Feminines.run (match g with
    | .aOrList => regularA
    | .ending => rn
    | .marked => markedU) ⟨s,s.word,g.affix⟩

def Grounded (s : Stem) (g : Ground) :=
  Feminine s ∧ match g with
    | .aOrList => Gana.ajadi ∈ s.classes ∨ Ends s 'a'
    | .ending => Ends s 'ṛ' ∨ Ends s 'n'
    | .marked => ∃ e ∈ s.terminal, UGives e

theorem introduction (s : Stem) (g : Ground) :
    introduce s g = true ↔ Grounded s g := by
  rw [introduce.eq_def,Bool.and_eq_true,gate_iff]
  cases g <;> simp [exactTap.iff_spec,exactRN.iff_spec,exactUgit.iff_spec,
    Grounded,regularASpec,rnSpec,uSpec,Puts,Ground.affix]

def grounds (s : Stem) :=
  [Ground.aOrList,.ending,.marked].filter (introduce s)

theorem offered (s : Stem) (g : Ground) : g ∈ grounds s ↔ Grounded s g := by
  have v : g ∈ [Ground.aOrList,.ending,.marked] := by cases g <;> decide
  rw [grounds,List.mem_filter,and_iff_right v,introduction]

end Panini.Whole.Striya
