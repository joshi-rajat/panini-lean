import Panini.Whole.VisargaStemRecover

/-!
# How much of a lexical entry is forced by the accusative?
-/

namespace Panini.Whole.VisargaStem
open Batch Grammar
open B063 (Case Count)
open Paradigm (Gender)
open Nouns (Entry)

theorem acc_tails (b : Bool) (g j : Gender) (n m : Count) :
    ∀ t ∈ Paradigm.tails g b .acc n, t ∈ Paradigm.tails j b .acc m ↔
      m = n ∧ (n = .sg ∨ j = g) := by
  cases b <;> cases g <;> cases j <;> cases n <;> cases m <;> decide +kernel

theorem acc (s : String) (g : Gender) (n : Count) (w : String)
    (a : (.acc,n) ∈ parse s g w) (t : String) (j : Gender) (m : Count) :
    (.acc,m) ∈ parse t j w ↔ t = s ∧ m = n ∧ (n = .sg ∨ j = g) := by
  obtain ⟨b,k,l⟩ := (form ..).mp a
  rw [form]
  constructor
  · rintro ⟨d,f,h⟩
    have e : b = d := by
      apply Classical.byContradiction
      intro ne
      have p := (Collision.classification ne ..).mp ⟨l,h⟩
      simp [Collision.Pattern] at p
    subst d
    have u : t = s := congrArg String.mk (f.1.trans k.1.symm)
    obtain ⟨x,v,rfl⟩ := List.mem_map.mp l
    obtain ⟨y,q,z⟩ := List.mem_map.mp h
    have p := congrArg String.data z
    simp only [String.data_append,List.append_cancel_left_eq] at p
    have r : y = x := congrArg String.mk p
    subst y
    exact ⟨u,(acc_tails _ _ _ _ _ x v).mp q⟩
  · rintro ⟨rfl,rfl,h⟩
    obtain ⟨x,v,rfl⟩ := List.mem_map.mp l
    exact ⟨b,k,List.mem_map.mpr ⟨x,(acc_tails _ _ _ _ _ x v).mpr ⟨rfl,h⟩,rfl⟩⟩

theorem fixed {s g n w} (k : 'ḥ' ∈ String.data s)
    (a : (.acc,n) ∈ parse s g w) (e : Entry) (m : Count) :
    (.acc,m) ∈ analyze e w ↔ m = n ∧
      ∃ j, e = .ordinary s j ∧ (n = .sg ∨ j = g) := by
  cases e with
  | ordinary t j =>
    simp [analyze,acc s g n w a t j m,and_comm,and_assoc,and_left_comm]
  | alternating r =>
    have d : ¬ (.acc,m) ∈ analyze (.alternating r) w := by
      intro h
      simp [analyze,Nouns.analyze,Derivation.StemAlternation.analyse] at h
      exact (unmarked r .acc m w h.2) ((internal_iff a).mpr k)
    simp [d]

end Panini.Whole.VisargaStem
