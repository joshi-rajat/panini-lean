import Panini.Whole.VisargaStemNominal
import Panini.Whole.Collision

/-!
# Inverting the extended stem interface

An internal ḥ in a display is always lexical. A word-final ḥ at
pause never forces us to postulate one inside the stem.
-/

namespace Panini.Whole.VisargaStem
open Integration Batch Grammar
open B063 (Case Count)
open Paradigm (Gender)

theorem form (s : String) (g : Gender) (c : Case) (n : Count) (w : String) :
    (c,n) ∈ parse s g w ↔ ∃ b, Base s b ∧ w ∈ Paradigm.forms b g c n := by
  simp [parse,List.mem_flatMap,Option.mem_toList,Option.mem_def,reads,Paradigm.mem_search_iff]

def Marked (w : String) := 'ḥ' ∈ w.data.dropLast

theorem ending : ∀ t ∈ Collision.inventory, t.data ≠ [] ∧ 'ḥ' ∉ t.data.dropLast := by
  decide +kernel

theorem internal_iff {s g c n w} (a : (c,n) ∈ parse s g w) :
    Marked w ↔ 'ḥ' ∈ s.data := by
  obtain ⟨b,⟨e,_⟩,j⟩ := (form ..).mp a
  obtain ⟨t,v,rfl⟩ := List.mem_map.mp j
  obtain ⟨f,p⟩ := ending t (Collision.covers _ _ _ _ t v)
  simp [Marked,String.data_append,List.dropLast_append_of_ne_nil f,e,p]

theorem old (s : String) (g : Gender) (c : Case) (n : Count) (w : String) :
    (c,n) ∈ Paradigm.analyze s g w ↔ (c,n) ∈ parse s g w ∧ ¬ Marked w := by
  by_cases k : 'ḥ' ∈ s.data
  · have j : Retroflex.base? s = none := by
      cases h : Retroflex.base? s with
      | none => rfl
      | some b => exact False.elim (((ordinary ..).mp ((Nominal.parse_iff ..).mp h)).2 k)
    simp only [Paradigm.analyze,j,List.not_mem_nil,false_iff,not_and]
    exact fun h f => f ((internal_iff h).mpr k)
  · have j : (c,n) ∈ parse s g w ↔ (c,n) ∈ Paradigm.analyze s g w := by
      simp only [parse,unchanged s k,Paradigm.analyze]
      cases Retroflex.base? s <;> simp
    rw [← j]
    exact ⟨fun a => ⟨a,mt (internal_iff a).mp k⟩,And.left⟩

theorem first {s g c n w} (a : (c,n) ∈ parse s g w) :
    w.data.head? = s.data.head? := by
  obtain ⟨b,⟨e,f,_⟩,j⟩ := (form ..).mp a
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp j
  simp only [String.data_append,e]
  cases d : b.data <;> simp [d] at f ⊢

theorem candidates {s g c n w} (a : (c,n) ∈ parse s g w) :
    Nouns.Entry.ordinary s g ∈ Unknown.candidates w := by
  obtain ⟨b,⟨e,_⟩,j⟩ := (form ..).mp a
  obtain ⟨t,v,rfl⟩ := List.mem_map.mp j
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨_,Unknown.width _ _ _ _ t v,?_⟩
  have f : Unknown.restore (b ++ t) t.data.length = s := by
    simp [Unknown.restore,String.data_append,List.take_left,← e]
  rw [f]
  cases g <;> simp

end Panini.Whole.VisargaStem
