import Panini.Whole.VisargaStemFamily
import Panini.Whole.NearAcc

/-!
# All readings with the old budget

A previously unmarked display cannot acquire even a single extra
reading. On it the inverse can reuse the earlier reader verbatim.
-/

namespace Panini.Whole.VisargaStem
open Batch
open Nouns (Entry)
open B063 (Case Count)

theorem unmarked (r : Derivation.StemAlternation.Lexeme) (c : Case) (n : Count) :
    ∀ w ∈ Derivation.StemAlternation.forms r c n, 'ḥ' ∉ w.data.dropLast := by
  cases r <;> rename_i k <;> cases k <;> cases c <;> cases n <;> decide +kernel

theorem old_entry (e : Entry) (c : Case) (n : Count) (w : String) :
    (e,c,n) ∈ Unknown.identify w ↔ (c,n) ∈ analyze e w ∧ ¬ Marked w := by
  rw [Unknown.identify_iff]
  cases e with
  | ordinary s g => exact old s g c n w
  | alternating r =>
    refine ⟨fun h => ⟨h,unmarked r c n w ?_⟩,And.left⟩
    simp [Nouns.analyze,Derivation.StemAlternation.analyse] at h
    exact h.2

theorem recall {e : Entry} {c n w} (a : (c,n) ∈ analyze e w) :
    e ∈ Unknown.candidates w := by
  cases e with
  | ordinary s g => exact candidates (s := s) (g := g) a
  | alternating r => exact Unknown.recall (.alternating r) w c n a

def identify (w : String) : List Unknown.Reading :=
  if w.data.dropLast.contains 'ḥ' then
    Unknown.unique ((Unknown.candidates w).flatMap fun e => (analyze e w).map (e,·))
  else Unknown.identify w

theorem readings (e : Entry) (c : Case) (n : Count) (w : String) :
    (e,c,n) ∈ identify w ↔ (c,n) ∈ analyze e w := by
  unfold identify
  split
  · simp [List.mem_flatMap,List.mem_map]
    exact fun a => recall a
  · rename_i k
    have p : ¬ Marked w := mt List.contains_iff_mem.mpr k
    simp [old_entry,p]

theorem distinct (w : String) : (identify w).Nodup := by
  unfold identify
  split <;> exact Unknown.nodup _

theorem conservative (w : String) (h : Unknown.identify w ≠ []) :
    identify w = Unknown.identify w := by
  obtain ⟨⟨e,c,n⟩,a⟩ := List.exists_mem_of_ne_nil _ h
  have j := ((old_entry ..).mp a).2
  simp [identify,List.contains_iff_mem,show 'ḥ' ∉ w.data.dropLast from j]

theorem initial {e : Entry} {n w} (h : (e,.acc,n) ∈ identify w) :
    Near.first w = Near.first e.stem := by
  rw [readings] at h
  cases e with
  | ordinary s g =>
    unfold Near.first
    rw [first (s := s) (g := g) h]
    rfl
  | alternating r =>
    exact Near.initial ((Unknown.identify_iff (.alternating r) .acc n w).mpr h)

end Panini.Whole.VisargaStem
