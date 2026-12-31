import Panini.Whole.NearBoundary
import Panini.Whole.Collision

/-!
# The accompanying accusative in the Nyāsa

The supplement cited in the Nyāsa on 8.1.7 supplies this case
for the three **repeated** expressions. Treat that qualification
as an external interpretation. Do not infer an object role merely
from an accusative. The other mode omits this supplement.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.7.htm
-/

namespace Panini.Whole.Near
open Batch Certified
open Repetition (Form Nearness)

open Nouns
open B063 (Count Case)

def row (supplement : Bool) (p : Echo.Pair) : Option Case :=
  if supplement && p.occurrences[1]?.any (·.amredita) then some .acc else none

theorem row_iff {i h p} (a : (h,p) ∈ generate i) (b : Bool) (c : Case) :
    row b p = some c ↔ b = true ∧ c = .acc := by
  obtain ⟨_,rfl⟩ := (checked ..).mp a
  cases b <;> simp [row,Echo.pair,eq_comm]

structure Context where
  particle : Input
  manner : Manner
  supplement : Bool
  noun : Entry
  count : Nat

def Context.ask (x : Context) (c : Case) : Nouns.Request :=
  ⟨x.noun,c,x.count⟩

def nominal (s : Bool) (x : Context) (p : Echo.Pair) :=
  (row x.supplement p).toList.flatMap fun c =>
    (inflect s).run (x.ask c)

theorem selected {x : Context} {h p} (a : (h,p) ∈ generate x.particle)
    (s : Bool) (t : History) (w : String) :
    (t,w) ∈ nominal s x p ↔ x.supplement = true ∧ Legal (x.ask .acc) t w := by
  simp [nominal,List.mem_flatMap,Option.mem_toList,Option.mem_def,row_iff a,Pass.checked,
    and_assoc,exists_and_left]
  intro _; rfl

theorem ordinary {s b : String} (h : Nominal.BaseOf s b) (w : String) :
    first (b ++ w) = first s := by
  obtain ⟨v,j,_⟩ := h
  simp only [first,String.data_append,v]
  cases e : b.data <;> simp [e] at j ⊢

theorem initial {e : Entry} {n : Count} {w : String}
    (h : (e,.acc,n) ∈ Unknown.identify w) : first w = first e.stem := by
  cases e with
  | ordinary s g =>
    cases hb : Integration.Retroflex.base? s with
    | none => simp [Unknown.identify_iff,analyze,Grammar.Paradigm.analyze,hb] at h
    | some b =>
      rw [Collision.inverse_form hb] at h
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
      exact ordinary ((Nominal.parse_iff _ _).mp hb) z
  | alternating r =>
    have k (v : Derivation.StemAlternation.Lexeme) (m : Count) :
        ∀ y ∈ Derivation.StemAlternation.forms v .acc m, first y = first (Alternating.stem v) := by
      cases v <;> rename_i key <;> cases key <;> cases m <;> decide +kernel
    apply k r n
    simp [Unknown.identify_iff,analyze,Derivation.StemAlternation.analyse] at h
    exact h.2

theorem preserves {x : Context} {t w} (h : Legal (x.ask .acc) t w) :
    Soft w ↔ Soft x.noun.stem := by
  have y := ((inflect false).realizes (x.ask .acc) w).mpr ⟨t,h⟩
  obtain ⟨n,_,k⟩ := (Nouns.reverse ..).mp y
  rw [Soft,Soft,initial ((Unknown.identify_iff x.noun .acc n w).mpr k)]

end Panini.Whole.Near
