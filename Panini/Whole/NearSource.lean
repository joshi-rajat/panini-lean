import Panini.Certified.Adverbs
import Panini.Certified.Comparisons
import Panini.Whole.EchoPair

/-!
# Direction words that can enter the proximity construction

Keep the alternatives of 5.3.31 and the two different endings at
5.3.39–40 available for inspection before testing the exact lexeme
under 8.1.7. The independent particle adhi is given lexically.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.7.htm
-/

namespace Panini.Whole.Near
open Batch Certified
open Repetition (Form Nearness)

inductive Source where
  | above (x : Adverbs.Bearing)
  | direction (x : Comparisons.Orientation)
  | adhi
  | other

inductive Head where | upari | adhi | adhas
  deriving DecidableEq, Repr

def Head.key : Head → String
  | .upari => "upari"
  | .adhi => "adhi"
  | .adhas => "adhas"

def forms : Source → List String
  | .above x =>
    if Adverbs.test Adverbs.defaultDirection ⟨x,.astaati⟩ then
      (Adverbs.fixedForms .urdhva .ordinary x).map Prod.snd
    else []
  | .direction x => (Comparisons.asi x).map Prod.snd ++ Comparisons.inAstati false (x,.astaati)
  | .adhi => ["adhi"]
  | .other => []

def Eligible : Source → Head → Prop
  | .above x,h => Adverbs.field x ∧ x.stem = .urdhva ∧ h = .upari
  | .direction x,h => Comparisons.context x ∧ x.stem = some .adhara ∧ h = .adhas
  | .adhi,h => h = .adhi
  | .other,_ => False

theorem above (x : Adverbs.Bearing) (s : String) :
    s ∈ forms (.above x) ↔
      Adverbs.field x ∧ x.stem = .urdhva ∧ (s = "upari" ∨ s = "upariṣṭāt") := by
  have k (y : B110.Ending) :
      (y,s) ∈ Adverbs.fixedForms .urdhva .ordinary x ↔ Adverbs.above ⟨x,(y,s)⟩ :=
    (Adverbs.test_iff _ ⟨x,(y,s)⟩).symm.trans (Adverbs.exactAbove.iff_spec _)
  simp only [forms]
  split
  · rename_i h
    simp [List.mem_map,Prod.exists,k,Adverbs.above,h,exists_or,exists_and_left]
  · rename_i h
    have j : ¬ Adverbs.field x := fun f => h ((Adverbs.exactAstati.iff_spec _).mpr ⟨f,rfl⟩)
    simp [j]

theorem direction (x : Comparisons.Orientation) (s : String) :
    s ∈ forms (.direction x) ↔ Comparisons.context x ∧
      ((x.stem = some .purva ∧ (s = "puras" ∨ s = "purastāt")) ∨
       (x.stem = some .adhara ∧ (s = "adhas" ∨ s = "adhastāt")) ∨
       (x.stem = some .avara ∧ (s = "avas" ∨ s = "avastāt"))) := by
  have k (y : B110.Ending) :
      (y,s) ∈ Comparisons.asi x ↔ Comparisons.asiReading ⟨x,(y,s)⟩ :=
    (Comparisons.test_iff _ ⟨x,(y,s)⟩).symm.trans (Comparisons.exactAsi.iff_spec _)
  have q : s ∈ Comparisons.inAstati false (x,.astaati) ↔
      Comparisons.astatiReading ⟨(x,.astaati),s⟩ :=
    (Comparisons.test_iff _ ⟨(x,.astaati),s⟩).symm.trans (Comparisons.exactAstati.iff_spec _)
  cases e : x.stem with
  | none => simp [forms,q,List.mem_map,k,Comparisons.asiReading,Comparisons.astatiReading,e]
  | some d =>
    cases d <;> simp [forms,q,List.mem_map,k,Comparisons.asiReading,
      Comparisons.astatiReading,e,exists_and_left,← and_or_left]

theorem heads (s : Source) (h : Head) : h.key ∈ forms s ↔ Eligible s h := by
  cases s <;> cases h <;>
    simp only [above,direction,Eligible,Head.key] <;> simp [forms]

end Panini.Whole.Near
