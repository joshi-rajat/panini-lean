import Panini.Whole.NityaScale
import Panini.Certified.Interpretation
import Panini.Certified.Bases
import Panini.Certified.StemEndings

/-!
# The outer action-degree suffix

Keep the two taddhita layers distinct. We take ām as the audible
suffix of 5.4.11. Its long vowel is present in the input. The
preceding short a is elided at the bha edge by 6.4.148.
-/

namespace Panini.Whole.Nitya
open Batch Certified
open B112 (Degree)

def endName : Degree → PrefixMeanings.DegreeEnd
  | .tarap => .tarap
  | .tamap => .tamap
  | _ => .other

def long (d : Degree) (kind : PrefixMeanings.Comparison) : PrefixMeanings.Degree :=
  ⟨{word := .other,sense := .other,output := .append .amuLong},[.tin],endName d,kind,false⟩

def issue (d : Degree) := PrefixMeanings.compareRun false (long d .action)

theorem issues (d : Degree) :
    issue d = true ↔ d = .tarap ∨ d = .tamap := by
  rw [issue,PrefixMeanings.exactLong.iff_spec]
  cases d <;> simp [PrefixMeanings.longSpec,PrefixMeanings.degreeDomain,
    PrefixMeanings.self,long,endName]

theorem no_substance (d : Degree) :
    ¬ PrefixMeanings.longSpec (long d .substance) := by
  rw [← PrefixMeanings.exactLong.iff_spec]
  cases d <;> decide

def edge (before : List Sound) : Bases.Edge :=
  ⟨before,some {family := .afterSupThroughKap "āmu",onset := .a},.bha⟩

def edit (before : List Sound) (v z : List Char) : StemEndings.Junction :=
  ⟨Bases.classify Bases.bha (edge before),v,'a',{exposed := ['A','m']},z⟩

def admissible (before : List Sound) (v z : List Char) :=
  Bases.bhaSpec (edge before) ∧ (edit before v z).following.taddhita = true ∧
  (edit before v z).bha = true ∧ (edit before v z).final = 'a' ∧ (edit before v z).out = v

theorem deleted (before : List Sound) (v z : List Char) :
    (StemEndings.elideAI (edit before v z) = true ↔ admissible before v z) ∧
    (admissible before v z ↔ z = v) := by
  have h : Bases.classify Bases.bha (edge before) = true := rfl
  have t := (Bases.exactBha.iff_spec _).mp h
  simp only [StemEndings.exactAI.iff_spec,admissible,edit,h,t]
  simp

def rule (d : Degree) : Catalog.Ref :=
  if d = .tarap then ⟨5,3,57⟩ else ⟨5,3,56⟩

def layers (d : Degree) : List Interpretation.Layer :=
  [.other "tiṅ",.taddhita (rule d)]

theorem outermost (d : Degree) :
    ¬ Interpretation.adverb (layers d) ∧
    Interpretation.adverb (layers d ++ [.taddhita ⟨5,4,11⟩]) := by
  rw [← Interpretation.exactIndeclinable.iff_spec,← Interpretation.exactIndeclinable.iff_spec]
  cases d <;> decide

end Panini.Whole.Nitya
