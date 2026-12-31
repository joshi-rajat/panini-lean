import Panini.Certified.Sandhi
import Panini.Whole.ManyePair

namespace Panini.Whole.Manye
open Batch Grammar Certified SentenceAccent
open B183 (Contour Tone nighata)

/-!
# Two singular middle endings on two supplied pre-ending bases

The lexical work up to bhokṣya and manya remains upstream. At
each boundary e replaces the preceding a by internal pararūpa.
Before se the a survives.
-/

inductive Part where
  | future | think
  deriving DecidableEq, Repr

def base : Part → String
  | .future => "bhokṣy"
  | .think => "many"

def cell (p : Part) (x : Agreement.Ending) : AgreementEndings.Cell :=
  ⟨if p = .future then .lrt else .lat,.atma,Personal.person62 x.person,
    Personal.number62 x.number⟩

open Sandhi in
def contact : Sandhi.Context := {w := ⟨basic .a,basic .e,true,[basic .e]⟩}

def join (p : Part) (x : Agreement.Ending) : Option String :=
  match AgreementEndings.middle (cell p x) with
  | (.ti,"e") => if Sandhi.internal contact then some (base p ++ "e") else none
  | (.thas,"se") => some (base p ++ "ase")
  | _ => none

def WordForm (p : Part) (x : Agreement.Ending) (w : String) :=
  (AgreementEndings.middleSpec .ti ⟨cell p x,"e"⟩ ∧
     Sandhi.Internal contact ∧ w = base p ++ "e") ∨
  (AgreementEndings.middleSpec .thas ⟨cell p x,"se"⟩ ∧ w = base p ++ "ase")

theorem boundary (p : Part) (x : Agreement.Ending) (w : String) :
    join p x = some w ↔ WordForm p x w := by
  rw [WordForm,← AgreementEndings.exactTi.iff_spec,
    ← AgreementEndings.exactThas.iff_spec,← Sandhi.exactInternal.iff_spec]
  have a : (cell p x).mode.marker = some 'ṭ' := by cases p <;> rfl
  have b : (cell p x).pada = .atma := rfl
  simp only [AgreementEndings.middleRun,a,b,beq_self_eq_true,Bool.true_and,beq_iff_eq]
  unfold join
  split
  · rename_i e
    rw [e]
    cases u : Sandhi.internal contact <;> simp [u,eq_comm]
  · rename_i e
    rw [e]
    simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq,false_and,false_or,
      eq_self_iff_true,true_and]
    exact eq_comm
  · rename_i e k
    have u : AgreementEndings.middle (cell p x) ≠ (.ti,"e") := e
    have d : AgreementEndings.middle (cell p x) ≠ (.thas,"se") := k
    simp [u,d]

structure PairWords where
  future : String
  think : String
  deriving DecidableEq, Repr

def spelling (a b : Agreement.Ending) : Option PairWords := do
  let f ← join .future a
  let m ← join .think b
  return ⟨f,m⟩

def Wording (a b : Agreement.Ending) (p : PairWords) :=
  WordForm .future a p.future ∧ WordForm .think b p.think

theorem spells (a b : Agreement.Ending) (p : PairWords) :
    spelling a b = some p ↔ Wording a b p := by
  cases p
  rw [spelling,Wording,← boundary,← boundary]
  cases join .future a <;> cases join .think b <;> simp

def table : Bool → PairWords
  | true => ⟨"bhokṣyase","manye"⟩
  | false => ⟨"bhokṣye","manyase"⟩

theorem computed (j : Bool) :
    spelling (forms j).1 (forms j).2 = some (table j) := by cases j <;> rfl

theorem result {s : Reading} (h : Valid s) {a b : Agreement.Ending}
    (u : Agreement.Permitted (pair s) a b) (p : PairWords) :
    Wording a b p ↔ p = table s.joking := by
  have k := (licensed h a b).mp u
  have e := congrArg (fun z => spelling z.1 z.2) k
  change spelling a b = _ at e
  rw [← spells,e]
  simp [computed,eq_comm]

end Panini.Whole.Manye
