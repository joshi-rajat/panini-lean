import Panini.Whole.NewCitation

/-!
# Citation controls

The two strings with ghṛta repeat the data in the local 2.3.63
certificate. All other text records here are synthetic controls,
including the use of a single dual spelling for two event analyses.
-/

namespace Panini.Whole.Citation.Example
open Certified.CaseAssignment
open Certified.UsageConditions (Record w)

def ghee : Lexeme := ⟨"Gft","ghṛta",.neuter⟩
def deva : Lexeme := ⟨"dev","deva",.masc⟩

def text : Record :=
  ⟨"Kāśikā",[],w " yajate",[("Kāśikā",w "Gftasya yajate"),("Kāśikā",w "Gftena yajate")]⟩

def event (r : Record) (k : Role) : Context :=
  ⟨⟨⟨1,2,k⟩,[]⟩,"yaj-devapūjā",true,r⟩

def sample : Input := ⟨event text .instrument,ghee,1⟩

def emits (i : Input) := (grammar false).outputs i

def set : Record :=
  ⟨"A",w "a ",w " b",[("B",w "a devAya b"),("A",w "a devasya b"),
      ("A",w "c devAya b"),("A",w "a devAya c"),("A",w "a devAByAm b")]⟩

def gift := event set .recipient

def witness : Input := ⟨gift,deva,1⟩

theorem gains :
    emits sample = ["ghṛtena","ghṛtasya"] ∧
    emits (texts sample []) = [] ∧
    emits (texts sample [("Kāśikā",w "Gftasya yajate")]) = ["ghṛtasya"] ∧
    emits witness = ["devasya"] ∧
    emits (add witness ("A",w "a devAya b")) = ["devāya","devasya"] ∧
    emits (add witness ("A",w "a devasya b")) = ["devasya"] := by
  decide +kernel

theorem dual :
    read gift deva "devābhyām" = [(.du,.recipient)] ∧
    read (event set .instrument) deva "devābhyām" = [(.du,.means)] ∧
    read gift deva "devāya" = [] ∧
    read gift deva "devasya" = [(.sg,.genitive)] ∧
    emits ⟨gift,deva,2⟩ = ["devābhyām"] ∧
    emits ⟨event set .instrument,deva,2⟩ = ["devābhyām"] := by
  decide +kernel

def marked (k : Nat) :=
  {gift with argument := ⟨⟨1,2,.recipient⟩,[⟨⟨k,2,.recipient⟩,some .krt⟩]⟩}

theorem controls :
    emits ⟨marked 1,deva,1⟩ = [] ∧ emits ⟨marked 2,deva,1⟩ = ["devasya"] ∧
    emits ⟨{gift with vedic := false},deva,1⟩ = [] ∧
    emits ⟨gift,deva,0⟩ = [] ∧ emits ⟨gift,deva,3⟩ = [] ∧
    emits ⟨gift,{deva with code := "devA"},1⟩ = [] ∧
    emits ⟨{sample.context with verb := "yaj"},ghee,1⟩ = [] ∧
    emits ⟨event text .agent,ghee,1⟩ = [] := by
  decide +kernel

end Panini.Whole.Citation.Example
