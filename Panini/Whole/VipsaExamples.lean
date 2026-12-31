import Panini.Whole.VipsaText

/-!
# Examples and exclusions for the quality branch of 8.1.4
-/

namespace Panini.Whole.Vipsa.Examples
open Batch Certified Repetition

def beautiful := template "ramaṇīya"
def again : Key := {beautiful with id := 1}

def village : Query := ⟨sample "ramaṇīya","grāma",[.udatta,.anudatta]⟩
def district : Query :=
  {village with stem := "janapada",tones := [.udatta,.anudatta,.anudatta,.anudatta]}

def separate : Scene := ⟨[0,1],[(beautiful,0),(again,1)]⟩
def several : Scene := merge separate [(beautiful,1),(again,0),(again,0)]

theorem sentences :
    (grammar true).outputs village = ["grāmogrāmoramaṇīyaḥ"] ∧
    (grammar false).outputs district = ["janapadojanapadoramaṇīyaḥ"] ∧
    scan "grāmogrāmoramaṇīyaḥ" = [("grāma","ramaṇīya")] ∧
    scan "janapadojanapadoramaṇīyaḥ" = [("janapada","ramaṇīya")] := by
  decide +kernel

theorem invalid :
    (grammar true).outputs {village with tones := [.udatta]} = [] ∧
    (grammar true).outputs {village with situation := separate} = [] ∧
    (grammar false).outputs
      {village with situation := {village.situation with targets := [0,0]}} = [] ∧
    scan "grāmojanapadoramaṇīyaḥ" = [] ∧
    scan "grāmogrāmoramaṇīyāḥ" = [] ∧
    scan "grāmogrāmoramaṇīya" = [] := by
  decide +kernel

/-- Repeating the evidence for one target does not add a third
history. Two complete predications can have one and the same text. -/
theorem histories :
    (grammar true).outputs {village with situation := several} =
      ["grāmogrāmoramaṇīyaḥ","grāmogrāmoramaṇīyaḥ"] ∧
    parse several "grāmogrāmoramaṇīyaḥ" = [(beautiful,"grāma"),(again,"grāma")] ∧
    parse separate "grāmogrāmoramaṇīyaḥ" = [] := by
  decide +kernel

end Panini.Whole.Vipsa.Examples
