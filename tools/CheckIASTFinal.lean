import Panini.Batch.B069
import Panini.Certified.Bases
import Panini.Whole.BenefitName
import Panini.Whole.ColorStem
import Panini.Whole.NamedStem

/-!
Regression checks for unbroken IAST lexical keys. Artificial inputs
with the same feature flags isolate the effect of the final vowel.
External hiatus, open-ended dictionaries and the lexical plausibility
of the synthetic meaning assignments are outside these checks.
-/

namespace Panini.EndControls

open Batch.B069 in
example : vowels "kakai".toList = 2 ∧ vowels "kaki".toList = 2 ∧
    shortI "kakai" false = false ∧ shortI "kaki" false = true ∧
    shortI "kaki" true = false ∧ namePlans "kakai" false ≠ [plain .dhak] := by
  decide +kernel

open Certified SecondaryQualities.Defaults

example (p : String) :
    ¬ FeminineAffixes.Ends {word := p ++ "ai"} 'i' ∧
    ¬ FeminineAffixes.Ends {word := p ++ "au"} 'u' ∧
    ¬ Rounded (p ++ "au") ∧ Batch.B095.uFinal (p ++ "au") = false := by
  rw [← FeminineAffixes.ends_iff, ← FeminineAffixes.ends_iff, ← finalU_iff]
  have u : IASTFinal.matchesEnd (p ++ "au") 'ū' = false := by
    simp [IASTFinal.matchesEnd,String.toList,String.data_append]
  simp [FeminineAffixes.ends,finalU,Batch.B095.uFinal,u,
    (IASTFinal.diphthongs p).1,(IASTFinal.diphthongs p).2]

def early (base : String) : Exchange.Early :=
  {base,source := .dat,meaning := .benefit,result := .yat}
def food (base : String) : Food := ⟨{early base with result := .cha},true,false⟩

example : Bases.lastIU "nau" = .other ∧ ¬gava ⟨early "nau","nau",false⟩ ∧
    gava ⟨early "guru","guru",false⟩ ∧ gava ⟨early "vadhū","vadhū",false⟩ ∧
    apupa (food "nau") ∧ ¬apupa (food "caru") ∧ apupa (food "nava") := by
  decide +kernel

open Whole.BenefitName in
example : derive.outputs (forBenefit "nau") = [(("nau",false),.cha)] ∧
    derive.outputs (forBenefit "guru") = [(("guru",false),.yat)] ∧
    Batch.B095.preKrita "nau" false none = [.cha] ∧
    Batch.B095.preKrita "guru" false none = [.yat] := by decide +kernel

open Certified.FeminineAffixes

def test (m : Menu) (s : Stem) (a : Mark) := check m ⟨s,.attach s.word a⟩

example : ¬test qualityU {word := "kau",quality := true} .ngis ∧
    test qualityU {word := "ku",quality := true} .ngis ∧
    ¬test bahu {word := "kai",animalPart := true} .ngis ∧
    test bahu {word := "ki",animalPart := true} .ngis ∧
    ¬test vedicBahu {word := "kai",animalPart := true,vedic := true} .ngis ∧
    test vedicBahu {word := "ki",animalPart := true,vedic := true} .ngis ∧
    ¬test humanI {word := "kai",kind := .humanKind} .ngis ∧
    test humanI {word := "ki",kind := .humanKind} .ngis ∧
    ¬test humanU {word := "kau",kind := .humanKind} .ung ∧
    test humanU {word := "ku",kind := .humanKind} .ung ∧
    ¬test humanU {word := "kyu",kind := .humanKind} .ung := by decide +kernel

example : Whole.ColorStem.forms {front := "ka",vowel := .u,quality := true} = [] ∧
    Whole.ColorStem.forms {front := "ka",vowel := .i,animalPart := true} = [] ∧
    Whole.ColorStem.forms {front := "k",vowel := .u,quality := true} ≠ [] ∧
    Whole.NamedStem.forms {word := "kai",kind := .humanKind,ending := some .iNj, descent := .gotra} = [] := by decide +kernel

end Panini.EndControls
