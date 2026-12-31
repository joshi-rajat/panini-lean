import Panini.Certified.Particles
import Panini.Certified.Designations

/-!
# Competing sources of gati

The action, word occurrence, dependencies and meanings refer to a
single analysis. The result field of the local query is always replaced.
An application contributes gati with nipāta. Optionality leaves other
independent introductions intact. The kṛñ exception on tiras is
resolved before this comparison. Actual cvi is tested separately
from a change of state without that suffix.
-/

namespace Panini.Whole.Gati
open Batch Certified.Particles

inductive Rule where
  | becoming | echo | respect | alam | antar | desire | puras | astam | accha | adas
  | tiras | strength | inner | place | marriage | binding | analogy
  deriving DecidableEq, Repr

def run : Rule → Query → Bool
  | .becoming => gati becoming .obligatory
  | .echo => gati echo .obligatory
  | .respect => gati respect .obligatory
  | .alam => gati (atSense ["alam"] .adornment) .obligatory
  | .antar => gati (outsideSense ["antar"] .possession) .obligatory
  | .desire => gati (atSense ["kaṇe","manas"] .satiety) .obligatory
  | .puras => gati (invariant "puras") .obligatory
  | .astam => gati (invariant "astam") .obligatory
  | .accha => gati accha .obligatory
  | .adas => gati (outsideSense ["adas"] .addressingAnother) .obligatory
  | .tiras => resolvedTiras
  | .strength => krRule strengthWords .optional
  | .inner => krRule innerWords .optional
  | .place => krRule placeWords .optional
  | .marriage => krRule hands .obligatory
  | .binding => bindingRule
  | .analogy => krRule analogies .obligatory

def Holds : Rule → Query → Prop
  | .becoming => becomingSpec
  | .echo => echoSpec
  | .respect => respectSpec
  | .alam => alamSpec
  | .antar => antarSpec
  | .desire => desireSpec
  | .puras => purasSpec
  | .astam => astamSpec
  | .accha => acchaSpec
  | .adas => adasSpec
  | .tiras => fun q => attached q ∧ q.item = .lexeme "tiras" ∧
      q.meaning = .concealment ∧ (marked q ∨ q.action.root = .krn ∧ q.result = [])
  | .strength => strengthSpec
  | .inner => innerSpec
  | .place => placeSpec
  | .marriage => marriageSpec
  | .binding => bindingSpec
  | .analogy => analogySpec

theorem proof (r : Rule) (q : Query) : run r q = true ↔ Holds r q := by
  cases r
  · exact exactBecoming.iff_spec _
  · exact exactEcho.iff_spec _
  · exact exactRespect.iff_spec _
  · exact exactAlam.iff_spec _
  · exact exactAntar.iff_spec _
  · exact exactDesire.iff_spec _
  · exact exactPuras.iff_spec _
  · exact exactAstam.iff_spec _
  · exact exactAccha.iff_spec _
  · exact exactAdas.iff_spec _
  · exact tiras_effect _
  · exact exactStrength.iff_spec _
  · exact exactInner.iff_spec _
  · exact exactPlacement.iff_spec _
  · exact exactMarriage.iff_spec _
  · exact exactBinding.iff_spec _
  · exact exactAnalogy.iff_spec _

def rules : List Rule :=
  [.becoming,.echo,.respect,.alam,.antar,.desire,.puras,.astam,.accha,.adas,
    .tiras,.strength,.inner,.place,.marriage,.binding,.analogy]

def issue (q : Query) (v : Bool) : Query :=
  {q with result := if v then [.nipata,.gati] else []}

def sources (q : Query) (v : Bool) :=
  rules.filter fun r => run r (issue q v)

theorem sources_iff (q : Query) (v : Bool) (r : Rule) :
    r ∈ sources q v ↔ Holds r (issue q v) := by
  have p : r ∈ rules := by cases r <;> decide
  simp [sources,proof,p]


theorem connected {q : Query} {r : Rule} (h : Holds r (issue q true)) : attached q := by
  cases r <;> exact h.1

theorem relaxed {q : Query} {r : Rule} (h : Holds r (issue q false)) :
    Holds r (issue q true) ∧ q.action.root = .krn := by
  cases r <;> simp [Holds,issue,alternatives,marked,becomingSpec,echoSpec,respectSpec,
    alamSpec,antarSpec,desireSpec,purasSpec,astamSpec,acchaSpec,adasSpec,strengthSpec,
    innerSpec,placeSpec,marriageSpec,bindingSpec,analogySpec] at h ⊢
  all_goals first | exact ⟨h,h.2.1⟩ | exact ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩

end Panini.Whole.Gati
