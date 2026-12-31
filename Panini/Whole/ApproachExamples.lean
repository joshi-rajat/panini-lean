import Panini.Whole.ApproachGrammar

/-!
# The action example from 8.1.4 and a separate sharpness test

The two targets, sample timeline, object ID and first contour
are illustrative annotations. The spelling with the labial breath
marks an additional pronunciation allowed by this model.
The eight-output stress test makes no claim of attested usage.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.4.htm
-/

namespace Panini.Whole.Approach.Examples
open Batch Certified

def person : Stem := ⟨.p .p,[.p .u,.p .r,.p .u,.p .«ṣ»]⟩
def endWord : Stem := ⟨.p .n,[.p .i,.p .dh,.p .a,.p .n]⟩

def sample (s o : Stem) (b : String) : Query :=
  let k : Vipsa.Key := ⟨7,.action,b ++ " iṇ"⟩
  let phones := (s.sounds ++ [B126.Phone.p .a]).map Grammar.Phonemes.from126
  {scene := ⟨[2,3],[(k,2),(k,3)]⟩,subject := s,patient := o,
   patientId := 8,pre := ⟨b,[7]⟩,verb := Eti.exampleRequest,
   tones := List.replicate (B132.nuclei (Grammar.Phonemes.slp phones)) .udatta}

def cited := sample person endWord "upa"

def stress := sample person ⟨.p .ph,[.p .a,.p .l]⟩ "pra"

def prior : Query :=
  {cited with prior := [⟨cited.roles.patient,some .krt⟩]}

def other : Query := {cited with verb.associate := some ⟨.asmad,3,.understood⟩}

def unrelated : Query := {cited with verb.associate := some ⟨.asmad,5,.understood⟩}

def forms := ["puruṣaḥpuruṣonidhanamupaiti","puruṣaḫpuruṣonidhanamupaiti"]

theorem cited_forms :
    (grammar true).outputs cited = forms ∧ (grammar false).outputs cited = forms := by
  decide +kernel

theorem eight : ((grammar true).outputs stress).length = 8 := by decide +kernel

theorem prior_mark :
    ((plan.before true).outputs (goal prior.roles prior.patient)) =
      ((plan.before true).outputs (goal cited.roles cited.patient)) ∧
    objCase prior.roles = .nom ∧ objCase cited.roles = .acc ∧ (grammar true).outputs prior = [] := by
  decide +kernel

theorem membership :
    Eti.run other.verb other.pre = ["upaiti"] ∧
    (grammar true).outputs other = [] ∧ (grammar true).outputs unrelated = forms ∧
    (grammar true).outputs {cited with scene.targets := [2,2]} = [] ∧
    (grammar true).outputs {cited with scene.targets := [2,3,5]} = [] ∧
    (grammar false).outputs {cited with tones := [.udatta]} = [] := by
  decide +kernel

end Panini.Whole.Approach.Examples
