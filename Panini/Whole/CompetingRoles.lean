import Panini.Whole.Participants
import Panini.Whole.RoleContrast

/-!
# Can a case ending expose a conflict in the input?

Use the diagnostic reading of Participants. Treat facts as independently
provided. A root requiring a recipient may be paired with a different
sense and independent evidence for a source. Such a record calls for
review, even if its two branches have the same spelling.
-/

namespace Panini.Whole.Participants
open Batch Designation Contrast
open B063 (Count)

def flagged (d : Data) := fromSource d && toRecipient d

theorem flagged_iff (d : Data) : flagged d = true ↔ Source d ∧ RootLink d := by
  rw [flagged,Bool.and_eq_true,source_iff,recipient_iff,overlap]

-- connects: Panini.Whole.Participants | Panini.Whole.RoleContrast | hidden | The two candidate roles in a flagged record share a word precisely in the dual or plural with no earlier expressions.
theorem hidden (s t : Bool) (x : Input Data) (n : Count)
    (he : x.entry.Available) (hn : Nominal.Numbered x.count n) (hm : x.marks = []) :
    Shares plan s t x .source .recipient ↔ flagged x.facts = true ∧ n ≠ .sg := by
  rw [shares_iff _ _ _ _ _ _ _ he hn,bare _ _ _ hm,bare _ _ _ hm,flagged,
    Bool.and_eq_true,source_iff,recipient_iff]
  cases n <;> simp [plan,SupportedRole,Arguments.row,key]

def scene : B015.Scene := ⟨[1,2,3],[(1,2),(1,3)],[3],[]⟩

def study : Data :=
  {a := {scene,token := 8,focus := 2,sense := .study,discipline := true,
         facts := [⟨8,1,.taughtBy,2⟩]}}

def doubleEvidence : Data :=
  {a := {study.a with root := .sprh,facts := ⟨8,1,.desires,2⟩ :: study.a.facts}}

def reply (when : Nat) : Data :=
  {a := {scene,token := 8,focus := 2,sense := .promise,root := .shru,preverbs := ["prati"]},
    time := 9,cues := [⟨⟨[2],[],[],[]⟩,8,when,some .request⟩]}

def seen (a : Certified.Relations.Record) : Data :=
  {a := {scene,token := 8,focus := 2,sense := .manifestation,root := .bhu},appearances := a}

def use (d : Data) (k : Nat) :=
  (derive plan true).outputs ⟨d,[],.ordinary "rāma" .masc,k⟩

theorem controls :
    use study 1 = ["rāmāt","rāmād"] ∧ use {a := {study.a with discipline := false}} 1 = [] ∧
    use {a := {study.a with token := 7}} 1 = [] ∧
    use (reply 8) 1 = ["rāmāya"] ∧ use (reply 9) 1 = [] ∧
    use (seen [(1,[2]),(1,[3])]) 2 = ["rāmābhyām"] ∧
    use (seen [(1,[3]),(1,[2])]) 2 = [] ∧
    flagged doubleEvidence = true ∧ use doubleEvidence 1 = ["rāmāya","rāmāt","rāmād"] ∧
    use doubleEvidence 2 = ["rāmābhyām","rāmābhyām"] ∧
    use doubleEvidence 3 = ["rāmebhyaḥ","rāmebhyaḥ"] := by decide +kernel

end Panini.Whole.Participants
