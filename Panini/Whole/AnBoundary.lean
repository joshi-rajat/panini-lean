import Panini.Whole.Visibility
import Panini.Whole.Nominal
import Panini.Batch.B185

/-!
# A deleted n is still visible to the earlier sup rules

Use the ordinary non-day, non-address, noncompound -an window of
B185. The lexical prefix preceding an is carried separately. We deal
only with the four overt endings in Boundary. We also run a deliberately
incorrect version in which every observer sees the latest spelling.
-/

namespace Panini.Whole.An
open Batch Boundary Conflict Conflict.Transfer
open Certified.VowelStrength (nominal pluralE change)
open B063 (Case Count)

/-- In every case the test retains the actual sup index. -/
def suffix (c : Case) (n : Count) (u : Slot) : Certified.Bases.Suffix :=
  { family := .sup (Nominal.cellIndex c n),
    onset := match u with | .locative => .s | _ => .bh }

def pada (c : Case) (n : Count) (u : Slot) :=
  let e : Certified.Bases.Edge := ⟨[.a,.n],some (suffix c n u),.pada⟩
  Certified.Bases.classify Certified.Bases.svadi e &&
    !Certified.Bases.classify Certified.Bases.bha {e with requested := .bha}

def locus (c : Case) (n : Count) (u : Slot) : Certified.WordEndings.Nominal :=
  {front := [.p .a],pada := pada c n u,out := [.p .a]}

def delete (c : Case) (n : Count) (u : Slot) :=
  let q := locus c n u
  Certified.WordEndings.dropN q &&
    !Certified.WordEndings.preserveN {q with out := q.front ++ [q.last]}

-- coverage: 1.4.17 | title | The overt bh or s of the selected endings licenses a pada boundary on the preceding ordinary stem.
-- coverage: 1.4.18 | title | None of the four onsets causes a competing bha assignment.
theorem title (c : Case) (n : Count) (u : Slot) : pada c n u = true := by
  cases u <;> rfl

-- coverage: 8.2.7 | deletion | The actual pada test licenses deletion of the final n before the four endings.
-- coverage: 8.2.8 | deletion | Neither the vocative nor the locative singular exception is present, even in the locative plural.
-- connects: Panini.Certified.WordEndings | Panini.Certified.Bases | deletion | The outcome of the name competition is passed as a condition to the actual n-deletion test.
theorem deletion (c : Case) (n : Count) (u : Slot) :
    delete c n u = true ∧ Certified.WordEndings.DropNSpec (locus c n u) ∧
      ¬Certified.WordEndings.PreserveNSpec
        {(locus c n u) with out := [.p .a,.p .n]} := by
  cases u <;> exact ⟨rfl,(Certified.WordEndings.exactDropN.iff_spec _).mp rfl,
    mt (Certified.WordEndings.exactPreserveN.iff_spec _).mpr (by exact Bool.false_ne_true)⟩

def test (u : Slot) (xs : List Sound) (r : Rule) : Bool :=
  let last := if xs.getLast? == some .a then Certified.VowelStrength.Last.a else .other
  let q := Live.boundary last u.ending
  match r with
  | .replace => (Live.slot u.ending).any fun e =>
      Certified.EndingChanges.aisRun ⟨xs.map B175.code,e,none,[],['E','s']⟩
  | .lengthen => nominal {q with proposed := change .aa}
  | .raise => pluralE {q with proposed := change .e}

def context (obey : Bool) (r : Rule) :=
  if obey then Visibility.looking r else {observer := Visibility.observer r}

def observed (obey : Bool) (r : Rule) :=
  (Visibility.read (Visibility.loss [.a]) (context obey r)).2

def candidates (obey : Bool) (u : Slot) :=
  Conflict.rules.filter fun r => test u (observed obey r) r

-- connects: Panini.Whole.Visibility | Panini.LiveBhis | contrast | Keeping the original n disables each of the three ordinary short-a edits. Erasing the purpose of the observation admits exactly the candidates of the short-a conflict.
theorem contrast (u : Slot) (b : String) :
    candidates true u = [] ∧
    candidates false u = Live.liveChoices b.data (start u.ending) := by
  rw [Live.same_choices]
  simp only [candidates,observed,context,if_true,Bool.false_eq_true,if_false,
    Visibility.three,Visibility.contrast]
  cases u <;> decide +kernel

def results (obey split : Bool) (u : Slot) : List (Option Rule × String) :=
  let choices := candidates obey u
  let s := start u.ending
  if choices.isEmpty then [(none,junction s)] else
    (choices.filter (fun r => !(choices.any (displaced split s r)))).map fun r =>
      (some r,junction (effect s r))

def kept : Slot → String
  | .instrumental => "abhis"
  | .sharedPlural => "abhyas"
  | .sharedDual => "abhyām"
  | .locative => "asu"

theorem preserve (split : Bool) (u : Slot) :
    results true split u = [(none,kept u)] := by
  rw [results,(contrast u "").1]
  cases u <;> rfl

theorem exposed (split : Bool) (u : Slot) :
    results false split u = [(some (principal u),beforePause u)] := by
  rw [results,(contrast u "").2]
  have h : (Live.liveChoices "".data (start u.ending)).isEmpty = false := by
    rw [Live.same_choices]
    cases u <;> decide
  simp only [h,Bool.false_eq_true,if_false]
  change (winning "" split u).map _ = _
  rw [unique,List.map_singleton,joined]

end Panini.Whole.An
