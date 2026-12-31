import Panini.Certified.RegionalNames
import Panini.Certified.Technical
import Panini.Whole.PlaceNames
import Panini.Derivation.TownForms
import Panini.Certified.EndingChanges
import Panini.Certified.Bases
import Panini.Certified.StemElisions
import Panini.Whole.Nominal

/-!
# The changing base in rājakīya

Follow the nongeographic reading of RegionalNames at 4.2.140 and
the negative example under 6.4.134 in StemElisions. Require the
śaiṣika analysis in the remaining genitive relation, and rājan
‘king’ as a simple lexical base. Use one ordinary spoken form,
without accent, other lexical overrides or external junction.
The choice to derive, the source occurrences and their semantic
link are inputs. Test the earlier grant of cha independently.
-/

namespace Panini.Whole.Rajan
open Certified Grammar Batch
open OriginSense (Frame Residual)

def grade (s : String) : Bool :=
  match Phonemes.readSLP? s with
  | none => false
  | some xs => Technical.gradeRun (xs.map PlaceNames.timed)

def Graded (s : String) : Prop :=
  ∃ xs, Phonemes.readSLP? s = some xs ∧ Technical.gradeSpec (xs.map PlaceNames.timed)

theorem grade_iff (s : String) : grade s = true ↔ Graded s := by
  unfold grade Graded
  cases Phonemes.readSLP? s <;> simp [Technical.exactVrddha.iff_spec]

def query (f : Frame) (action : RegionalNames.Act) : RegionalNames.Query :=
  ⟨f,{vrddha := grade f.stem},f.source,f.stem,action⟩

def allows (f : Frame) :=
  RegionalNames.choose RegionalNames.general (query f (.grant "cha"))

def change (f : Frame) (k : String) :=
  RegionalNames.run RegionalNames.royal (query f (.change k "cha"))

theorem allows_iff (f : Frame) : allows f = true ↔ Residual f ∧ Graded f.stem := by
  simp [allows,RegionalNames.exactGeneral.iff_spec,RegionalNames.Accepts,
    RegionalNames.Law,query,grade_iff]

theorem change_iff (f : Frame) (k : String) :
    change f k = true ↔ Residual f ∧ f.stem = "rAjan" ∧ k = "rAjak" := by
  simp [change,RegionalNames.exactRoyal.iff_spec,RegionalNames.Law,query]

def Domain (f : Frame) :=
  f.relation = .remaining .gen ∧ Residual f ∧ f.stem = "rAjan"

def corrected (f : Frame) := String.mk (f.stem.toList.dropLast ++ ['k'])

def start (f : Frame) :=
  decide (f.relation = .remaining .gen) && allows f && change f (corrected f)

-- connects: Panini.Certified.RegionalNames | Panini.Certified.Technical | start_iff | Derive cha from the initial vowel and check the edit of the very same source occurrence to rājak.
theorem start_iff (f : Frame) : start f = true ↔ Domain f := by
  rw [start,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,allows_iff,change_iff]
  constructor
  · rintro ⟨⟨r,_⟩,h,k,_⟩
    exact ⟨r,h,k⟩
  · rintro ⟨r,h,k⟩
    refine ⟨⟨r,h,(grade_iff _).mp ?_⟩,h,k,?_⟩
    · rw [k]; decide +kernel
    · unfold corrected
      rw [k]
      rfl

end Panini.Whole.Rajan
