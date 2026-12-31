import Panini.Whole.AccGen
import Panini.Certified.KrtQualifications
import Panini.Certified.Habitual

/-!
# Two sources of śatṛ

A replacement of laṭ and a direct prescription can both receive the
name sat. Only the latter can supply the dviṣ exception under the
case reading here. Track compulsory replacement separately from
whether an unchanged finite alternative was initially possible.
-/

namespace Panini.Whole.Participle
open Batch Certified KrtQualifications
open Tense (Sign)
open CaseAssignment (Argument Slot Expression)
open B063 (Count)

def trial (u : PresentUse) (s : Sign) := {u with afterStep := s}

def demand (q : PresentUse) := vocative q || marking q

def Forced (u : PresentUse) :=
  (u.target = .agrees u.participant .first ∧ u.participant ∈ u.vocatives) ∨ Pointing u

def General (u : PresentUse) := u.target = .nominalSuffix ∨ u.target = .firstMember ∨
  ∃ c, u.target = .agrees u.participant c

def satSign (u : PresentUse) := participle u.pada

def replace (u : PresentUse) :=
  let q := trial u (satSign u)
  (agreement q || demand q) && Tense.sat q.afterStep

def stay (u : PresentUse) :=
  agreement (trial u .lat) && !demand (trial u (satSign u))

def Replaces (u : PresentUse) := u.beforeStep = .lat ∧ (General u ∨ Forced u)

def Stays (u : PresentUse) :=
  u.beforeStep = .lat ∧ u.target = .agrees u.participant .first ∧ ¬Forced u

theorem intended (u : PresentUse) : Sat (trial u (satSign u)) :=
  (sat_iff _).mp rfl

theorem demand_iff (u : PresentUse) :
    demand (trial u (satSign u)) = true ↔ u.beforeStep = .lat ∧ Forced u := by
  rw [demand,Bool.or_eq_true,exactVocative.iff_spec,exactMarking.iff_spec,
    Vocative,Marking,and_iff_left (intended u),and_iff_left (intended u)]
  rw [← and_or_left]
  refine and_congr_right fun _ => or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨_,v,rfl,t⟩
    exact ⟨t,v⟩
  · exact fun ⟨t,v⟩ => ⟨_,v,rfl,t⟩

theorem name (u : PresentUse) : Tense.SatLaw (satSign u) := by
  apply (Tense.exactSat.iff_spec _).mp
  cases h : u.pada <;> simp [satSign,h,participle,Tense.sat]

-- connects: Panini.Certified.KrtQualifications | Panini.Certified.Tense | replace_iff | Select the pada-specific replacement and test its sat designation on the same sign.
theorem replace_iff (u : PresentUse) : replace u = true ↔ Replaces u := by
  have k : Tense.sat (trial u (satSign u)).afterStep = true := (Tense.exactSat.iff_spec _).mpr (name u)
  rw [replace,Bool.and_eq_true,and_iff_left k,Bool.or_eq_true,demand_iff,
    exactAgreement.iff_spec,Agreement]
  simp only [intended,true_or,and_true]
  simp [trial,General,Replaces,← and_or_left,or_assoc]

-- coverage: 3.2.125 | stay_iff | Compulsory replacement is tested on the competing sat proposal before deciding whether laṭ can survive.
-- coverage: 3.2.126 | stay_iff | The directed event relation can remove the first-case finite alternative even without a vocative.
theorem stay_iff (u : PresentUse) : stay u = true ↔ Stays u := by
  have h : ¬Sat (trial u .lat) := by simp [Sat,trial]
  rw [stay,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    demand_iff,exactAgreement.iff_spec,Agreement]
  simp only [h,false_or,and_false,and_true]
  by_cases b : u.beforeStep = .lat <;> simp [Stays,trial,b]

theorem stronger (u : PresentUse) (h : Stays u) : Replaces u :=
  ⟨h.1,.inl (.inr (.inr ⟨.first,h.2.1⟩))⟩

def options (u : PresentUse) :=
  (if replace u then [satSign u] else []) ++ (if stay u then [.lat] else [])

theorem options_iff (u : PresentUse) (s : Sign) :
    s ∈ options u ↔ (Replaces u ∧ s = satSign u) ∨ (Stays u ∧ s = .lat) := by
  unfold options
  split <;> split <;> simp_all [← replace_iff,← stay_iff]

theorem mandatory (u : PresentUse) (h : u.beforeStep = .lat) (f : Forced u) :
    options u = [satSign u] := by
  have a : Replaces u := ⟨h,.inr f⟩
  have b : ¬Stays u := fun y => y.2.2 f
  simp [options,replace_iff,stay_iff,a,b]

theorem optional (u : PresentUse) (h : Stays u) :
    options u = [satSign u,.lat] := by
  simp [options,replace_iff,stay_iff,h,stronger u h]

end Panini.Whole.Participle
