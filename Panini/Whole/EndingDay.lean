import Panini.Whole.EndingOverlap

/-!
# Actual ṭac as input to 5.4.88–90

The before-state is the result of resolving the suffix. A merely
possible insertion never suffices. Both inhibitions of the ahna
replacement consult the same before-state.
-/

namespace Panini.Whole.Samasanta
open Certified CompoundsFinal CompoundSuffixes

def Expected (i : Input) (r : Result) :=
  Tat i.f ∧ i.f.right = "ahan" ∧ i.f.left ≠ "ahan" ∧ TimeBase i.f ∧
    Ends ⟨i.f,r⟩ .tac

def Held (i : Input) :=
  (i.f.numeral = true ∧ i.f.aggregate = true) ∨ i.f.left = "puRya" ∨ i.f.left = "eka"

def Switch (i : Input) (r : Result) := Expected i r ∧ ¬ Held i

def replaces (i : Input) (r : Result) :=
  change ⟨i.f,r,replaceDay i.f⟩ &&
    !(block collectiveDay ⟨i.f,r,r⟩ || block lastOrOne ⟨i.f,r,r⟩)

theorem proposal (i : Input) (r : Result) :
    change ⟨i.f,r,replaceDay i.f⟩ = true ↔ Expected i r := by
  rw [exactDay.iff_spec,Changed]
  have k : Ends ⟨{i.f with right := "ahna"},replaceDay i.f⟩ .tac :=
    (extension_iff ..).mp rfl
  exact and_iff_left k

theorem vetoes (i : Input) (r : Result) (a : Expected i r) :
    (block collectiveDay ⟨i.f,r,r⟩ || block lastOrOne ⟨i.f,r,r⟩) = true ↔
    Held i := by
  have p : Preserved ⟨i.f,r,r⟩ := ⟨a,a.2.2.2.2⟩
  rw [Bool.or_eq_true,exactCollectiveDay.iff_spec,exactLastOrOne.iff_spec,
    collectiveDaySpec,lastOrOneSpec,and_iff_right p,and_iff_right p]
  rfl

theorem switch_iff (i : Input) (r : Result) :
    replaces i r = true ↔ Switch i r := by
  rw [replaces,Bool.and_eq_true,proposal,Bool.not_eq_true',← Bool.not_eq_true,Switch]
  exact and_congr_right fun a => not_congr (vetoes i r a)

def day (i : Input) (r : Result) := if replaces i r then replaceDay i.f else r

def Day (i : Input) (r s : Result) :=
  (Changed ⟨i.f,r,s⟩ ∧ ¬ Held i) ∨ (¬ Switch i r ∧ s = r)

theorem day_iff (i : Input) (r s : Result) :
    s = day i r ↔ Day i r s := by
  have k : Changed ⟨i.f,r,s⟩ ↔ Expected i r ∧ s = replaceDay i.f :=
    and_congr_right fun _ => (extension_iff {i.f with right := "ahna"} .tac s).symm
  rw [day,Day,k]
  by_cases a : Switch i r
  · simp [a,(switch_iff ..).mpr a,a.1,a.2]
  · rw [if_neg (mt (switch_iff ..).mp a)]
    exact ⟨fun h => .inr ⟨a,h⟩,
      fun h => h.elim (fun u => False.elim (a ⟨u.1.1,u.2⟩)) And.right⟩

theorem bare_iff (i : Input) (r : Result) :
    day i r = bare i.f ↔ r = bare i.f := by
  unfold day
  split
  · rename_i h
    have a := ((switch_iff ..).mp h).1.2.2.2.2
    have e := (extension_iff ..).mpr a
    rw [e]
    have k : replaceDay i.f ≠ bare i.f := by
      intro d
      have u := congrArg (fun x : Result => x.items.length) d
      simp [replaceDay,attach,bare,members] at u
    exact iff_of_false k (Ne.symm (separate i.f _))
  · exact Iff.rfl

end Panini.Whole.Samasanta
