import Panini.Whole.SnapshotOrder
import Panini.Whole.RuCompetition

/-!
# A limit of the single-prefix representation

Take the ru competition with both named exceptions and preference
for u. At an immediately following short a, the projected locus
changes from s through r to u. Stop before further sound changes.
We test a proposal for storing views. A failure here does not reject
a derivation or claim that the hypothetical client would apply.
-/

namespace Panini.Whole.Snapshot
open Visibility
open Certified.ConsonantChoice

def source : Edit := {Ru.edit with generalizations := [Ru.between,Ru.voiced]}
def nextEdit : Edit := ⟨Ru.between,[.r],[.u],[]⟩
def history := [source,nextEdit]
def client (o : PlaceInText) : Client := {observer := o}

theorem named (o : PlaceInText) :
    Visibility.read source (client o) = Ru.see Ru.named o := by
  have k : Hidden source (client o) ↔
      o < Ru.producer ∧ o ≠ Ru.between ∧ o ≠ Ru.voiced := by
    simp [Hidden,source,Ru.edit,client,show Ru.producer ≠ nLopa by decide,
      show Ru.producer ≠ mu by decide,show tripadi ≤ Ru.producer by decide]
  by_cases b : o = Ru.between ∨ o = Ru.voiced
  · have a : ¬Hidden source (client o) := by rw [k]; rcases b with rfl|rfl <;> simp
    rw [Visibility.after _ _ a]
    rcases b with rfl|rfl
    · exact (Ru.views Ru.named).1.symm
    · exact (Ru.views Ru.named).2.1.symm
  · have d : o ≠ Ru.between ∧ o ≠ Ru.voiced := by simpa using b
    have j : Ru.see Ru.named o =
        if o < Ru.producer then (.old,[.s]) else (.new,[.r]) := by
      simp [Ru.see,Ru.named,d.1,d.2,Ru.default_view]
    rw [j]
    split
    · exact Visibility.before _ _ (k.mpr ⟨by assumption,d⟩)
    · exact Visibility.after _ _ (fun t => by have := (k.mp t).1; contradiction)

theorem sides (o : PlaceInText) :
    concealed (client o) source = true ↔ o < Ru.producer ∧ o ≠ Ru.between ∧ o ≠ Ru.voiced := by
  rw [side _ _ _ (named o)]
  simp [Ru.see,Ru.named,Ru.default_view]
  split
  · rename_i h
    rcases h with rfl|rfl <;> simp
  · rename_i h
    have d : o ≠ Ru.between ∧ o ≠ Ru.voiced := by simpa using h
    split <;> simp_all

theorem last_visible (o : PlaceInText) :
    concealed (client o) nextEdit = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have k := (local_iff ..).mp h
  simp [Hidden,nextEdit,Ru.between,nLopa,mu,tripadi] at k

-- connects: Panini.Whole.SnapshotView | Panini.Whole.RuView | obstruction | A hidden source followed by visible u makes one prefix impossible except at the named early clients.
theorem obstruction (o : PlaceInText) :
    inspect (client o) [.s] history = none ↔
      o < Ru.producer ∧ o ≠ Ru.between ∧ o ≠ Ru.voiced := by
  rw [← sides]
  have ok : check [.s] history = true := rfl
  rw [inspect,if_pos ok,history]
  cases k : concealed (client o) source <;> simp [scan,k,last_visible]

-- connects: Panini.Whole.RuCompetition | Panini.Whole.SnapshotView | event | The actual short-a competition permits the u step although no single snapshot represents all prospective clients.
theorem event (body : List Char) :
    Ru.run Ru.chosen body (some (.p .a)) = some .u ∧
    inspect (client Ru.between) [.s] history = some (2,[.u]) ∧
    inspect (client Ru.later) [.s] history = some (2,[.u]) ∧
    inspect (client na) [.s] history = none := by
  refine ⟨Ru.total ..,rfl,rfl,(obstruction ..).mpr ?_⟩
  decide

end Panini.Whole.Snapshot
