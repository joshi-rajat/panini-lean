import Panini.Whole.Visibility
import Panini.Certified.Hiatus
import Panini.Certified.Sibilants
import Panini.Certified.Pause
import Panini.Certified.Sandhi

/-!
# A named dependency across the Tripādī boundary

An explicit reference to ru can see the source of the r. Keep this
override of ordinary visibility separate from the later competition
between the u and y operations.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.114.htm
-/

namespace Panini.Whole.Ru
open Batch Certified
open B126 (Phone)
open ConsonantChoice (PlaceInText Seen)

def producer : PlaceInText := ⟨3753,by decide⟩
def between : PlaceInText := ⟨2552,by decide⟩
def voiced : PlaceInText := ⟨2553,by decide⟩
def later : PlaceInText := ⟨3812,by decide⟩

theorem addresses :
    Catalog.atOrdinal producer.val = ⟨8,2,66⟩ ∧
    Catalog.atOrdinal between.val = ⟨6,1,113⟩ ∧
    Catalog.atOrdinal voiced.val = ⟨6,1,114⟩ ∧
    Catalog.atOrdinal later.val = ⟨8,3,17⟩ := by decide +kernel

def edit : Visibility.Edit := {producer,old := [.s],new := [.r]}

/-- A counterfactual can deny either early rule the named dependency.
Unrelated clients have only the default view in this experiment. -/
structure Access where
  a : Bool
  hash : Bool
  deriving DecidableEq, Repr

def named : Access := ⟨true,true⟩
def strict : Access := ⟨false,false⟩

def see (p : Access) (o : PlaceInText) : Visibility.Result :=
  if (p.a && o == between) || (p.hash && o == voiced) then (.new,[.r])
  else Visibility.read edit {observer := o}

theorem default_view (o : PlaceInText) :
    Visibility.read edit {observer := o} =
      if o < producer then (.old,[.s]) else (.new,[.r]) := by
  have d : Visibility.Hidden edit {observer := o} ↔ o < producer := by
    simp [Visibility.Hidden,edit,show producer ≠ ConsonantChoice.nLopa by decide,
      show producer ≠ ConsonantChoice.mu by decide,show ConsonantChoice.tripadi ≤ producer by decide]
  split
  · exact Visibility.before _ _ (d.mpr ‹_›)
  · exact Visibility.after _ _ (fun h => ‹¬o < producer› (d.mp h))

theorem changed (p : Access) (o : PlaceInText) :
    see p o ≠ see strict o ↔
      (p.a = true ∧ o = between) ∨ (p.hash = true ∧ o = voiced) := by
  simp only [see,default_view,strict,Bool.false_and,Bool.or_false,Bool.false_eq_true,
    if_false,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  split
  · rename_i h
    have lt : o < producer := h.elim (fun k => k.2 ▸ (by decide : between < producer))
      (fun k => k.2 ▸ (by decide : voiced < producer))
    simp [lt,h]
  · simp_all

theorem views (p : Access) :
    see p between = (if p.a then (.new,[.r]) else (.old,[.s])) ∧
    see p voiced = (if p.hash then (.new,[.r]) else (.old,[.s])) ∧
    see p later = (.new,[.r]) := by
  simp [see,default_view,show between ≠ voiced by decide,show voiced ≠ between by decide,
    show later ≠ between by decide,show later ≠ voiced by decide,
    show between < producer by decide,show voiced < producer by decide,
    show ¬later < producer by decide]

def ru (body : List Char) (result : List Char × B191.Phone) :=
  Pause.ruRun ⟨body ++ ['a'],'s',true,result⟩

theorem tagged (body : List Char) (result : List Char × B191.Phone) :
    ru body result = true ↔ result = (body ++ ['a'],.ru) := by
  cases result
  simp [ru,Pause.exactRu.iff_spec,Pause.Ru]

end Panini.Whole.Ru
