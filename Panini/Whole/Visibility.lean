import Panini.Certified.ConsonantChoice
import Panini.Grammar.Scheduler

/-!
# Observing a single edit, with the two 8.2 exceptions

The caller names the observer at its effective address and supplies
the producer's scope inclusions. The edit is one complete affected
stretch. No inference about interaction between overlapping edits is
made. Both the side and the original or changed sounds are retained.
-/

namespace Panini.Whole.Visibility
open Certified.ConsonantChoice

structure Edit where
  producer : PlaceInText
  old : List Sound
  new : List Sound
  generalizations : List PlaceInText := []

structure Client where
  observer : PlaceInText
  acts : List Operation := []
  nextKrt : Bool := false

abbrev Result := Seen × List Sound

def trial (e : Edit) (c : Client) (out : Result) : Inspection :=
  ⟨c.observer,e.producer,e.generalizations,e.old,e.new,out⟩

def test (e : Edit) (c : Client) (out : Result) :=
  let q := trial e c out
  if e.producer = nLopa then inspectN ⟨q,c.acts,c.nextKrt⟩
  else if e.producer = mu ∧ c.observer = na then inspectMu q
  else inspect q

def Consults (c : Client) :=
  Operation.replaceSup ∈ c.acts ∨ Operation.beforeSup ∈ c.acts ∨
  Operation.pitch ∈ c.acts ∨ Operation.designation ∈ c.acts ∨
  (Operation.tuk ∈ c.acts ∧ c.nextKrt = true)

def Hidden (e : Edit) (c : Client) :=
  if e.producer = nLopa then
    (tripadi ≤ e.producer ∧ c.observer < e.producer ∧ c.observer ∉ e.generalizations) ∧ Consults c
  else if e.producer = mu ∧ c.observer = na then False
  else tripadi ≤ e.producer ∧ c.observer < e.producer ∧ c.observer ∉ e.generalizations

-- coverage: 8.2.1 | test_iff | The effective observer and scope exception decide the default view, even when both sound lists coincide.
-- coverage: 8.2.2 | test_iff | On the n-deletion branch the original is reserved for the stipulated actions of an earlier observer.
-- coverage: 8.2.3 | test_iff | On the mu branch the special observer reads the changed side irrespective of default ordering.
theorem test_iff (e : Edit) (c : Client) (z : Result) :
    test e c z = true ↔ (Hidden e c ∧ z = (.old,e.old)) ∨ (¬ Hidden e c ∧ z = (.new,e.new)) := by
  unfold test Hidden
  by_cases h : e.producer = nLopa
  · simp only [h,if_true,exactNView.iff_spec,InspectNSpec,Reading,Prior,Relevant,
      Consults,trial,true_and]
  · by_cases k : e.producer = mu ∧ c.observer = na
    · simp [h,k,exactMuView.iff_spec,InspectMuSpec,trial,k.1,k.2,show mu ≠ nLopa by decide]
    · simp [h,k,exactPrior.iff_spec,InspectSpec,Reading,Prior,trial]

def read (e : Edit) (c : Client) : Result :=
  if test e c (.old,e.old) then (.old,e.old) else (.new,e.new)

theorem read_iff (e : Edit) (c : Client) (z : Result) :
    z = read e c ↔ test e c z = true := by
  by_cases h : Hidden e c <;> simp [read,test_iff,h]

theorem before (e : Edit) (c : Client) (h : Hidden e c) : read e c = (.old,e.old) :=
  ((read_iff _ _ _).mpr ((test_iff _ _ _).mpr (.inl ⟨h,rfl⟩))).symm

theorem after (e : Edit) (c : Client) (h : ¬ Hidden e c) : read e c = (.new,e.new) :=
  ((read_iff _ _ _).mpr ((test_iff _ _ _).mpr (.inr ⟨h,rfl⟩))).symm

theorem catalog :
    Catalog.atOrdinal tripadi.val = ⟨8,2,1⟩ ∧
    Catalog.atOrdinal nLopa.val = ⟨8,2,7⟩ ∧
    Catalog.atOrdinal mu.val = ⟨8,2,80⟩ ∧
    Catalog.atOrdinal na.val = ⟨7,3,120⟩ := by decide +kernel

def observer (r : Conflict.Rule) : PlaceInText :=
  ⟨Catalog.ordinal (Grammar.Scheduler.source r),
   (Catalog.ordinal_spec (Grammar.Scheduler.source_valid r)).1⟩

def looking (r : Conflict.Rule) : Client :=
  {observer := observer r,acts := [if r = .replace then .replaceSup else .beforeSup]}

def loss (xs : List Sound) : Edit := ⟨nLopa,xs ++ [.n],xs,[]⟩

-- connects: Panini.Certified.ConsonantChoice | Panini.Grammar.Scheduler | three | Compute all three observer addresses from the catalog. They probe sup or its preceding stem and must still see the deleted n.
theorem three (xs : List Sound) (r : Conflict.Rule) :
    read (loss xs) (looking r) = (.old,xs ++ [.n]) := by
  apply before
  cases r <;> simp [Hidden,loss,looking,Consults] <;> decide

theorem contrast (xs : List Sound) (r : Conflict.Rule) :
    read (loss xs) {observer := observer r} = (.new,xs) := by
  apply after
  simp [Hidden,loss,Consults]

theorem mu_na (xs ys : List Sound) :
    read ⟨mu,xs,ys,[]⟩ {observer := na,acts := [.replaceSup]} = (.new,ys) := by
  apply after
  simp [Hidden,show mu ≠ nLopa by decide]

end Panini.Whole.Visibility
