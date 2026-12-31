import Panini.Whole.AdhyaEdge

/-!
# Certify a degree before realizing either occurrence

The description chosen for each referent may differ, but the inner
affix and case ending must be identical. The degree remains nominal.
No action-degree āmu attaches to either copy.
-/

namespace Panini.Whole.Adhya
open Batch Certified
open Nitya (Level)

def dictionary (x : Input) (l : Level) :=
  Quantity.general (simple x.lexicon x.quality) &&
  (l == .bare || Quantity.extended (extended x.lexicon x.quality))

theorem present (x : Input) (l : Level) :
    dictionary x l = true ↔ Listed x.lexicon x.quality := by
  have h := (Quantity.exactExtendedStem.iff_spec _).mpr (after x.lexicon x.quality).2
  simp [dictionary,simple_iff,h]

def dAffix : Level → B112.Degree
  | .more => .tarap
  | _ => .tamap

def Qualified (x : Input) (l : Level) :=
  Listed x.lexicon x.quality ∧ Common x l ∧ Patients x ∧
    Vipsa.Covers x.scene (key x) ∧ x.tones.length = count x.quality l

def options (a : Bool) (x : Input) :=
  (shared x).filter fun l => dictionary x l && check a x l && good x l

theorem options_iff (a : Bool) (x : Input) (l : Level) :
    l ∈ options a x ↔ Qualified x l := by
  simp only [options,List.mem_filter,Bool.and_eq_true,present,checked,echoes,agreement,
    tones,Qualified,and_assoc]
  exact ⟨fun ⟨h,k,b⟩ => ⟨k,h,b⟩,fun ⟨h,k,b⟩ => ⟨k,h,b⟩⟩

def NominalDegree (x : Input) (l : Level) :=
  l ≠ .bare → Quantity.stem (extended x.lexicon x.quality) ∧
    Nitya.Survives (dAffix l) ∧ ¬PrefixMeanings.longSpec (nominalDegree (dAffix l)) ∧
    Nitya.baseText (dAffix l) = audible l ∧
    (∀ i ∈ x.scene.targets, ∃ s, (i,some s) ∈ x.readings ∧
      offered s (dAffix l) = true)

theorem formation (x : Input) (l : Level) (h : Qualified x l) : NominalDegree x l := by
  intro n
  have g : Nitya.gha (dAffix l) = true := by cases l <;> rfl
  have u := (contrast _ g).2
  refine ⟨(after ..).2,u.2,u.1,?_,fun i m => ?_⟩
  · cases l <;> first | contradiction | rfl
  · obtain ⟨s,j,b,rfl⟩ := h.2.1 i m
    cases s with
    | none => exact (n rfl).elim
    | some s =>
      refine ⟨s,j,(Nitya.route s false _).mpr ⟨b,?_⟩⟩
      obtain ⟨r,t,f⟩ := s
      cases f <;> rfl

def Witness (x : Input) (l : Level) (p : Echo.Pair) :=
  Listed x.lexicon x.quality ∧ Common x l ∧ Acc x l ∧
    Vipsa.Covers x.scene (key x) ∧ Vipsa.Aligned (query x l) ∧
    Echo.Copies ⟨4,copy x l,[]⟩ (copy x l) p ∧
    NominalDegree x l ∧ Checked (base x.quality l) ∧
    p.copies.outer = [] ∧ (copy x l).ending = suffix l ++ ["am"]

theorem witness (x : Input) (l : Level) (p : Echo.Pair) :
    Witness x l p ↔ Qualified x l ∧ p = echo x l := by
  constructor
  · rintro ⟨a,b,c,d,e,j,_⟩
    exact ⟨⟨a,b,(paths ..).mp c,d,(tones ..).mp e⟩,((Echo.presentation ..).mp j).2.2⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨a,b,c,d,e⟩ := h
    have k := (tones ..).mpr e
    obtain ⟨f,g,j,_⟩ := inside x l ((echoes ..).mpr ⟨d,k⟩)
    exact ⟨a,b,(paths ..).mpr c,d,k,f,formation _ _ ⟨a,b,c,d,e⟩,certified _,j,g⟩

end Panini.Whole.Adhya
