import Panini.Whole.RuCompetition

/-!
# Does the new o absorb an initial short a?

Scope here is the ordinary eṅ rule with the obligatory ṛc and
Yajus protections. Pass the original lexical keys as well as the
new vowels. The key "uras" is still available when the left vowel
is already o.
-/

namespace Panini.Whole.Ru
open Batch Certified
open B126 (Phone)
open ConsonantChoice (PlaceInText Seen)

open Hiatus

structure Recital where
  left : String := ""
  right : String := ""
  rest : List String := []
  leftQuarter : Option Nat := none
  rightQuarter : Option Nat := none
  yajus : Bool := false
  tone : Hiatus.Tone := .unspecified
  afterA : Option Sound := none

def crossing (f : Recital) : Hiatus.Verse :=
  let x := lit .o
  let y := {lit .a with tone := f.tone}
  {c := {x,y,out := .protect x y}, left := f.left, right := f.right,
   rest := f.rest, rqX := f.leftQuarter, rqY := f.rightQuarter, yajus := f.yajus,
   afterA := f.afterA}

inductive Ground where
  | line | seven | chest | litany | limb | velar | scatter
  deriving DecidableEq, Repr

def reasons : List Ground := [.line,.seven,.chest,.litany,.limb,.velar,.scatter]

def protect (f : Recital) (g : Ground) :=
  let v := crossing f
  match g with
  | .line => keepIf line v
  | .seven => keepIf seven v
  | .chest => keepIf chest v
  | .litany => keepIf litany v
  | .limb => keepIf limb v
  | .velar => keepIf kuDha v
  | .scatter => keepIf scatter v

def SameQuarter (f : Recital) :=
  ∃ i, f.leftQuarter = some i ∧ f.rightQuarter = some i

def Reason (f : Recital) : Ground → Prop
  | .line => SameQuarter f ∧ f.afterA ≠ some .v ∧ f.afterA ≠ some .y
  | .seven => SameQuarter f ∧ f.right ∈
      ["avyāt","avadyāt","avakramuḥ","avrata","ayam","avantu","avasyu"]
  | .chest => f.yajus = true ∧ f.left = "uras"
  | .litany => f.yajus = true ∧
      (f.left ∈ ["āpo","juṣāṇo","vṛṣṇo","varṣiṣṭhe"] ∨
       (f.left = "ambe" ∧ f.right = "ambāle" ∧ ∃ r, f.rest = "ambike" :: r) ∨
       (f.left = "ambāle" ∧ f.right = "ambike"))
  | .limb => f.yajus = true ∧ (f.left = "aṅga" ∨ f.right = "aṅga")
  | .velar => f.yajus = true ∧ f.tone = .low ∧
      f.afterA ∈ [some .k,some .kh,some .g,some .gh,some .«ṅ»,some .dh]
  | .scatter => f.yajus = true ∧ f.tone = .low ∧ f.right = "avapathāḥ"

theorem reasons_iff (f : Recital) (g : Ground) :
    protect f g = true ↔ Reason f g := by
  have a : Hiatus.Context (crossing f) := ⟨rfl,rfl,.inr rfl,rfl,rfl⟩
  have b : preserve (crossing f).c := rfl
  cases g <;>
    simp only [protect,exactLine.iff_spec,exactSeven.iff_spec,exactChest.iff_spec,
      exactLitany.iff_spec,exactLimb.iff_spec,exactKuDha.iff_spec,exactScatter.iff_spec,
      LineSpec,SevenSpec,ChestSpec,LitanySpec,LimbSpec,KuDhaSpec,ScatterSpec,a,b,
      true_and,and_true] <;>
    simp [crossing,Within,Reason,SameQuarter]
  all_goals simp only [eq_comm (a := "ambāle"),eq_comm (a := "aṅga"),
    eq_comm (b := f.rest),implies_true]

def blockers (f : Recital) := reasons.filter (protect f)

theorem blocked (f : Recital) (g : Ground) :
    g ∈ blockers f ↔ Reason f g := by
  have h : g ∈ reasons := by cases g <;> decide
  simp [blockers,h,reasons_iff]

theorem clear (f : Recital) : (blockers f).isEmpty = true ↔ ∀ g, ¬ Reason f g := by
  simp only [← blocked,List.isEmpty_iff]
  cases blockers f with
  | nil => simp
  | cons x xs => exact iff_of_false (by simp) (fun h => h x List.mem_cons_self)

end Panini.Whole.Ru
