import Panini.Whole.RuCounts

/-!
# A supplied expression record changes what the same spelling reveals
-/

namespace Panini.Whole.Ru.Noun
open Batch Nominal Construction
open B063 (Case Count)
open Grammar.Paradigm (Gender)

open Certified.CaseAssignment

def argument (marked : Bool) : Argument :=
  let target : Slot := ⟨0,1,.source⟩
  ⟨target,if marked then [⟨target,some .ting⟩] else []⟩

def atra : Right := {sounds := [.p .a,.p .t,.p .r,.p .a]}

theorem contrast :
    bare chosen atra "devebhyotra" = five "dev" "deva" ∧
    lookup chosen atra (argument false) "devebhyotra" =
      [("deva",.masc,.abl,.pl),("deva",.neuter,.abl,.pl)] ∧
    lookup chosen atra (argument true) "devebhyotra" =
      [("devebhya",.masc,.nom,.sg)] := by decide +kernel

-- connects: Panini.Whole.RuInverse | Panini.Whole.Arguments | histories | The unexpressed source admits either gender at any plural count, and the expressed role admits the hypothetical long nominative stem at count one.
theorem histories (split : Bool) (k : Nat) (g : Gender) :
    (Derives Arguments.simple.plan split chosen atra
      ⟨argument false,"deva",g,k⟩ .abl .pl "devebhyotra" ↔ 3 ≤ k) ∧
    (Derives Arguments.simple.plan split chosen atra
      ⟨argument true,"devebhya",g,k⟩ .nom .sg "devebhyotra" ↔ g = .masc ∧ k = 1) := by
  obtain ⟨_,h,j⟩ := contrast
  unfold lookup at h j
  simp only [← inverse,h,j]
  cases g <;> simp [Numbered]

theorem masked (split : Bool) (k : Nat) (g : Gender) :
    ¬ Derives Arguments.simple.plan split chosen atra
      ⟨argument true,"deva",g,k⟩ .abl .pl "devebhyotra" ∧
    ¬ Derives Arguments.simple.plan split chosen atra
      ⟨argument false,"devebhya",g,k⟩ .nom .sg "devebhyotra" := by
  obtain ⟨_,h,j⟩ := contrast
  unfold lookup at h j
  simp only [← inverse,h,j]
  simp

end Panini.Whole.Ru.Noun
