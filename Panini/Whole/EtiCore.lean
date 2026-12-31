import Panini.Whole.EtiRequest
import Panini.Certified.RootChanges
import Panini.Certified.VerbAlternation

/-!
# From the classified personal ending to eti

Supply the default sign and perform its luk. Guṇa works on the
unextended stem with the surviving finite ending. The independent
check below permits arbitrary replacement strings in this position.
-/

namespace Panini.Whole.Eti
open Batch Grammar Certified Derivation

def designate : Absolutives.Designation :=
  {basis := .dhatoh, personal := some (.lat,⟨.parasmai,.third,.sg⟩),
   markers := [], out := [.sarvadhatuka]}

def stem (pre : String) : PastStems.Input :=
  {root := .lex go.entry,form := .vocalized [] .i [],preverbs := [pre],
   gana := .ad,current := none,next := .other (Markers.spell raw),
   sarva := Absolutives.assigns designate .sarvadhatuka}

def disappear : RootChanges.Theme := ⟨.adadi,.sap,.luk⟩

def ending : B175.Affix :=
  {kind := .sarvaTin,first := 't',rest := ['i'],pit := true}

def change (out : List Char) : VerbAlternation.Site :=
  ⟨[],'i',[],{cls := .sarva,text := reading.text.toList,marks := [.p],tin := true},
    out,false,false⟩

def graded := B175.regular (Markers.spell rootLoss.output).toList .vikLuk ending

def Forms (pre : String) (v : List Char) :=
  Citation ∧ Absolutives.SarvaSpec designate ∧
    PastStems.Sap (PastStems.trial (stem pre) .sap) ∧ RootChanges.adSpec disappear ∧
    ending.text = reading.text.toList ∧ VerbAlternation.Regular (change v)

theorem grade (pre : String) (v : List Char) :
    Forms pre v ↔ v = ['e'] := by
  have j : VerbAlternation.Regular (change v) ↔ v = ['e'] := by
    rw [← VerbAlternation.exactRegular.iff_spec]
    change (true && true && (true && (v == ['e']))) = true ↔ _
    simp
  rw [Forms,j]
  exact ⟨fun h => h.2.2.2.2.2,fun h =>
    ⟨citation,(Absolutives.exactSarva.iff_spec _).mp rfl,
     (PastStems.exactSap.iff_spec _).mp ((PastStems.run_iff ..).mpr (by exact List.mem_singleton.mpr rfl)),(RootChanges.exactAd.iff_spec _).mp rfl,rfl,h⟩⟩

def core (pre : String) : List String :=
  (PastStems.sap (stem pre)).flatMap fun w =>
    if w.slot = .sap && RootChanges.sapBy .luk disappear then
      [String.mk graded ++ reading.text]
    else []

-- connects: Panini.Certified.RootChanges | Panini.Certified.VerbAlternation | form | Prove the śap insertion and luk history on the same root and the only permitted grade before tip.
theorem form (pre : String) :
    core pre = ["eti"] ∧ Forms pre graded ∧ String.mk graded ++ reading.text = "eti" := by
  exact ⟨rfl,(grade ..).mpr rfl,rfl⟩

end Panini.Whole.Eti
