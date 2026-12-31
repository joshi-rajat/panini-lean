import Panini.Whole.BhujDrink

/-!
# Principal verb in the present

The same participant controls the finite verb and provides the
reference for the preceding actions. The start of this particular
motion supplies their upper time bound, even if the end is open.
-/

namespace Panini.Whole.Bhuj
open Batch Certified Grammar Derivation

structure Main where
  book : Book
  party : Personal.Party
  whenHere : Tense.Span
  now : Nat
  associate : Option B018.Associate := none
  prior : RemainingVoices.Record := ⟨0,[],[],[]⟩

def present (x : Main) : Tense.Base :=
  {time := {now := x.now,dawn := 0,recent := 0,first := x.whenHere},result := .give .lat}

def active (x : Main) : RemainingVoices.Residual :=
  ⟨x.prior,{member := .ting 0}⟩

def admit (x : Main) :=
  listed x.book.bhvadi vraj && Tense.ongoing (present x) &&
  RemainingVoices.defaultRun (active x) &&
  decide (Personal.controller x.party x.associate = some Eti.a)

def Going (x : Main) :=
  vraj ∈ x.book.bhvadi ∧
  x.whenHere.start ≤ x.now ∧ (∀ n, x.whenHere.duration = some n → x.now ≤ x.whenHere.start + n) ∧
  RemainingVoices.defaultSpec (active x) ∧ Agreement.CertifiedChoice x.party x.associate
    .parasmai (Agreement.make .parasmai .prathama .eka)

theorem moving_iff (x : Main) : admit x = true ↔ Going x := by
  simp only [Going,admit,Bool.and_eq_true,root,Tense.exactPresent.iff_spec,
    RemainingVoices.exactResidual.iff_spec,decide_eq_true_eq,Agreement.controls]
  simp [Tense.OngoingLaw,Tense.Present,Tense.times,Tense.finish,present,
    Eti.a,Agreement.make,and_assoc]

def ending := Markers.attach Eti.a goLog .parasmai
def stem : PastStems.Input :=
  {root := .lex vraj.entry,form := .vocalized [.c "v",.c "r"] .a ["j"],
   gana := .bhu,current := none,next := .other (Markers.spell Eti.raw),
   sarva := Absolutives.assigns (Nitya.cover .parasmai) .sarvadhatuka}

def assemble :=
  (PastStems.sap stem).flatMap fun choice =>
    if choice.slot = .sap then
      (B035.vikarana .bhvadi motion none .ordinary (.sarva .kartari)).map fun v =>
        v.join ++ ending.text
    else []

def Finite (w : String) :=
  Moving ∧ AgreementEndings.assignment ⟨Origin.cell Eti.a ending.series,Markers.spell Eti.raw⟩ ∧
  Markers.source ending.suffixLog = Eti.raw ∧ ItMarkers.finalSpec Eti.endingMark ∧
  ItMarkers.deletionSpec Eti.endingLoss ∧ ending.suffixLog = Eti.reading.suffixLog ∧
  ending.text = (Personal.realize .lat Eti.a .parasmai).ending ∧
  Nitya.Theme ∧ Absolutives.SarvaSpec (Nitya.cover .parasmai) ∧
  PastStems.Sap (PastStems.trial stem .sap) ∧
  B035.vikarana .bhvadi motion none .ordinary (.sarva .kartari) =
    [B035.suffixed motion .shap] ∧
  motion ++ Markers.spell (Markers.audible Nitya.theme) ++ ending.text = w

theorem finite : assemble = ["vrajati"] ∧ Finite "vrajati" :=
  ⟨rfl,moving,(AgreementEndings.exactTing.iff_spec _).mp rfl,rfl,
    (ItMarkers.exactFinal.iff_spec _).mp rfl,(ItMarkers.exactDeletion.iff_spec _).mp rfl,rfl,
    (Markers.realized Eti.a .parasmai).1,Nitya.theme_ok,
    (Absolutives.exactSarva.iff_spec _).mp rfl,(PastStems.exactSap.iff_spec _).mp rfl,rfl,rfl⟩

def principal (x : Main) := if admit x then assemble else []

theorem principal_iff (x : Main) (w : String) :
    w ∈ principal x ↔ Going x ∧ Finite w := by
  have f : Finite w ↔ w = "vrajati" := by
    refine ⟨fun h => ?_,by rintro rfl; exact finite.2⟩
    exact h.2.2.2.2.2.2.2.2.2.2.2.symm
  rw [principal,finite.1,← moving_iff,f]
  split <;> simp_all

end Panini.Whole.Bhuj
