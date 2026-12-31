import Panini.Whole.NayaVoice
import Panini.Certified.Retention
import Panini.Certified.VerbScopes

/-!
# Ordinary second singular imperative

The active branch removes p and replaces si by non-pit hi.
In the middle thās keeps final s, becomes se and finally sva.
The latter replacement precludes the more general āma order.
-/

namespace Panini.Whole.Naya
open Batch Certified Derivation Grammar
open B018 (Pada)
open B008 (oral)

def command : Absolutives.Assignment :=
  {affix := .lakara .lot,result := .agent,valency := .objectIntended,motion := true}

def scope (t k : Nat) : VerbScopes.Instruction :=
  ⟨⟨3,4,k⟩,t,command,⟨t,.lot,.tit⟩⟩

theorem target (t k : Nat) :
    VerbScopes.scope (scope t k) = true ↔ 78 ≤ k ∧ k ≤ 112 := by
  rw [VerbScopes.exactScope.iff_spec]
  simp [scope,VerbScopes.Scope,command,VerbScopes.marker]

def a : Personal.Agreement := ⟨.madhyama,.eka⟩
def cell (p : Pada) : AgreementEndings.Cell := ⟨.lot,Personal.to62 p,.madhyama,.sg⟩
def raw (p : Pada) := Markers.citation p .madSg
def assignment (p : Pada) := Agreement.make p .madhyama .eka
def ending (p : Pada) := B062.imperative .ordinary (Personal.to62 p) .madhyama .sg
def text (p : Pada) := Personal.spell (ending p).body

theorem assigned (p : Pada) :
    AgreementEndings.assignment ⟨cell p,Markers.spell (raw p)⟩ ∧
    Markers.spell (raw p) = (assignment p).citation ∧
    Markers.source (Markers.ending p .madSg) = raw p ∧
    (ending p).augment = [] ∧ (ending p).pit = false ∧
    text p = (Personal.realize .lot a p).ending := by
  refine ⟨(AgreementEndings.exactTing.iff_spec _).mp ?_,?_,?_,?_,?_,rfl⟩
  all_goals cases p <;> rfl

def good (p : Pada) : ItMarkers.Site :=
  {domain := Markers.inflection,text := raw p,pos := 2,span := (raw p).drop 2,
   effect := if p = .parasmai then .mark else .barFinal}

def activeLoss : ItMarkers.Deletion :=
  ⟨[.sound (.c .s),.sound (oral .i),.it Nitya.pa []],
    Markers.audible (Markers.ending .parasmai .madSg)⟩

def Active :=
  ItMarkers.finalSpec (good .parasmai) ∧ ItMarkers.deletionSpec activeLoss ∧
  Markers.spell activeLoss.output = "si" ∧
  AgreementEndings.markSpec .hi ⟨cell .parasmai,ending .parasmai⟩ ∧
  text .parasmai = "hi"

theorem active : Active :=
  ⟨(ItMarkers.exactFinal.iff_spec _).mp rfl,(ItMarkers.exactDeletion.iff_spec _).mp rfl,rfl,
    (AgreementEndings.exactHi.iff_spec _).mp rfl,rfl⟩

def initial := Markers.endingText .atmane .madSg

open AgreementEndings in
def Middle :=
  ItMarkers.vetoSpec (good .atmane) ∧
  Markers.audible (Markers.ending .atmane .madSg) = raw .atmane ∧
  middleSpec .thas ⟨cell .atmane,initial⟩ ∧ initial = "se" ∧
  editSpec .afterSV ⟨cell .atmane,(ending .atmane).body⟩ ∧ text .atmane = "sva" ∧
  (∀ z, ¬middleSpec .ti ⟨cell .atmane,z⟩) ∧
  (∀ z, ¬editSpec .toAm ⟨cell .atmane,z⟩)

theorem middle : Middle := by
  refine ⟨(ItMarkers.exactVeto.iff_spec _).mp rfl,rfl,
    (AgreementEndings.exactThas.iff_spec _).mp rfl,rfl,
    (AgreementEndings.exactSV.iff_spec _).mp rfl,rfl,fun z => ?_,fun z => ?_⟩
  · rw [← AgreementEndings.exactTi.iff_spec]
    exact Bool.false_ne_true
  · rw [← AgreementEndings.exactAm.iff_spec]
    exact Bool.false_ne_true

end Panini.Whole.Naya
