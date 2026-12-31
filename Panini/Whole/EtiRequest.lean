import Panini.Whole.Origin
import Panini.Whole.Agreement
import Panini.Certified.RemainingVoices
import Panini.Certified.Tense

/-!
# The iṇ of motion with an agent and a present-time reading

The supplied dictionary row is the adādi class. We distinguish iṇ from
iṅ even though both lose a final nasal. The caller supplies the earlier
middle-voice grounds, including any withdrawals, for this occurrence.
Here and below we retain only the third singular active derivation.
-/

namespace Panini.Whole.Eti
open Batch Grammar Certified Derivation
open ItMarkers (Lexeme)
open B008 (oral Phone)

def n : Phone := .c (.stop .retroflex .nasal)
def p : Phone := .c (.stop .labial .voiceless)
def t : Phone := .c (.stop .dental .voiceless)
def go : Lexeme := ⟨"iṇ", [oral .i,n]⟩
def a : Personal.Agreement := ⟨.prathama,.eka⟩
def reading := Markers.attach a (Markers.parse .root go.citation) .parasmai
def raw := Markers.citation reading.series reading.slot

open ItMarkers in
def rootMark : Site := {domain := .root,text := go.citation,pos := 1,span := [n]}

open ItMarkers in
def endingMark : Site := {domain := Markers.inflection,text := raw,pos := 2,span := [p]}

open ItMarkers in
def rootLoss : Deletion :=
  ⟨[.sound (oral .i),.it n []],Markers.audible reading.rootLog⟩

open ItMarkers in
def endingLoss : Deletion :=
  ⟨[.sound t,.sound (oral .i),.it p []],Markers.audible reading.suffixLog⟩

open ItMarkers in
def Citation :=
  finalSpec rootMark ∧ deletionSpec rootLoss ∧ Markers.source reading.rootLog = go.citation ∧
  finalSpec endingMark ∧ deletionSpec endingLoss ∧ Markers.source reading.suffixLog = raw ∧
  AgreementEndings.assignment ⟨Origin.cell a reading.series, Markers.spell raw⟩ ∧
  Markers.spell rootLoss.output = "i" ∧ reading.text = "ti"

-- connects: Panini.Certified.ItMarkers | Panini.Derivation.Markers | citation | Carry both final markers through deletion on the assigned teaching strings of iṇ and tip.
theorem citation : Citation := by
  exact ⟨(ItMarkers.exactFinal.iff_spec _).mp rfl,
    (ItMarkers.exactDeletion.iff_spec _).mp rfl,rfl,
    (ItMarkers.exactFinal.iff_spec _).mp rfl,
    (ItMarkers.exactDeletion.iff_spec _).mp rfl,rfl,
    (AgreementEndings.exactTing.iff_spec _).mp rfl,rfl,rfl⟩

structure Request where
  adadi : List Lexeme
  time : Tense.Calendar
  prior : RemainingVoices.Record
  party : Personal.Party
  associate : Option B018.Associate := none

def residual (x : Request) : RemainingVoices.Residual :=
  ⟨x.prior,{member := .ting 0}⟩

def present (x : Request) : Tense.Base :=
  {time := x.time,result := .give .lat}

def dictionary (x : Request) : ItMarkers.Catalogue :=
  ⟨[x.adadi],go,.action⟩

def Eligible (x : Request) :=
  go ∈ x.adadi ∧ Tense.Present x.time ∧ RemainingVoices.defaultSpec (residual x) ∧
    Agreement.CertifiedChoice x.party x.associate .parasmai
      (Agreement.make .parasmai .prathama .eka)

def admit (x : Request) :=
  ItMarkers.root (dictionary x) && Tense.ongoing (present x) &&
    RemainingVoices.defaultRun (residual x) &&
    decide (Personal.controller x.party x.associate = some a)

theorem listed (x : Request) :
    ItMarkers.root (dictionary x) = true ↔ go ∈ x.adadi := by
  rw [ItMarkers.exactRoot.iff_spec]
  simp [ItMarkers.rootSpec,dictionary]
  constructor
  · rintro ⟨⟨u,v⟩,h,k,j⟩
    cases k
    cases j
    exact h
  · exact fun h => ⟨go,h,rfl,rfl⟩

theorem eligible (x : Request) : admit x = true ↔ Eligible x := by
  simp only [admit,Eligible,Bool.and_eq_true,listed,Tense.exactPresent.iff_spec,
    RemainingVoices.exactResidual.iff_spec,decide_eq_true_eq,Agreement.controls]
  simp [Tense.OngoingLaw,present,a,Agreement.make,and_assoc]

end Panini.Whole.Eti
