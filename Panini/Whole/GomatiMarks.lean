import Panini.Whole.StriyaAgent
import Panini.Whole.Possess
import Panini.Whole.BhujSuffix
import Panini.Certified.WordEndings

/-!
# When a deleted marker is still needed

Three ordinary possession readings. Start with a bearer and observations
attributed to bearers. Only the matup route is followed. Use the ordinary
lexical exclusions of 8.2.9, without additions, special names, other
derivative histories, accent or Vedic options. A retained marker is a
property of a derivation even when it no longer has a printed position.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.9.htm
-/

namespace Panini.Whole.Gomati
open Batch Certified Derivation Feminines
open B008 (Phone oral)

inductive Item where
  | cow | tree | barley
  deriving DecidableEq, Repr

def Item.text : Item → String
  | .cow => "go"
  | .tree => "vṛkṣa"
  | .barley => "yava"

def Item.sounds : Item → List Sound
  | .cow => [.g,.o]
  | .tree => [.v,.«ṛ»,.k,.«ṣ»,.a]
  | .barley => [.y,.a,.v,.a]

structure Claim where
  item : Item
  bearer : Nat
  records : List (String × Nat × Possess.Sense)
  source : B106.Vibhakti := .nom
  target : B106.Vibhakti := .gen

def scene (x : Claim) : Possess.Scene :=
  {stem := x.item.sounds.map fun phon => .phone (.listed phon)
   sense := .ordinary, bearer := x.bearer,observations := x.records
   purpose := .description .abundance,source := x.source,target := x.target}

def Holds (x : Claim) :=
  x.source = .nom ∧ (x.target = .gen ∨ x.target = .loc) ∧
    (x.item.text,x.bearer,Possess.Sense.ordinary) ∈ x.records

theorem sound (x : Claim) : (scene x).word = x.item.text := by
  rcases x with ⟨i,_,_,_,_⟩
  cases i <;> rfl

theorem offered (x : Claim) (b : String) :
    (b, Possess.Suffix.matup) ∈ Possess.pipeline.outputs (scene x) ↔ Holds x ∧ b = x.item.text := by
  rw [Possess.complete,Possess.Derives,Possess.Base]
  have a : ¬ Possess.Figurative (scene x) := by
    simp [Possess.Figurative,scene]
  have p : (scene x).purpose = .description .abundance := rfl
  simp only [Possess.Licensed,p,a,not_false_eq_true,reduceCtorEq,true_or,true_and,
    false_and,false_or,if_false,Possess.Standing,sound]
  exact and_congr_left fun _ => by simp [Holds,scene,show (scene x).word = x.item.text from sound x]

def teaches : List Phone := [Bhuj.ma,oral .a,Eti.t,Bhuj.nasalU,AgeStem.pSound]
def pieces := Markers.parse (.affix true false) teaches
def heard := Markers.spell (Markers.audible pieces)

def tag : Markers.Event → Option Char
  | .nasal .u _ => some 'u'
  | .finalIt (.stop .labial .voiceless) => some 'p'
  | _ => none

def history := pieces.filterMap tag

def site (j : Nat) (v : Phone) : ItMarkers.Site :=
  {domain := .affix true false,text := teaches,pos := j,span := [v]}

def nominalSite : Quantity.Expression := ⟨⟨[],[]⟩,0,.terminal .taddhita⟩

def Marked :=
  ItMarkers.nasalSpec (site 3 Bhuj.nasalU) ∧ ItMarkers.finalSpec (site 4 AgeStem.pSound) ∧
  Markers.source pieces = teaches ∧
  ItMarkers.deletionSpec ⟨(pieces.map Markers.Event.piece).map ItMarkers.block,Markers.audible pieces⟩ ∧
  history = ['u','p'] ∧ heard = "mat" ∧ Quantity.stem nominalSite

theorem retained : Marked := by
  exact ⟨(ItMarkers.exactNasal.iff_spec _).mp rfl,(ItMarkers.exactFinal.iff_spec _).mp rfl,
    rfl,(ItMarkers.exactDeletion.iff_spec _).mp rfl,rfl,rfl,
    (Quantity.exactExtendedStem.iff_spec _).mp rfl⟩

def nominal (b : String) (record : List Char) : Stem :=
  {word := b ++ heard, terminal := [⟨.affix,record⟩],
   basis := if Quantity.extended nominalSite then .stem else .other}

def permits (b : String) (record : List Char) :=
  (Striya.candidates (nominal b record) .nom .sg).contains
    (.marked,⟨b ++ heard,.ngip⟩,"su")

theorem test (b : String) (record : List Char) :
    permits b record = true ↔ 'u' ∈ record ∨ 'ṛ' ∈ record ∨ 'ḷ' ∈ record := by
  rw [permits,List.contains_iff,Striya.exact]
  have a := retained.2.2.2.2.2.2
  simp [Striya.Grounded,Striya.Ground.basis,nominal,Feminine,UGives,
    Quantity.exactExtendedStem.iff_spec,a,B063.sup]

theorem missing (b : String) :
    (nominal b history).word = (nominal b ['p']).word ∧
      permits b history = true ∧ permits b ['p'] = false := by
  have h : history = ['u','p'] := retained.2.2.2.2.1
  simp [h,← Bool.not_eq_true,test,nominal]

end Panini.Whole.Gomati
