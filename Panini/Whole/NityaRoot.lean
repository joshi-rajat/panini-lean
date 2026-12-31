import Panini.Whole.NityaGrade
import Panini.Whole.EtiCore
import Panini.Derivation.AffixSurvival

/-!
# The two bhvādi roots in the recurrence examples

The dictionary is an external bhvādi row. Keep the nasal
vowel of the cooking entry distinct from the heard a in pac.
The former, though absent from the final word, bears the signal
for the rule on the beneficiary of the action.

* https://thevyasa.in/dhatupatha/ (1.1151 and 1.464)
-/

namespace Panini.Whole.Nitya
open Batch Certified Derivation
open B008 (Phone oral)
open ItMarkers (Lexeme)

inductive Root where
  | cook | talk
  deriving Repr, DecidableEq

def du : List Phone := [.c (.stop .retroflex .voiced),oral .u]
def pa : Phone := .c (.stop .labial .voiceless)
def ca : Phone := .c (.stop .palatal .voiceless)
def ja : Phone := .c (.stop .palatal .voiced)
def nasalA : Root → Phone
  | .cook => .v .a .svarita true
  | .talk => .v .a .udatta true

def utter : Root → List Phone
  | .cook => [pa,.v .a .anudatta false,ca]
  | .talk => [ja,.v .a .udatta false,.c .l,pa]

def entry : Root → Lexeme
  | .cook => ⟨"ḍupacaṣ",du ++ utter .cook ++ [nasalA .cook,.c .ss]⟩
  | .talk => ⟨"jalpa",utter .talk ++ [nasalA .talk]⟩

def analyze (r : Root) := Markers.parse .root (entry r).citation
def heard (r : Root) := Markers.spell (Markers.audible (analyze r))

def marking (r : Root) (pos : Nat) (span : List Phone) : ItMarkers.Site :=
  {domain := .root,text := (entry r).citation,pos,span}

open ItMarkers in
def deletion (r : Root) : Deletion :=
  let front := if r = .cook then [Block.it (.c (.stop .retroflex .voiced)) [oral .u]] else []
  let back := if r = .cook then [Block.it (.c .ss) []] else []
  ⟨front ++ (utter r).map Block.sound ++ [.it (nasalA r) []] ++ back,
    Markers.audible (analyze r)⟩

def Parsed (r : Root) :=
  (r = .cook → ItMarkers.pairSpec (marking r 0 du) ∧
    ItMarkers.finalSpec (marking r 6 [.c .ss])) ∧
  ItMarkers.nasalSpec (marking r (if r = .cook then 5 else 4) [nasalA r]) ∧
  Markers.source (analyze r) = (entry r).citation ∧
  ItMarkers.deletionSpec (deletion r) ∧ Markers.audible (analyze r) = utter r ∧
  heard r = (if r = .cook then "pac" else "jalp") ∧
  ((analyze r).any Markers.byBenefit = true ↔ r = .cook)

theorem parsed (r : Root) : Parsed r := by
  refine ⟨?_,(ItMarkers.exactNasal.iff_spec _).mp ?_,?_,
    (ItMarkers.exactDeletion.iff_spec _).mp ?_,?_,?_,?_⟩
  · rintro rfl
    exact ⟨(ItMarkers.exactPair.iff_spec _).mp rfl,(ItMarkers.exactFinal.iff_spec _).mp rfl⟩
  all_goals cases r <;> decide

def dictionary (xs : List Lexeme) (r : Root) : ItMarkers.Catalogue :=
  ⟨[xs],entry r,.action⟩

theorem listed (xs : List Lexeme) (r : Root) :
    ItMarkers.root (dictionary xs r) = true ↔ entry r ∈ xs := by
  rw [ItMarkers.exactRoot.iff_spec]
  simp [ItMarkers.rootSpec,dictionary]
  constructor
  · rintro ⟨⟨s,l⟩,m,h,e⟩
    cases h
    cases e
    exact m
  · exact fun h => ⟨_,h,rfl,rfl⟩

end Panini.Whole.Nitya
