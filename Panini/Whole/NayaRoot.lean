import Panini.Whole.NityaFinite
import Panini.Whole.Directive
import Panini.Whole.EtiPrefix
import Panini.Certified.LexicalChanges
import Panini.Certified.ClusterChanges
import Panini.Certified.StemElisions
import Panini.Certified.Sandhi
import Panini.Certified.Voices

/-!
# From ṇīñ to nī

Preserve the citation as well as the working spelling. The final
ñ affects the beneficiary rule. The initial ṇ may later be relevant
to retroflexion even though the stem starts with a dental.

* https://sanskritvidya.com/read/dhatupatha/1/1049
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.65.htm
-/

namespace Panini.Whole.Naya
open Batch Certified Derivation
open B008 (Phone)
open ItMarkers (Lexeme)

def retro : Phone := .c (.stop .retroflex .nasal)
def front : Phone := .c (.stop .dental .nasal)
def longI : Phone := .v .ii .anudatta false
def palatal : Phone := .c (.stop .palatal .nasal)
def lead : Lexeme := ⟨"ṇīñ",[retro,longI,palatal]⟩
def parsed := Markers.parse .root lead.citation
def loss : ItMarkers.Deletion :=
  ⟨[.sound retro,.sound longI,.it palatal []],Markers.audible parsed⟩
def nDental : LexicalChanges.Initial :=
  ⟨.lexicalRoot,.p .«ṇ»,[.ii],[.p .n,.ii]⟩

def RootSteps :=
  ItMarkers.finalSpec {domain := .root,text := lead.citation,pos := 2,span := [palatal]} ∧
  ItMarkers.deletionSpec loss ∧ Markers.source parsed = lead.citation ∧
  Markers.audible parsed = [retro,longI] ∧ parsed.any Markers.byBenefit = true ∧
  LexicalChanges.DentalN nDental ∧ Markers.spell [front,longI] = "nī"

theorem rootSteps : RootSteps :=
  ⟨(ItMarkers.exactFinal.iff_spec _).mp rfl,(ItMarkers.exactDeletion.iff_spec _).mp rfl,
    rfl,rfl,rfl,(LexicalChanges.exactDentalN.iff_spec _).mp rfl,rfl⟩

def catalogue (xs : List Lexeme) : ItMarkers.Catalogue := ⟨[xs],lead,.action⟩

theorem listed (xs : List Lexeme) : ItMarkers.root (catalogue xs) = true ↔ lead ∈ xs := by
  rw [ItMarkers.exactRoot.iff_spec]
  simp [ItMarkers.rootSpec,catalogue]
  constructor
  · rintro ⟨⟨a,b⟩,m,h,j⟩
    cases h
    cases j
    exact m
  · exact fun h => ⟨_,h,rfl,rfl⟩

end Panini.Whole.Naya
