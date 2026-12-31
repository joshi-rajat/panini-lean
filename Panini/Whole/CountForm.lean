import Panini.Whole.TimeCase
import Panini.Certified.ItMarkers
import Panini.Derivation.KrtCases

/-!
# The overt repetition adverbs of the three-numeral comparison

Read normalized suc and kṛtvasuc with nasalized u and a final c.
The two marker sites are in the original instruction, even though
one sound becomes final in the result. The k of a secondary suffix
survives the initial-marker test.
-/

namespace Panini.Whole.Repetition
open Batch Certified B008 ItMarkers
open Derivation.KrtCases (Numeral)
open PrefixMeanings (Edit)

def k := Phone.c (.stop .velar .voiceless)
def lastC := Phone.c (.stop .palatal .voiceless)
def nasalU := Phone.v .u .unspecified true

def stemPart : Numeral → List Phone
  | .two | .three => [.c .s]
  | .five => [k,oral .vocalicR,.c (.stop .dental .voiceless),.c .v,oral .a,.c .s]

def taught (m : Numeral) := stemPart m ++ [nasalU,lastC]
def suffixDomain : B008.Domain := .affix true false
def uSite (m : Numeral) : ItMarkers.Site :=
  ⟨suffixDomain,taught m,(stemPart m).length,[nasalU],.mark,.other⟩
def cSite (m : Numeral) : ItMarkers.Site :=
  ⟨suffixDomain,taught m,(stemPart m).length+1,[lastC],.mark,.other⟩

def deletion (m : Numeral) : Deletion :=
  ⟨(B008.analyse suffixDomain (taught m)).map block, B008.surface suffixDomain (taught m)⟩

def approved (m : Numeral) :=
  one nasal (uSite m) && atEnd .mark (cSite m) && erase (deletion m)

theorem preserved :
    ¬ startSpec lashakuSpec ⟨suffixDomain,taught .five,0,[k],.mark,.other⟩ ∧
    startSpec lashakuSpec ⟨.affix false false,taught .five,0,[k],.mark,.other⟩ := by
  simp only [← exactLashaku.iff_spec]
  decide

theorem approvals (m : Numeral) :
    approved m = true ↔ nasalSpec (uSite m) ∧ finalSpec (cSite m) ∧ deletionSpec (deletion m) := by
  simp [approved,exactNasal.iff_spec,exactFinal.iff_spec,exactDeletion.iff_spec,and_assoc]

theorem marks (m : Numeral) :
    nasalSpec (uSite m) ∧ finalSpec (cSite m) ∧ deletionSpec (deletion m) := by
  rw [← approvals]
  cases m <;> rfl

def readPhone : Phone → Option Char
  | .c (.stop .velar .voiceless) => some 'k'
  | .v .vocalicR .unspecified false => some 'ṛ'
  | .c (.stop .dental .voiceless) => some 't'
  | .c .v => some 'v'
  | .v .a .unspecified false => some 'a'
  | .c .s => some 's'
  | _ => none

def before (m : Numeral) : Option String := do
  guard (approved m)
  let letters ← (deletion m).output.mapM readPhone
  return m.base ++ String.mk letters

def form : Numeral → String
  | .two => "dvis"
  | .three => "tris"
  | .five => "pañcakṛtvas"

def pause : Numeral → String
  | .two => "dviḥ"
  | .three => "triḥ"
  | .five => "pañcakṛtvaḥ"

theorem removed (m : Numeral) : before m = some (form m) := by
  simp only [before,(approvals m).mpr (marks m)]
  cases m <;> rfl

def atEndOfPhrase (m : Numeral) := (before m).toList.flatMap Nominal.edges

theorem final (m : Numeral) :
    atEndOfPhrase m = [pause m] ∧ Nominal.AtPause (form m) (pause m) := by
  rw [atEndOfPhrase,removed,← Nominal.edges_iff]
  cases m <;> constructor <;> first | rfl | exact List.mem_cons_self

end Panini.Whole.Repetition
