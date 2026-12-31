import Panini.Whole.Cases
import Panini.Certified.Genitives
import Panini.Certified.LexicalChanges
import Panini.Certified.ItMarkers

/-!
# Calling a person by a masculine short-a name

We use the project's normalized su citation with a nasalized u in
the teaching form. The marker decision is taken on the two original
sounds. A second deletion depends on the word being used in address.
-/

namespace Panini.Whole.Address
open Batch Certified Cases
open B063 (Count Case)
open CaseAssignment (Graph Query Reads)
open Genitives (Act Addressee)

abbrev Acts := Graph Act

def calling (q : Query Acts) := Genitives.address q &&
  Genitives.named .amantrita ⟨q,.word⟩

def singular (q : Query Acts) := Genitives.named .sambuddhi ⟨q,.ending⟩

theorem called_iff (q : Query Acts) :
    calling q = true ↔ Addressee q.input ∧ Reads q .nom := by
  simp [calling,Genitives.exactAddressCase.iff_spec,Genitives.exactCalledWord.iff_spec,
    Genitives.addressed,Genitives.calledWord]

theorem ending_iff (q : Query Acts) :
    singular q = true ↔ Addressee q.input ∧ q.number = .sg ∧ Reads q .nom := by
  simp [singular,Genitives.exactCalledSuffix.iff_spec,Genitives.calledSuffix]

def call (g : Acts) (n : Count) := canonical g n .nom

theorem admits (g : Acts) (n : Count) : calling (call g n) = true ↔ Addressee g := by
  simp only [called_iff,call,reads_iff,and_true]
  rfl

theorem single (g : Acts) (n : Count) :
    singular (call g n) = true ↔ Addressee g ∧ n = .sg := by
  simp only [ending_iff,call,reads_iff,and_true]
  rfl

section Marker
open B008 ItMarkers

def nasalU := Phone.v .u .unspecified true
def domain : Domain := .affix false true
def taught : List Phone := [.c .s,nasalU]
def original : Site := ⟨domain,taught,1,[nasalU],.mark,.other⟩
def deletion : Deletion :=
  ⟨(analyse domain taught).map block,surface domain taught⟩

def strip (s : String) :=
  s == "su" && one nasal original && erase deletion && decide (deletion.output = [.c .s])

theorem stripped (s : String) : strip s = true ↔ s = B063.sup .nom .sg := by
  have h := (exactNasal.iff_spec original).mp (by decide)
  have k := (exactDeletion.iff_spec deletion).mp (by decide)
  have m : deletion.output = [.c .s] := by decide
  simp [strip,exactNasal.iff_spec,exactDeletion.iff_spec,h,k,m]
  rfl

end Marker

/-- Only the junction (short a, s) is submitted to 6.1.69.
The preceding part of the name is retained separately. -/
def loss (voc : Bool) : LexicalChanges.LossSite :=
  ⟨[],.p .a,.neither,.su,voc,.p .s,[],[.p .a]⟩

def drops (q : Query Acts) :=
  strip q.affix && LexicalChanges.loss69 (loss (singular q))

theorem deleted (g : Acts) (n : Count) :
    drops (call g n) = true ↔ Addressee g ∧ n = .sg := by
  have h (v : Bool) : LexicalChanges.loss69 (loss v) = true ↔ v = true := by
    rw [LexicalChanges.exactAddress.iff_spec]
    cases v <;> simp [LexicalChanges.AddressLoss,loss] <;> decide
  simp only [drops,Bool.and_eq_true,stripped,h,single]
  exact and_iff_right_of_imp (fun p => by rw [p.2]; rfl)

end Panini.Whole.Address
