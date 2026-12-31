import Panini.Whole.PlutaDuration
import Panini.Whole.AddressSamples

/-!
# Tests of hearing, quantity and the carrier of protraction

These are constructed comparisons. The transliteration controls
deliberately permit a phone boundary that a lexicon might reject.
The lists of booleans mark the prolonged positions in vowel order.
-/

namespace Panini.Whole.Pluta
open Batch Certified Grammar.Phonemes
open B163 (Phone Stem)
open WordEndings (Nucleus Vocalic Line prolong)
open ConsonantChoice (AddressSource Protraction)

def east (code stem : String) : Request :=
  {noun := Calls.exampleOf code stem 1,reading := .eastern}

def variants (q : Request) :=
  (grammar.outputs q).map fun o => flags o.2.2

def comparison : Request :=
  {noun := Calls.scholars.noun,attributes := Calls.scholars.attributes,
   nearer := [Calls.plural],reading := .eastern}

theorem merger :
    (grammar.outputs comparison).length = 8 ∧
    (grammar.outputs comparison).eraseDups.length = 7 ∧
    (grammar.outputs {comparison with reading := .finalOnly}).eraseDups.length = 2 := by
  decide

theorem cluster_controls :
    variants (east "aK" "akha") = [[false,false],[false,true]] ∧
    variants (east "akh" "akha") = [[false,false],[true,false],[false,true]] ∧
    variants (east "fkz" "ṛkṣa") = [[false,false],[false,true]] ∧
    variants (east "akz" "akṣa") = [[false,false],[true,false],[false,true]] := by
  decide

theorem long_and_cluster :
    variants (east "devadatt" "devadatta") =
      [[false,false,false,false],[true,false,false,false],
       [false,false,true,false],[false,false,false,true]] := by decide

def dual : Request := {noun := (Calls.simple 2).noun}

def withParticle (k : Hail) : Request :=
  {dual with particle := some ⟨k,.low,[Calls.ordinary]⟩,nearer := [Calls.ordinary]}

def times (q : Request) :=
  (grammar.outputs q).map fun u => (stamps u.2).map WordEndings.Timed.components

theorem carriers :
    times dual = [[[(.a,1),(.u,2)]]] ∧
    times (withParticle .he) = [[[(.e,3)]]] ∧
    times (withParticle .hai) = [[[(.a,1),(.i,2)]]] ∧
    variants (withParticle .hai) = [[false,false]] := by decide

theorem negative :
    grammar.outputs {dual with effort := false} = [] ∧
    grammar.outputs {dual with nearer := [Hail.he.token]} = [] ∧
    grammar.outputs {withParticle .he with nearer := [Hail.hai.token]} = [] ∧
    grammar.outputs {dual with noun := (Calls.simple 0).noun} = [] := by decide

end Panini.Whole.Pluta
