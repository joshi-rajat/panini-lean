import Panini.Whole.Agreement
import Panini.Whole.TinSentence

namespace Panini.Whole.Manye
open Batch Grammar Certified SentenceAccent
open B183 (Contour Tone nighata)

/-!
# Paired person selection in the ehi construction

Use singular middle forms. The roles expressed by the endings
come from the analysis, before any switch of grammatical person.
The two associated pronouns can be silent and can be distant.
-/

structure Reading where
  speaker : Nat
  hearer : Nat
  onAction : List Certified.Person.Associate
  onMan : List Certified.Person.Associate
  joking : Bool

def pair (s : Reading) : Certified.Person.Pair :=
  {action := ⟨[(s.speaker,0)],s.onAction,.atmane,.eka⟩
   attendant := ⟨[(s.hearer,0)],s.onMan,.atmane,.eka⟩
   verb := .manDivadi
   force := if s.joking then .teasing else .other}

def Valid (s : Reading) :=
  s.speaker ≠ s.hearer ∧
  Certified.Person.Linked (pair s).action .asmad ∧
  Certified.Person.Linked (pair s).attendant .yusmad ∧
  ¬ Certified.Person.Linked (pair s).attendant .asmad

def check (s : Reading) :=
  s.speaker != s.hearer &&
    Certified.Person.usual (pair s).action == .uttama &&
    Certified.Person.usual (pair s).attendant == .madhyama

theorem ready (s : Reading) : check s = true ↔ Valid s := by
  simp [check,Valid,Certified.Person.speaker,Certified.Person.addressed,and_assoc]

def first := Agreement.make .atmane .uttama .eka
def second := Agreement.make .atmane .madhyama .eka

def forms (joking : Bool) := if joking then (second,first) else (first,second)

theorem changes {s : Reading} (h : Valid s) :
    Certified.Person.exchange (pair s) = s.joking := by
  have a := (Certified.Person.speaker _).mpr h.2.1
  have b := (Certified.Person.addressed _).mpr h.2.2
  rw [Certified.Person.exchange,a,b]
  cases k : s.joking <;> simp [pair,k] <;> rfl

theorem endings {s : Reading} (h : Valid s) : Agreement.pair (pair s) = forms s.joking := by
  have a := (Certified.Person.speaker _).mpr h.2.1
  have b := (Certified.Person.addressed _).mpr h.2.2
  rw [Agreement.pair,changes h,Agreement.defaultEnding,Agreement.defaultEnding,a,b]
  rfl

theorem licensed {s : Reading} (h : Valid s) (a b : Agreement.Ending) :
    Agreement.Permitted (pair s) a b ↔ (a,b) = forms s.joking := by
  rw [← Agreement.pair_iff,endings h]

theorem switched {s : Reading} (h : Valid s) {a b : Agreement.Ending}
    (u : Agreement.Permitted (pair s) a b) :
    Agreement.Exchange (pair s) a b ↔ s.joking = true := by
  rw [Agreement.exchange_exact,changes h]
  refine ⟨And.left,fun e => ⟨e,?_⟩⟩
  have t := (licensed h a b).mp u
  rw [e] at t
  exact Prod.mk.inj t

end Panini.Whole.Manye
