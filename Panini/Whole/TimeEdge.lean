import Panini.Whole.CountCompare

/-!
# Time noun followed by its count adverb at pause

The lexical base is not part of the junction. The pre-pause ending
passed to the junction has already been scanned for retroflexion.
The three relevant following sounds are d, t, and p.
-/

namespace Panini.Whole.Repetition
open Batch Grammar Certified
open Derivation.KrtCases (Numeral)
open B063 (Count)

def initial : Numeral → Sound
  | .two => .d
  | .three => .t
  | .five => .p

def nasalText : B200.Segment → String
  | .bare .n => "n"
  | .bare .m => "m"
  | .anusvara => "ṃ"
  | _ => ""

def normalized (sym : Sound) :=
  (B200.parasavarna .anusvara sym true).filter (Oblation.nasal sym)

theorem alternatives (m : Numeral) (r : B200.Segment) :
    r ∈ normalized (initial m) ↔ Sibilants.FinalMSpec (Meal.nasal (initial m)) ∧
      Consonants.wordNasalSpec (Oblation.nasalSite (initial m) r) := by
  rw [normalized,List.mem_filter,Oblation.nasal_iff]
  refine and_iff_right_of_imp ?_
  rintro ⟨_,h⟩
  have t := (Consonants.exactFinalAnusvara.iff_spec _).mpr h
  rw [Consonants.wordNasal,Consonants.nasalRun,Bool.and_eq_true,List.contains_iff] at t
  cases m <;> exact t.2

open Sibilants in
def toS := propose .visarga (lit .t) (lit .s)

theorem dental : Sibilants.DentalSpec toS := (Sibilants.exactDental.iff_spec _).mp rfl

def afterS (b v : String) (sym : Sound) :=
  let rest := String.mk v.toList.tail
  match sym with
  | .d => if Meal.softR b (.voiced .dental false) 'd' then [b ++ "r" ++ v] else []
  | .t => if Sibilants.dental toS then
            Visarga.hardForms b true Visarga.nominal (.stop .dental false) rest
          else []
  | .p => Visarga.hardForms b true Visarga.nominal (.stop .labial false) rest
  | _ => []

def edge (u : String) (m : Numeral) (v : String) : List String :=
  let b := String.mk u.toList.dropLast
  let sym := initial m
  match u.toList.getLast? with
  | some 's' => afterS b v sym
  | some 'm' => (normalized sym).map fun z => b ++ nasalText z ++ v
  | _ => [u ++ v]

def bound (u : String) (m : Numeral) :=
  (atEndOfPhrase m).flatMap (edge u m)

def plural (live : Bool) := if live then "āṇā" else "ānā"

def account (live rel : Bool) : Count → Numeral → List String
  | .sg,m => [(if rel then "asya" else "e") ++ pause m]
  | .du,.two => ["ayordviḥ"]
  | .du,.three => ["ayostriḥ"]
  | .du,.five => ["ayoḥpañcakṛtvaḥ","ayoḫpañcakṛtvaḥ"]
  | .pl,m =>
    if rel then [plural live ++ "ṃ" ++ pause m,
      plural live ++ (if m = .five then "m" else "n") ++ pause m]
    else ["eṣu" ++ pause m]

def ending (live rel : Bool) (n : Count) :=
  Paradigm.nasal live (Nominal.underlying .masc (row rel) n)

-- connects: Panini.Whole.CountForm | Panini.Grammar.Visarga | calculated | Preserve dual s up to its actual neighbor and keep the three different junction patterns in time expressions.
theorem calculated (live rel : Bool) (n : Count) (m : Numeral) :
    bound (ending live rel n) m = account live rel n m := by
  rw [bound,(final m).1]
  cases live <;> cases rel <;> cases n <;> cases m <;> rfl

theorem inhabited (live rel : Bool) (n : Count) (m : Numeral) :
    account live rel n m ≠ [] := by
  cases rel <;> cases m <;> cases n <;> simp [account]

end Panini.Whole.Repetition
