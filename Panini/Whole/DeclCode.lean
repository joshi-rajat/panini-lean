import Panini.Whole.PrePause
import Panini.Whole.DrinkGrade

/-!
# A comparison table for the 42 short-a cells before short a

Write down the expected segment from the end of the base through
the initial a of the following word. The last column is sometimes
implicit. For instance o already includes the a of atra, and e
includes it in the locative but leaves it audible in the neuter dual.
The live flag is the internal retroflexion environment at the base.
Compare Nominal.underlying for the independent pre-contact table.
The executable derivation and proof of correspondence are separate.
-/
namespace Panini.Whole.DeclCode
open Batch Grammar
open B063 (Case Count)
open Paradigm (Gender Cell)
open DrinkGrade (Cue)

def core (live : Bool) (g : Gender) : Case → Count → List String
  | .nom,.sg => if g = .masc then ["o"] else ["ama"]
  | .acc,.sg => ["ama"]
  | .nom,.du | .acc,.du => if g = .masc then ["āva"] else ["ea"]
  | .nom,.pl =>
    if g = .masc then ["āya","āa"]
    else if live then ["āṇya","āṇia"] else ["ānya","ānia"]
  | .acc,.pl =>
    if g = .masc then ["āna"]
    else if live then ["āṇya","āṇia"] else ["ānya","ānia"]
  | .instr,.sg => [if live then "eṇā" else "enā"]
  | .dat,.sg => ["āyā"]
  | .abl,.sg => ["āda"]
  | .gen,.sg => ["asyā"]
  | .loc,.sg => ["e"]
  | .instr,.du | .dat,.du | .abl,.du => ["ābhyāma"]
  | .gen,.du | .loc,.du => ["ayora"]
  | .instr,.pl => ["aira"]
  | .dat,.pl | .abl,.pl => ["ebhyo"]
  | .gen,.pl => [if live then "āṇāma" else "ānāma"]
  | .loc,.pl => ["eṣva","eṣua"]

def forms (b : String) (g : Gender) (d : Case) (n : Count) (q : Cue) :=
  (core (Nominal.scan b) g d n).map fun s => b ++ s ++ DrinkGrade.tail q

theorem form_iff (b : String) (g : Gender) (d : Case) (n : Count) (q : Cue) (w : String) :
    w ∈ forms b g d n q ↔
      ∃ s ∈ core (Nominal.scan b) g d n, b ++ s ++ DrinkGrade.tail q = w := List.mem_map

theorem small (live : Bool) (g : Gender) (d : Case) (n : Count) :
    (core live g d n).Nodup ∧
    (core live g d n).length = if n = .pl ∧ (d = .loc ∨ d = .nom ∨
      (g = .neuter ∧ d = .acc)) then 2 else 1 := by
  cases live <;> cases g <;> cases d <;> cases n <;> decide

theorem sizes (b : String) (g : Gender) (d : Case) (n : Count) (q : Cue) :
    (forms b g d n q).Nodup ∧ 0 < (forms b g d n q).length ∧
      (forms b g d n q).length ≤ 2 := by
  obtain ⟨h,e⟩ := small (Nominal.scan b) g d n
  refine ⟨List.pairwise_map.mpr (h.imp ?_),?_⟩
  · intro s u ne eq
    have h := congrArg String.data eq
    simp only [String.data_append] at h
    exact ne (String.ext (List.append_cancel_left (List.append_cancel_right h)))
  · rw [forms,List.length_map,e]
    split <;> decide

end Panini.Whole.DeclCode
