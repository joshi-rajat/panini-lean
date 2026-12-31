import Panini.Certified.Declension
import Panini.Certified.PronounChanges
import Panini.Whole.Attachment
import Panini.Grammar.Phonemes

/-!
# The effective suffix on the two personal pronouns

Retain the row, number and original sup even when the suffix
is replaced. In particular the two occurrences of bhyas do not
trigger the same edit. All the suffixes here are overt.
-/

namespace Panini.Whole.Personal
open Batch Certified
open B063 (Case Count)
open B169 (Person Register Letters)
open Declension.Personal (Op Change Region replacement)

structure Cell where
  person : Person
  row : Case
  number : Count
  deriving DecidableEq

def head : Person → B161.Personal
  | .speaker => .asmad | .hearer => .yusmad

def cas : Case → B161.Case
  | .nom => .nom | .acc => .acc | .instr => .ins | .dat => .dat
  | .abl => .abl | .gen => .gen | .loc => .loc

def num : Count → B161.Count
  | .sg => .sg | .du => .du | .pl => .pl

def row : Case → B169.Vibhakti
  | .nom => .nom | .acc => .acc | .instr => .ins | .dat => .dat
  | .abl => .abl | .gen => .gen | .loc => .loc

def number : Count → B169.Count
  | .sg => .sg | .du => .du | .pl => .pl

def edit (x : Cell) :=
  Declension.Personal.edit (some (head x.person)) (cas x.row) (num x.number)

def Changed (x : Cell) (o : Op) (t : Change) :=
  Region o (cas x.row) (num x.number) ∧ t = replacement o

section
open Declension Declension.Personal

theorem by_rule (o : Op) (q : Declension.Personal.Query) :
    run o q = true ↔ spec o q := by
  cases o
  · exact wholeGenitive.iff_spec q
  · exact firstTwo.iff_spec q
  · exact leadingN.iff_spec q
  · exact bhyam.iff_spec q
  · exact ablativePlural.iff_spec q
  · exact ablativeSingular.iff_spec q
  · exact absorbSut.iff_spec q

theorem edited (x : Cell) (o : Op) (t : Change) :
    edit x = some (o,t) ↔ Changed x o t := by
  let q : Declension.Personal.Query :=
    ⟨some (head x.person),cas x.row,num x.number,t⟩
  have a : pair q := by cases h : x.person <;> simp [pair,q,h,head]
  have j := by_rule o q
  rw [spec,and_iff_right a,Declension.Personal.run,decide_eq_true_eq] at j
  exact j
end

def basic (x : Cell) := B169.regular (row x.row) (number x.number)

def suffix (x : Cell) := ((edit x).map (fun u => u.2.result)).getD (basic x)

theorem unchanged (x : Cell) :
    edit x = none ↔ ∀ o, ¬ Region o (cas x.row) (num x.number) := by
  constructor
  · intro j o h
    have k := (edited x o _).mpr ⟨h,rfl⟩
    rw [j] at k
    contradiction
  · intro h
    cases e : edit x with
    | none => rfl
    | some u => exact False.elim (h _ ((edited ..).mp e).1)

def Exponent (x : Cell) (t : String) :=
  ((∀ o, ¬ Region o (cas x.row) (num x.number)) ∧ t = basic x) ∨
  ∃ o z, Changed x o z ∧ t = z.result

theorem exponent (x : Cell) (t : String) : t = suffix x ↔ Exponent x t := by
  simp only [Exponent,← unchanged,← edited,suffix]
  cases edit x with
  | none => simp
  | some val => obtain ⟨o,z⟩ := val; simp [and_assoc]


def sounds : String → B163.Stem
  | "a" => [.listed .a]
  | "am" => [.listed .a,.listed .m]
  | "ns" => [.listed .n,.listed .s]
  | "bhyam" => [.listed .bh,.listed .y,.listed .a,.listed .m]
  | "at" => [.listed .a,.listed .t]
  | "ākam" => [.aa,.listed .k,.listed .a,.listed .m]
  | "ā" => [.aa]
  | "bhyām" => [.listed .bh,.listed .y,.aa,.listed .m]
  | "bhis" => [.listed .bh,.listed .i,.listed .s]
  | "os" => [.listed .o,.listed .s]
  | "i" => [.listed .i]
  | "su" => [.listed .s,.listed .u]
  | _ => []

def edge (x : Cell) : PronounChanges.Boundary :=
  ⟨.sup x.row x.number,(sounds (suffix x)).map B163.Phone.base,(edit x).isSome⟩

theorem spoken (x : Cell) :
    Integration.Nasal.spell (sounds (suffix x)) = suffix x ∧ (edge x).sounds ≠ [] := by
  obtain ⟨p,c,n⟩ := x
  cases p <;> cases c <;> cases n <;> decide +kernel

theorem distinguishes :
    let d : Cell := ⟨.hearer,.dat,.pl⟩
    let b : Cell := ⟨.hearer,.abl,.pl⟩
    B063.sup d.row d.number = B063.sup b.row b.number ∧
    suffix d = "bhyam" ∧ suffix b = "at" := by decide

end Panini.Whole.Personal
