import Panini.Whole.PersonalEnding

/-!
# The two edit sites of a personal pronoun

For this grid the actual number of referents is the ending number.
The following word is absent. The register only selects the special
nominative dual. Neither operation consumes the output of the other.
-/

namespace Panini.Whole.Personal
open Batch Certified
open B063 (Case Count)
open B169 (Person Register Letters)
open Declension.Personal (Op Change Region replacement)
open PronounChanges

def speaker (r : Register) (x : Cell) : Personal :=
  ⟨some x.person,[],x.number,r⟩

def ask (r : Register) (x : Cell) (ys : Letters) : PersonalQuery :=
  ⟨[],speaker r x,edge x,ys⟩

inductive Back where
  | consonant | object | pair | glide | delete
  deriving DecidableEq

def Back.letters : Back → Letters
  | .delete => []
  | .glide => ['y']
  | _ => ['ā']

def checkBack (q : PersonalQuery) : Back → Bool
  | .consonant => finalA q
  | .object => accusative q
  | .pair => dualA q
  | .glide => finalY q
  | .delete => residue q

def BackSpec (q : PersonalQuery) : Back → Prop
  | .consonant => finalASpec q
  | .object => accusativeSpec q
  | .pair => dualASpec q
  | .glide => finalYSpec q
  | .delete => residueSpec q

theorem back_iff (q : PersonalQuery) (op : Back) :
    checkBack q op = true ↔ BackSpec q op := by
  cases op
  · exact exactFinalA.iff_spec q
  · exact exactAccusative.iff_spec q
  · exact exactDualA.iff_spec q
  · exact exactFinalY.iff_spec q
  · exact exactResidue.iff_spec q

def back (r : Register) (x : Cell) : Back :=
  if x.row = .acc then .object
  else if x.row = .nom ∧ x.number = .du ∧ r = .ordinary then .pair
  else if (edge x).substituted then .delete
  else if PronounChanges.vowel (edge x) then .glide else .consonant

def after (x : Cell) (op : Back) :=
  beginning x.person ++ ['a'] ++ op.letters

def backs : List Back := [.consonant,.object,.pair,.glide,.delete]

def success (r : Register) (x : Cell) (op : Back) :=
  checkBack (ask r x (after x op)) op

theorem just_one (r : Register) (x : Cell) :
    backs.filter (success r x) = [back r x] := by
  obtain ⟨p,c,n⟩ := x
  cases p <;> cases c <;> cases n <;> cases r <;> decide +kernel

theorem last_letter (r : Register) (x : Cell) (op : Back) :
    BackSpec (ask r x (after x op)) op ↔ op = back r x := by
  have e : op ∈ backs := by cases op <;> decide
  have z : op ∈ backs.filter (success r x) ↔ op ∈ backs ∧ success r x op = true :=
    List.mem_filter
  rw [just_one,List.mem_singleton,and_iff_right e] at z
  rw [← back_iff]
  exact z.symm


theorem last_result (r : Register) (x : Cell) (op : Back) (ys : Letters) :
    BackSpec (ask r x ys) op ↔ op = back r x ∧ ys = after x op := by
  constructor
  · intro h
    have t : Tail (ask r x ys) op.letters := by
      cases op with
      | consonant => exact h.2.2
      | object => exact h.2
      | pair => exact h.2
      | glide => exact h.2.2
      | delete => exact h.2.2.2.2
    have k : ys = after x op := by
      obtain ⟨p,g,u⟩ := t
      have j : x.person = p := Option.some.inj g
      subst p
      simpa [Result,ask,speaker,after] using u
    subst ys
    exact ⟨(last_letter ..).mp h,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact (last_letter ..).mpr rfl

theorem onsets (r : Register) (x : Cell) :
    (back r x = .consonant ↔ (edit x).isSome = false ∧
        (x.row = .instr ∧ x.number ≠ .sg ∨ x.row = .dat ∨ x.row = .abl ∨
          x.row = .loc ∧ x.number = .pl)) ∧
    (back r x = .glide ↔ x.row = .instr ∧ x.number = .sg ∨
        x.row = .gen ∧ x.number = .du ∨ x.row = .loc ∧ x.number ≠ .pl) := by
  obtain ⟨p,c,n⟩ := x
  cases p <;> cases c <;> cases n <;> cases r <;> decide +kernel

end Panini.Whole.Personal
