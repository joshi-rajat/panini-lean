import Panini.Whole.KharWinner

/-!
# Carry the selected dental s into 8.4.40–41

The left word contributes s immediately before the right onset.
The vetoes at this specific site are checked in the two local
instructions. We are not testing a following dental after a stop.
-/

namespace Panini.Whole.Khar
open Batch Certified
open B126 (Phone)

def query (y : Phone) (z : Sound) : Consonants.Contact :=
  ⟨.s,y.radical,false,.pada .other,false,z⟩

def pal (y : Phone) := Consonants.runPal (query y .«ś»)
def retro (y : Phone) := Consonants.runRetro (query y .«ṣ»)

def Pal (y : Phone) := y.radical ∈ [Sound.«ś»,.c,.ch,.j,.jh,.«ñ»]
def Retro (y : Phone) := y.radical ∈ [Sound.«ṣ»,.«ṭ»,.«ṭh»,.«ḍ»,.«ḍh»,.«ṇ»]

theorem proposals (y : Phone) : (pal y = true ↔ Pal y) ∧ (retro y = true ↔ Retro y) := by
  rw [pal,retro,Consonants.exactPalatal.iff_spec,Consonants.exactRetroflex.iff_spec]
  simp [Consonants.palSpec,Consonants.retroSpec,Consonants.veto42,Consonants.veto43,
    Consonants.veto44,query,Pal,Retro,Consonants.matchesRow,List.zip]

theorem exclusive (y : Phone) : ¬(Pal y ∧ Retro y) := by
  unfold Pal Retro
  cases y.radical <;> decide

def realize (y : Phone) : Mark → Char
  | .dental => if pal y then 'ś' else if retro y then 'ṣ' else 's'
  | .keep => 'ḥ'
  | .back => 'ẖ'
  | .lip => 'ḫ'

def Realized (y : Phone) (z : Char) : Mark → Prop
  | .dental => (Pal y ∧ z = 'ś') ∨ (Retro y ∧ z = 'ṣ') ∨ (¬Pal y ∧ ¬Retro y ∧ z = 's')
  | .keep => z = 'ḥ'
  | .back => z = 'ẖ'
  | .lip => z = 'ḫ'

theorem letter_iff (y : Phone) (m : Mark) (z : Char) :
    z = realize y m ↔ Realized y z m := by
  cases m with
  | dental =>
    obtain ⟨p,r⟩ := proposals y
    unfold realize Realized
    by_cases h : Pal y
    · have u : ¬Retro y := fun q => exclusive y ⟨h,q⟩
      simp [p,r,h,u]
    · by_cases j : Retro y <;> simp [p,r,h,j]
  | _ => rfl

theorem recover (y : Phone) (m n : Mark) :
    realize y m = realize y n ↔ m = n := by
  cases m <;> cases n <;> simp only [realize] <;>
    cases pal y <;> cases retro y <;> decide

end Panini.Whole.Khar
