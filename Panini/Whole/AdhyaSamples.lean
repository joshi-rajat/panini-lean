import Panini.Whole.AdhyaCount

/-!
# Attaining the bound and reproducing the cited accusative

The first target can be compared within a pair while the second is
set apart from a group. Both select tarap. The wider sample also
supplies separate unmarked comparisons and explicit bare readings.
-/

namespace Panini.Whole.Adhya
open Batch
open Nitya (Level Scale)
open B018 (Pada)

def both : Naya.Record := ⟨false,false,false,true⟩
def plain : Naya.Record := ⟨false,false,false,false⟩

def dataSet : List (Nat × Option Scale) :=
  [(5,none),(6,none),(5,some ⟨4,0,.pair⟩),(6,some ⟨3,2,.separated⟩),
   (5,some ⟨4,1,.unmarked⟩),(6,some ⟨3,0,.unmarked⟩)]

def sample (q : Quality) (b : Naya.Pre) (l : Level) : Input :=
  let k : Vipsa.Key := ⟨8,.action,b.text ++ " " ++ Naya.lead.entry⟩
  {scene := ⟨[5,6],[(k,5),(k,6)]⟩,quality := q,
   lexicon := ⟨[],[(1,11),(2,12)]⟩,readings := dataSet,command := Naya.sample b both,
   tones := List.replicate (count q l) .anudatta}

theorem sample_ok (q : Quality) (b : Naya.Pre) (l : Level) :
    Qualified (sample q b l) l := by
  rw [← options_iff false]
  cases q <;> cases b <;> cases l <;> decide

theorem reaches (a : Bool) (c : Code) (h : Legal c) :
    c.write ∈ (grammar a).outputs (sample c.q c.b c.l) := by
  rw [outputs]
  have j : Naya.Permits (Naya.sample c.b both) c.p := by
    rw [← Naya.voices]
    change c.p ∈ [Pada.parasmai,.atmane]
    cases c.p <;> simp
  exact ⟨c.l,c.p,c.v,⟨sample_ok ..,Naya.sample_ok ..,j,h⟩,rfl⟩

def eight := sample .delicate .pra .more

def cited : Input :=
  {sample .wealthy .aa .more with
    command := Naya.sample .aa plain,readings := dataSet.take 4}

theorem sharp (a : Bool) : ((grammar a).outputs eight).length = 8 := by
  rw [language _ _ (Naya.sample_ok ..),product]
  cases a <;> decide

theorem example_text (a : Bool) :
    (grammar a).outputs cited = ["āḍhyataramāḍhyataramānaya"] := by
  rw [language _ _ (Naya.sample_ok ..)]
  cases a <;> decide

end Panini.Whole.Adhya
