import Panini.Whole.BhujCopy
import Panini.Certified.Consonants
import Panini.Certified.Sibilants

/-!
# Nasal contacts in the joined reading

The two readings of the first nasal are shared by both roots.
A second nasal just before vrajati has the additional possibility
v̐ instead of ṃ (the nasalized v is followed by the ordinary v).
Use a combining candrabindu to print that segment.
-/

namespace Panini.Whole.Bhuj
open Batch Certified
open B200 (Segment)

inductive Next where
  | food | water | verb
  deriving DecidableEq, Repr

def onset : Act → Next
  | .eat => .food
  | .drink => .water

def Next.sound : Next → Sound
  | .food => .bh
  | .water => .p
  | .verb => .v

def readHead (w : String) : Option Next :=
  match w.toList with
  | 'b' :: 'h' :: _ => some .food
  | 'p' :: _ => some .water
  | 'v' :: _ => some .verb
  | _ => none

theorem begins (a : Act) (s : Suffix) :
    readHead (text a s) = some (onset a) := by cases a <;> cases s <;> rfl

def firstM (e : Next) := Sibilants.propose (Sibilants.lit .m) (Sibilants.lit e.sound) .anusvara
def site (e : Next) (z : Segment) : Consonants.NasalSite :=
  ⟨.anusvara,e.sound,true,true,z⟩

def Nasal (e : Next) (z : Segment) :=
  Sibilants.FinalMSpec (firstM e) ∧ Consonants.nasalSpec (site e z) ∧
  Consonants.wordNasalSpec (site e z)

def segment (e : Next) (takePartner : Bool) : Segment :=
  if takePartner then
    if e = .verb then .nasalGlide .v else .bare .m
  else .anusvara

def tryM (e : Next) (z : Segment) :=
  Sibilants.finalM (firstM e) && Consonants.nasalRun (site e z) &&
  Consonants.wordNasal (site e z)

theorem nasal_test (e : Next) (z : Segment) :
    tryM e z = true ↔ Nasal e z := by
  rw [tryM,Nasal,Bool.and_eq_true,Bool.and_eq_true,Sibilants.exactFinalM.iff_spec,
    Consonants.exactAnusvara.iff_spec,Consonants.exactFinalAnusvara.iff_spec,and_assoc]

theorem nasal (e : Next) (z : Segment) : Nasal e z ↔ ∃ b, z = segment e b := by
  rw [← nasal_test]
  have t : Sibilants.finalM (firstM e) = true := by cases e <;> rfl
  have l : Consonants.nasalPaths (site e z) = [segment e false,segment e true] := by
    cases e <;> rfl
  simp [tryM,t,Consonants.wordNasal,Consonants.nasalRun,l,Bool.exists_bool,
    show (site e z).atEnd = true from rfl,show (site e z).result = z from rfl]

def printer (e : Next) (useAlt : Bool) :=
  match segment e useAlt with
  | .bare .m => "m"
  | .nasalGlide .v => "v̐"
  | _ => "ṃ"

def finish (w : String) (e : Next) (useAlt : Bool) :=
  String.mk w.toList.dropLast ++ printer e useAlt

def window (e : Next) (out : List Sandhi.Letter) : Sandhi.Window :=
  ⟨Sandhi.aa,Sandhi.basic e.sound,true,out⟩

def Quiet (e : Next) :=
  ∀ z, ¬Sandhi.Guna (window e z) ∧ ¬Sandhi.Elevated (window e z) ∧
    ¬Sandhi.Homogeneous (window e z)

theorem quiet (e : Next) : Quiet e := by
  intro z
  rw [← Sandhi.exactGuna.iff_spec,← Sandhi.exactVrddhi.iff_spec,
    ← Sandhi.exactHomogeneous.iff_spec]
  cases e <;> exact ⟨Bool.false_ne_true,Bool.false_ne_true,Bool.false_ne_true⟩

theorem edgeForm (a : Act) :
    (text a .namul).toList.getLast? = some 'm' ∧
    (text a .ktva).toList.getLast? = some 'ā' := by cases a <;> exact ⟨rfl,rfl⟩

end Panini.Whole.Bhuj
