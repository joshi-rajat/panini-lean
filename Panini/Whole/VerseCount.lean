import Panini.Whole.VerseContact

/-!
# Count the syllables in the realized line, before and after copying

The context strings are previously scanned SLP1. No changes at
their outer interfaces are postulated. The merger flag for 8.1.6
is computed from the repeated particle and the recitation mode.
-/

namespace Panini.Whole.Verse
open Batch Certified Repetition
open B132 (nuclei)
open B183 (Contour Tone nighata)

def syllables (s : List String) := nuclei (String.join s)

theorem total (a b : String) : nuclei (a ++ b) = nuclei a + nuclei b := by
  simp [nuclei,String.data_append,List.filter_append]

theorem plus (a b : List String) :
    syllables (a ++ b) = syllables a + syllables b := by
  have h (s : String) (xs : List String) :
      xs.foldl (· ++ ·) s = s ++ String.join xs := by
    induction xs generalizing s with
    | nil => simp [String.join]
    | cons x xs ih =>
      change xs.foldl (· ++ ·) (s ++ x) = s ++ xs.foldl (· ++ ·) ("" ++ x)
      rw [ih (s ++ x),ih ("" ++ x)]
      simp [String.append_assoc]
  unfold syllables
  rw [show String.join (a ++ b) = String.join a ++ String.join b from
    List.foldl_append.trans (h _ _),total]

def twice (p : Particle) (connected : Bool) :=
  if connected then [joined p] else [key p,key p]

def added (p : Particle) (connected : Bool) :=
  if p == .upa && !connected then 2 else 1

theorem counted (p : Particle) (connected : Bool) :
    syllables (twice p connected) = nuclei (key p) + added p connected := by
  cases p <;> cases connected <;> decide

structure Site where
  particle : Particle
  pitch : Contour
  connected : Bool

def slot (s : Site) : Form := {key := key s.particle,tones := s.pitch}

def original (s : Site) := [key s.particle]
def expanded (s : Site) := twice s.particle s.connected
def gain (s : Site) := added s.particle s.connected

def WellFormed (s : Site) := s.pitch.length = nuclei (key s.particle)

def before (l r : List String) (s : Site) :=
  syllables (l ++ original s ++ r)

def after (l r : List String) (s : Site) :=
  syllables (l ++ expanded s ++ r)

theorem difference (l r : List String) (s : Site) :
    after l r s = before l r s + gain s := by
  have e : syllables (original s) = nuclei (key s.particle) := by
    simp [syllables,original,String.join]
  simp only [after,before,plus,expanded,counted,e,gain]
  omega

structure Line where
  left : List String
  focus : Site
  right : List String
  metre : Metre
  target : Nat

def recite (x : Line) : Context :=
  {form := slot x.focus
   metre := x.metre
   before := before x.left x.right x.focus
   merged := x.focus.connected && x.focus.particle == .upa
   capacity := x.target}

def Fits (x : Line) := x.metre = .rc ∧ after x.left x.right x.focus = x.target

theorem membership (p : Particle) :
    key p = "pra" ∨ key p = "sam" ∨ key p = "upa" ∨ key p = "ud" := by
  cases p <;> simp [key]

theorem adds (x : Line) : Repetition.gain (recite x) = gain x.focus := by
  obtain ⟨_,⟨p,_,b⟩,_,_,_⟩ := x
  cases p <;> cases b <;> rfl

theorem fill (x : Line) (r : Result) :
    offer metreTest onceDoubled ⟨recite x,r⟩ = true ↔
      Fits x ∧ Repeated r (slot x.focus) := by
  rw [exactFill.iff_spec,FillSpec]
  have m := membership x.focus.particle
  have k := metre_iff (recite x)
  rw [adds] at k
  rw [Fits,difference]
  exact ⟨fun ⟨a,_,b,c,d⟩ => ⟨⟨a,k.mpr ⟨b,c⟩⟩,d⟩,
    fun ⟨⟨a,g⟩,d⟩ => ⟨a,m,(k.mp g).1,(k.mp g).2,d⟩⟩

end Panini.Whole.Verse
