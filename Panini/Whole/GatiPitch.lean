import Panini.Whole.Renewed

namespace Panini.Whole.VerbalGroup
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

/-!
# Consecutive gatis attached to a single action

The test at a preverb uses the designation of the next pada.
Only at the last one can the finite pitch matter. The relevant
accent may lie in the ending, and is read after prior lowering.
-/

def prefixWord : Word :=
  {key := "",kind := .upasarga,gati := true,link := .direct}

def verbWord : Word := {key := "",kind := .tin,link := .direct}

def testAt (o : Opening) (w : Word) (p : Contour) : Query :=
  ⟨{head := prefixWord,right := [w],opening := o},p,nighata p⟩

def marked (o : Opening) (x y p : Contour) (tail : List Contour) :=
  if tail.isEmpty then beforeHigh ⟨testAt o verbWord p,x,y⟩
  else successive (testAt o prefixWord p)

def Due (o : Opening) (x y : Contour) (tail : List Contour) :=
  o = .internal ∧ (tail ≠ [] ∨ Tone.udatta ∈ x ++ y)

theorem marked_iff (o : Opening) (x y p : Contour) (tail : List Contour) :
    marked o x y p tail = true ↔ Due o x y tail := by
  cases tail with
  | nil =>
    simp only [marked,List.isEmpty_nil,if_true,exactBeforeHigh.iff_spec]
    simp [BeforeHighSpec,NextTo,testAt,verbWord,prefixWord,Low,nighata,Due]
  | cons _ _ =>
    simp only [marked,List.isEmpty_cons,Bool.false_eq_true,if_false,exactSuccessive.iff_spec]
    simp [SuccessiveSpec,NextTo,testAt,prefixWord,Low,nighata,Due]

def cascade (o : Opening) (x y : Contour) : List Contour → List Contour
  | [] => []
  | p :: ps =>
    (if marked o x y p ps then nighata p else p) :: cascade .internal x y ps

def Accent (o : Opening) (x y : Contour) : List Contour → List Contour → Prop
  | [],[] => True
  | p :: ps,q :: qs =>
    (Due o x y ps → Repetition.LowTrack p q) ∧ (¬ Due o x y ps → q = p) ∧
    Accent .internal x y ps qs
  | _,_ => False

theorem follows (o : Opening) (x y : Contour) (ps qs : List Contour) :
    cascade o x y ps = qs ↔ Accent o x y ps qs := by
  induction ps generalizing o qs with
  | nil => cases qs <;> simp [cascade,Accent]
  | cons p ps ih =>
    cases qs with
    | nil => simp [cascade,Accent]
    | cons q qs =>
      rw [cascade,List.cons.injEq,Accent,ih,← Repetition.low_track]
      by_cases k : Due o x y ps
      · simp [k,(marked_iff o x y p ps).mpr k,eq_comm]
      · simp [k,mt (marked_iff o x y p ps).mp k,eq_comm]


theorem interior (ps : List Contour) (p x y : Contour) :
    cascade .internal x y (ps ++ [p]) =
      ps.map nighata ++ [if Tone.udatta ∈ x ++ y then nighata p else p] := by
  induction ps with
  | nil =>
    by_cases k : Tone.udatta ∈ x ++ y
    · have m := (marked_iff .internal x y p []).mpr ⟨rfl,.inr k⟩
      simp [cascade,m,k]
    · have m : marked .internal x y p [] ≠ true := by simp [marked_iff,Due,k]
      simp [cascade,m,k]
  | cons q ps ih =>
    have m := (marked_iff .internal x y q (ps ++ [p])).mpr ⟨rfl,.inl (by simp)⟩
    simp [cascade,m,ih]

theorem opening (o : Opening) (h : o ≠ .internal) (p x y : Contour) (ps : List Contour) :
    cascade o x y (p :: ps) = p :: cascade .internal x y ps := by
  have m : marked o x y p ps ≠ true := by simp [marked_iff,Due,h]
  rw [cascade,if_neg m]

theorem length_cascade (o : Opening) (x y : Contour) (ps : List Contour) :
    (cascade o x y ps).map List.length = ps.map List.length := by
  induction ps generalizing o with
  | nil => rfl
  | cons p ps ih =>
    rw [cascade]
    split <;> simp [ih,nighata]

theorem reset (o : Opening) (x y : Contour) (ps : List Contour) :
    cascade o x y (ps.map nighata) = ps.map nighata := by
  induction ps generalizing o with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,cascade,ih]
    split <;> simp [nighata]

end Panini.Whole.VerbalGroup
