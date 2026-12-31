import Panini.Whole.AddressShape

/-!
# Predict and distinguish contours without listing histories

The target word may stand for any restored address in the test.
This replacement is valid only for the two specified accent rules.
-/

namespace Panini.Whole.Calls
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour nighata)

def Yields (s : Scene) (t : Description) (p : Contour) :=
  ∃ vs, Valid t [] s.left vs ∧ Intonation s vs p

theorem answer (w : Word) (ws : List Word) :
    Answer (w :: ws) ↔ ∃ a rest, ws = a :: rest ∧ a.key = "ām" ∧ a.kind = .nipata := by
  simp only [Answer,List.cons.injEq]
  exact ⟨fun ⟨_,b,r,⟨_,e⟩,j⟩ => ⟨b,r,e,j⟩,fun ⟨b,r,e,j⟩ => ⟨w,b,r,⟨rfl,e⟩,j⟩⟩

theorem replace (s : Scene) (w u : Word) (ws : List Word) :
    Falls s (w :: ws) ↔ Falls s (u :: ws) := by
  simp [Falls,answer]

def change (s : Scene) (t : Description) (b : Bool) :=
  let ws := bare s.left
  lower s t (if b then t.word :: ws else ws)

theorem substitution (s : Scene) (t : Description) (a : t.word.vocative = true) (w : Word) :
    lower s t (w :: bare s.left) = change s t true := by
  apply Bool.eq_iff_iff.mpr
  change _ ↔ lower s t (t.word :: bare s.left) = true
  rw [lower_iff s t _ a,lower_iff s t _ a,replace s w t.word]

def mask (s : Scene) (t : Description) (b : Bool) : Bool :=
  if b then (possibilities t s.left).2 else (possibilities t s.left).1

def predict (s : Scene) (t : Description) :=
  ([false,true].filter (mask s t)).map fun b => pitch s (change s t b)

theorem prediction (s : Scene) (t : Description) (p : Contour)
    (a : t.word.vocative = true) :
    p ∈ predict s t ↔ Yields s t p := by
  rw [predict,List.mem_map]
  constructor
  · rintro ⟨b,g,rfl⟩
    have h := (List.mem_filter.mp g).2
    cases b
    · obtain ⟨vs,k,u⟩ := (attain t s.left).1 h
      refine ⟨vs,(exhaustive t [] _ _).mp k,(line_iff _ _ _ _ a).mp ?_⟩
      rw [line,u]
      rfl
    · obtain ⟨w,vs,k,u⟩ := (attain t s.left).2 h
      refine ⟨vs,(exhaustive t [] _ _).mp k,(line_iff _ _ _ _ a).mp ?_⟩
      rw [line,u,substitution s t a]
  · rintro ⟨vs,g,u⟩
    have j : Visible t true s.left (effective s.left vs) :=
      ⟨vs,(exhaustive ..).mpr g,rfl⟩
    rw [(line_iff _ _ _ _ a).mpr u,line]
    rcases shapes j with ⟨k,f⟩|⟨k,w,f,_⟩
    · exact ⟨false,List.mem_filter.mpr ⟨by simp,k⟩,by rw [f]; rfl⟩
    · exact ⟨true,List.mem_filter.mpr ⟨by simp,k⟩,by rw [f,substitution s t a]⟩

def quick (s : Scene) : List Sound :=
  (Address.run s.noun).flatMap fun (h,w) =>
    (predict s (focus s h w)).map fun p => (w,p)

-- connects: Panini.Whole.AddressSentence | Panini.Whole.AddressShape | quick_iff | Recover the full set of spellings with sentence accent using only two shapes of left context.
theorem quick_iff (s : Scene) (w : String) (p : Contour) :
    (w,p) ∈ quick s ↔ (w,p) ∈ grammar.outputs s := by
  rw [Pass.realizes]
  simp only [quick,List.mem_flatMap,Prod.exists,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨h,u,k,_,j,rfl,rfl⟩
    rw [identity (s := s) k,prediction _ _ _ rfl] at j
    obtain ⟨vs,v,e⟩ := j
    exact ⟨h,vs,(Address.complete ..).mp k,v,e⟩
  · rintro ⟨h,vs,k,v,e⟩
    have a := (Address.complete ..).mpr k
    exact ⟨h,w,a,p,by rw [identity (s := s) a,prediction _ _ _ rfl]; exact ⟨vs,v,e⟩,rfl,rfl⟩

end Panini.Whole.Calls
