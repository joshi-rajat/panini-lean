import Panini.Whole.TinSentence

namespace Panini.Whole.CausalHi
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

/-!
# Correlated hi and independent protection

Check the frame of every member with its own visibility analysis.
A verb already obliged to retain its pitch cannot be chosen for
lowering. When the word is already low, its two decisions agree,
so the canonical representation always records retention.
-/

structure Site where
  verb : Tin.Input
  side : Side
  index : Nat

def row (x : Site) (p : Contour) : Correlate :=
  ⟨⟨Tin.actual x.verb,x.verb.contour,p⟩,x.side,x.index⟩

def keep (x : Site) := row x x.verb.contour

def ready (x : Site) :=
  x.verb.word.kind == .tin && !x.verb.word.vocative &&
  Tin.proposes (Tin.actual x.verb) x.verb.contour

def Prepared (x : Site) :=
  Tin.Valid x.verb ∧
  ∃ vs, Calls.Valid (Tin.description x.verb) [] x.verb.context.prior vs ∧
    Candidate (Tin.frame x.verb (Calls.effective x.verb.context.prior vs))

theorem prepared (x : Site) : ready x = true ↔ Prepared x := by
  simp only [ready,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',Tin.proposal,Prepared]
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨vs,c,e⟩ := (Headings.ordinary (Tin.description x.verb) h.2
      x.verb.context.prior _).mpr rfl
    exact ⟨h,vs,c,by rw [e]; exact k⟩
  · rintro ⟨h,vs,c,k⟩
    have d := (Headings.ordinary (Tin.description x.verb) h.2 x.verb.context.prior _).mp
      ⟨vs,c,rfl⟩
    rw [d] at k
    exact ⟨h,k⟩

def check (w : Word) (xs : List Site) :=
  xs.all ready && correlated ⟨w,xs.map keep⟩

def Eligible (w : Word) (xs : List Site) :=
  (∀ x ∈ xs, Prepared x) ∧ CorrelatedSpec ⟨w,xs.map keep⟩

theorem eligible (w : Word) (xs : List Site) : check w xs = true ↔ Eligible w xs := by
  simp only [check,Eligible,Bool.and_eq_true,List.all_eq_true,prepared,exactCorrelated.iff_spec]

def free (x : Site) :=
  let p := x.verb.contour
  p != nighata p && (Tin.generate x.verb).contains (false,nighata p)

def permits (x : Site) (p : Contour) :=
  p = x.verb.contour ∨ Tin.Derives x.verb false p

theorem lowered (x : Site) (p : Contour) :
    Tin.Derives x.verb false p ↔ p = nighata x.verb.contour ∧
    Tin.Derives x.verb false (nighata x.verb.contour) := by
  constructor
  · intro h
    have k : p = nighata x.verb.contour := h.2.1
    exact ⟨k,k ▸ h⟩
  · rintro ⟨rfl,h⟩
    exact h

theorem freedom (x : Site) :
    free x = true ↔ x.verb.contour ≠ nighata x.verb.contour ∧
    Tin.Derives x.verb false (nighata x.verb.contour) := by
  simp [free,List.contains_iff_mem,Tin.certified]


theorem status {x : Site} (a : Prepared x) :
    free x = true ↔ x.verb.contour ≠ nighata x.verb.contour ∧
    ¬ Tin.Required x.verb.context.analysis (Tin.actual x.verb) x.verb.contour := by
  have h : Candidate (Tin.actual x.verb) := by
    have j := (prepared x).mpr a
    exact (Tin.proposal ..).mp (Bool.and_eq_true _ _ |>.mp j).2
  rw [freedom,Tin.Derives,and_iff_right a.1,Tin.visibility a.1]
  simp [Tin.pitch,Tin.Allowed,h]

def emit (x : Site) (b : Bool) := Tin.pitch x.verb.contour b

theorem outcome (x : Site) (p : Contour) :
    permits x p ↔ ∃ b, (b = false → free x = true) ∧ emit x b = p := by
  rw [permits,lowered]
  constructor
  · rintro (h|⟨h,d⟩)
    · exact ⟨true,by simp,h.symm⟩
    · by_cases m : x.verb.contour = nighata x.verb.contour
      · exact ⟨true,by simp,m.trans h.symm⟩
      · exact ⟨false,fun _ => (freedom x).mpr ⟨m,d⟩,h.symm⟩
  · rintro ⟨b,h,rfl⟩
    cases b
    · exact .inr ⟨rfl,((freedom x).mp (h rfl)).2⟩
    · exact .inl rfl

theorem decides (x : Site) (b : Bool) (h : b = false → free x = true) :
    emit x b = x.verb.contour ↔ b = true := by
  cases b
  · exact iff_of_false (Ne.symm ((freedom x).mp (h rfl)).1) (by decide)
  · exact iff_of_true rfl rfl

end Panini.Whole.CausalHi
