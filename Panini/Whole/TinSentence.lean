import Panini.Whole.TinResolve
import Panini.Whole.Pass

namespace Panini.Whole.Tin
open Batch Certified SentenceAccent
open B183 (Contour Tone Treatment nighata realize)

/-!
The independent account keeps the raw history of earlier vocatives.
The procedure uses the unique effective context for a finite target.
Pitches, discourse links and series membership remain explicit inputs.
-/

structure Context where
  prior : List Calls.Prior := []
  right : List Word := []
  opening : Opening := .internal
  vedic : Bool := false
  omitted : List Word := []
  earlierVerbs : List Nat := []
  laterVerbs : List Nat := []
  analysis : Analysis := {}

structure Input where
  word : Word
  contour : Contour
  context : Context

def description (i : Input) : Repetition.Finite.Description := ⟨i.word,0,[]⟩

def frame (i : Input) (ws : List Word) : Frame :=
  {head := i.word,left := ws,right := i.context.right,opening := i.context.opening,
   vedic := i.context.vedic,omitted := i.context.omitted,earlierVerbs := i.context.earlierVerbs,
   laterVerbs := i.context.laterVerbs}

def actual (i : Input) := frame i (Calls.bare i.context.prior)

def Valid (i : Input) := i.word.kind = .tin ∧ i.word.vocative = false

def Derives (i : Input) (b : Bool) (u : Contour) :=
  Valid i ∧ u = pitch i.contour b ∧
  ∃ vs, Calls.Valid (description i) [] i.context.prior vs ∧
    Allowed i.context.analysis (frame i (Calls.effective i.context.prior vs)) i.contour b

def generate (i : Input) :=
  if i.word.kind == .tin && !i.word.vocative then
    (resolve i.context.analysis (actual i) i.contour).map (fun b => (b,pitch i.contour b))
  else []

theorem visibility {i : Input} (h : Valid i) (b : Bool) :
    (∃ vs, Calls.Valid (description i) [] i.context.prior vs ∧
      Allowed i.context.analysis (frame i (Calls.effective i.context.prior vs)) i.contour b) ↔
    Allowed i.context.analysis (actual i) i.contour b := by
  have e := Headings.ordinary (description i) h.2 i.context.prior
  constructor
  · rintro ⟨vs,a,k⟩
    rw [(e _).mp ⟨vs,a,rfl⟩] at k
    exact k
  · intro k
    obtain ⟨vs,hv,r⟩ := (e _).mpr rfl
    exact ⟨vs,hv,by rw [r]; exact k⟩

theorem certified (i : Input) (b : Bool) (u : Contour) :
    (b,u) ∈ generate i ↔ Derives i b u := by
  have e : (i.word.kind == .tin && !i.word.vocative) = true ↔ Valid i := by simp [Valid]
  unfold generate
  by_cases h : Valid i
  · rw [if_pos (e.mpr h),Derives,visibility h]
    cases b <;> simp [h,resolution,eq_comm,and_comm]
  · rw [if_neg (mt e.mp h)]
    simp [Derives,h]

theorem progress (i : Input) : Valid i ↔ ∃ b u, Derives i b u := by
  constructor
  · intro h
    obtain ⟨b,k⟩ := List.exists_mem_of_ne_nil _ (total i.context.analysis (actual i) i.contour)
    exact ⟨b,_,h,rfl,(visibility h b).mpr ((resolution ..).mp k)⟩
  · rintro ⟨_,_,h,_⟩
    exact h

def sentence : Pass Input Bool Contour where
  accepts := Valid
  allows := Derives
  run := generate
  checked := certified
  progress := progress

theorem outputs (i : Input) (a : Valid i) :
    sentence.outputs i = tones i.context.analysis (actual i) i.contour := by
  simp [Pass.outputs,sentence,generate,a.1,a.2,tones,Function.comp_def]

theorem surface (i : Input) (a : Valid i) (u : Contour) :
    u ∈ sentence.outputs i ↔ Reading i.context.analysis ⟨actual i,i.contour,u⟩ := by
  rw [outputs i a]
  exact correct _ ⟨actual i,i.contour,u⟩

end Panini.Whole.Tin
