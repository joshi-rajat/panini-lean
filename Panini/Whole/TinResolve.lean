import Panini.Whole.TinEvidence

namespace Panini.Whole.Tin
open Batch Certified SentenceAccent
open B183 (Contour Tone Treatment nighata realize)

/-!
# Competing protections of one finite word

One independent mandatory protection suffices to keep the word.
An optional protection can be exercised, or left unused. A restored
lowering removes just the protection defeated at its own site.
These are explicit choices of interpretation. Joint constructions
requiring decisions on several verbs have a separate domain.
-/

def proposes (f : Frame) (p : Contour) :=
  (f.head.kind == .tin) && (f.left.head?.any fun w => w.kind != .tin) &&
  (Headings.imposed 28 f p == some (nighata p))

theorem proposal (f : Frame) (p : Contour) :
    proposes f p = true ↔ Candidate f := by
  let q : Query := ⟨f,p,nighata p⟩
  have k : Low q := by simp [q,Low,nighata]
  have h := (Headings.finite q).symm.trans (exactFinite.iff_spec q)
  rw [DefaultAccent,and_iff_left k] at h
  refine Iff.trans ?_ h
  simp only [q,proposes,Bool.and_eq_true,beq_iff_eq,and_assoc]
  cases f.left <;> simp

def Protected (c : Analysis) (f : Frame) (p : Contour) :=
  ∃ r, Holds c f p r ∧ treatment r ≠ .lower

def Required (c : Analysis) (f : Frame) (p : Contour) :=
  ∃ r, Holds c f p r ∧ treatment r = .retain

def possible (xs : List Cause) := xs.any fun r => treatment r != .lower
def necessary (xs : List Cause) := xs.any fun r => treatment r == .retain

theorem admits (c : Analysis) (f : Frame) (p : Contour) :
    possible (evidence c f) = true ↔ Protected c f p := by
  simp [possible,Protected,List.any_eq_true,listed c f p]

theorem requires (c : Analysis) (f : Frame) (p : Contour) :
    necessary (evidence c f) = true ↔ Required c f p := by
  simp [necessary,Required,List.any_eq_true,listed c f p]

theorem strengthens {xs : List Cause} (h : necessary xs = true) : possible xs = true := by
  obtain ⟨r,k,a⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨r,k,by simp [beq_iff_eq.mp a]⟩

/-- True records retention. False records lowering, even on an
already low word. -/
def Allowed (c : Analysis) (f : Frame) (p : Contour) (keep : Bool) :=
  if keep then ¬ Candidate f ∨ Protected c f p
  else Candidate f ∧ ¬ Required c f p

def choices (base : Bool) (xs : List Cause) : List Bool :=
  if !base || necessary xs then [true] else
  if possible xs then [true,false] else [false]

def resolve (c : Analysis) (f : Frame) (p : Contour) :=
  choices (proposes f p) (evidence c f)

theorem choice (base : Bool) (xs : List Cause) (b : Bool) :
    b ∈ choices base xs ↔
    if b then base ≠ true ∨ possible xs = true else base = true ∧ necessary xs ≠ true := by
  have h := @strengthens xs
  cases b <;> cases base <;> cases e : necessary xs <;> cases d : possible xs <;>
    simp_all [choices]

theorem resolution (c : Analysis) (f : Frame) (p : Contour) (b : Bool) :
    b ∈ resolve c f p ↔ Allowed c f p b := by
  rw [resolve,choice,Allowed]
  simp only [ne_eq,proposal,admits c f p,requires c f p]

theorem total (c : Analysis) (f : Frame) (p : Contour) : resolve c f p ≠ [] := by
  unfold resolve choices
  split
  · simp
  · split <;> simp

def pitch (p : Contour) (b : Bool) := if b then p else nighata p

def Reading (c : Analysis) (q : Query) :=
  (Keeps q ∧ (¬ Candidate q.f ∨ Protected c q.f q.input)) ∨
  (DefaultAccent q ∧ ¬ Required c q.f q.input)

def tones (c : Analysis) (f : Frame) (p : Contour) :=
  (resolve c f p).map (pitch p)

theorem correct (c : Analysis) (q : Query) :
    q.result ∈ tones c q.f q.input ↔ Reading c q := by
  have k : Low q ↔ q.result = nighata q.input := by
    simp [Low,nighata,List.eq_replicate_iff]
  simp only [tones,List.mem_map,resolution,Bool.exists_bool,Allowed,pitch,
    Bool.false_eq_true,if_false,if_true,Reading,DefaultAccent,k,Keeps]
  simp only [eq_comm,and_comm,and_assoc,and_left_comm,or_comm]

end Panini.Whole.Tin
