import Panini.Whole.TinSentence

namespace Panini.Whole.VerbalGroup
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

/-!
# Renewed lowering of the entire verbal group

The earlier sentence treatment has already affected the verb. The
left context now ends just outside its attached preverbs. Rule 68
requires a preceding word and rule 69 may apply in initial position.
-/

structure Blame where
  focus : Focus := .other
  plural : Bool := false

def tracks (ps : List Contour) (v : Contour) := ps ++ [v]

def probe (f : Frame) (ps : List Contour) (v : Contour) : Group :=
  ⟨f,ps,v,(tracks ps v).map nighata⟩

def admire (f : Frame) (ps : List Contour) (v : Contour) :=
  Headings.permitted 68 f && praisedVerb (probe f ps v)

def objectTo (b : Blame) (f : Frame) (ps : List Contour) (v : Contour) :=
  Headings.permitted 69 f && censure ⟨probe f ps v,b.focus,b.plural⟩

def Admired (f : Frame) :=
  f.head.kind = .tin ∧ f.opening = .internal ∧ Praised f

def Blamed (b : Blame) (f : Frame) :=
  f.head.kind = .tin ∧ f.opening = .internal ∧ b.focus = .act ∧
  ∃ w ws, f.right = w :: ws ∧ Critic w

theorem praises (f : Frame) (ps : List Contour) (v : Contour) :
    admire f ps v = true ↔ Admired f := by
  rw [admire,Bool.and_eq_true,Headings.requires 68 (by decide) (by decide),
    exactPraisedVerb.iff_spec,PraisedVerbSpec,← map_iff]
  change Interior f ∧ (f.head.kind = .tin ∧ f.opening = .internal) ∧ Praised f ∧
    (tracks ps v).map nighata = (tracks ps v).map nighata ↔ _
  constructor
  · rintro ⟨_,⟨h,e⟩,a,_⟩
    exact ⟨h,e,a⟩
  · rintro ⟨h,e,w,ws,k,a⟩
    exact ⟨⟨e,w,ws,k⟩,⟨h,e⟩,⟨w,ws,k,a⟩,rfl⟩

theorem criticizes (b : Blame) (f : Frame) (ps : List Contour) (v : Contour) :
    objectTo b f ps v = true ↔ Blamed b f := by
  rw [objectTo,Bool.and_eq_true,Headings.released 69 (by decide) (by decide),
    exactCensure.iff_spec,CensureSpec,← map_iff]
  simp [probe,entering,tracks,FiniteGroup,Blamed,and_assoc,and_comm,and_left_comm]

/-- One flag per group. Censure directed at a plural action offers
retention of the incoming pitches, unless praise already forces
the whole group low. -/
def renew (b : Blame) (f : Frame) (ps : List Contour) (v : Contour) :=
  if admire f ps v then [false]
  else if objectTo b f ps v then (if b.plural then [false,true] else [false])
  else [true]

def Authorized (b : Blame) (f : Frame) (k : Bool) :=
  if k then ¬ Admired f ∧ (Blamed b f → b.plural = true)
  else Admired f ∨ Blamed b f

theorem renewed (b : Blame) (f : Frame) (ps : List Contour) (v : Contour) (k : Bool) :
    k ∈ renew b f ps v ↔ Authorized b f k := by
  unfold renew Authorized
  rw [← praises f ps v,← criticizes b f ps v]
  cases p : admire f ps v <;> cases e : objectTo b f ps v <;> cases k <;>
    cases h : b.plural <;> simp [p,e,h]


structure Pitches where
  attached : List Contour
  stem : Contour
  ending : Contour
  deriving DecidableEq, Repr

def Pitches.verb (s : Pitches) := s.stem ++ s.ending
def Pitches.all (s : Pitches) := tracks s.attached s.verb

def adjust (s : Pitches) (k : Bool) : Pitches :=
  ⟨s.attached.map (fun p => Tin.pitch p k),Tin.pitch s.stem k,Tin.pitch s.ending k⟩

theorem pitch_append (p q : Contour) (k : Bool) :
    Tin.pitch (p ++ q) k = Tin.pitch p k ++ Tin.pitch q k := by
  cases k
  · symm
    simp [Tin.pitch,nighata,List.eq_replicate_iff,List.mem_replicate]
  · rfl

theorem adjustment (s : Pitches) (k : Bool) :
    (adjust s k).all = if k then s.all else s.all.map nighata := by
  simp only [Pitches.all,tracks,Pitches.verb,adjust,← pitch_append]
  cases k <;> simp [Tin.pitch]

def GroupReading (b : Blame) (f : Frame) (s : Pitches) (k : Bool)
    (os : List Contour) :=
  Authorized b f k ∧ if k then os = s.all else Deaccented s.all os

theorem exact_group (b : Blame) (f : Frame) (s : Pitches) (k : Bool) (os : List Contour) :
    k ∈ renew b f s.attached s.verb ∧ (adjust s k).all = os ↔
    GroupReading b f s k os := by
  rw [renewed,GroupReading,adjustment]
  cases k <;> simp [← map_iff,eq_comm]

theorem live (b : Blame) (f : Frame) (s : Pitches) :
    renew b f s.attached s.verb ≠ [] := by
  unfold renew
  split
  · simp
  · split
    · split <;> simp
    · simp

end Panini.Whole.VerbalGroup
