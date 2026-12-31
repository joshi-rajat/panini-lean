import Panini.Whole.EndingDay
import Panini.Whole.Headings
import Panini.Grammar.Phonemes

/-!
# The pitch of the following nominal member

The input gives the incoming contour for each morphological result.
This exposes where an account of pre-sentence accent must be plugged
in. Clause 67 sees one whole nominal target in the same compound.
-/

namespace Panini.Whole.Samasanta
open Batch Certified CompoundsFinal Repetition.Finite
open SentenceAccent (Word Link Opening Interior Low)
open B183 (Contour Tone nighata)
open Grammar.Phonemes (slpToIAST?)

structure Accent where
  incoming : Result → Contour
  link : Link := .direct
  opening : Opening := .internal

/-- Match lexical SLP1 keys before transliteration. An unsegmented
IAST string alone need not identify its consonant sequence. -/
def praiseKeys :=
  ["kAzWa","dAruRa","amAtAputra","ayuta","adButa","anukta","BfSa",
   "Gora","parama","su","ati"]

def first (s : String) : Word :=
  {key := if praiseKeys.contains s then (slpToIAST? s).getD "" else "",
   link := .direct,sense := .praise}

theorem translations : praiseKeys.all (fun s => praise (first s)) = true := by
  decide +kernel

theorem first_iff (s : String) :
    Praise (first s) ↔ s ∈ praiseKeys := by
  constructor
  · intro h
    by_cases e : s ∈ praiseKeys
    · exact e
    · simp [Praise,first,e] at h
  · intro e
    have k := List.all_eq_true.mp translations s e
    simpa [praise,Praise,and_assoc] using k

def left (i : Input) (a : Accent) : Word :=
  {first i.f.left with
    link := a.link
    sense := if i.attitude == .praise then .praise else .other}

def finalMember (r : Result) :=
  match r.items.reverse with
  | .suffix _ :: .member w :: _ | .member w :: _ => w
  | _ => ""

def frame (i : Input) (a : Accent) (r : Result) : SentenceAccent.Frame :=
  {head := {key := (slpToIAST? (finalMember r)).getD "",kind := .sup}
   left := [left i a]
   opening := a.opening
   vedic := i.f.vedic}

def Lower (i : Input) (a : Accent) :=
  a.opening = .internal ∧ a.link = .direct ∧ i.attitude = .praise ∧
    i.f.left ∈ praiseKeys

theorem word_iff (i : Input) (a : Accent) :
    Praise (left i a) ↔ a.link = .direct ∧ i.attitude = .praise ∧
      i.f.left ∈ praiseKeys := by
  rw [← first_iff]
  by_cases h : i.attitude = .praise <;> simp [left,Praise,first,h]

def trigger (i : Input) (a : Accent) (r : Result) :=
  let f := frame i a r
  let p := a.incoming r
  Headings.permitted 67 f && praisedMember ⟨⟨f,p,nighata p⟩,true⟩

theorem trigger_iff (i : Input) (a : Accent) (r : Result) :
    trigger i a r = true ↔ Lower i a := by
  simp only [trigger,Bool.and_eq_true,Headings.requires 67 (by decide) (by decide),
    exactPraisedMember.iff_spec]
  simp [Interior,PraisedMemberSpec,Praised,Low,nighata,frame,word_iff,Lower,and_assoc]

def tune (i : Input) (a : Accent) (r : Result) :=
  if trigger i a r then nighata (a.incoming r) else a.incoming r

def Reading (i : Input) (a : Accent) (r : Result) (q : Contour) :=
  PraisedMemberSpec ⟨⟨frame i a r,a.incoming r,q⟩,true⟩ ∨
    (¬ Lower i a ∧ q = a.incoming r)

theorem tune_iff (i : Input) (a : Accent) (r : Result) (q : Contour) :
    q = tune i a r ↔ Reading i a r q := by
  have e : PraisedMemberSpec ⟨⟨frame i a r,a.incoming r,q⟩,true⟩ ↔
      Lower i a ∧ q = nighata (a.incoming r) := by
    simp [PraisedMemberSpec,Praised,frame,word_iff,Lower,Low,nighata,
      List.eq_replicate_iff,and_assoc]
  rw [Reading,e,tune]
  by_cases h : Lower i a <;> simp [← trigger_iff i a r] at h ⊢ <;> simp [h]

end Panini.Whole.Samasanta
