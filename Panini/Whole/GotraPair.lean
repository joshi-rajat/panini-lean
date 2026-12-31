import Panini.Whole.GotraNoun

namespace Panini.Whole.AfterVerb
open Batch Certified SentenceAccent
open B183 (Contour Tone nighata)
open VerbalGroup (Request Pitches)

structure Input where
  verb : Request
  noun : Noun

/-- Fill the right edge for the finite word and for its group. -/
def place (i : Input) : Request :=
  {i.verb with external :=
    {i.verb.external with
     right := word i.noun :: i.verb.external.right,
     analysis := {i.verb.external.analysis with joint := .nextWord}}}

def context (i : Input) := VerbalGroup.input (place i)
def finiteWord (i : Input) := VerbalGroup.head (context i)
def inner (i : Input) := VerbalGroup.inner (context i)
def outside (i : Input) := VerbalGroup.outer (context i)

abbrev History := (Bool × Bool) × Bool
abbrev Output := Pitches × Contour

def Valid (i : Input) :=
  VerbalGroup.Licensed i.verb ∧ VerbalGroup.Valid (VerbalGroup.input i.verb)

def Derives (i : Input) (h : History) (o : Output) :=
  VerbalGroup.Parse (place i) h.1 o.1 ∧ Allows (finiteWord i) i.noun h.2 ∧
    o.2 = Tin.pitch i.noun.pitch h.2

def run (i : Input) :=
  (VerbalGroup.run (place i)).flatMap fun u =>
    (choices (finiteWord i) i.noun).map fun b => ((u.1,b),(u.2,Tin.pitch i.noun.pitch b))

theorem pair (i : Input) (h : History) (o : Output) :
    (h,o) ∈ run i ↔ Derives i h o := by
  obtain ⟨x,y⟩ := h
  obtain ⟨p,q⟩ := o
  rw [run,List.mem_flatMap]
  constructor
  · rintro ⟨⟨a,c⟩,k,v⟩
    obtain ⟨b,l,t⟩ := List.mem_map.mp v
    simp only [Prod.mk.injEq] at t
    obtain ⟨⟨rfl,rfl⟩,rfl,e⟩ := t
    exact ⟨(VerbalGroup.parses ..).mp k,(chosen ..).mp l,e.symm⟩
  · rintro ⟨a,b,c⟩
    exact ⟨(x,p),(VerbalGroup.parses ..).mpr a,List.mem_map.mpr
      ⟨y,(chosen ..).mpr b,by dsimp at c; rw [c]⟩⟩

theorem progress (i : Input) : Valid i ↔ ∃ h o, Derives i h o := by
  have e : Valid i ↔ VerbalGroup.attachedWord.accepts (place i) := Iff.rfl
  rw [e,VerbalGroup.attachedWord.progress]
  constructor
  · rintro ⟨u,v,h⟩
    have k : choices (finiteWord i) i.noun ≠ [] := by
      unfold choices
      split
      · split <;> simp
      · simp
    obtain ⟨b,l⟩ := List.exists_mem_of_ne_nil _ k
    exact ⟨(u,b),(v,_),h,(chosen ..).mp l,rfl⟩
  · rintro ⟨h,o,a,_⟩
    exact ⟨_,_,a⟩

def grammar : Pass Input History Output where
  accepts := Valid
  allows := Derives
  run := run
  checked := pair
  progress := progress

theorem outputs (i : Input) (p : Pitches) (q : Contour) :
    (p,q) ∈ grammar.outputs i ↔
    p ∈ VerbalGroup.attachedWord.outputs (place i) ∧ licensed (finiteWord i) i.noun q := by
  rw [Pass.realizes,Pass.realizes,← spelling,List.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩,v,k,h⟩
    exact ⟨⟨a,v⟩,b,(chosen ..).mpr k,h.symm⟩
  · rintro ⟨⟨a,v⟩,b,k,h⟩
    exact ⟨(a,b),v,(chosen ..).mp k,h.symm⟩

end Panini.Whole.AfterVerb
