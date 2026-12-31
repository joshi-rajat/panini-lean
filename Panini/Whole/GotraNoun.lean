import Panini.Whole.AccentSpan

namespace Panini.Whole.AfterVerb
open Batch Certified SentenceAccent
open B183 (Contour Tone nighata)

/-!
# A noun immediately after a verb

The noun after a finite verb in 8.1.27 and the following word
tested at 57 and 69 share one lexical key and sense. The pitch
changes act on distinct targets. A pāda boundary can separate them.
-/

structure Noun where
  key : String
  sense : Sense
  pitch : Contour
  link : Link := .direct
  opening : Opening := .internal

def word (n : Noun) : Word :=
  {key := n.key,kind := .sup,sense := n.sense,link := n.link}

def frame (v : Word) (n : Noun) : Frame :=
  {head := word n,left := [v],opening := n.opening}

def Due (v : Word) (n : Noun) :=
  v.kind = .tin ∧ n.opening = .internal ∧ Gotra (word n)

def applies (v : Word) (n : Noun) :=
  Headings.permitted 27 (frame v n) &&
    nominal ⟨frame v n,n.pitch,nighata n.pitch⟩

theorem due (v : Word) (n : Noun) :
    applies v n = true ↔ Due v n := by
  rw [applies,Bool.and_eq_true,Headings.requires 27 (by decide) (by decide),
    exactGotra.iff_spec]
  simp [Nominal,AfterTin,Low,nighata,Interior,frame,Due,and_assoc,and_comm,and_left_comm]

def choices (v : Word) (n : Noun) :=
  if applies v n then (if n.key == "nāma" then [false,true] else [false])
  else [true]

def Allows (v : Word) (n : Noun) (b : Bool) :=
  if b then Due v n → n.key = "nāma" else Due v n

theorem chosen (v : Word) (n : Noun) (b : Bool) :
    b ∈ choices v n ↔ Allows v n b := by
  rw [Allows,← due,choices]
  cases applies v n <;> cases b <;> by_cases k : n.key = "nāma" <;> simp [k]

def licensed (v : Word) (n : Noun) (p : Contour) :=
  Nominal ⟨frame v n,n.pitch,p⟩ ∨ (¬ Due v n ∧ p = n.pitch)

theorem spelling (v : Word) (n : Noun) (p : Contour) :
    p ∈ (choices v n).map (Tin.pitch n.pitch) ↔ licensed v n p := by
  have e : AfterTin (frame v n) ↔ Due v n := by
    simp [AfterTin,frame,Due,and_assoc,and_left_comm,and_comm]
  simp only [List.mem_map,chosen,Allows,Bool.exists_bool,Bool.false_eq_true,if_false,
    if_true,Tin.pitch,licensed,Nominal,e]
  have u : Low ⟨frame v n,n.pitch,p⟩ ↔ p = nighata n.pitch := by
    simp [Low,nighata,List.eq_replicate_iff]
  rw [u]
  by_cases h : Due v n <;> simp [h,Keeps,frame,word,eq_comm]

end Panini.Whole.AfterVerb
