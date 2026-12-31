import Panini.Whole.TripReplay
import Panini.Whole.Ranked

/-!
# Acting before or after the neighboring modifier

A cell holds the semantic block and optionally a decision together
with its actual pronounced pieces. Consult the neighboring pronunciation
when present, or its lexical onset while that decision is still open.
Admissible completions are specified independently of any schedule.
-/

namespace Panini.Whole.Agenda
open Bhuj (Main Block Choice Next Trial)

abbrev Record := Choice × List String
abbrev Cell := Block × Option Record
abbrev State := List Cell

def initial (bs : List Block) : State := bs.map (·,none)
def blocks (s : State) := s.map Prod.fst

def observe : State → Option Next
  | [] => Bhuj.readHead "vrajati"
  | (b,none) :: _ => some (Bhuj.onset b.head.act)
  | (_,some (_,ys)) :: _ => Bhuj.readHead (String.join ys)

def Fits (r : Option Record) (c : Choice) (ys : List String) :=
  r = none ∨ r = some (c,ys)

def Solves (x : Main) : State → List Choice → Prop
  | [],[] => Bhuj.Going x
  | (b,r) :: s,c :: cs =>
    (∃ ys, Trial x b (Bhuj.next (blocks s)) c ys ∧ Fits r c ys) ∧ Solves x s cs
  | _,_ => False

def Viable (x : Main) (s : State) := ∃ cs, Solves x s cs

theorem projects {x : Main} {s : State} {cs : List Choice} (h : Solves x s cs) :
    Bhuj.Authorized x (blocks s) cs := by
  induction s generalizing cs with
  | nil => cases cs <;> exact h
  | cons a s ih =>
    rcases a with ⟨b,r⟩
    cases cs with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨⟨ys,t,_⟩,v⟩ := h
      obtain ⟨e,m,_⟩ := (Bhuj.trial ..).mp t
      exact ⟨e,m,ih v⟩

theorem empty (x : Main) (bs : List Block) (cs : List Choice) :
    Solves x (initial bs) cs ↔ Bhuj.Authorized x bs cs := by
  induction bs generalizing cs with
  | nil => cases cs <;> rfl
  | cons b bs ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      change Solves x ((b,none) :: initial bs) (c :: cs) ↔ _
      simp only [Solves,ih,Bhuj.Authorized,Bhuj.trial,Fits,true_or,and_true]
      simp [and_assoc]

theorem ready (x : Main) (bs : List Block) :
    Viable x (initial bs) ↔ Bhuj.Accepts x bs := by
  constructor
  · rintro ⟨cs,h⟩
    exact Bhuj.safe ((empty ..).mp h)
  · intro h
    exact ⟨_,(empty ..).mpr (Bhuj.continues x bs h)⟩

theorem predicts {x : Main} {s : State} (h : Viable x s) :
    observe s = some (Bhuj.next (blocks s)) := by
  obtain ⟨cs,v⟩ := h
  cases s with
  | nil => rfl
  | cons a s =>
    rcases a with ⟨b,_|⟨k,ys⟩⟩
    · rfl
    cases cs with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨⟨z,t,g⟩,_⟩ := v
      obtain ⟨_,_,rfl⟩ := (Bhuj.trial ..).mp t
      simp [Fits] at g
      obtain ⟨rfl,rfl⟩ := g
      simpa only [String.append_empty] using
        (Bhuj.starts b.head.act (Bhuj.next (blocks s)) (Bhuj.frequent b) k "")

theorem visible {x : Main} {s : State} {cs : List Choice} {w : String}
    (h : Solves x s cs) (d : Bhuj.Derives x (blocks s) cs w) :
    observe s = Bhuj.readHead w := by
  obtain ⟨a,rfl⟩ := (Bhuj.normal ..).mp d
  exact (predicts ⟨cs,h⟩).trans (Bhuj.preview a).symm

end Panini.Whole.Agenda
