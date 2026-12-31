import Panini.Whole.KharExamples

/-!
# A following consonant-initial stem

Predict the preceding short -as from a two-phone window. The stem
body excludes its thematic vowel. In our use that vowel can change
but never becomes a sibilant. The cluster test therefore needs only
the body. Keep phones separate even when IAST is ambiguous.
-/

namespace Panini.Whole.Approach
open Batch
open B126 (Phone Form)

structure Stem where
  first : Phone
  rest : Form := []
  deriving DecidableEq

def Stem.sounds (s : Stem) := s.first :: s.rest
def Stem.body (s : Stem) := Ru.spell s.sounds
def Stem.word (s : Stem) := s.body ++ "a"

def Consonant (s : Stem) :=
  Ru.zone (some s.first) = .hard ∨ Ru.zone (some s.first) = .hash

instance (s : Stem) : Decidable (Consonant s) := by unfold Consonant; infer_instance

def cluster (s : Stem) := s.rest.head?.any (fun p => Khar.group p == .hiss)

def hardTable (p : Phone) (second : Bool) : List String :=
  if second then ["aḥ"] else
  match p with
  | .p .k | .p .kh => ["aḥ","aẖ"]
  | .p .p | .p .ph => ["aḥ","aḫ"]
  | .p .«ś» => ["aḥ","aś"]
  | .p .«ṣ» => ["aḥ","aṣ"]
  | .p .s => ["aḥ","as"]
  | .p .c | .p .ch => ["aś"]
  | .p .«ṭ» | .p .«ṭh» => ["aṣ"]
  | _ => ["as"]

def table (s : Stem) :=
  if Ru.zone (some s.first) = .hard then hardTable s.first (cluster s) else ["o"]

def breath (z : Char) := "a" ++ String.mk [z]

theorem letters (p : Phone) (u : Bool) (h : Ru.zone (some p) = .hard) :
    ((Khar.forecast (Khar.behavior Khar.tie) (Khar.group p) u).2.map
      (Khar.realize p)).map breath = hardTable p u := by
  cases p with
  | p x => cases x <;> first | contradiction | cases u <;> rfl
  | _ => contradiction

def atRight (b : String) (s : Stem) (ys : Form) : Ru.Site :=
  {body := b,right := s.sounds ++ ys}

theorem unchanged (s : Stem) (ys : Form)
    (h : ys.head?.any (fun p => Khar.group p == .hiss) = false) :
    ((s.rest ++ ys).head?.any (fun p => Khar.group p == .hiss)) = cluster s := by
  unfold cluster
  cases s.rest with
  | nil => exact h
  | cons => rfl

theorem sameContact (b : String) (s : Stem) (ys : Form) (c : Consonant s)
    (h : ys.head?.any (fun p => Khar.group p == .hiss) = false) :
    (Khar.Edge.grammar Khar.Edge.standard).outputs (atRight b s ys) =
    (table s).map (fun u => b ++ u ++ Ru.spell (s.sounds ++ ys)) := by
  rcases c with t|t
  · let j : Khar.Window := ⟨s.first,(s.rest ++ ys).head?⟩
    have e : Khar.Edge.next (atRight b s ys) = some j := by
      simp [Khar.Edge.next,atRight,Ru.Site.onset,Stem.sounds,t,j]
    have k : j.cluster = cluster s := unchanged s ys h
    rw [Khar.Edge.hard _ e,Khar.writes,table,if_pos t,k,← letters _ _ t]
    simp [Khar.Edge.render,atRight,breath,List.map_map,Function.comp_def,
      String.append_assoc,Khar.Edge.standard,j,Khar.Window.cls]
  · have e : Khar.Edge.next (atRight b s ys) = none :=
      (Khar.Edge.untouched _).mpr (by change Ru.zone (some s.first) ≠ .hard; rw [t]; decide)
    have y : Ru.zone (atRight b s ys).onset = .hash := t
    rw [Khar.Edge.ordinary _ e,Ru.actual,Ru.schedule,y,table,t]
    change [b ++ ("o" ++ Ru.spell (s.sounds ++ ys))] = [b ++ "o" ++ Ru.spell (s.sounds ++ ys)]
    rw [String.append_assoc]

end Panini.Whole.Approach
