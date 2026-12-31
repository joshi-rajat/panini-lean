import Panini.Whole.TimedIkPlace

/-!
# Timing and the two sources of change

The caller supplies two consecutive vowel events in the same utterance.
Durations are in ticks, with 2*(scale+1) ticks per mātrā. The left
vowel is one of the seven ordinary ik phones. The test is local to this
one junction, with no protected hiatus, pluta or special affix rules.
-/

namespace Panini.Whole.TimedIk
open Certified Batch B126
open Initial (Vowel)

inductive Left where
  | i | ii | u | uu | vocalicR | longR | vocalicL
  deriving DecidableEq, Repr

def Left.vowel : Left → Vowel
  | .i => .i | .ii => .«ī» | .u => .u | .uu => .«ū»
  | .vocalicR => .«ṛ» | .longR => .«ṝ» | .vocalicL => .«ḷ»

def actual : Vowel → Phone
  | .«ā» => .aa | .«ī» => .ii | .«ū» => .uu | .«ṝ» => .rr
  | x => .p x.base

def writeVowel : Vowel → String
  | .«ā» => "ā" | .«ī» => "ī" | .«ū» => "ū" | .«ṝ» => "ṝ"
  | .«ḷ» => "ḷ" | .«ṛ» => "ṛ" | .ai => "ai" | .au => "au"
  | x => String.singleton (B165.letter x.base)

structure Timing where
  scale : Nat
  onset : Nat
  next : Nat
  deriving Repr

def ticks (t : Timing) (x : Vowel) :=
  (if (actual x).long then 4 else 2) * (t.scale+1)

def stream (t : Timing) (x : Left) (z : Vowel) : LexicalChanges.Stream :=
  ⟨t.scale,[⟨writeVowel x.vowel,t.onset,ticks t x.vowel⟩,⟨writeVowel z,t.next,ticks t z⟩]⟩

def Touch (t : Timing) (x : Left) :=
  t.next = t.onset + ticks t x.vowel + (t.scale + 1)

def ask (t : Timing) (x : Left) (z : Vowel) (n : Nat) (result : Form) :
    LexicalChanges.ScopeQuery :=
  ⟨⟨6,1,n⟩,stream t x z,[⟨0,result⟩],[⟨0,result⟩]⟩

-- connects: Panini.Certified.Person | Panini.Certified.LexicalChanges | contact_iff | The saṃhitā heading retains a singleton proposal at exactly the half-mātrā contact and in precisely the inherited section.
theorem contact_iff (t : Timing) (x : Left) (z : Vowel) (n : Nat) (w : Form) :
    LexicalChanges.gate (ask t x z n w) = true ↔
      73 ≤ n ∧ n ≤ 157 ∧ Touch t x := by
  rw [LexicalChanges.exactContactScope.iff_spec]
  have same : LexicalChanges.AtContact (stream t x z) [⟨0,w⟩] [⟨0,w⟩] ↔
      Person.closeSpec (LexicalChanges.contactAt (stream t x z) ⟨0,w⟩) := by
    constructor
    · intro a
      cases a with
      | keep h _ => exact h
      | skip _ rest => cases rest
    · exact fun h => .keep h .nil
  simp only [LexicalChanges.Governed,ask,true_and,same,← Person.exactContact.iff_spec]
  simp [Person.closeRun,Person.junction,LexicalChanges.contactAt,stream,Touch]
  exact fun _ _ => eq_comm

theorem ik (x : Left) : denote (.i,2) x.vowel.base := by cases x <;> decide
theorem sound (z : Vowel) : (actual z).radical = z.base := by cases z <;> rfl

def winning (x : Left) : Sound :=
  (winners x.vowel.base).headD x.vowel.base

theorem picked (x : Left) : winning x = glide x.vowel.base := by
  rw [winning,single (ik x)]
  rfl

def slide (x : Left) (z : Vowel) : Form := [.p (winning x),actual z]

def stretch : Left → Phone
  | .i | .ii => .ii
  | .u | .uu => .uu
  | _ => .rr

def together (x : Left) (z : Vowel) :=
  Recital.rep x.vowel.base == Recital.rep z.base

end Panini.Whole.TimedIk
