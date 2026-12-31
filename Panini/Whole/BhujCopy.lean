import Panini.Batch.B132
import Panini.Whole.BhujSelect

/-!
# One choice, two occurrences

An ordinary prior action uses a single gerund. Repetition copies the
completed kṛt expression before either external sandhi site is resolved.
Both alternatives have two nuclei in the internal sound encoding.
-/

namespace Panini.Whole.Bhuj
open Batch Certified Repetition

def form (b : Block) (w : String) : Form := {key := w,tones := b.tones}

def location (b : Block) (w : String) : Context :=
  {form := form b w,category := .indeclinableKrt,primary := prominent b,
   continuous := coherent b && frequent b}

def twin (b : Block) (w : String) := Echo.pair (form b w)
def pairTest (b : Block) (w : String) (p : Echo.Pair) :=
  Echo.valid ⟨4,form b w,[]⟩ (form b w) p &&
  repeatedActs ⟨location b w,p.copies⟩

def Copies (b : Block) (w : String) (p : Echo.Pair) :=
  Echo.Copies ⟨4,form b w,[]⟩ (form b w) p ∧
  RepeatedActsSpec ⟨location b w,p.copies⟩

theorem correct (b : Block) (w : String) (p : Echo.Pair) :
    pairTest b w p = true ↔ Copies b w p := by
  rw [pairTest,Copies,Bool.and_eq_true,Echo.accepted,exactRepeatedActs.iff_spec]

theorem usePair (b : Block) (w : String) (p : Echo.Pair) (h : Coherent b) (v : ModeOK b) :
    Copies b w p ↔ Frequent b ∧ p = twin b w := by
  have c := (consistent _).mpr h
  simp only [Copies,Echo.presentation,RepeatedActsSpec,← repeat_iff,Repetition.Nitya,
    Distribution,location,c,Bool.true_and,repeated_iff,twin]
  simp [Echo.scope,prominent,List.all_eq_true]
  constructor
  · rintro ⟨e,⟨_,k⟩,_⟩
    exact ⟨k,e⟩
  · rintro ⟨k,rfl⟩
    exact ⟨rfl,⟨v.2 k,k⟩,rfl⟩

def multiplicity (b : Block) (w : String) :=
  if frequent b then some (twin b w) else none

def ValidCopy (b : Block) (w : String) (p : Option Echo.Pair) :=
  match p with
  | none => ¬Frequent b
  | some k => Copies b w k

theorem determined (b : Block) (w : String) (p : Option Echo.Pair)
    (h : Coherent b) (v : ModeOK b) :
    ValidCopy b w p ↔ p = multiplicity b w := by
  cases p <;> simp only [ValidCopy,multiplicity,usePair _ _ _ h v,← repeated_iff]
  all_goals cases frequent b <;> simp

def checkCopy (b : Block) (w : String) :=
  !frequent b || pairTest b w (twin b w)

theorem no_gap (b : Block) (w : String) (h : Coherent b) (v : ModeOK b) :
    checkCopy b w = true := by
  rw [checkCopy,Bool.or_eq_true,correct,usePair _ _ _ h v,← repeated_iff]
  cases frequent b <;> simp

theorem toneFit (b : Block) (s : Suffix) (v : ModeOK b) :
    b.tones.length = B132.nuclei (String.mk (changes b.head.act s ++ slp s)) := by
  rw [v.1]
  cases b.head.act <;> cases s <;> rfl

end Panini.Whole.Bhuj
