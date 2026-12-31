import Panini.Whole.BhujExamples

/-!
# Forget the boundaries of earlier actions

Each input supplies a list of actions in discourse order. A grouping
records the root and the number of additional episodes in each block.
A witness must come from the previous sentence grammar, with its full
checks of time, identity, context, morphology and joined phonology.
-/

namespace Panini.Whole.Group
open Bhuj

structure Part where
  act : Act
  extra : Nat
  deriving DecidableEq, Repr

def part (b : Block) : Part := ⟨b.head.act,b.tail.length⟩

def expand (p : Part) := List.replicate (p.extra+1) p.act

def flatten (ps : List Part) := ps.flatMap expand

def heard (bs : List Block) := bs.flatMap fun b => (events b).map Episode.act

theorem copies (b : Block) (k : Coherent b) : (events b).map Episode.act = expand (part b) := by
  rw [expand,List.eq_replicate_iff]
  refine ⟨by simp [events,part],?_⟩
  intro a m
  obtain ⟨f,h,rfl⟩ := List.mem_map.mp m
  exact (k.2 f h).1

theorem forget {x : Main} {bs : List Block} (h : Accepts x bs) :
    heard bs = flatten (bs.map part) := by
  induction bs with
  | nil => rfl
  | cons b l ih =>
    have u := ih ⟨h.1,fun z m => h.2 z (.tail _ m)⟩
    simp only [heard,flatten,List.flatMap_cons,List.map_cons] at u ⊢
    rw [copies b (h.2 _ (.head _)).2.1,u]

def heardText : List Act → String
  | [] => "vrajati"
  | a :: as => text a .ktva ++ heardText as

def tally (w : String) := w.data.count 't'

theorem plus (w v : String) : tally (w ++ v) = tally w + tally v := by
  simp [tally,List.count_append]

theorem visible (as : List Act) : tally (heardText as) = as.length + 1 := by
  induction as with
  | nil => rfl
  | cons a l ih =>
    have k : tally (text a .ktva) = 1 := by cases a <;> rfl
    rw [heardText,plus,k,ih,List.length_cons]
    omega

def Fits (as : List Act) (ps : List Part) (w : String) :=
  ∃ (x : Main) (bs : List Block) (cs : List Choice),
    heard bs = as ∧ bs.map part = ps ∧ Derives x bs cs w

def Short (ps : List Part) := ∀ p ∈ ps, p.extra ≤ 1

end Panini.Whole.Group
