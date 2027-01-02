import Panini.Whole.DeclChainRiver

/-!
# The lexical contrast can be delayed arbitrarily long

A text can already have many readings when a further clause forces
the two lexical policies apart. The earlier clauses have ordinary
names with shared spellings. Only the last object uses the river name.
-/

namespace Panini.Whole.DeclDelay
open DeclChain (Scene Port exitPort join paths)
open DeclChainIndex (build correct)
open DeclRiverScope (later)

def key (i : Nat) : Port := some (⟨i,1⟩,.ordinary "avastāra" .masc)

def first : Scene :=
  ⟨{DeclStory.twins with names := fun _ => [.ordinary "avastāra" .masc]},
    "avastārovastāramatrapaśyati"⟩

def back : Scene :=
  ⟨{first.roster with
     facts := {event := 11,participants := [7,8,9],controls := [(9,7),(9,8)],
               goals := fun _ i => if i == 7 || i == 8 then 1 else 0}},first.text⟩

def last : Scene :=
  ⟨{back.roster with
     facts := {event := 12,participants := [9,10],controls := [(9,10)],
               goals := fun _ i => if i == 10 then 1 else 0},
     names := fun i => [.ordinary (if i == 10 then "avatāra" else "avastāra") .masc]},
     "avastārovatāramatrapaśyati"⟩

def exits (b : Bool) (s : Scene) (u : Port) :=
  ((DeclChain.options later b s).filter (join u)).map fun z => exitPort z.2

def initial (b : Bool) :=
  (DeclInfer.read later b first.roster first.text).map fun t => exitPort t.2.2.2

def ordinary : Scene :=
  ⟨{last.roster with names := first.roster.names},first.text⟩

/-- Each two-clause block makes another choice, and the next block
starts from the same named participant regardless of the choice. -/
def pairs : Nat → List Scene
  | 0 => []
  | n+1 => back :: first :: pairs n

theorem size (n : Nat) : (pairs n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs,ih,Nat.mul_succ]

theorem transitions (b : Bool) :
    initial b = [key 9,key 9] ∧
    exits b back (key 9) = [key 7,key 8] ∧
    exits b first (key 7) = [key 9] ∧ exits b first (key 8) = [key 9] ∧
    (exits b ordinary (key 9)).length = 1 ∧
    (exits b last (key 9)).length = (if b then 1 else 0) := by
  cases b <;> decide +kernel

def count (b : Bool) (ss : List Scene) (u : Port) := (paths later b ss u).length

theorem sum (b : Bool) (s : Scene) (ss : List Scene) (u : Port) :
    count b (s :: ss) u = ((exits b s u).map (count b ss)).sum := by
  simp only [count,paths,List.length_flatMap,List.length_map,exits,List.map_map,
    Function.comp_def]

theorem factor (b : Bool) (n : Nat) (ss : List Scene) :
    count b (pairs n ++ ss) (key 9) = 2^n * count b ss (key 9) := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    obtain ⟨_,a,c,d,_⟩ := transitions b
    rw [pairs,List.cons_append,List.cons_append,sum,a]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [sum,sum,c,d]
    simp [ih,Nat.pow_succ,Nat.mul_two,Nat.add_mul]

theorem total (b : Bool) (n : Nat) (ss : List Scene) :
    (build later b first (pairs n ++ ss)).1 = 2^(n+1) * count b ss (key 9) := by
  have e := congrArg (fun xs => (xs.map (count b (pairs n ++ ss))).sum) (transitions b).1
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,factor] at e
  rw [(correct ..).1,Nat.pow_succ,Nat.mul_two,Nat.add_mul,← e]
  simp only [initial,DeclChain.read,List.length_flatMap,List.length_map,List.map_map,
    Function.comp_def,count]

theorem one (b : Bool) (s : Scene) :
    count b [s] (key 9) = (exits b s (key 9)).length := by
  rw [sum]
  generalize exits b s (key 9) = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_comm]
    rfl

theorem keep (n : Nat) :
    build later false first (pairs n) = build later true first (pairs n) ∧
      (build later true first (pairs n)).1 = 2^(n+1) := by
  have k (b : Bool) : (build later b first (pairs n)).1 = 2^(n+1) := by
    simpa [count,paths] using total b n []
  exact ⟨DeclChainRiver.same_index (by rw [k]; exact Nat.ne_of_gt (Nat.pow_pos (by decide))),
    k true⟩

theorem separate (n : Nat) :
    (build later false first (pairs n ++ [last])).1 = 0 ∧
    (build later true first (pairs n ++ [last])).1 = 2^(n+1) ∧
    build later false first (pairs n ++ [ordinary]) =
      build later true first (pairs n ++ [ordinary]) ∧
    (build later true first (pairs n ++ [ordinary])).1 = 2^(n+1) := by
  have a (b : Bool) := (transitions b).2.2.2.2.1
  have k (b : Bool) := (transitions b).2.2.2.2.2
  refine ⟨?_,?_,DeclChainRiver.same_index ?_,?_⟩ <;>
    simp [total,one,a,k,Nat.ne_of_gt (Nat.pow_pos (show 0 < 2 by decide) (n := n+1))]

/-- Even a correct prediction on every successful broad input is impossible
using only a fixed initial window, the number of lines and the broad count. -/
def Predicts (window : Nat) (f : List Scene → Nat → Nat → Bool) :=
  ∀ ss : List Scene, 0 < (build later true first ss).1 →
    (f (ss.take window) ss.length (build later true first ss).1 = true ↔
      (build later false first ss).1 = 0)

-- connects: Panini.Whole.DeclChainRiver | Panini.Whole.DeclChainIndex | no_window | Pairs of inputs of the same length and broad count can defer detection of an exceptional name arbitrarily long.
theorem no_window (window : Nat) (f : List Scene → Nat → Nat → Bool) :
    ¬ Predicts window f := by
  intro good
  obtain ⟨a,b,c,d⟩ := separate window
  have pos : 0 < 2^(window+1) := Nat.pow_pos (by decide)
  have bound : window ≤ (pairs window).length := by rw [size]; omega
  have x := (good (pairs window ++ [last]) (b.symm ▸ pos)).mpr a
  have y := good (pairs window ++ [ordinary]) (d.symm ▸ pos)
  rw [List.take_append_of_le_length bound,List.length_append,b] at x
  rw [List.take_append_of_le_length bound,List.length_append,d,c,d] at y
  exact Nat.ne_of_gt pos (y.mp x)

end Panini.Whole.DeclDelay
