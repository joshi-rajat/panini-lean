import Panini.Whole.StreamCutBook

/-!
# Counting for an arbitrary dictionary

Store one count per possible starting position, scanning the cut list
from right to left. A row counts the ways to finish a division starting
there. It can be used after a position i exactly when the interval
from i to this row is licensed by the dictionary. There is no assumption
on dictionary contents, duplications, entry lengths or merger safety.
-/

namespace Panini.Whole.StreamCut

def fits (b : Book) (s : Text) (i : Nat) (js : List Nat) :=
  (pieces s i js).all (check b)

def solutions (b : Book) (s : Text) (i : Nat) (xs : List Nat) :=
  (choose xs).filter (fits b s i)

def divisions (b : Book) (s : Text) := solutions b s 0 (cuts s)

theorem fits_iff (b : Book) (s : Text) (js : List Nat) :
    fits b s 0 js = true ↔ Division b s js := by
  simp only [fits,Division,List.all_eq_true,checks]

theorem listed (b : Book) (s : Text) (js : List Nat) :
    js ∈ divisions b s ↔ Division b s js := by
  rw [divisions,solutions,List.mem_filter,fits_iff,and_iff_right_of_imp]
  intro d
  have a : Good s 0 js := by
    intro v k
    obtain ⟨x,_,h⟩ := d v k
    exact ⟨x,h⟩
  have h := (complete ..).mpr a
  exact (List.mem_ite_nil_right.mp h).2

theorem once (b : Book) (s : Text) : (divisions b s).Nodup :=
  (no_duplicates _ (List.nodup_range.filter _)).filter _

theorem next (b : Book) (s : Text) (i j : Nat) (xs : List Nat) :
    solutions b s i (j::xs) =
      solutions b s i xs ++
        (if check b (sectionAt s i j) then (solutions b s j xs).map (j :: ·) else []) := by
  rw [solutions,choose,List.filter_append,List.filter_map]
  have r : (fits b s i ∘ (j :: ·)) =
      fun l => check b (sectionAt s i j) && fits b s j l := by
    funext l
    simp only [Function.comp_apply,fits,pieces,List.all_cons]
  rw [r]
  cases h : check b (sectionAt s i j) <;> simp [solutions]

abbrev Rows := List (Nat × Nat)

def ways (b : Book) (s : Text) (i : Nat) : Rows → Nat
  | [] => if check b (s.drop i) then 1 else 0
  | (j,n)::rest => ways b s i rest + if check b (sectionAt s i j) then n else 0

def table (b : Book) (s : Text) : List Nat → Rows
  | [] => []
  | j::js =>
    let rest := table b s js
    (j,ways b s j rest) :: rest

theorem positions (b : Book) (s : Text) (js : List Nat) :
    (table b s js).map Prod.fst = js := by
  induction js <;> simp_all [table]

theorem tabulate (b : Book) (s : Text) (i : Nat) (js : List Nat) :
    ways b s i (table b s js) = (solutions b s i js).length := by
  induction js generalizing i with
  | nil =>
    simp only [table,ways,solutions,choose,List.filter_cons,fits,pieces,List.all_cons,
      List.all_nil,Bool.and_true]
    split <;> rfl
  | cons j js ih =>
    rw [table,ways,ih,ih,next,List.length_append]
    split <;> simp

def total (b : Book) (s : Text) := ways b s 0 (table b s (cuts s))

-- connects: Panini.Whole.StreamCutCount | Panini.Whole.StreamCutBook | counted | Count exactly the divisions licensed by any dictionary without enumerating them.
theorem counted (b : Book) (s : Text) :
    total b s = (divisions b s).length ∧ (divisions b s).Nodup ∧
      ∀ js, js ∈ divisions b s ↔ Division b s js :=
  ⟨tabulate ..,once ..,listed b s⟩

end Panini.Whole.StreamCut
