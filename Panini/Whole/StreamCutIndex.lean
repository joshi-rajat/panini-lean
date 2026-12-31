import Panini.Whole.StreamCutTable

/-!
# Random access to a dictionary reading

Skip a whole group of solutions using its count. The list of potential
cuts gets strictly shorter on both branches. Ranking starts at zero.
-/

namespace Panini.Whole.StreamCut

def fetch (b : Book) (s : Text) : Rows → Nat → Nat → Option (List Nat)
  | [],i,k => if check b (s.drop i) && k == 0 then some [] else none
  | (j,_)::rest,i,k =>
    let n := ways b s i rest
    if k < n then fetch b s rest i k
    else if check b (sectionAt s i j) then
      (fetch b s rest j (k - n)).map (j :: ·)
    else none

theorem lookup (b : Book) (s : Text) (xs : List Nat) (i k : Nat) :
    fetch b s (table b s xs) i k = (solutions b s i xs)[k]? := by
  induction xs generalizing i k with
  | nil =>
    simp only [table,fetch,solutions,choose,List.filter_cons,fits,pieces,List.all_cons,
      List.all_nil,Bool.and_true]
    cases h : check b (s.drop i) <;> simp [List.getElem?_singleton]
  | cons j xs ih =>
    rw [table,fetch,next]
    simp only [tabulate]
    split
    · rename_i h
      rw [List.getElem?_append_left h,ih]
    · rename_i h
      rw [List.getElem?_append_right (Nat.le_of_not_lt h)]
      cases a : check b (sectionAt s i j) <;> simp [List.getElem?_map,ih]

def atIndex (b : Book) (s : Text) (k : Nat) := fetch b s (table b s (cuts s)) 0 k

theorem index (b : Book) (s : Text) (k : Nat) :
    atIndex b s k = (divisions b s)[k]? := lookup ..

theorem outside (b : Book) (s : Text) (k : Nat) :
    atIndex b s k = none ↔ total b s ≤ k := by
  rw [index,List.getElem?_eq_none_iff,(counted ..).1]

-- connects: Panini.Whole.StreamCutTable | Panini.Whole.LiquidReplay | reachable | Each admissible division can be retrieved without first building any competing division.
theorem reachable (b : Book) (s : Text) (js : List Nat) :
    Division b s js ↔ ∃ k, atIndex b s k = some js := by
  simp only [index,← listed,List.mem_iff_getElem?]

theorem zero (b : Book) (s : Text) :
    total b s = 0 ↔ ¬ ∃ js, Division b s js := by
  rw [(counted ..).1,List.length_eq_zero_iff]
  simp [← listed,List.eq_nil_iff_forall_not_mem]

theorem clean (b : Book) (h : Clean b) (s : Text) :
    total b s = (if (solve b s).isSome then 1 else 0) := by
  have f (js : List Nat) : js ∈ divisions b s ↔ solve b s = some js := by
    rw [listed,unique b h]
  rw [(counted ..).1]
  cases d : solve b s with
  | none =>
    have k : divisions b s = [] := List.eq_nil_iff_forall_not_mem.mpr fun j m =>
      by simpa [d] using (f j).mp m
    rw [k]; rfl
  | some l =>
    have u : ∀ (ls : List (List Nat)), ls.Nodup →
        (∀ a, a ∈ ls ↔ a = l) → ls = [l] := by
      rintro (_|⟨x,xs⟩) n t
      · have h := (t l).mpr rfl
        contradiction
      · obtain rfl := (t x).mp List.mem_cons_self
        have q : xs = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro a m
          have g := (t a).mp (List.mem_cons_of_mem _ m)
          exact (List.nodup_cons.mp n).1 (g ▸ m)
        rw [q]
    rw [u _ (once ..) (fun a => by simp [f,d,eq_comm])]
    rfl

end Panini.Whole.StreamCut
