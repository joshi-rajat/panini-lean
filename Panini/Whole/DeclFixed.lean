import Panini.Whole.DeclCode

/-!
# Recover the short-a cell with base, gender and adverb fixed

Compare the ordinary seven rows of Grammar.Paradigm at pause against
the independent DeclCode table before atra or adhunā. A reading is a
case and number. Either pronunciation of a cell should yield the same
readings. The two words have an unmarked junction and the fixed base
is the part before the final thematic a.

For the neuter, pause e can stand for either direct dual or the
locative singular. In DeclCode the direct dual retains the following
a whereas the locative absorbs it. The proof checks whether any other
ambiguity changes across the full table, including both nasal contexts.
It concerns the table, without presuming that an arbitrary input
string names a valid stem or that a cue can be inferred from it.
-/

namespace Panini.Whole.DeclFixed
open Batch Grammar
open B063 (Case Count allCells)
open Paradigm (Gender Cell readings)
open DrinkGrade (Cue)
open DeclCode (forms core)

def search (b : String) (g : Gender) (q : Cue) (w : String) : List Cell :=
  allCells.filter fun d => decide (w ∈ forms b g d.1 d.2 q)

private theorem cell (c : Case) (n : Count) : (c,n) ∈ allCells := by
  cases c <;> cases n <;> decide

theorem mem_search (b : String) (g : Gender) (q : Cue) (w : String) (c : Case) (n : Count) :
    (c,n) ∈ search b g q w ↔ w ∈ forms b g c n q := by
  simp [search,cell]

theorem distinct (b : String) (g : Gender) (q : Cue) (w : String) :
    (search b g q w).Nodup := (show allCells.Nodup from by decide).filter _

private def scan (live : Bool) (g : Gender) (s : String) : List Cell :=
  allCells.filter fun d => decide (s ∈ core live g d.1 d.2)

private theorem cancel (b x y : String) (q : Cue)
    (e : b ++ x ++ DrinkGrade.tail q = b ++ y ++ DrinkGrade.tail q) : x = y := by
  have h := congrArg String.data e
  simp only [String.data_append] at h
  exact String.ext (List.append_cancel_left (List.append_cancel_right h))

private theorem strip (b s : String) (g : Gender) (q : Cue) :
    search b g q (b ++ s ++ DrinkGrade.tail q) = scan (Nominal.scan b) g s := by
  apply List.filter_congr
  intro d _
  rw [decide_eq_decide,DeclCode.form_iff]
  exact ⟨fun ⟨u,m,e⟩ => cancel _ _ _ _ e ▸ m,fun m => ⟨s,m,rfl⟩⟩

/-- Number is absent from the input to the search. It appears only
in the comparison with the independent description at pause. -/
def restricted (g : Gender) (c : Case) (n : Count) : List Cell :=
  (readings g c n).filter fun d => decide (n = d.2)

private theorem table (live : Bool) (g : Gender) :
    ∀ d ∈ allCells, ∀ s ∈ core live g d.1 d.2, scan live g s = restricted g d.1 d.2 := by
  cases live <;> cases g <;> decide +kernel

variable {b w : String} {g : Gender} {c : Case} {n : Count} {q : Cue}

theorem search_exact (h : w ∈ forms b g c n q) : search b g q w = restricted g c n := by
  obtain ⟨s,m,rfl⟩ := (DeclCode.form_iff ..).mp h
  rw [strip]
  exact table _ _ _ (cell c n) _ m

theorem equivalence (h : w ∈ forms b g c n q) (c' : Case) (n' : Count) :
    w ∈ forms b g c' n' q ↔ (c',n') ∈ readings g c n ∧ n = n' := by
  rw [← mem_search,search_exact h,restricted,List.mem_filter,decide_eq_true_eq]

/-- Compare with any actual pause spelling, including either final
stop of an ablative singular. No conversion of its last sound is needed. -/
theorem pause {v : String} (h : w ∈ forms b g c n q) (a : v ∈ Paradigm.forms b g c n) :
    search b g q w = (Paradigm.search b g v).filter (fun d => decide (n = d.2)) := by
  rw [search_exact h,Paradigm.search_exact a]
  rfl

theorem shared (b : String) (g : Gender) (q : Cue) (c c' : Case) (n n' : Count) :
    (∃ w ∈ forms b g c n q, w ∈ forms b g c' n' q) ↔
      (∃ v ∈ Paradigm.forms b g c n, v ∈ Paradigm.forms b g c' n') ∧ n = n' := by
  rw [Paradigm.syncretism_iff]
  constructor
  · rintro ⟨_,h,k⟩
    exact (equivalence h c' n').mp k
  · intro e
    obtain ⟨v,k⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
      (DeclCode.sizes b g c n q).2.1)
    exact ⟨v,k,(equivalence k c' n').mpr e⟩

theorem number {c' : Case} {n' : Count} (h : w ∈ forms b g c n q)
    (k : w ∈ forms b g c' n' q) : n = n' := ((equivalence h ..).mp k).2

def ambiguity (g : Gender) (c : Case) (n : Count) : Nat :=
  if n = .du ∧ (c = .instr ∨ c = .dat ∨ c = .abl) then 3
  else if n = .du ∨ (n = .pl ∧ (c = .dat ∨ c = .abl)) ∨
    (g = .neuter ∧ (c = .nom ∨ c = .acc)) then 2
  else 1

theorem size (h : w ∈ forms b g c n q) :
    (search b g q w).length = ambiguity g c n := by
  rw [search_exact h]
  cases g <;> cases c <;> cases n <;> decide

theorem case_identifiable_iff (h : w ∈ forms b g c n q) :
    (∀ d ∈ search b g q w, d.1 = c) ↔
      ¬(n = .du ∨ (n = .pl ∧ (c = .dat ∨ c = .abl)) ∨
        (g = .neuter ∧ (c = .nom ∨ c = .acc))) := by
  rw [search_exact h]
  cases g <;> cases c <;> cases n <;> decide

theorem changed_iff (h : w ∈ forms b g c n q) :
    search b g q w ≠ readings g c n ↔
      g = .neuter ∧ ((n = .du ∧ (c = .nom ∨ c = .acc)) ∨ (c = .loc ∧ n = .sg)) := by
  rw [search_exact h]
  cases g <;> cases c <;> cases n <;> decide

/-! ## Distinct whole spellings across the 21 cells of a given gender -/

private def pieces (live : Bool) (g : Gender) :=
  allCells.flatMap fun d => core live g d.1 d.2

private theorem inventory (live : Bool) (g : Gender) :
    let xs := pieces live g
    xs.eraseDups.Nodup ∧ xs.eraseDups.length = (if g = .masc then 18 else 16) ∧
      (∀ s ∈ xs, s ∈ xs.eraseDups) ∧ (∀ s ∈ xs.eraseDups, s ∈ xs) := by
  cases live <;> cases g <;> decide +kernel

def vocabulary (b : String) (g : Gender) (q : Cue) : List String :=
  (pieces (Nominal.scan b) g).eraseDups.map fun s => b ++ s ++ DrinkGrade.tail q

theorem vocabulary_size (b : String) (g : Gender) (q : Cue) :
    (vocabulary b g q).Nodup ∧
      (vocabulary b g q).length = if g = .masc then 18 else 16 := by
  obtain ⟨unique,count,_⟩ := inventory (Nominal.scan b) g
  rw [vocabulary,List.length_map,count]
  exact ⟨List.pairwise_map.mpr (unique.imp fun ne e => ne (cancel _ _ _ _ e)),rfl⟩

theorem vocabulary_iff (b : String) (g : Gender) (q : Cue) (w : String) :
    w ∈ vocabulary b g q ↔ ∃ c n, w ∈ forms b g c n q := by
  obtain ⟨_,_,into,back⟩ := inventory (Nominal.scan b) g
  rw [vocabulary,List.mem_map]
  constructor
  · rintro ⟨s,k,rfl⟩
    obtain ⟨⟨c,n⟩,_,m⟩ := List.mem_flatMap.mp (back _ k)
    exact ⟨c,n,(DeclCode.form_iff ..).mpr ⟨s,m,rfl⟩⟩
  · rintro ⟨c,n,m⟩
    obtain ⟨s,k,rfl⟩ := (DeclCode.form_iff ..).mp m
    exact ⟨s,into s (List.mem_flatMap.mpr ⟨_,cell c n,k⟩),rfl⟩

theorem controls :
    search "phal" .neuter .place "phaleatra" = [(.nom,.du),(.acc,.du)] ∧
    search "phal" .neuter .place "phaletra" = [(.loc,.sg)] ∧
    search "phal" .neuter .time "phaleadhunā" = [(.nom,.du),(.acc,.du)] ∧
    search "dev" .masc .place "devābhyāmatra" = [(.instr,.du),(.dat,.du),(.abl,.du)] ∧
    search "patr" .neuter .place "patrāṇyatra" = [(.nom,.pl),(.acc,.pl)] ∧
    search "patr" .neuter .place "patrāṇiatra" = [(.nom,.pl),(.acc,.pl)] ∧
    search "patr" .neuter .place "patrānyatra" = [] ∧
    search "phal" .neuter .time "phaletra" = [] := by
  decide +kernel

end Panini.Whole.DeclFixed
