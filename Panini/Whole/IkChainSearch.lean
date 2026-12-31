import Panini.Whole.IkChainOrder

/-!
# Every complete path

A complete derivation is a sequence of licensed steps ending exactly
when none remains. The recursion uses a strict decrease proved from
the two local operations. No bound on the number of histories is an
input. Different orders can produce the same output with different
intermediate histories. We retain all such histories.
-/

namespace Panini.Whole.IkChain
open Batch.B126 (Form)

def Final (w : Form) := ∀ m, ¬ Step w m

theorem stopped (w : Form) : choices w = [] ↔ Final w := by
  simp only [Final,← step_iff]
  cases choices w with
  | nil => simp
  | cons m ms =>
    simp only [List.cons_ne_nil,false_iff]
    exact fun h => h m List.mem_cons_self

inductive Derivation : Form → List Move → Form → Prop where
  | done {w} : Final w → Derivation w [] w
  | more {w m ms u} : Step w m → Derivation m.target ms u → Derivation w (m :: ms) u

abbrev Result := List Move × Form

def prepend (m : Move) (r : Result) : Result := (m :: r.1,r.2)

def search (w : Form) : List Result :=
  if choices w = [] then [([],w)]
  else (choices w).attach.flatMap fun m => (search m.val.target).map (prepend m.val)
termination_by vowels w
decreasing_by
  exact Nat.lt_of_succ_le (Nat.le_of_eq (decrease ((step_iff ..).mp m.property)))

theorem extends_iff (w : Form) (ms : List Move) (u : Form) :
    (ms,u) ∈ ((choices w).attach.flatMap fun m =>
        (search m.val.target).map (prepend m.val)) ↔
      ∃ m tail, Step w m ∧ (tail,u) ∈ search m.target ∧ ms = m :: tail := by
  simp only [List.mem_flatMap,List.mem_attach,true_and,List.mem_map]
  constructor
  · rintro ⟨⟨m,h⟩,⟨tail,out⟩,p,e⟩
    change (m :: tail,out) = (ms,u) at e
    cases e
    exact ⟨_,_,(step_iff ..).mp h,p,rfl⟩
  · rintro ⟨m,tail,h,p,rfl⟩
    exact ⟨⟨m,(step_iff ..).mpr h⟩,(tail,u),p,rfl⟩

-- connects: Panini.Whole.IkChainOrder | Panini.Whole.IkChainSites | sound_complete | Every generated schedule is legal and finished, and every legal complete schedule occurs.
theorem sound_complete (w : Form) (ms : List Move) (u : Form) :
    (ms,u) ∈ search w ↔ Derivation w ms u := by
  induction w using termination.induction generalizing ms u with
  | h w ih =>
    rw [search]
    split
    · rename_i e
      have f := (stopped _).mp e
      rw [List.mem_singleton]
      constructor
      · rintro ⟨⟩
        exact .done f
      · intro h
        cases h with
        | done => rfl
        | more a _ => exact (f _ a).elim
    · rename_i e
      rw [extends_iff]
      constructor
      · rintro ⟨m,tail,a,b,rfl⟩
        exact .more a ((ih _ ⟨m,a,rfl⟩ _ _).mp b)
      · intro h
        cases h with
        | done a => exact (e ((stopped _).mpr a)).elim
        | more a b => exact ⟨_,_,a,(ih _ ⟨_,a,rfl⟩ _ _).mpr b,rfl⟩

theorem progress (w : Form) : ∃ ms u, Derivation w ms u := by
  induction w using termination.induction with
  | h w ih =>
    by_cases e : choices w = []
    · exact ⟨_,_,.done ((stopped _).mp e)⟩
    obtain ⟨m,p⟩ := List.exists_mem_of_ne_nil _ e
    have a := (step_iff ..).mp p
    obtain ⟨_,_,b⟩ := ih _ ⟨m,a,rfl⟩
    exact ⟨_,_,.more a b⟩

theorem accounting {w ms u} (h : Derivation w ms u) :
    ms.length + vowels u = vowels w ∧ Final u := by
  induction h with
  | done f => exact ⟨by simp,f⟩
  | more a _ ih =>
    have := decrease a
    exact ⟨by rw [List.length_cons]; omega,ih.2⟩

end Panini.Whole.IkChain
