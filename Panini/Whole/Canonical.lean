import Panini.Whole.Forest

/-!
# Unique shift-reduce history and exact work per segmentation

The sum of the number of recorded moves and the number of final
roots is twice the number of input words plus one. A particular
forest determines the move sequence, hence all intermediate states.
This is about this parser, not a universal grammatical order.
-/

namespace Panini.Whole.Nested
open Integration

def potential : State → Nat
  | .active st xs => st.length + 2 * xs.length + 1
  | .done fs => fs.length

theorem unit_cost {u : Context} {s r t} (h : Step u s r t) :
    potential t + 1 = potential s := by
  cases h <;> simp [potential] <;> omega

theorem chain_cost {u : Context} {s tr t} (p : (rules u).Prefix s tr t) :
    tr.length + potential t = potential s := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    have e := unit_cost h
    rw [List.length_cons]
    omega

theorem exact_length {u : Context} {xs tr fs} (p : (tr,fs) ∈ parses u xs) :
    tr.length + fs.length = 2 * xs.length + 1 := by
  simpa [potential] using chain_cost ((runs_iff ..).mp p).ends.1

def code : Tree → List Move
  | .leaf _ => [.shift]
  | .node a b => code a ++ code b ++ [.reduce]

def history : State → List Move
  | .active st _ => st.reverse.flatMap code
  | .done fs => fs.flatMap code ++ [.close]

theorem one_move {u : Context} {s r t} (h : Step u s r t) :
    history t = history s ++ [r] := by
  cases h <;> simp [history,code,List.flatMap_append]

theorem past {u : Context} {s tr t} (h : (rules u).Prefix s tr t) :
    history t = history s ++ tr.map Prod.fst := by
  induction h with
  | nil => simp
  | cons p _ ih => simp [ih,one_move p]

theorem canonical {u : Context} {xs tr fs} (p : (tr,fs) ∈ parses u xs) :
    tr.map Prod.fst = fs.flatMap code ++ [.close] := by
  simpa [history] using (past ((runs_iff ..).mp p).ends.1).symm

theorem functional {u : Context} {s r t v} (h : Step u s r t) (j : Step u s r v) : t = v := by
  cases h <;> cases j <;> rfl

theorem same {u : Context} {s t v a b}
    (p : (rules u).Prefix s a t) (q : (rules u).Prefix s b v)
    (k : a.map Prod.fst = b.map Prod.fst) : a = b ∧ t = v := by
  induction p generalizing b with
  | nil =>
    cases q
    · exact ⟨rfl,rfl⟩
    · contradiction
  | cons h _ ih =>
    cases q with
    | nil => contradiction
    | cons j q =>
      obtain ⟨rfl,e⟩ := List.cons.inj k
      obtain rfl := functional h j
      obtain ⟨rfl,rfl⟩ := ih q e
      exact ⟨rfl,rfl⟩

theorem unique_history {u : Context} {xs fs a b}
    (p : (a,fs) ∈ parses u xs) (q : (b,fs) ∈ parses u xs) : a = b :=
  (same ((runs_iff ..).mp p).ends.1 ((runs_iff ..).mp q).ends.1
    ((canonical p).trans (canonical q).symm)).1

theorem no_infinite_path (u : Context) (states : Nat → State) :
    ¬∀ i, ∃ r, Step u (states i) r (states (i+1)) :=
  (implements u).no_infinite_path states

end Panini.Whole.Nested
