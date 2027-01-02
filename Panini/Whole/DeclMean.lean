import Panini.Whole.DeclInterview

/-!
# Average cost with equal weight for each observable behavior

At most 64 units can be saved relative to seven questions per
behavior. Give a transcript of length d a credit of max(7-d,0).
Branching halves the credit budget. This argument allows trees of
unrestricted finite depth and arbitrary binary questions.
-/

namespace Panini.Whole.DeclMean
open DeclIntervention (Setting)
open DeclAdaptive (Tree trace plan ask settings leaves Solves keys)
open DeclScopeChoice (key)
open DeclSurvey (predict)

abbrev Codes := List (List Bool)

def credit (n : Nat) (cs : Codes) := (cs.map fun c => n+1-c.length).sum

theorem append (n : Nat) (a b : Codes) :
    credit n (a ++ b) = credit n a + credit n b := by
  induction a with
  | nil => simp [credit]
  | cons c cs ih =>
    change (n+1-c.length) + credit n (cs ++ b) = (n+1-c.length + credit n cs) + credit n b
    rw [ih,Nat.add_assoc]

theorem next (b : Bool) (n : Nat) (cs : Codes) :
    credit (n+1) (cs.map (b :: ·)) = credit n cs := by
  simp [credit,List.map_map,Function.comp_def]

theorem zero (b : Bool) (cs : Codes) : credit 0 (cs.map (b :: ·)) = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (0+1-(c.length+1)) + credit 0 (cs.map (b :: ·)) = 0
    omega

variable {α : Type}

theorem budget (t : Tree α) (n : Nat) : credit n (leaves t) ≤ 2^n := by
  induction t generalizing n with
  | stop =>
    change n + 1 ≤ 2^n
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  | ask q y z a b =>
    rw [leaves,append]
    cases n with
    | zero => rw [zero,zero]; decide
    | succ n =>
      rw [next,next,Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add (a n) (b n)

theorem erase (n : Nat) {c : List Bool} {cs : Codes} (m : c ∈ cs) :
    credit n cs = n+1-c.length + credit n (cs.erase c) := by
  induction cs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases k : x = c
    · subst x
      rw [List.erase_cons_head]
      rfl
    have e := ih ((List.mem_cons.mp m).resolve_left (Ne.symm k))
    rw [List.erase_cons_tail (show ¬(x == c) = true by simpa using k)]
    change (n+1-x.length) + credit n xs = _ + ((n+1-x.length) + credit n _)
    rw [e,Nat.add_left_comm]

theorem sub (n : Nat) {cs ds : Codes} (d : cs.Nodup) (h : cs ⊆ ds) :
    credit n cs ≤ credit n ds := by
  induction cs generalizing ds with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    obtain ⟨f,d⟩ := List.nodup_cons.mp d
    rw [erase n (h List.mem_cons_self)]
    apply Nat.add_le_add_left
    apply ih d
    intro x m
    have ne : x ≠ c := fun e => f (e ▸ m)
    exact (List.mem_erase_of_ne ne).mpr (h (List.mem_cons_of_mem _ m))

def cost (cs : Codes) := (cs.map List.length).sum

theorem charge (cs : Codes) : cs.length * 7 ≤ cost cs + credit 6 cs := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    change (cs.length+1)*7 ≤ c.length + cost cs + ((6+1-c.length) + credit 6 cs)
    omega

theorem lower (f : Setting → α → Bool) (t : Tree α) (ok : Solves f t)
    (sample : List Setting) (d : (sample.map key).Nodup) (n : sample.length = 54) :
    314 ≤ cost (sample.map fun h => trace f h t) := by
  let cs := sample.map fun h => trace f h t
  have distinct : cs.Nodup := List.pairwise_map.mpr
    ((List.pairwise_map.mp d).imp (fun ne eq => ne (ok _ _ eq)))
  have incl : cs ⊆ leaves t := by
    intro c k
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp k
    exact DeclAdaptive.seen f h t
  have le := Nat.le_trans (sub 6 distinct incl) (budget t 6)
  have count : cs.length = 54 := by simp [cs,n]
  have z := charge cs
  rw [count] at z
  change 314 ≤ cost cs
  omega

/-- Choose one setting for each behavior, irrespective of how many
settings have that behavior. -/
def pick (a : DeclScopeChoice.Key) : Setting :=
  (settings.find? fun h => key h == a).getD ⟨DeclOrders.catalog,DeclIntervention.strict⟩

def sample := keys.map pick

theorem representatives : sample.map key = keys := by
  rw [sample,List.map_map]
  refine Eq.trans (b := keys.map id) (List.map_congr_left ?_) (by simp)
  intro a m
  obtain ⟨h,mem,e⟩ := List.mem_map.mp ((Unknown.mem_unique ..).mp m)
  have ne : (settings.find? fun t => key t == a) ≠ none := by
    rw [ne_eq,List.find?_eq_none]
    intro k
    exact k h mem (by simp [e])
  obtain ⟨t,k⟩ := Option.ne_none_iff_exists'.mp ne
  have v := List.find?_some k
  simp only [Function.comp_def,pick,k,Option.getD_some]
  exact beq_iff_eq.mp v

theorem achieved :
    cost (sample.map fun h => trace ask h plan) = 314 := by
  have e : ask = predict := funext fun h => funext (DeclSurvey.observed h)
  rw [e]
  decide +kernel

theorem optimal (f : Setting → α → Bool) (t : Tree α) (ok : Solves f t) :
    cost (sample.map fun h => trace ask h plan) ≤ cost (sample.map fun h => trace f h t) := by
  rw [achieved]
  exact lower f t ok sample (by rw [representatives]; exact Unknown.nodup _)
    (by rw [sample,List.length_map,DeclAdaptive.counts.2])

end Panini.Whole.DeclMean
