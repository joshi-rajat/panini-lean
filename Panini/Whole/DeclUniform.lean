import Panini.Whole.DeclMean
import Panini.Whole.DeclReportTests

/-!
# Average query cost with equal weight on the 96 settings

Every setting contributes one transcript, even when two settings
have the same behavior. A leaf can only contain settings of one
behavior. The larger this class, the less we charge per setting.
-/

namespace Panini.Whole.DeclUniform
open DeclAdaptive (Tree Solves trace settings ask)
open DeclIntervention (Setting)
open DeclScopeChoice (key Key)
open DeclSurvey (Probe predict)
open DeclMean (cost)

def multiplicity (k : Key) := (settings.filter fun h => key h == k).length

def price (m : Nat) := if m ≤ 1 then 8 else if m ≤ 2 then 7 else 6

def fee (h : Setting) := price (multiplicity (key h))

theorem inventory :
    (settings.map fee).sum = 672 ∧ ∀ h ∈ settings, multiplicity (key h) ≤ 4 := by
  decide +kernel

def budget (d : Nat) := if d ≤ 7 then 2^(7-d) else 0

theorem halves (d : Nat) : budget (d+1) + budget (d+1) ≤ budget d := by
  by_cases e : d < 7
  · simp only [budget,if_pos (show d+1 ≤ 7 by omega),if_pos (show d ≤ 7 by omega)]
    rw [show 7-d = (7-(d+1))+1 by omega,Nat.pow_succ,Nat.mul_two]
    exact Nat.le_refl _
  · rw [budget,if_neg (by omega)]
    exact Nat.zero_le _

theorem unit (m d : Nat) (small : m ≤ 4) : m * (price m - d) ≤ budget d := by
  by_cases h : d < 8
  · have check : ∀ n ∈ List.range 5, ∀ k ∈ List.range 8, n * (price n - k) ≤ budget k := by
      decide
    exact check m (List.mem_range.mpr (by omega)) d (List.mem_range.mpr h)
  · have e : price m ≤ d := by
      unfold price
      split
      · omega
      · split <;> omega
    rw [Nat.sub_eq_zero_of_le e,Nat.mul_zero]
    exact Nat.zero_le _

variable {α : Type} (f : Setting → α → Bool)

def remaining (t : Tree α) (d : Nat) (hs : List Setting) :=
  (hs.map fun h => fee h - (d + (trace f h t).length)).sum

def Resolves (t : Tree α) (hs : List Setting) :=
  ∀ h ∈ hs, ∀ u ∈ hs, trace f h t = trace f u t → key h = key u

theorem leaf (d : Nat) (hs : List Setting) (sub : hs.Sublist settings)
    (ok : Resolves f .stop hs) : remaining f .stop d hs ≤ budget d := by
  cases hs with
  | nil => exact Nat.zero_le _
  | cons h hs =>
    have same (u : Setting) (m : u ∈ h :: hs) := ok u m h List.mem_cons_self rfl
    have k := (sub.filter (fun u => key u == key h)).length_le
    rw [List.filter_eq_self.mpr (fun u m => beq_iff_eq.mpr (same u m))] at k
    have e : (h :: hs).map (fun u => fee u - (d + (trace f u .stop).length)) =
        (h :: hs).map (fun _ => fee h - d) := by
      apply List.map_congr_left
      intro u m
      simp [fee,same u m,trace]
    rw [remaining,e,List.map_const',List.sum_replicate_nat]
    exact Nat.le_trans (Nat.mul_le_mul_right _ k)
      (unit _ _ (inventory.2 h (sub.subset List.mem_cons_self)))

theorem branch (p : α) (y n : Tree α) (d : Nat) (hs : List Setting) :
    remaining f (.ask p y n) d hs =
      remaining f y (d+1) (hs.filter fun h => f h p) +
      remaining f n (d+1) (hs.filter fun h => !f h p) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    unfold remaining at ih ⊢
    cases e : f h p <;>
      simp only [List.map_cons,List.sum_cons,List.filter_cons,trace,e,
        Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,
        List.length_cons] at ih ⊢ <;> omega

theorem credit (t : Tree α) (d : Nat) (hs : List Setting) (sub : hs.Sublist settings)
    (ok : Resolves f t hs) : remaining f t d hs ≤ budget d := by
  induction t generalizing d hs with
  | stop => exact leaf f d hs sub ok
  | ask p y n left right =>
    rw [branch]
    apply Nat.le_trans _ (halves d)
    apply Nat.add_le_add
    · apply left _ _ (List.filter_sublist.trans sub)
      intro a m b k e
      obtain ⟨m,r⟩ := List.mem_filter.mp m
      obtain ⟨k,s⟩ := List.mem_filter.mp k
      exact ok a m b k (by simp [trace,r,s,e])
    · apply right _ _ (List.filter_sublist.trans sub)
      intro a m b k e
      obtain ⟨m,r⟩ := List.mem_filter.mp m
      obtain ⟨k,s⟩ := List.mem_filter.mp k
      simp only [Bool.not_eq_true'] at r s
      exact ok a m b k (by simp [trace,r,s,e])

theorem lower (t : Tree α) (ok : Solves f t) :
    544 ≤ cost (settings.map fun h => trace f h t) := by
  have bill (hs : List Setting) : (hs.map fee).sum ≤
      cost (hs.map fun h => trace f h t) + remaining f t 0 hs := by
    induction hs with
    | nil => exact Nat.zero_le _
    | cons h hs ih =>
      unfold cost remaining at ih ⊢
      simp only [List.map_cons,List.sum_cons,Nat.zero_add] at ih ⊢
      omega
  have c := credit f t 0 settings (.refl _) (fun a _ b _ => ok a b)
  have b := bill settings
  rw [inventory.1] at b
  change _ ≤ 128 at c
  omega


/-- First find the priority behavior. Then ask whether the later
exception is licensed, and only if it is, test the sighting too. -/
def plan : Tree Probe :=
  let scope : Tree Probe := .ask .late (.ask .early .stop .stop) .stop
  let ld : Tree Probe := .ask .ld scope scope
  let iu : Tree Probe := .ask .iu scope scope
  let left : Tree Probe := .ask .lu (.ask .il ld iu) (.ask .iu ld (.ask .il ld scope))
  let right : Tree Probe := .ask .lu (.ask .iu (.ask .il scope ld) ld) (.ask .il iu ld)
  .ask .id left right

theorem depth : DeclAdaptive.depth plan = 7 := by decide

private theorem check : ∀ h ∈ settings, ∀ t ∈ settings,
    trace predict h plan = trace predict t plan → key h = key t := by
  decide +kernel

theorem identifies : Solves ask plan := by
  have e : ask = predict := funext fun h => funext (DeclSurvey.observed h)
  rw [e]
  exact fun h t => check h (DeclAdaptive.all_settings _) t (DeclAdaptive.all_settings _)

theorem achieved :
    cost (settings.map fun h => trace ask h plan) = 544 ∧
    cost (settings.map fun h => trace ask h DeclAdaptive.plan) = 560 := by
  have e : ask = predict := funext fun h => funext (DeclSurvey.observed h)
  rw [e]
  decide +kernel

theorem optimal (t : Tree α) (ok : Solves f t) :
    cost (settings.map fun h => trace ask h plan) ≤
    cost (settings.map fun h => trace f h t) := by
  rw [achieved.1]
  exact lower f t ok

def decode (answers : List Bool) :=
  settings.find? fun h => trace predict h plan == answers

theorem lookup (h : Setting) :
    ∃ t, decode (trace ask h plan) = some t ∧ key t = key h := by
  have e : ask = predict := funext fun u => funext (DeclSurvey.observed u)
  have ne : decode (trace ask h plan) ≠ none := by
    rw [decode,ne_eq,List.find?_eq_none]
    intro k
    exact k h (DeclAdaptive.all_settings h) (by rw [e]; simp)
  obtain ⟨t,k⟩ := Option.ne_none_iff_exists'.mp ne
  have m := List.find?_some k
  rw [← e] at m
  exact ⟨t,k,identifies t h (beq_iff_eq.mp m)⟩

-- connects: Panini.Whole.DeclReportTests | Panini.Whole.DeclSurvey | predicts | The answers in the interview with a total cost of 544 predict any new binary test of a set of reports.
theorem predicts {h t : Setting} (k : decode (trace ask h plan) = some t)
    (w : DeclReportTests.Test) : DeclReportTests.ask t w = DeclReportTests.ask h w := by
  obtain ⟨u,m,e⟩ := lookup h
  obtain rfl := Option.some.inj (m.symm.trans k)
  exact (DeclReportTests.classify ..).mpr e w

end Panini.Whole.DeclUniform
