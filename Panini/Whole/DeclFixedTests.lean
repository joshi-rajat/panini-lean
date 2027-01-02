import Panini.Whole.DeclAdaptive

/-!
# Why a fixed list of tests needs a seventh observation

On each test there are two possibilities. Some priority succeeds with
the strict policy, in which case no priority can detect a lexical
switch. Or every priority fails under the strict policy, in which case
that test cannot distinguish orders at the strict setting. Apply the
binary counting argument separately to the disjoint sets of tests.
-/

namespace Panini.Whole.DeclFixedTests
open DeclAdaptive (bound)
open DeclIntervention (Setting Question answer strict later both normalize)
open DeclScopeChoice (key)
open DeclOrders (Rank catalog signature)
open DeclRiverScope (Policy)

def Solves (qs : List Question) :=
  ∀ h t, (∀ w ∈ qs, answer h w = answer t w) → key h = key t

def vectors : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (vectors k).map (true :: ·) ++ (vectors k).map (false :: ·)

theorem size (n : Nat) : (vectors n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [vectors,ih,Nat.pow_succ,Nat.mul_two]

theorem present (qs : List Question) (h : Setting) :
    qs.map (answer h) ∈ vectors qs.length := by
  induction qs with
  | nil => simp [vectors]
  | cons q qs ih => cases e : answer h q <;> simp [vectors,e,ih]

def live (w : Question) := DeclOrders.ranks.any fun x => answer ⟨x,strict⟩ w

def silent (w : Question) := !live w

theorem live_iff (w : Question) :
    live w = true ↔ ∃ x, answer ⟨x,strict⟩ w = true := by
  rw [live,List.any_eq_true]
  exact ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,DeclOrders.all_ranks _,h⟩⟩

variable {qs : List Question}

theorem five (solves : Solves qs) : 5 ≤ (qs.filter live).length := by
  have le := bound DeclOrders.signatures (vectors (qs.filter live).length)
    (fun h => (qs.filter live).map (answer ⟨h.order,strict⟩))
    (fun h => signature h.order) DeclOrders.eighteen.1 (by
      intro a m
      obtain ⟨x,rfl⟩ := (DeclOrders.signatures_iff ..).mp m
      exact ⟨⟨x,strict⟩,rfl⟩) (fun _ => present ..) (by
      intro h t e
      have k : key ⟨h.order,strict⟩ = key ⟨t.order,strict⟩ := by
        apply solves
        intro w m
        by_cases b : live w = true
        · exact List.map_inj_left.mp e w (List.mem_filter.mpr ⟨m,b⟩)
        · apply Bool.eq_iff_iff.mpr
          exact ⟨fun v => False.elim (b ((live_iff w).mpr ⟨_,v⟩)),
            fun v => False.elim (b ((live_iff w).mpr ⟨_,v⟩))⟩
      exact (Prod.mk.inj k).1)
  rw [DeclOrders.eighteen.2,size] at le
  apply Decidable.byContradiction
  intro h
  have k := Nat.pow_le_pow_right (n := 2) (by decide)
    (show (qs.filter live).length ≤ 4 by omega)
  exact (by decide : ¬18 ≤ 2^4) (Nat.le_trans le k)

theorem two (solves : Solves qs) : 2 ≤ (qs.filter silent).length := by
  have le := bound [strict,later,both] (vectors (qs.filter silent).length)
    (fun h => (qs.filter silent).map (answer ⟨catalog,h.policy⟩))
    (fun h => normalize h.policy) (by decide) (by
      intro a m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      exact ⟨⟨catalog,a⟩,by rcases m with rfl|rfl|rfl <;> rfl⟩)
    (fun _ => present ..) (by
      intro h t e
      have k : key ⟨catalog,h.policy⟩ = key ⟨catalog,t.policy⟩ := by
        apply solves
        intro w m
        by_cases b : live w = true
        · obtain ⟨_,v⟩ := (live_iff w).mp b
          exact DeclScopeChoice.independent v ..
        · exact List.map_inj_left.mp e w (List.mem_filter.mpr ⟨m,by simp [silent,b]⟩)
      exact (Prod.mk.inj k).2)
  rw [size] at le
  apply Decidable.byContradiction
  intro h
  have k := Nat.pow_le_pow_right (n := 2) (by decide)
    (show (qs.filter silent).length ≤ 1 by omega)
  exact (by decide : ¬3 ≤ 2^1) (Nat.le_trans le k)

theorem split (qs : List Question) :
    (qs.filter live).length + (qs.filter silent).length = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases e : live q <;> simp only [List.filter_cons,show silent q = !live q from rfl,
      e,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,List.length_cons] <;> omega

-- connects: Panini.Whole.DeclScopeChoice | Panini.Whole.DeclAdaptive | lower | The lexical contrast separates the possible questions into two disjoint groups and forces different information bounds.
theorem lower (h : Solves qs) : 7 ≤ qs.length := by
  have a := five h
  have b := two h
  have c := split qs
  omega

open DeclSurvey (Probe query predict)

def probes : List Probe := [.il,.id,.iu,.ld,.lu,.late,.early]

def fixed := probes.map query

theorem length : fixed.length = 7 := rfl

private theorem checked : ∀ h ∈ DeclAdaptive.settings, ∀ t ∈ DeclAdaptive.settings,
    probes.map (predict h) = probes.map (predict t) → key h = key t := by
  decide +kernel

theorem upper : Solves fixed := by
  intro h t agrees
  apply checked h (DeclAdaptive.all_settings h) t (DeclAdaptive.all_settings t)
  apply List.map_congr_left
  intro p m
  rw [← DeclSurvey.observed,← DeclSurvey.observed]
  exact agrees _ (List.mem_map_of_mem m)

end Panini.Whole.DeclFixedTests
