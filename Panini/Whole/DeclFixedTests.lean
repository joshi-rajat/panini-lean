import Panini.Whole.DeclAdaptive

/-!
# Why a fixed list of tests needs a seventh observation

On each test there are two possibilities. Some priority succeeds with
the strict policy, in which case no priority can detect a lexical
switch. Or every priority fails under the strict policy, in which case
that test cannot distinguish orders at the strict setting. Apply the
binary counting argument separately to the disjoint sets of tests.
The counting step works for any binary observations with this
separation property.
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

namespace Binary

variable {α : Type} (ask : Setting → α → Bool) (active : α → Bool)

/-- An inactive test cannot see the order under strict scope.
An active test cannot see the scope at the catalog order. -/
structure Split : Prop where
  inactive : ∀ w, active w ≠ true → ∀ x y, ask ⟨x,strict⟩ w = ask ⟨y,strict⟩ w
  activeAtCatalog : ∀ w, active w = true → ∀ g d, ask ⟨catalog,g⟩ w = ask ⟨catalog,d⟩ w

def Identifies (qs : List α) :=
  ∀ h t, (∀ w ∈ qs, ask h w = ask t w) → key h = key t

theorem occurs (qs : List α) (h : Setting) :
    qs.map (ask h) ∈ vectors qs.length := by
  induction qs with
  | nil => simp [vectors]
  | cons q qs ih => cases e : ask h q <;> simp [vectors,e,ih]

variable {qs : List α}

theorem five (sp : Split ask active) (solves : Identifies ask qs) : 5 ≤ (qs.filter active).length := by
  have le := bound DeclOrders.signatures (vectors (qs.filter active).length)
    (fun h => (qs.filter active).map (ask ⟨h.order,strict⟩))
    (fun h => signature h.order) DeclOrders.eighteen.1 (by
      intro a m
      obtain ⟨x,rfl⟩ := (DeclOrders.signatures_iff ..).mp m
      exact ⟨⟨x,strict⟩,rfl⟩) (fun _ => occurs ..) (by
      intro h t e
      have k : key ⟨h.order,strict⟩ = key ⟨t.order,strict⟩ := by
        apply solves
        intro w m
        by_cases b : active w = true
        · exact List.map_inj_left.mp e w (List.mem_filter.mpr ⟨m,b⟩)
        · exact sp.inactive w b _ _
      exact (Prod.mk.inj k).1)
  rw [DeclOrders.eighteen.2,size] at le
  apply Decidable.byContradiction
  intro h
  have k := Nat.pow_le_pow_right (n := 2) (by decide)
    (show (qs.filter active).length ≤ 4 by omega)
  exact (by decide : ¬18 ≤ 2^4) (Nat.le_trans le k)

theorem two (sp : Split ask active) (solves : Identifies ask qs) : 2 ≤ (qs.filter (fun w => !active w)).length := by
  have le := bound [strict,later,both] (vectors (qs.filter (fun w => !active w)).length)
    (fun h => (qs.filter (fun w => !active w)).map (ask ⟨catalog,h.policy⟩))
    (fun h => normalize h.policy) (by decide) (by
      intro a m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      exact ⟨⟨catalog,a⟩,by rcases m with rfl|rfl|rfl <;> rfl⟩)
    (fun _ => occurs ..) (by
      intro h t e
      have k : key ⟨catalog,h.policy⟩ = key ⟨catalog,t.policy⟩ := by
        apply solves
        intro w m
        by_cases b : active w = true
        · exact sp.activeAtCatalog w b _ _
        · exact List.map_inj_left.mp e w (List.mem_filter.mpr ⟨m,by simp [b]⟩)
      exact (Prod.mk.inj k).2)
  rw [size] at le
  apply Decidable.byContradiction
  intro h
  have k := Nat.pow_le_pow_right (n := 2) (by decide)
    (show (qs.filter (fun w => !active w)).length ≤ 1 by omega)
  exact (by decide : ¬3 ≤ 2^1) (Nat.le_trans le k)

theorem partition (qs : List α) :
    (qs.filter active).length + (qs.filter (fun w => !active w)).length = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases e : active q <;> simp only [List.filter_cons,
      e,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,List.length_cons] <;> omega


theorem lower (sp : Split ask active) (h : Identifies ask qs) : 7 ≤ qs.length := by
  have a := five ask active sp h
  have b := two ask active sp h
  have c := partition active qs
  omega

end Binary

theorem separation : Binary.Split answer live := by
  constructor
  · intro w b x y
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun v => False.elim (b ((live_iff w).mpr ⟨_,v⟩)),
      fun v => False.elim (b ((live_iff w).mpr ⟨_,v⟩))⟩
  · intro w b g d
    obtain ⟨_,v⟩ := (live_iff w).mp b
    exact DeclScopeChoice.independent v ..

variable {qs : List Question}

theorem five (solves : Solves qs) : 5 ≤ (qs.filter live).length :=
  Binary.five _ _ separation solves

theorem two (solves : Solves qs) : 2 ≤ (qs.filter silent).length :=
  Binary.two _ _ separation solves

theorem split (qs : List Question) :
    (qs.filter live).length + (qs.filter silent).length = qs.length :=
  Binary.partition live qs

-- connects: Panini.Whole.DeclScopeChoice | Panini.Whole.DeclAdaptive | lower | The lexical contrast separates the possible questions into two disjoint groups and forces different information bounds.
theorem lower (h : Solves qs) : 7 ≤ qs.length :=
  Binary.lower _ _ separation h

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
