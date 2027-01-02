import Panini.Whole.DeclScopeChoice
import Panini.Whole.DeclSurvey

/-!
# Six adaptive yes-or-no observations suffice and are necessary

There are four switch settings and 24 priority orders, but only
54 distinguishable behaviors. Questions are linked texts together
with their event facts. A question returns only existence of a
reading. The lower bound even allows arbitrary yes-or-no questions.
-/

namespace Panini.Whole.DeclAdaptive
open DeclIntervention (Setting Question answer)
open DeclScopeChoice (key Key)
open DeclSurvey (Probe query predict)

def settings : List Setting :=
  DeclOrders.ranks.flatMap fun x => DeclSurvey.policies.map fun g => ⟨x,g⟩

theorem all_settings (h : Setting) : h ∈ settings :=
  List.mem_flatMap.mpr ⟨h.order,DeclOrders.all_ranks _,
    List.mem_map.mpr ⟨h.policy,DeclSurvey.policies_all _,rfl⟩⟩

def keys := Unknown.unique (settings.map key)

theorem counts : settings.length = 96 ∧ keys.length = 54 := by decide +kernel

/-- A way to tally a lower bound without selecting any particular
representatives of the equivalence classes. -/
theorem bound {A B : Type} [DecidableEq A] [DecidableEq B]
    (domain : List A) (labels : List B) (out : Setting → B) (code : Setting → A)
    (nd : domain.Nodup) (present : ∀ a ∈ domain, ∃ h, code h = a)
    (seen : ∀ h, out h ∈ labels)
    (separate : ∀ h t, out h = out t → code h = code t) :
    domain.length ≤ labels.length := by
  let pick (b : B) := (settings.find? fun h => out h == b).map code
  have cover : domain ⊆ labels.filterMap pick := by
    intro a m
    obtain ⟨h,rfl⟩ := present a m
    refine List.mem_filterMap.mpr ⟨out h,seen h,?_⟩
    have e : (settings.find? fun t => out t == out h) ≠ none := by
      rw [ne_eq,List.find?_eq_none]
      intro k
      exact k h (all_settings h) (by simp)
    obtain ⟨t,k⟩ := Option.ne_none_iff_exists'.mp e
    have k0 := List.find?_some k
    have eq := separate t h (beq_iff_eq.mp k0)
    simp [pick,k,eq]
  exact Nat.le_trans (Capacity.bound_by_cover nd _ cover) (List.length_filterMap_le ..)

inductive Tree (α : Type) where
  | stop
  | ask (q : α) (yes no : Tree α)

variable {α : Type}

def trace (ask : Setting → α → Bool) (h : Setting) : Tree α → List Bool
  | .stop => []
  | .ask q y n =>
    let b := ask h q
    b :: (if b then trace ask h y else trace ask h n)

def depth : Tree α → Nat
  | .stop => 0
  | .ask _ y n => max (depth y) (depth n) + 1

def leaves : Tree α → List (List Bool)
  | .stop => [[]]
  | .ask _ y n => (leaves y).map (true :: ·) ++ (leaves n).map (false :: ·)

theorem seen (ask : Setting → α → Bool) (h : Setting) (t : Tree α) :
    trace ask h t ∈ leaves t := by
  induction t with
  | stop => simp [trace,leaves]
  | ask q y n a b => cases u : ask h q <;> simp [trace,leaves,u,a,b]

theorem size (t : Tree α) : (leaves t).length ≤ 2^depth t := by
  induction t with
  | stop => exact Nat.le_refl _
  | ask q y n a b =>
    rw [leaves,List.length_append,List.length_map,List.length_map,depth,Nat.pow_succ,Nat.mul_two]
    exact Nat.add_le_add (Nat.le_trans a (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..)))
      (Nat.le_trans b (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..)))

def Solves (ask : Setting → α → Bool) (t : Tree α) :=
  ∀ h j, trace ask h t = trace ask j t → key h = key j

theorem lower (ask : Setting → α → Bool) (t : Tree α) (solves : Solves ask t) :
    6 ≤ depth t := by
  have le := bound keys (leaves t) (fun h => trace ask h t) key (Unknown.nodup _)
    (fun a m => by obtain ⟨h,_,e⟩ := List.mem_map.mp ((Unknown.mem_unique ..).mp m); exact ⟨h,e⟩) (fun h => seen ask h t) solves
  have k := Nat.le_trans le (size t)
  rw [counts.2] at k
  apply Decidable.byContradiction
  intro h
  have small := Nat.pow_le_pow_right (n := 2) (by decide) (show depth t ≤ 5 by omega)
  exact (by decide : ¬54 ≤ 2^5) (Nat.le_trans k small)

/-- An affirmative first answer means D outranks I. The next text
tests both L against I and the later licensing of the river name.
Which spelling we use for this test depends on that first answer. -/
def plan : Tree Probe :=
  let single (p : Probe) : Tree Probe := .ask p .stop .stop
  let twice (p : Probe) (t : Tree Probe) : Tree Probe := .ask p t t
  let lu := single .lu
  let ld := single .ld
  let lex := Tree.ask .late (single .early) .stop
  let afterL := twice .early (twice .ld (.ask .iu lu .stop))
  let afterI := twice .early (twice .ld (.ask .iu .stop lu))
  let left := Tree.ask .iu (.ask .il (twice .ld lu) lex)
    (.ask .late (twice .early lu) (.ask .il ld lu))
  let right := Tree.ask .iu (.ask .late (twice .early lu) (.ask .il lu ld))
    (.ask .il lex (twice .ld lu))
  .ask .id (.ask .midL afterL left) (.ask .midI afterI right)

def ask (h : Setting) (p : Probe) := answer h (query p)

theorem depth_six : depth plan = 6 := by decide

private theorem check : ∀ h ∈ settings, ∀ j ∈ settings,
    trace predict h plan = trace predict j plan → key h = key j := by
  decide +kernel

theorem upper : Solves ask plan := by
  have e : ask = predict := funext fun h => funext (DeclSurvey.observed h)
  rw [e]
  exact fun h j => check h (all_settings h) j (all_settings j)

theorem classify (h t : Setting) :
    (∀ w : Question, answer h w = answer t w) ↔ key h = key t := by
  constructor
  · intro e
    have eq (u : Tree Probe) : trace ask h u = trace ask t u := by
      induction u with
      | stop => rfl
      | ask p y n a b => simp only [trace,ask,e,a,b]
    exact upper h t (eq plan)
  · exact DeclScopeChoice.same

end Panini.Whole.DeclAdaptive
