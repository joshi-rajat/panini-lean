import Panini.Whole.Interleave
import Panini.Whole.Stages

/-!
# Schedules for two decisions on each of two words

A side indicates which word gets the next step. Selection on that
word always precedes its inflection. A prefix choosing either side
can only continue at a state where the next stage has a valid input.
-/

namespace Panini.Whole.Stages
open Integration Interleave
open Side (left right)

def six : List (List Side) :=
  [[.left,.left,.right,.right],[.left,.right,.left,.right],[.left,.right,.right,.left],
   [.right,.left,.left,.right],[.right,.left,.right,.left],[.right,.right,.left,.left]]

theorem six_distinct : six.Nodup ∧ six.length = 6 := by decide

theorem orders (o : List Side) : Fits o 2 2 ↔ o ∈ six := by
  constructor
  · intro h
    cases h <;> rename_i h <;> cases h <;> rename_i h <;> cases h <;>
      rename_i h <;> cases h <;> rename_i h <;> cases h <;> decide
  · simp only [six,List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> repeat constructor

variable {I A M B O : Type}
variable {p : Pass I A M} {q : Pass M B O}
variable (safe : p.Feeds q)

def both (safe : p.Feeds q) := Interleave.system (system safe) (system safe)

def start (p : Pass I A M) (q : Pass M B O) (x y : I)
    (hx : p.accepts x) (hy : p.accepts y) : State p q × State p q :=
  (.start x hx,.start y hy)

abbrev Result (A M B O : Type) := (A × M × B) × O
abbrev Schedule (p : Pass I A M) (q : Pass M B O) :=
  Interleave.Trace (State p q) (State p q) Phase Phase

def Scheduled (safe : p.Feeds q) {x y : I} (hx : p.accepts x) (hy : p.accepts y)
    (u v : Result A M B O) (o : List Side) :=
  ∃ tr, (tr,(finish p q u,finish p q v)) ∈ Engine.runs (both safe) (start p q x y hx hy) ∧
    order tr = o

-- connects: Panini.Whole.Interleave | Panini.Whole.Stages | scheduled | The exact local decisions survive every legal interleaving, including the two serial orders.
theorem scheduled {x y : I} (hx : p.accepts x) (hy : p.accepts y)
    (u v : Result A M B O) (o : List Side) :
    Scheduled safe hx hy u v o ↔
      u ∈ (p.chain q safe).run x ∧ v ∈ (p.chain q safe).run y ∧ o ∈ six := by
  have c := Interleave.all_orders (implements safe) (implements safe)
    (.start x hx) (finish p q u) (.start y hy) (finish p q v)
  rw [← completes safe x hx u,← completes safe y hy v,← orders]
  constructor
  · rintro ⟨tr,k,rfl⟩
    obtain ⟨a,b,f⟩ := (c _ _ _).mp ⟨tr,k,rfl,rfl,rfl⟩
    rw [trace_length safe a,trace_length safe b] at f
    exact ⟨⟨_,a⟩,⟨_,b⟩,f⟩
  · rintro ⟨⟨l,a⟩,⟨r,b⟩,f⟩
    have k : Fits o l.length r.length := by rw [trace_length safe a,trace_length safe b]; exact f
    obtain ⟨tr,e,_,_,z⟩ := (c _ _ _).mpr ⟨a,b,k⟩
    exact ⟨tr,e,z⟩

include safe in
theorem no_loop (states : Nat → State p q × State p q) :
    ¬∀ n, ∃ r, (Interleave.rules (rules p q) (rules p q)).step
        (states n) r (states (n+1)) :=
  (Interleave.implements (implements safe) (implements safe)).no_infinite_path states

theorem finished {x y : I} (hx : p.accepts x) (hy : p.accepts y)
    {tr : Schedule p q} {t}
    (m : (tr,t) ∈ Engine.runs (both safe) (start p q x y hx hy)) :
    tr.length = 4 ∧ order tr ∈ six ∧
    ∃ u v, t = (finish p q u,finish p q v) ∧
      u ∈ (p.chain q safe).run x ∧ v ∈ (p.chain q safe).run y := by
  obtain ⟨a,b⟩ := projects
    ((Interleave.implements (implements safe) (implements safe)).exact_runs _ _ _ |>.mp m)
  have l := ((implements safe).exact_runs _ _ _).mpr a
  have r := ((implements safe).exact_runs _ _ _).mpr b
  have k := fits tr
  have e := length tr
  change (first tr, t.1) ∈ Engine.runs (system safe) (.start x hx) at l
  change (Interleave.second tr, t.2) ∈ Engine.runs (system safe) (.start y hy) at r
  rw [trace_length safe l,trace_length safe r] at k e
  obtain ⟨a₁,m₁,b₁,z₁,_,h₁,f₁,_⟩ := (full safe _ _ _ _).mp l
  obtain ⟨a₂,m₂,b₂,z₂,_,h₂,f₂,_⟩ := (full safe _ _ _ _).mp r
  exact ⟨e,(orders _).mp k,((a₁,m₁,b₁),z₁),((a₂,m₂,b₂),z₂),Prod.ext f₁ f₂,h₁,h₂⟩

theorem continue_prefix {x y : I} (hx : p.accepts x) (hy : p.accepts y)
    {tr : Schedule p q} {t}
    (m : (Interleave.rules (rules p q) (rules p q)).Prefix (start p q x y hx hy) tr t) :
    ∃ rest u, tr.length + rest.length = 4 ∧
      (tr ++ rest,u) ∈ Engine.runs (both safe) (start p q x y hx hy) := by
  obtain ⟨rest,u,_,k⟩ :=
    (Interleave.implements (implements safe) (implements safe)).extend m
  exact ⟨rest,u,by simpa using (finished safe hx hy k).1,k⟩

end Panini.Whole.Stages
