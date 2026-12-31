import Panini.Whole.GatiVedic
import Panini.Whole.Parallel

/-!
# Both sides of a governing action

Input order is reading order. In particular an imitation's immediate
successor is derived before the left side is reversed for the placement
scan. The supplied verb token is the pre-sandhi form at the boundary.
-/

namespace Panini.Whole.Gati
open Batch Certified.Particles
open B017 (Register)

structure Span where
  action : Action
  verb : String
  before : List Word
  after : List Word

def text (xs : List Word) := xs.map (fun w => spelling w.item)

def prepare (a : Action) (b : Bool) (tail : List String) :
    List Word → List Site × List String
  | [] => ([],tail)
  | x :: xs =>
    let p := prepare a b tail xs
    (⟨x,a,b,p.2⟩ :: p.1, spelling x.item :: p.2)

theorem context (a : Action) (b : Bool) (tail : List String) (xs : List Word) :
    (prepare a b tail xs).2 = text xs ++ tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [prepare,text] at ih ⊢; exact ih

theorem following (a : Action) (b : Bool) (tail : List String) (l : List Word)
    (x : Word) (r : List Word) :
    (prepare a b tail (l ++ x :: r)).1[l.length]? =
      some ⟨x,a,b,text r ++ tail⟩ := by
  induction l with
  | nil => simp [prepare,context]
  | cons y ys ih => simpa [prepare] using ih

theorem echo_at (a : Action) (b : Bool) (tail : List String) (l : List Word)
    (x : Word) (r : List Word) (s : Site)
    (h : (prepare a b tail (l ++ x :: r)).1[l.length]? = some s) :
    Rule.echo ∈ sources (request s) true ↔ a.node ∈ x.related ∧
      (∃ w, x.item = .imitation w) ∧ (text r ++ tail).head? ≠ some "iti" := by
  rw [following] at h
  obtain rfl := Option.some.inj h
  rw [sources_iff]
  simp only [Holds,echoSpec,marked,issue,request,attached,← List.mem_iff_append,and_true]
  cases text r ++ tail <;> simp

def left (x : Span) :=
  (prepare x.action true (x.verb :: text x.after) x.before).1.reverse

def right (x : Span) := (prepare x.action false [] x.after).1

def rows (reg : Register) (b : Bool) (xs : List Site) :=
  if reg = .ordinary then enumerate b xs else vedic xs

theorem rows_iff (reg : Register) (b : Bool) (xs : List Site) (rs : List Result) :
    rs ∈ rows reg b xs ↔ Reading reg b xs rs := by
  cases reg
  · exact enumerate_iff ..
  · exact vedic_iff ..

theorem no_repeat (reg : Register) (b : Bool) (xs : List Site) :
    (rows reg b xs).Nodup := by
  cases reg
  · exact distinct ..
  · exact unique ..

def Open (reg : Register) (b : Bool) (xs : List Site) :=
  reg = .vedic ∨ ¬∃ e, Reason b xs e

theorem accepts (reg : Register) (b : Bool) (xs : List Site) :
    Open reg b xs ↔ (rows reg b xs) ≠ [] := by
  cases reg
  · simp [Open,rows,reason]
  · simp only [Open,true_or,rows,reduceCtorEq,if_false]
    rw [← List.length_pos_iff,population]
    exact iff_of_true trivial (Nat.pow_pos (by decide))

def side (reg : Register) (b : Bool) : Pass (List Site) (List Bool) (List Result) where
  accepts := Open reg b
  allows xs vs rs := Reading reg b xs rs ∧ rs.map Result.verbal = vs
  run xs := (rows reg b xs).map fun rs => (rs.map Result.verbal,rs)
  checked xs vs rs := by simp [List.mem_map,rows_iff]
  progress xs := by
    rw [accepts]
    constructor
    · intro p
      obtain ⟨rs,t⟩ := List.exists_mem_of_ne_nil _ p
      exact ⟨_,rs,(rows_iff ..).mp t,rfl⟩
    · rintro ⟨_,rs,t,_⟩ h
      have k := (rows_iff ..).mpr t
      rw [h] at k
      contradiction

def analyze (reg : Register) := (side reg true).both (side reg false) left right

theorem full (reg : Register) (x : Span) (l r : List Result) :
    (l,r) ∈ (analyze reg).outputs x ↔
      Reading reg true (left x) l ∧ Reading reg false (right x) r := by
  rw [Pass.realizes]
  exact ⟨fun ⟨_,p,q⟩ => ⟨p.1,q.1⟩,fun ⟨p,q⟩ => ⟨(_,_),⟨p,rfl⟩,q,rfl⟩⟩

end Panini.Whole.Gati
