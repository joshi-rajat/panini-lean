import Panini.Whole.Sentence

/-!
# Exactly what is identifiable from a joined clause?

Take raw counts, including zero, and one choice of voice. Two inputs share
a finished spelling precisely if their voices agree and both pairs of
counts belong to the same nonzero grammatical number classes. The inverse
cannot recover the exact cardinality of a plural.
-/

namespace Panini.Whole.Frame
open Grammar Batch Integration
open Clause (Reading)
open B063 (Count)

structure Counts where
  voice : Roles.Voice
  boys : Nat
  fruit : Nat
  deriving Repr, DecidableEq

def ReadingOf (x : Counts) (r : Reading) :=
  r.voice = x.voice ∧ Nominal.Numbered x.boys r.cooks ∧ Nominal.Numbered x.fruit r.fruit

def parse (x : Counts) := Clause.parse x.voice x.boys x.fruit

theorem parse_iff (x : Counts) (r : Reading) : parse x = some r ↔ ReadingOf x r := by
  rcases r with ⟨v,a,p⟩
  simp only [parse,Clause.parse,ReadingOf,← Nominal.column]
  cases NumberCase.number? x.boys <;> cases NumberCase.number? x.fruit <;>
    simp [eq_comm (a := v)]

def Positive (x : Counts) := 0 < x.boys ∧ 0 < x.fruit

theorem can_parse (x : Counts) : Positive x ↔ ∃ r, ReadingOf x r := by
  simp only [← parse_iff]
  have h : parse x = none ↔ ¬Positive x := by
    rw [parse,Clause.rejected,Positive]
    omega
  cases e : parse x <;> simp_all

def reading : Pass Counts Unit Reading where
  accepts := Positive
  allows x _ := ReadingOf x
  run x := (parse x).toList.map fun r => ((),r)
  checked x u r := by cases u; simp [Option.mem_toList,Option.mem_def,parse_iff]
  progress x := by simpa using can_parse x

def joined (s : Bool) := reading.chain (sentence s) (by intro _ _ _ _; trivial)

theorem total (s : Bool) (x : Counts) :
    (joined s).run x ≠ [] ↔ Positive x := ((joined s).productive x).symm

-- connects: Panini.Whole.Sentence | Panini.Integration.NumberCase | full | The complete noun and verb histories use the reading selected by both arbitrary raw counts and the choice of voice.
theorem full (s : Bool) (x : Counts) (r : Reading) (h : Record) (w : String) :
    (((),r,h),w) ∈ (joined s).run x ↔ ReadingOf x r ∧ Licensed r h w :=
  (joined s).checked x ((),r,h) w

theorem one_reading (s : Bool) {x : Counts} {r : Reading} (h : ReadingOf x r) :
    (joined s).outputs x = Clause.utter r := by
  rw [joined, Pass.outputs_chain]
  change ((((parse x).toList.map (fun r => ((),r))).map Prod.snd).flatMap _) = _
  rw [(parse_iff _ _).mpr h]
  simp [outputs]

theorem inverse (s : Bool) (x : Counts) (w : String) :
    w ∈ (joined s).outputs x ↔ ∃ r, ReadingOf x r ∧ Clause.analyze w = [r] := by
  cases e : parse x with
  | none =>
    rw [joined, Pass.outputs_chain]
    simp [Pass.outputs,reading,e,← parse_iff]
  | some r =>
    rw [one_reading s ((parse_iff _ _).mp e),← outputs s,recover]
    simp [← parse_iff,e]

def Same (a b : Nat) := (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨ (3 ≤ a ∧ 3 ≤ b)

theorem same_iff (a b : Nat) : Same a b ↔ ∃ n, Nominal.Numbered a n ∧ Nominal.Numbered b n := by
  constructor
  · rintro (h|h|h)
    · exact ⟨.sg,h⟩
    · exact ⟨.du,h⟩
    · exact ⟨.pl,h⟩
  · rintro ⟨n,h⟩
    cases n
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-- The site convention may vary across the two derivations. -/
theorem shared (s t : Bool) (x y : Counts) :
    (∃ w, w ∈ (joined s).outputs x ∧ w ∈ (joined t).outputs y) ↔
      x.voice = y.voice ∧ Same x.boys y.boys ∧ Same x.fruit y.fruit := by
  rw [same_iff,same_iff]
  constructor
  · rintro ⟨w,h,k⟩
    obtain ⟨r,a,ha⟩ := (inverse _ _ _).mp h
    obtain ⟨u,b,hb⟩ := (inverse _ _ _).mp k
    obtain rfl := List.singleton_inj.mp (ha.symm.trans hb)
    exact ⟨a.1.symm.trans b.1,⟨_,a.2.1,b.2.1⟩,⟨_,a.2.2,b.2.2⟩⟩
  · rintro ⟨e,⟨a,ax,ay⟩,⟨p,px,py⟩⟩
    let r : Reading := ⟨x.voice,a,p⟩
    have hx : ReadingOf x r := ⟨rfl,ax,px⟩
    have hy : ReadingOf y r := ⟨e,ay,py⟩
    rw [one_reading s hx,one_reading t hy,Clause.utter_exact]
    obtain ⟨w,h⟩ := List.exists_mem_of_ne_nil _ (nonempty r)
    exact ⟨w,h,h⟩

theorem ambiguity (s : Bool) (m n : Nat) :
    (joined s).outputs ⟨.passive,1,m + 3⟩ =
      (joined s).outputs ⟨.passive,1,n + 3⟩ := by
  have h (k : Nat) : ReadingOf ⟨.passive,1,k+3⟩ ⟨.passive,.sg,.pl⟩ :=
    ⟨rfl,rfl,show 3 ≤ k + 3 by omega⟩
  rw [one_reading _ (h m),one_reading _ (h n)]

end Panini.Whole.Frame
