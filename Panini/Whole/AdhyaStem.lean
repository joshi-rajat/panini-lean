import Panini.Whole.NityaDuration
import Panini.Whole.ApproachGrammar
import Panini.Whole.NayaGrammar
import Panini.Certified.Quantity

/-!
# A quality applied to one person at a time

Two dictionary entries from the discussion of 5.3.57. We take
them as already supplied lexical qualities. The class and the
mapping of lexical IDs are fixed, the sense relation and the list
of roots are external. Only the gha branch of comparison is studied.
-/

namespace Panini.Whole.Adhya
open Batch Certified
open Nitya (Scale Level level selected)
open B112 (Degree)

inductive Quality where
  | wealthy | delicate
  deriving Repr, DecidableEq

def Quality.id : Quality → Nat
  | .wealthy => 1
  | .delicate => 2

def Quality.name : Quality → String
  | .wealthy => "āḍhya"
  | .delicate => "sukumāra"

def simple (l : B006.Lexicon) (q : Quality) : Quantity.Expression :=
  ⟨l,q.id,.unextended⟩

def extended (l : B006.Lexicon) (q : Quality) : Quantity.Expression :=
  ⟨l,q.id,.terminal .taddhita⟩

def Listed (l : B006.Lexicon) (q : Quality) :=
  (∃ m, (q.id,m) ∈ l.senses) ∧ q.id ∉ l.rootKeys

theorem simple_iff (l : B006.Lexicon) (q : Quality) :
    Quantity.general (simple l q) = true ↔ Listed l q := by
  rw [Quantity.exactGeneralStem.iff_spec]
  simp [Quantity.denoting,simple,Listed]

theorem after (l : B006.Lexicon) (q : Quality) :
    ¬Quantity.denoting (extended l q) ∧ Quantity.stem (extended l q) := by
  rw [← Quantity.exactGeneralStem.iff_spec,← Quantity.exactExtendedStem.iff_spec]
  exact ⟨Bool.false_ne_true,rfl⟩

def offered (s : Scale) (d : Degree) :=
  Nitya.licenses s false d && Nitya.gha d

def nominal (s : Scale) :=
  [Degree.tarap,.tamap,.iyasun,.isthan].filter (offered s)

theorem choices (s : Scale) :
    nominal s = if s.standard < s.rank then [selected s.frame] else [] := by
  have e (d : Degree) : offered s d = Nitya.available s d :=
    Bool.eq_iff_iff.mpr ((Nitya.route s false d).trans (Nitya.allowed ..).symm)
  simp only [nominal,funext e]
  exact Nitya.filtered s

def suffix : Level → List String
  | .bare => []
  | .more => ["tarap"]
  | .most => ["tamap"]

def audible : Level → String
  | .bare => ""
  | .more => "tara"
  | .most => "tama"

def form (q : Quality) (l : Level) := q.name ++ audible l

def stems (q : Quality) : Option Scale → List String
  | none => [q.name]
  | some s => (nominal s).map fun d => q.name ++ Nitya.baseText d

theorem realization (q : Quality) (s : Option Scale) [Decidable (Nitya.Above s)] :
    stems q s = if Nitya.Above s then [form q (level s)] else [] := by
  cases s with
  | none => rw [if_pos (by trivial)]; cases q <;> rfl
  | some s =>
    rw [stems,choices]
    by_cases h : s.standard < s.rank
    · rw [if_pos h,if_pos (show Nitya.Above (some s) from h)]
      obtain ⟨r,t,f⟩ := s
      cases f <;> rfl
    · rw [if_neg h,if_neg (show ¬Nitya.Above (some s) from h)]
      rfl

end Panini.Whole.Adhya
