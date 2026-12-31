import Panini.Whole.Nested
import Panini.Whole.Ranked

/-!
# A terminating shift-reduce parser for arbitrary token lists

Shift a new leaf, or reduce the top two constituents if this particular
genitive combination is licensed. Closing the input keeps the remaining
trees separate. A forest is a segmentation into candidate expressions.
It makes no claim about larger syntactic relations between those roots.
-/

namespace Panini.Whole.Nested
open Integration

abbrev Forest := List Tree

inductive State where
  | active (stack : Forest) (unread : List Token)
  | done (roots : Forest)
  deriving DecidableEq, Repr

inductive Move where
  | shift | reduce | close
  deriving DecidableEq, Repr

inductive Step (u : Context) : State → Move → State → Prop where
  | shift (st xs v) : Step u (.active st (v :: xs)) .shift (.active (.leaf v :: st) xs)
  | reduce (st xs a b) : Permitted u a b →
      Step u (.active (b :: a :: st) xs) .reduce (.active (.node a b :: st) xs)
  | close (st) : Step u (.active st []) .close (.done st.reverse)

def Finished : State → Prop
  | .active .. => False
  | .done _ => True

def rules (u : Context) : Rules State Move := ⟨Step u,Finished⟩

def advance (st : Forest) : List Token → Move × State
  | [] => (.close,.done st.reverse)
  | v :: xs => (.shift,.active (.leaf v :: st) xs)

def merge (u : Context) (xs : List Token) : Forest → List (Move × State)
  | b :: a :: st => if eligible u a b then [(.reduce,.active (.node a b :: st) xs)] else []
  | _ => []

def next (u : Context) : State → List (Move × State)
  | .done _ => []
  | .active st xs => advance st xs :: merge u xs st

def rank : State → Nat
  | .active st xs => st.length + 2 * xs.length + 1
  | .done _ => 0

theorem advance_step (u : Context) (st : Forest) (xs : List Token) :
    Step u (.active st xs) (advance st xs).1 (advance st xs).2 := by
  cases xs
  · exact .close _
  · exact .shift _ _ _

theorem step_iff (u : Context) (s : State) (r : Move) (t : State) :
    (r,t) ∈ next u s ↔ Step u s r t := by
  constructor
  · intro h
    cases s with
    | done _ => contradiction
    | active st xs =>
      rcases List.mem_cons.mp h with e|k
      · change (r,t) = ((advance st xs).1,(advance st xs).2) at e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact advance_step ..
      · match st with
        | [] | [_] => contradiction
        | b :: a :: ls =>
          rw [merge] at k
          split at k
          · next p =>
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp k)
            exact .reduce _ _ _ _ ((eligible_iff ..).mp p)
          · contradiction
  · intro v
    cases v with
    | shift => exact List.mem_cons_self
    | close => exact List.mem_cons_self
    | reduce st xs a b p => simp [next,merge,(eligible_iff ..).mpr p]

theorem decreases {u : Context} {s r t} (h : Step u s r t) : rank t < rank s := by
  cases h <;> simp [rank] <;> omega

def parser (u : Context) : Engine.System State Move :=
  ⟨next u,rank,fun _ _ _ h => decreases ((step_iff ..).mp h)⟩

theorem implements (u : Context) : Implements (parser u) (rules u) where
  moves := step_iff u
  stop s := by cases s <;> simp [parser,rules,next,Finished]

abbrev Trace := Engine.Trace State Move

theorem bounded {u : Context} {xs : List Token} {tr : Trace} {t : State}
    (h : (rules u).Prefix (.active [] xs) tr t) :
    tr.length + rank t ≤ 2 * xs.length + 1 := by
  simpa [parser,rank] using (implements u).bound h

theorem finishes {u : Context} {s t : State} {tr : Trace}
    (h : (rules u).Prefix s tr t) :
    ∃ b fs, (rules u).Complete t b (.done fs) ∧ (tr ++ b,.done fs) ∈ Engine.runs (parser u) s := by
  obtain ⟨b,v,k,m⟩ := (implements u).extend h
  have f : Finished v := k.ends.2
  cases v with
  | active st xs => exact False.elim f
  | done fs => exact ⟨b,fs,k,m⟩

end Panini.Whole.Nested
