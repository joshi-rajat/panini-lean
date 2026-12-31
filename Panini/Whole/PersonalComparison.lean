import Panini.Whole.PersonalReplay

/-!
# Locating the disagreement between the two derivations

The alternate route uses B169's ṭi deletion with abhyam, and its
already simplified accusative plural exponent. The first route keeps
the a of ad under 7.2.90, takes bhyam and removes the last s of ns
after joining. We compare the same lexical cell at five checkpoints.
-/

namespace Panini.Whole.Personal
open Batch Certified
open B063 (Case Count)
open B169 (Person Register Letters)
open Declension.Personal (Op Change Region replacement)

def retained (x : Cell) (h : History) :=
  let ys := changedBack x h
  B169.joinParts (ys.take 1) ys.tail

def stem (x : Cell) (h : History) :=
  B169.joinParts (changedFront h) (retained x h)

def datum (r : Register) (x : Cell) :=
  B169.inflectedParts r x.person (row x.row) (number x.number)

def secondStem (r : Register) (x : Cell) :=
  B169.joinParts (datum r x).1 (datum r x).2

def secondEnding (x : Cell) := B169.exponent (row x.row) (number x.number)

def secondJoin (r : Register) (x : Cell) :=
  B169.joinParts (secondStem r x) (secondEnding x).data

def specialPlural (c : Case) := c = .dat ∨ c = .abl ∨ c = .gen

instance (c : Case) : Decidable (specialPlural c) := by unfold specialPlural; infer_instance

theorem difference (r : Register) (x : Cell) (h : History) (p : Replay r x h) :
    changedFront h = (datum r x).1 ∧
    (retained x h ≠ (datum r x).2 ↔ h.last = .delete) ∧
    (stem x h ≠ secondStem r x ↔ x.number = .pl ∧ specialPlural x.row) ∧
    (h.exponent ≠ secondEnding x ↔ x.number = .pl ∧ (x.row = .dat ∨ x.row = .acc)) ∧
    (joined x h ≠ secondJoin r x ↔ x.number = .pl ∧ x.row = .acc) ∧
    reduce x (joined x h) = secondJoin r x := by
  rw [reduction _ _ _ p,(replay ..).mp p]
  obtain ⟨a,c,n⟩ := x
  cases a <;> cases c <;> cases n <;> cases r <;> decide +kernel


theorem stems (r : Register) (x : Cell) (h : History) (a : Replay r x h)
    (e : stem x h ≠ secondStem r x) :
    stem x h = PronounChanges.beginning x.person ++ ['a'] ∧
    secondStem r x = PronounChanges.beginning x.person := by
  obtain ⟨n,c⟩ := (difference _ _ _ a).2.2.1.mp e
  rw [(replay ..).mp a]
  obtain ⟨u,k,m⟩ := x
  change m = .pl at n
  subst m
  rcases c with j|j|j <;> change k = _ at j <;> subst k <;>
    cases u <;> cases r <;> decide +kernel

def StartA (v : Letters) := v.head? = some 'a' ∨ v.head? = some 'ā'

instance (v : Letters) : Decidable (StartA v) := by unfold StartA; infer_instance

def absorb (v : Letters) : Letters := if StartA v then v else 'a' :: v

theorem joins (p : Person) (u v : Letters) :
    B169.joinParts (PronounChanges.beginning p ++ ['a']) u =
      B169.joinParts (PronounChanges.beginning p) v ↔ v = absorb u := by
  have left_eq : B169.joinParts (PronounChanges.beginning p ++ ['a']) u =
      PronounChanges.beginning p ++ absorb u := by
    cases u with
    | nil => cases p <;> rfl
    | cons x xs =>
      by_cases a : x = 'a'
      · subst x; cases p <;> rfl
      by_cases b : x = 'ā'
      · subst x; cases p <;> rfl
      simp [B169.joinParts,List.reverse_append,a,b,absorb,StartA]
  have right_eq : B169.joinParts (PronounChanges.beginning p) v =
      PronounChanges.beginning p ++ v := by
    cases p <;> rfl
  rw [left_eq,right_eq,List.append_cancel_left_eq,eq_comm]

/-- Arbitrary suffixes, before any pause rule. This is a statement
about contact under the restricted join, not about what suffixes the
grammar actually allows. -/
theorem contact (r : Register) (x : Cell) (h : History) (a : Replay r x h)
    (e : stem x h ≠ secondStem r x) (u v : Letters) :
    B169.joinParts (stem x h) u = B169.joinParts (secondStem r x) v ↔ v = absorb u := by
  rw [(stems _ _ _ a e).1,(stems _ _ _ a e).2,joins]

theorem same (r : Register) (x : Cell) (h : History) (a : Replay r x h)
    (e : stem x h ≠ secondStem r x) (s : Letters) :
    B169.joinParts (stem x h) s = B169.joinParts (secondStem r x) s ↔ StartA s := by
  rw [contact _ _ _ a e,absorb]
  split <;> simp_all


/-- All suffix strings on the retained-a side that would give a
specified suffix on the other side, with no duplicates. -/
def alternatives (v : Letters) : List Letters :=
  (if StartA v then [v] else []) ++
  (if v.head? = some 'a' ∧ ¬ StartA v.tail then [v.tail] else [])

theorem inverse (v u : Letters) :
    u ∈ alternatives v ↔ v = absorb u := by
  have a : (u ∈ if StartA v then [v] else []) ↔ StartA u ∧ v = u := by
    split
    · rename_i j
      exact ⟨fun p => by obtain rfl := List.mem_singleton.mp p; exact ⟨j,rfl⟩,
        fun ⟨_,e⟩ => List.mem_singleton.mpr e.symm⟩
    · rename_i j
      exact ⟨by simp,fun ⟨k,e⟩ => False.elim (j (e.symm ▸ k))⟩
  have b : (u ∈ if v.head? = some 'a' ∧ ¬ StartA v.tail then [v.tail] else []) ↔
      ¬ StartA u ∧ v = 'a' :: u := by
    constructor
    · intro j
      split at j
      · rename_i k
        obtain rfl := List.mem_singleton.mp j
        exact ⟨k.2,by cases v <;> simp_all⟩
      · contradiction
    · rintro ⟨k,rfl⟩
      rw [if_pos ⟨rfl,k⟩]; exact List.mem_singleton_self _
  rw [alternatives,List.mem_append,a,b,absorb]
  split <;> simp_all

theorem possible_endings (v : Letters) :
    (alternatives v).Nodup ∧ (alternatives v).length ≤ 2 := by
  cases v with
  | nil => simp [alternatives,StartA]
  | cons z zs => unfold alternatives; split <;> split <;> simp

theorem three_pairs :
    alternatives "abhyam".data = ["abhyam".data,"bhyam".data] ∧
    alternatives "at".data = ["at".data,"t".data] ∧
    alternatives "ākam".data = ["ākam".data] := by decide

end Panini.Whole.Personal
