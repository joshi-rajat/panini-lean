import Panini.Whole.ExtentWords
import Panini.Whole.Designation
import Panini.Whole.Parallel

/-!
# Measuring the interval between two role occurrences

The endpoints are resolved by arbitrary verified role designators.
The same person at another event or in another role can give a second
endpoint. On the same event and nominal, require the ordered pair
of roles to be licensed together as additional input evidence. A
second mention of the same predicate-nominal-role triple
cannot. The interval has its own count and noun.
-/

namespace Panini.Whole.Between
open Batch Cases Designation
open Certified.CaseAssignment (Argument Axis Interval Role Slot exactInterval intervalSpec)
open Nouns (Context Entry)
open B063 (Count Case)

def test := localRule exactInterval

def Proper (i : Interval) :=
  (i.axis = .time ∨ i.axis = .distance) ∧
    ∃ p q, i.left = .participant p ∧ i.right = .participant q ∧ p ≠ q

theorem choice (i : Interval) (n : Count) (c : Case) :
    test.plan.permits i n c ↔ Proper i ∧ (c = .loc ∨ c = .abl) := by
  change intervalSpec (canonical i n c) ↔ _
  simp only [intervalSpec,reads_iff]
  simp [canonical,Proper,and_assoc]

structure Scene (I J : Type) where
  left : Input I
  right : Input J
  axis : Axis
  noun : Entry
  count : Nat
  together : List (Slot × Slot) := []

abbrev Prepared := Context Argument × Context Interval × Context Argument

variable {I J : Type} (d : Designator I) (e : Designator J)

def interval (x : Scene I J) (a b : Role) : Interval :=
  ⟨x.axis,.participant (arg d x.left a).target,.participant (arg e x.right b).target⟩

def prepare (x : Scene I J) (a b : Role) : Prepared :=
  (context d x.left a, ⟨interval d e x a b,x.noun,x.count⟩, context e x.right b)

theorem proper (x : Scene I J) (a b : Role) :
    Proper (interval d e x a b) ↔
      (x.axis = .time ∨ x.axis = .distance) ∧
      (d.event x.left.facts ≠ e.event x.right.facts ∨
       d.participant x.left.facts ≠ e.participant x.right.facts ∨ a ≠ b) := by
  by_cases h : d.event x.left.facts = e.event x.right.facts <;>
    by_cases k : d.participant x.left.facts = e.participant x.right.facts <;>
    simp [Proper,interval,arg,h,k]

def Joint (x : Scene I J) (a b : Role) :=
  d.event x.left.facts = e.event x.right.facts →
  d.participant x.left.facts = e.participant x.right.facts →
  ((arg d x.left a).target,(arg e x.right b).target) ∈ x.together

def simultaneous (x : Scene I J) (a b : Role) :=
  if d.event x.left.facts = e.event x.right.facts ∧
      d.participant x.left.facts = e.participant x.right.facts then
    x.together.contains ((arg d x.left a).target,(arg e x.right b).target)
  else true

theorem joint (x : Scene I J) (a b : Role) :
    simultaneous d e x a b = true ↔ Joint d e x a b := by
  by_cases h : d.event x.left.facts = e.event x.right.facts <;>
    by_cases k : d.participant x.left.facts = e.participant x.right.facts <;>
    simp [simultaneous,Joint,h,k]

def Pairs (x : Scene I J) (a b : Role) :=
  d.grants x.left.facts a ∧ e.grants x.right.facts b ∧ Joint d e x a b ∧
    Proper (interval d e x a b)

def Well (x : Scene I J) :=
  ready x.left ∧ ready x.right ∧ x.noun.Available ∧ 0 < x.count

def rolesAt :=
  roles.flatMap fun a => roles.map (a,·)

def column (n : Nat) := (Integration.NumberCase.number? n).getD .sg

def selectPair (x : Scene I J) :=
  if x.left.entry.check && decide (0 < x.left.count) &&
    x.right.entry.check && decide (0 < x.right.count) &&
    x.noun.check && decide (0 < x.count) then
      rolesAt.filterMap fun (a,b) =>
        if d.proposes x.left.facts a && e.proposes x.right.facts b && simultaneous d e x a b &&
          test.accept (canonical (interval d e x a b) (column x.count) .loc)
        then some ((a,b),prepare d e x a b) else none
  else []

theorem pair_iff (x : Scene I J) (a b : Role) (t : Prepared) :
    ((a,b),t) ∈ selectPair d e x ↔ Well x ∧ Pairs d e x a b ∧ t = prepare d e x a b := by
  have init (a b) : test.accept (canonical (interval d e x a b) (column x.count) .loc) = true ↔
      Proper (interval d e x a b) :=
    (test.agrees _).trans ((choice ..).trans (and_iff_left (.inl rfl)))
  have r (t : Role) : t ∈ roles := by cases t <;> decide
  unfold selectPair
  split
  · rename_i p
    have w : Well x := by
      simpa only [Well,ready,Bool.and_eq_true,decide_eq_true_eq,Nouns.available_iff,and_assoc] using p
    simp [List.mem_filterMap,rolesAt,List.mem_flatMap,List.mem_map,Prod.exists,
      r,init,joint,d.correct,e.correct,w,Pairs,and_assoc]
    exact ⟨fun ⟨_,p,_,q,j,h,rfl,rfl,u⟩ => ⟨p,q,j,h,u.symm⟩,
      fun ⟨p,q,j,h,u⟩ => ⟨a,p,b,q,j,h,rfl,rfl,u.symm⟩⟩
  · rename_i p
    have w : ¬Well x := by
      simpa only [Well,ready,Bool.and_eq_true,decide_eq_true_eq,Nouns.available_iff,and_assoc] using p
    simp [w]


def selection : Pass (Scene I J) (Role × Role) Prepared where
  accepts x := Well x ∧ ∃ a b, Pairs d e x a b
  allows x r t := Well x ∧ Pairs d e x r.1 r.2 ∧ t = prepare d e x r.1 r.2
  run := selectPair d e
  checked x r t := pair_iff d e x r.1 r.2 t
  progress := by
    intro x
    exact ⟨fun ⟨w,a,b,p⟩ => ⟨(a,b),_,w,p,rfl⟩,fun ⟨(a,b),_,w,p,_⟩ => ⟨w,a,b,p⟩⟩

def realizations (s : Bool) : Pass Prepared (Nouns.Path × Nouns.Path × Nouns.Path)
    (String × String × String) :=
  (Nouns.grammar Arguments.simple.plan s).both
    ((Nouns.grammar test.plan s).both (Nouns.grammar Arguments.simple.plan s)
      Prod.fst Prod.snd) Prod.fst Prod.snd

theorem safe (s : Bool) : (selection d e).Feeds (realizations s) := by
  rintro x ⟨a,b⟩ _ ⟨⟨h,k,g,l⟩,⟨p,q,_,m⟩,rfl⟩
  have left := Designation.safe d s x.left a (context d x.left a) ⟨h,p,rfl⟩
  have right := Designation.safe e s x.right b (context e x.right b) ⟨k,q,rfl⟩
  obtain ⟨n,f⟩ := (Alternating.has_number _).mp l
  exact ⟨left,⟨g,n,.loc,f,(choice _ n .loc).mpr ⟨m,.inl rfl⟩⟩,right⟩

def derive (s : Bool) := (selection d e).chain (realizations s) (safe d e s)

theorem total (s : Bool) (x : Scene I J) :
    (derive d e s).run x ≠ [] ↔ Well x ∧ ∃ a b, Pairs d e x a b :=
  ((derive d e s).productive x).symm

theorem every (s : Bool) (x : Scene I J) (a b : Role) (h : Well x) (p : Pairs d e x a b) :
    ∃ t w, (((a,b),prepare d e x a b,t),w) ∈ (derive d e s).run x :=
  (selection d e).continues _ (safe d e s) ((pair_iff ..).mpr ⟨h,p,rfl⟩)

end Panini.Whole.Between
