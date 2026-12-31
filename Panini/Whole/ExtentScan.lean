import Panini.Whole.Measure
import Panini.Whole.Extent

/-!
# Compressing evidence of complete extent

A measured region has discrete units. The direct specification lists
them all and records which subject holds in each one. The algorithm
instead computes the first uncovered unit for the chosen subject. A
single representative region is enough to answer the case queries.
-/

namespace Panini.Whole.Measure
open Batch Certified.CaseAssignment Cases
open B063 (Case Count)

structure Record where
  axis : Axis
  range : Segment
  target : Subject
  evidence : List (Subject × Segment)
  ended : List Nat
  achieved : List Nat

def units (x : Segment) := List.range' x.start (x.stop - x.start)

theorem units_iff (x : Segment) (u : Nat) :
    u ∈ units x ↔ Inside x u := by
  simp only [units,List.mem_range',Nat.one_mul,Inside]
  constructor
  · rintro ⟨i,h,k⟩
    omega
  · intro h
    exact ⟨u-x.start,by omega,by omega⟩

theorem nonempty (x : Segment) : units x ≠ [] ↔ x.start < x.stop := by
  rw [← List.length_pos_iff,units,List.length_range']
  omega

def expand (x : Record) : Span :=
  ⟨x.axis,units x.range,x.target,
    x.evidence.flatMap (fun (s,r) => (units r).map (s,·)),x.ended,x.achieved⟩

def relevant (x : Record) :=
  (x.evidence.filter fun p => p.1 == x.target).map Prod.snd

def Witness (x : Record) (u : Nat) :=
  ∃ r, (x.target,r) ∈ x.evidence ∧ Inside r u

theorem present (x : Record) (u : Nat) :
    (x.target,u) ∈ (expand x).incidence ↔ Witness x u := by
  simp [expand,List.mem_flatMap,List.mem_map,Prod.exists,units_iff,Witness]
  exact ⟨fun ⟨_,r,h,m,rfl⟩ => ⟨r,h,m⟩,fun ⟨r,h,m⟩ => ⟨x.target,r,h,m,rfl⟩⟩

theorem relevant_iff (x : Record) (u : Nat) :
    Covered (relevant x) u ↔ Witness x u := by
  simp [Covered,relevant,List.mem_map,Prod.exists,Witness]

def first (x : Record) := gap (relevant x) x.range.start

theorem result (x : Record) :
    x.range.start ≤ first x ∧ ¬Witness x (first x) ∧
      ∀ u, x.range.start ≤ u → u < first x → Witness x u := by
  simpa only [First,first,relevant_iff] using earliest (relevant x) x.range.start

def Full (x : Record) :=
  (x.axis = .time ∨ x.axis = .distance) ∧ x.range.start < x.range.stop ∧
    ∀ u, Inside x.range u → Witness x u

def Met (x : Record) :=
  ∃ a, x.target = .action a ∧ a ∈ x.ended ∧ a ∈ x.achieved

theorem expanded (x : Record) : CoversAll (expand x) ↔ Full x := by
  change ((_ ∨ _) ∧ units x.range ≠ [] ∧
    ∀ u ∈ units x.range, (x.target,u) ∈ (expand x).incidence) ↔ _
  simp only [Full,nonempty,units_iff,present]
  rfl

def compress (x : Record) : Span :=
  ⟨x.axis,if x.range.start < x.range.stop then [x.range.start] else [],x.target,
    if x.range.stop ≤ first x then [(x.target,x.range.start)] else [],x.ended,x.achieved⟩

theorem covered (x : Record) :
    x.range.stop ≤ first x ↔ ∀ u, Inside x.range u → Witness x u := by
  simp only [first,throughout_iff,Throughout,relevant_iff,Inside,and_imp]

theorem compressed (x : Record) : CoversAll (compress x) ↔ Full x := by
  rw [Full,← covered]
  by_cases p : x.range.start < x.range.stop <;> by_cases h : x.range.stop ≤ first x <;>
    simp [CoversAll,compress,p,h]

def fast := Extent.test.along compress
def slow := Extent.test.along expand

def Licenses (q : Query Record) :=
  Full q.input ∧ ((Met q.input ∧ Reads q .instr) ∨ (¬Met q.input ∧ Reads q .acc))

theorem fast_iff (q : Query Record) : fast.accept q = true ↔ Licenses q := by
  rw [fast,Test.along,Extent.compatible,resolvedExtent]
  exact and_congr_left' (compressed q.input)

theorem slow_iff (q : Query Record) : slow.accept q = true ↔ Licenses q := by
  rw [slow,Test.along,Extent.compatible,resolvedExtent]
  exact and_congr_left' (expanded q.input)

-- connects: Panini.Whole.Measure | Panini.Whole.Extent | equivalent | For any proposed affix, coverage by a sorted scan gives exactly the same case decision as listing all units.
theorem equivalent (q : Query Record) : fast.accept q = slow.accept q :=
  Bool.eq_iff_iff.mpr ((fast_iff q).trans (slow_iff q).symm)

end Panini.Whole.Measure
