import Panini.Certified.ClusterChanges
import Panini.Batch.B200

/-!
# Three ways to block retroflexion

These are vetoes at a proposed source and target. We do not re-run
the licensing rule. Each veto returns the complete unchanged span when
applicable. It cannot authorize a ṇ, even when the output also contains
other changes. Source–target dependence is evaluated one pair at a time.
The gap has all segments, including each whole intervening word as a unit.
The same representation is used by the positive rules in ClusterChanges.
-/
namespace Panini.Certified.SoundRestrictions

open ClusterChanges

/-- The snapshot log records the final segment of the *root* at each
step, including the input to the present step. A node identifies a
specific occurrence of that root within a derivation. -/
structure History where
  v : Verbal
  snapshots : List (Nat × Sound)

def past (q : History) :=
  applyVerb q.v (q.v.locus == .root && q.v.verb == "naś" &&
    q.snapshots.any (fun e => e.1 == q.v.node && e.2 == .«ṣ»)) .forbidden

def PastVeto (q : History) : Prop :=
  Prefix q.v ∧ q.v.locus = .root ∧ q.v.verb = "naś" ∧
    (q.v.node, Sound.«ṣ») ∈ q.snapshots ∧ Keeps q.v.w

private def pra (node : Nat) : Verbal :=
  { w := { src := lit .r, gap := [.segment (lit .a)], out := [lit .r,lit .a,lit .n] }
    source := .upasarga node, node, verb := "naś", citation := [lit .«ṇ»,lit .a,lit .«ś»] }

-- coverage: 8.4.36 | exactHistory | Keep the initial n of naś governed by a preverb when this root has ended in ṣ, including an earlier ṣ since replaced by k.
-- reading: 8.4.36 | exactHistory | Kāśikā bhūtapūrva reading with Nyāsa on the preverb source. The ṣ must belong to that root occurrence. | Prefix and root dependency, root-initial locus, full history of root finals including the present, proposed result. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.36.htm
theorem exactHistory : RuleExact "8.4.36" past PastVeto := by
  refine ⟨?_, ⟨⟨pra 2, [(2,.«ś»),(2,.«ṣ»),(2,.k)]⟩, rfl⟩,
    ⟨⟨pra 2, [(1,.«ṣ»),(2,.«ś»)]⟩, rfl⟩⟩
  intro q
  have h : q.snapshots.any (fun e => e.1 == q.v.node && e.2 == .«ṣ») = true ↔
      (q.v.node,Sound.«ṣ») ∈ q.snapshots := by
    simp [List.any_eq_true,Prod.exists]
  simp [past,applyVerb,run_forbidden,PastVeto,Prefix,attached, h,and_assoc]
  cases q.v.source <;> simp

/-- Material to the right within the same pada, in the analysis at this
step. A separate following word does not undo pada-final status. -/
structure EdgeCheck where
  w : Span
  tail : List Letter

def boundary (q : EdgeCheck) := run q.w q.tail.isEmpty .forbidden

def AtEdge (q : EdgeCheck) : Prop :=
  Path q.w ∧ (∀ x, x ∉ q.tail) ∧ Keeps q.w

-- coverage: 8.4.37 | exactBoundaryVeto | Retain the dental n at the very end of a pada, including when another word follows.
-- reading: 8.4.37 | exactBoundaryVeto | Kāśikā prohibition on a pada-final target. Pause is unnecessary. | Source, complete transparent interval and target, remaining material in its pada and proposed result. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.37.htm
theorem exactBoundaryVeto : RuleExact "8.4.37" boundary AtEdge := by
  refine ⟨?_, ⟨⟨(pra 2).w,[]⟩,rfl⟩, ⟨⟨(pra 2).w,[lit .a]⟩,rfl⟩⟩
  intro q
  have h : q.tail.isEmpty = true ↔ ∀ x, x ∉ q.tail := by
    cases q.tail with
    | nil => simp
    | cons a as => exact ⟨fun h => by contradiction,fun h => (h a (List.mem_cons_self)).elim⟩
  simp only [boundary,run_forbidden,AtEdge,h]

/-!
For 38 the ordinary path test has already excluded the very intervals
we need to inspect. Scan the raw gap instead. A segment is distinct
from a whole word with that spelling. As in 8.4.2 the independent āṅ
is transparent. Taddhita domains follow the Kāśikā's supplement.
-/
def intervenes (w : Span) :=
  w.connected && cause w.src && w.target == lit .n &&
    w.gap.any (fun u => match u with | .pada _ => true | _ => false) &&
    w.out == w.emit .n

def Crossed (w : Span) : Prop :=
  w.connected = true ∧ Cause w.src ∧ w.target = lit .n ∧
    (∃ xs, ClusterChanges.Unit.pada xs ∈ w.gap) ∧ Keeps w

private def interval (unit : ClusterChanges.Unit) : Span :=
  { src := lit .r, gap := [.segment (lit .a), unit], out := [lit .r,lit .a,lit .g,lit .o,lit .n] }

-- coverage: 8.4.38 | exactIntervention | A whole intervening pada blocks the source across it, exempting āṅ and the taddhita intervention.
-- reading: 8.4.38 | exactIntervention | Kāśikā ataddhita supplement with 8.4.2 āṅ. Includes embedded and independently pronounced padas. | Full source-to-target span with intervening constituents, āṅ identity, taddhita analyses and proposed output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.38.htm
theorem exactIntervention : RuleExact "8.4.38" intervenes Crossed := by
  refine ⟨?_, ⟨interval (.pada [lit .g,lit .o]),rfl⟩,
    ⟨interval (.taddhita [lit .g,lit .o]),rfl⟩⟩
  intro w
  have h : w.gap.any (fun u => match u with | .pada _ => true | _ => false) = true ↔
      ∃ xs, ClusterChanges.Unit.pada xs ∈ w.gap := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨u,hu,hh⟩
      cases u <;> simp at hh
      exact ⟨_,hu⟩
    · rintro ⟨xs,hx⟩
      exact ⟨.pada xs,hx,rfl⟩
  have hc : cause w.src = true ↔ Cause w.src := by
    unfold cause Cause
    cases base w.src <;> simp
  by_cases ht : w.target = lit .n <;>
    simp [intervenes,Crossed,h,hc,ht,Span.emit,Keeps,and_assoc]

end Panini.Certified.SoundRestrictions
