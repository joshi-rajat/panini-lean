import Panini.Whole.SnapshotView

/-!
# Spotting an obstruction

When the physical history is valid, two particular changes suffice
to demonstrate that the client cannot use one historical prefix.
In the absence of exceptions a chronological list in nondecreasing
textual order always admits such a prefix.
-/

namespace Panini.Whole.Snapshot
open Visibility
open Certified.ConsonantChoice

theorem unique (c : Client) (x : Span) (es : List Edit) (v w : View)
    (p : Describes c x es v) (q : Describes c x es w) : v = w :=
  Option.some.inj (((scan_iff ..).mpr p).symm.trans ((scan_iff ..).mpr q))

def Clash (c : Client) (es : List Edit) :=
  ∃ (i j : Nat) (f : i < es.length) (g : j < es.length),
    i < j ∧ Hidden es[i] c ∧ ¬ Hidden es[j] c

theorem reject (c : Client) (x : Span) (es : List Edit) (h : Chain x es) :
    inspect c x es = none ↔ Clash c es := by
  have p : inspect c x es = none ↔ ¬ Continues c es := by
    have d := possible c x es
    rw [and_iff_right h] at d
    rw [← d]
    cases inspect c x es <;> simp
  rw [p,Continues,List.pairwise_iff_getElem,Clash]
  simp only [Classical.not_forall,exists_prop]

def Plain (e : Edit) := e.producer ≠ nLopa ∧ e.producer ≠ mu ∧ e.generalizations = []

theorem plain (c : Client) {e : Edit} (p : Plain e) :
    Hidden e c ↔ tripadi ≤ e.producer ∧ c.observer < e.producer := by
  simp [Hidden,p.1,p.2.1,p.2.2]

-- connects: Panini.Whole.SnapshotView | Panini.Certified.ConsonantChoice | ordered | Ordinary edits in nondecreasing rule order admit a consistent cut for every client.
theorem ordered (x : Span) (es : List Edit) (h : Chain x es)
    (p : ∀ e ∈ es, Plain e) (r : es.Pairwise (fun e f => e.producer ≤ f.producer))
    (c : Client) : (inspect c x es).isSome = true := by
  apply (possible ..).mpr
  refine ⟨h,List.Pairwise.imp_of_mem ?_ r⟩
  intro a b m n le t
  have u := (plain c (p a m)).mp t
  exact (plain c (p b n)).mpr ⟨Fin.le_trans u.1 le,Fin.lt_of_lt_of_le u.2 le⟩

theorem side (c : Client) (e : Edit) (v : Result) (h : Visibility.read e c = v) :
    concealed c e = (v.1 == .old) := by
  obtain k|k := (test_iff ..).mp ((Visibility.read_iff ..).mp h.symm)
  · rw [k.2]; exact (local_iff ..).mpr k.1
  · rw [k.2]
    exact Bool.eq_false_iff.mpr (mt (local_iff ..).mp k.1)

end Panini.Whole.Snapshot
