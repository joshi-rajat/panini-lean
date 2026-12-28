import Panini.Optimality

/-!
# Marker count with an unlimited sound list

With a common right endpoint, whichever interval starts later is contained
in the other. This containment also holds for the *sets* of labels, even
when a label occurs many times. Thus an antichain of classes requires at
least one distinct closing position per class.
-/

namespace Panini

/-- An antichain of eleven classes from the target inventory. -/
def widthWitness : List Code := [
  (.a, 1), (.i, 2), (.e, 3), (.ai, 4), (.kh, 12), (.«ṅ», 7),
  (.c, 13), (.j, 10), (.jh, 9), (.y, 6), (.«ś», 14)
]

theorem widthWitness_mem : ∀ c ∈ widthWitness, c ∈ inventory := by decide

/-- Each class has a sound absent from the other, in both directions. -/
abbrev Incomparable (p q : Code) : Prop :=
  (∃ x ∈ decode p.1 p.2, ¬ denote q x) ∧ (∃ z ∈ decode q.1 q.2, ¬ denote p z)

theorem widthWitness_apart : widthWitness.Pairwise Incomparable := by decide +kernel

/-- Erase the endpoint of the first class. All remaining classes still
have their endpoints because neither class in any pair contains the other. -/
theorem markers_of_antichain {xs : List Sound} {marks : List Nat} {cs : List Code}
    (apart : cs.Pairwise Incomparable)
    (enc : ∀ p ∈ cs, Marked xs marks (denote p)) : cs.length ≤ marks.length := by
  induction cs generalizing marks with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp apart
    obtain ⟨lp, rp, mp, hp⟩ := enc p List.mem_cons_self
    have others : ∀ q ∈ ps, Marked xs (marks.erase rp) (denote q) := by
      intro q hq
      obtain ⟨lq, rq, mq, spec⟩ := enc q (List.mem_cons_of_mem p hq)
      have ne : rq ≠ rp := by
        intro eq
        subst rq
        obtain ⟨⟨x, xp, xq⟩, ⟨z, zq, zp⟩⟩ := first q hq
        rcases Nat.le_total lp lq with le | le
        · obtain ⟨i, li, ir, oi⟩ := (spec z).mp zq
          exact zp ((hp z).mpr ⟨i, Nat.le_trans le li, ir, oi⟩)
        · obtain ⟨i, li, ir, oi⟩ := (hp x).mp xp
          exact xq ((spec x).mpr ⟨i, Nat.le_trans le li, ir, oi⟩)
      exact ⟨lq, rq, (List.mem_erase_of_ne ne).mpr mq, spec⟩
    have le := ih rest others
    have pos := List.length_pos_of_mem mp
    rw [List.length_erase_of_mem mp] at le
    rw [List.length_cons]
    omega

/-- Eleven markers are necessary regardless of sound order or repetition. -/
theorem unrestricted_markers {xs : List Sound} {marks : List Nat}
    (ok : Represents xs marks) : 11 ≤ marks.length :=
  markers_of_antichain widthWitness_apart (fun p hp => ok p (widthWitness_mem p hp))

end Panini
