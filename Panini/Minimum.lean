import Panini.Inventory
import Panini.Intervals

/-!
# Which sound has to repeat?

An alternative alphabet may have any length and any order. Each target is
a set of sounds. It only has to appear as the contents of some interval.
We allow a cut after *every* position in this file. Restricting cuts to
markers cannot evade a lower bound proved under that relaxation.
-/

namespace Panini

def Realizes (xs : List Sound) : Prop :=
  ∀ p ∈ inventory, Encodes xs (denote p)

theorem traditional_realizes : Realizes sounds :=
  fun p _ => ⟨sounds.idxOf p.1, rowEnd p.2, fun _ => mem_decode_iff⟩

/-- Code aL includes all 42 labels, so coverage is a consequence. -/
theorem covers_sounds {xs : List Sound} (ok : Realizes xs) (x : Sound) : x ∈ xs := by
  obtain ⟨_, _, h⟩ := ok (.a, 14) (by decide)
  obtain ⟨i, _, _, hi⟩ := (h x).mp (aL_all x)
  exact List.mem_of_getElem? (i := i) hi

/-- A small warm-up. Restricted to h, y, ś, the three sets aṬ, yaR,
śaL would have to realize all three pairs as intervals. -/
theorem triangle_obstruction {xs : List Sound} (ok : Realizes xs) :
    ¬ (Single xs .h ∧ Single xs .y ∧ Single xs .«ś») :=
  triangle (ok (.a, 5) (by decide)) (ok (.y, 13) (by decide))
    (ok (.«ś», 14) (by decide)) (by decide) (by decide) (by decide)

/-- **Three classes alone force h to repeat.** Each contains h. Each
contains one sound (a, ñ or ś) missing from both of the others. With a
single h, at least two of these witnesses would have to lie on the same
side. The interval reaching the farther one would include the nearer one.
No restriction at all on the multiplicities of the other sounds is used. -/
theorem three_classes_force_h {xs : List Sound}
    (atClass : Encodes xs (denote (.a, 5)))
    (hashClass : Encodes xs (denote (.h, 10)))
    (shalClass : Encodes xs (denote (.«ś», 14))) :
    ¬ Single xs .h :=
  three_branches (a := .a) (b := .«ñ») (c := .«ś»)
    atClass hashClass shalClass (by decide) (by decide) (by decide)

theorem h_must_repeat {xs : List Sound} (ok : Realizes xs) : ¬ Single xs .h :=
  three_classes_force_h (ok (.a, 5) (by decide)) (ok (.h, 10) (by decide))
    (ok (.«ś», 14) (by decide))

theorem two_h_positions {xs : List Sound} (ok : Realizes xs) :
    ∃ i j : Nat, i < j ∧ xs[i]? = some .h ∧ xs[j]? = some .h :=
  exists_repeat (h_must_repeat ok)

/-- A strict lower bound against *every* arrangement with fewer slots. -/
theorem minimum_length {xs : List Sound} (ok : Realizes xs) : 43 ≤ xs.length := by
  have bound := length_lt_of_repeat sounds_drop_last_nodup
    (fun x _ => covers_sounds ok x) (fun nd => h_must_repeat ok (single_of_nodup nd .h))
  rw [List.length_dropLast, sounds_length] at bound
  exact bound

theorem optimal_repeats_only_h {xs : List Sound} (ok : Realizes xs)
    (short : xs.length ≤ 43) (x : Sound) (ne : x ≠ .h) : Single xs x := by
  have one := atMostOneRepeat_of_length sounds_drop_last_nodup
    (fun x _ => covers_sounds ok x) (by rw [List.length_dropLast, sounds_length]; exact short)
  exact Classical.byContradiction fun many => ne (one x .h many (h_must_repeat ok))

theorem sound_optimal :
    Realizes sounds ∧ sounds.length = 43 ∧
      ∀ xs, Realizes xs → sounds.length ≤ xs.length := by
  exact ⟨traditional_realizes, sounds_length, fun _ ok => sounds_length ▸ minimum_length ok⟩

end Panini
