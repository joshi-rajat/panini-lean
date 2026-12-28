import Std

/-!
The fourteen Śivasūtras and the literal interval operation of Aṣṭādhyāyī 1.1.71.
Compare the table in https://prakrit.info/vrddhi/grammar/chapter-1/ and the
worked examples in https://learnsanskrit.org/panini/shivasutras/.

We work with the sounds **as listed**, before any extension to related sounds
by other rules. A consonant's recitation vowel is omitted. A marker is never
a member of the decoded interval, even when its spelling matches a sound.
-/

namespace Panini

inductive Sound where
  | a | i | u | «ṛ» | «ḷ» | e | o | ai | au
  | h | y | v | r | l
  | «ñ» | m | «ṅ» | «ṇ» | n
  | jh | bh | gh | «ḍh» | dh
  | j | b | g | «ḍ» | d
  | kh | ph | ch | «ṭh» | th | c | «ṭ» | t | k | p
  | «ś» | «ṣ» | s
  deriving DecidableEq, Repr

inductive Marker where
  | «Ṇ» | K | «Ṅ» | C | «Ṭ» | M | «Ñ» | «Ṣ» | «Ś» | V | Y | R | L
  deriving DecidableEq, Repr

structure Row where
  body : List Sound
  marker : Marker
  deriving DecidableEq, Repr

def rows : List Row := [
  ⟨[.a, .i, .u], .«Ṇ»⟩,
  ⟨[.«ṛ», .«ḷ»], .K⟩,
  ⟨[.e, .o], .«Ṅ»⟩,
  ⟨[.ai, .au], .C⟩,
  ⟨[.h, .y, .v, .r], .«Ṭ»⟩,
  ⟨[.l], .«Ṇ»⟩,
  ⟨[.«ñ», .m, .«ṅ», .«ṇ», .n], .M⟩,
  ⟨[.jh, .bh], .«Ñ»⟩,
  ⟨[.gh, .«ḍh», .dh], .«Ṣ»⟩,
  ⟨[.j, .b, .g, .«ḍ», .d], .«Ś»⟩,
  ⟨[.kh, .ph, .ch, .«ṭh», .th, .c, .«ṭ», .t], .V⟩,
  ⟨[.k, .p], .Y⟩,
  ⟨[.«ś», .«ṣ», .s], .R⟩,
  ⟨[.h], .L⟩
]

def sounds : List Sound := rows.flatMap Row.body

private def cumulative (n : Nat) : List Row → List Nat
  | [] => []
  | row :: rest =>
    let next := n + row.body.length
    next :: cumulative next rest

/-- Exclusive endpoints in the zero-based list of sound occurrences. -/
def ends : List Nat := cumulative 0 rows

/-- Row numbers are 1 through 14. An invalid row gives an empty prefix. -/
def rowEnd (row : Nat) : Nat := (0 :: ends)[row]?.getD 0

/-- Start at the first occurrence, so haL opens in row 5. Keeping both
occurrences of h in the list preserves positions. Membership ignores repeats. -/
def decode (start : Sound) (row : Nat) : List Sound :=
  (sounds.take (rowEnd row)).drop (sounds.idxOf start)

/-- Translate ordinary list slices into the half-open intervals of our model. -/
theorem mem_slice_iff {α : Type} {xs : List α} {x : α} {lo hi : Nat} :
    x ∈ (xs.take hi).drop lo ↔ ∃ i, lo ≤ i ∧ i < hi ∧ xs[i]? = some x := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, hj⟩
    rw [List.getElem?_drop, List.getElem?_take] at hj
    split at hj
    · exact ⟨_, Nat.le_add_right _ _, by assumption, hj⟩
    · contradiction
  · rintro ⟨i, hlo, hhi, hx⟩
    refine ⟨i - lo, ?_⟩
    rw [List.getElem?_drop, List.getElem?_take, Nat.add_sub_of_le hlo, if_pos hhi, hx]

theorem mem_decode_iff {x start : Sound} {row : Nat} :
    x ∈ decode start row ↔
      ∃ i, sounds.idxOf start ≤ i ∧ i < rowEnd row ∧ sounds[i]? = some x :=
  mem_slice_iff

/-- All possible end rows with this written marker, prior to checking the start. -/
def markerRows (stop : Marker) : List Nat :=
  (rows.zipIdx 1).filterMap fun (r, i) => if r.marker = stop then some i else none

/-- The caller can inspect alternatives instead of guessing the intended Ṇ. -/
def possibleRows (start : Sound) (stop : Marker) : List Nat :=
  (markerRows stop).filter fun row => !(decode start row).isEmpty

theorem rows_length : rows.length = 14 := by decide
theorem sounds_length : sounds.length = 43 := by decide
theorem distinct_length : sounds.eraseDups.length = 42 := by decide
theorem sounds_drop_last_nodup : sounds.dropLast.Nodup := by decide
theorem mem_sounds (x : Sound) : x ∈ sounds := by cases x <;> decide
theorem mem_sounds_dropLast (x : Sound) : x ∈ sounds.dropLast := by cases x <;> decide
theorem sound_count (x : Sound) :
    sounds.count x = if x = .h then 2 else 1 := by cases x <;> decide
theorem ends_eq :
    ends = [3, 5, 7, 9, 13, 14, 19, 21, 24, 29, 37, 39, 42, 43] := by decide

theorem marker_count (stop : Marker) :
    (markerRows stop).length = if stop = .«Ṇ» then 2 else 1 := by cases stop <;> decide

theorem «two_Ṇ_rows» : markerRows .«Ṇ» = [1, 6] := by decide

theorem distinct_eq_dropLast : sounds.eraseDups = sounds.dropLast := by decide

theorem rowEnd_mem (row : Nat) : rowEnd row ∈ 0 :: ends := by
  unfold rowEnd
  cases h : (0 :: ends)[row]? with
  | none => exact List.mem_cons_self
  | some n => exact List.mem_of_getElem? h

theorem rowEnd_le_length (row : Nat) : rowEnd row ≤ sounds.length := by
  have bounds : ∀ n ∈ 0 :: ends, n ≤ sounds.length := by decide
  exact bounds _ (rowEnd_mem row)

theorem decode_length (start : Sound) (row : Nat) :
    (decode start row).length = rowEnd row - sounds.idxOf start := by
  rw [decode, List.length_drop, List.length_take, Nat.min_eq_left (rowEnd_le_length row)]

theorem decode_nonempty_iff {start : Sound} {row : Nat} :
    decode start row ≠ [] ↔ sounds.idxOf start < rowEnd row := by
  rw [← List.length_pos_iff, decode_length]
  omega

theorem mem_possibleRows {row : Nat} {start : Sound} {stop : Marker} :
    row ∈ possibleRows start stop ↔
      row ∈ markerRows stop ∧ sounds.idxOf start < rowEnd row := by
  simp only [possibleRows, List.mem_filter, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decode_nonempty_iff]

/-- Exactly three bare sound-marker pairs admit two readings mechanically.
This statement concerns the table, not which readings the grammar actually uses. -/
theorem ambiguity_iff (start : Sound) (stop : Marker) :
    1 < (possibleRows start stop).length ↔
      stop = .«Ṇ» ∧ (start = .a ∨ start = .i ∨ start = .u) := by
  by_cases h : stop = .«Ṇ»
  · subst stop
    unfold possibleRows
    rw [«two_Ṇ_rows»]
    cases start <;> decide
  · have bound : (possibleRows start stop).length ≤ (markerRows stop).length :=
      List.length_filter_le _ _
    rw [marker_count, if_neg h] at bound
    simp [h, Nat.not_lt_of_ge bound]

theorem decode_aC :
    decode .a 4 = [.a, .i, .u, .«ṛ», .«ḷ», .e, .o, .ai, .au] := by decide
theorem decode_iK : decode .i 2 = [.i, .u, .«ṛ», .«ḷ»] := by decide
theorem «decode_yaṆ» : decode .y 6 = [.y, .v, .r, .l] := by decide
theorem «decode_śaL» : decode .«ś» 14 = [.«ś», .«ṣ», .s, .h] := by decide
theorem decode_haL : decode .h 14 = sounds.drop 9 := by decide
theorem «possible_aṆ» : possibleRows .a .«Ṇ» = [1, 6] := by decide
theorem «possible_yaṆ» : possibleRows .y .«Ṇ» = [6] := by decide

end Panini
