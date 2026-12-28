import Panini.Optimality

/-!
# Trading extra sound positions for fewer closing markers

Partition the 41 classes into eleven chains under inclusion. Each chain
occupies a separate segment and shares a single closing marker. For example,
the third segment is ai, au, e, o. Its whole length represents eC, and its
last two positions represent eṄ.

The entries in each segment are the successive set differences, starting
with the largest class minus the next largest and ending with the smallest
class. Only membership matters. There is no claim that this construction
minimizes the number of sound positions among eleven-marker representations.
-/

namespace Panini

/-- One line per set difference, with long differences wrapped. In the
comments, a5 means the code starting at a and ending in row 5. -/
def chainSounds : List Sound := [
  -- [0, 42)   a14 ⊃ a10 ⊃ a7 ⊃ a6 ⊃ a5 ⊃ a4 ⊃ a2 ⊃ a1
  .kh, .ph, .ch, .«ṭh», .th, .c, .«ṭ», .t, .k, .p,
  .«ś», .«ṣ», .s,
  .jh, .bh, .gh, .«ḍh», .dh, .j, .b, .g, .«ḍ», .d,
  .«ñ», .m, .«ṅ», .«ṇ», .n,
  .l,
  .h, .y, .v, .r,
  .e, .o, .ai, .au,
  .«ṛ», .«ḷ»,
  .a, .i, .u,
  -- [42, 55)   i6 ⊃ i4 ⊃ i2 ⊃ u2
  .h, .y, .v, .r, .l,
  .e, .o, .ai, .au,
  .i,
  .u, .«ṛ», .«ḷ»,
  -- [55, 59)   e4 ⊃ e3
  .ai, .au,
  .e, .o,
  -- [59, 61)   ai4
  .ai, .au,
  -- [61, 93)   y13 ⊃ y12 ⊃ m12 ⊃ ṅ7
  .«ś», .«ṣ», .s,
  .y, .v, .r, .l, .«ñ»,
  .m, .jh, .bh, .gh, .«ḍh», .dh, .j, .b, .g, .«ḍ»,
  .d, .kh, .ph, .ch, .«ṭh», .th, .c, .«ṭ», .t, .k,
  .p,
  .«ṅ», .«ṇ», .n,
  -- [93, 125)   v14 ⊃ kh13 ⊃ kh12 ⊃ ch11
  .v, .r, .l, .«ñ», .m, .«ṅ», .«ṇ», .n, .jh, .bh,
  .gh, .«ḍh», .dh, .j, .b, .g, .«ḍ», .d, .h,
  .«ś», .«ṣ», .s,
  .kh, .ph, .k, .p,
  .ch, .«ṭh», .th, .c, .«ṭ», .t,
  -- [125, 156)   r14 ⊃ jh13 ⊃ jh12 ⊃ j10 ⊃ b10
  .r, .l, .«ñ», .m, .«ṅ», .«ṇ», .n, .h,
  .«ś», .«ṣ», .s,
  .jh, .bh, .gh, .«ḍh», .dh, .kh, .ph, .ch, .«ṭh», .th,
  .c, .«ṭ», .t, .k, .p,
  .j,
  .b, .g, .«ḍ», .d,
  -- [156, 174)   v10 ⊃ jh10 ⊃ jh9 ⊃ bh9
  .v, .r, .l, .«ñ», .m, .«ṅ», .«ṇ», .n,
  .j, .b, .g, .«ḍ», .d,
  .jh,
  .bh, .gh, .«ḍh», .dh,
  -- [174, 194)   h10 ⊃ y8 ⊃ y7 ⊃ y6
  .h, .gh, .«ḍh», .dh, .j, .b, .g, .«ḍ», .d,
  .jh, .bh,
  .«ñ», .m, .«ṅ», .«ṇ», .n,
  .y, .v, .r, .l,
  -- [194, 227)   h14 ⊃ jh14 ⊃ c13 ⊃ ś13
  .y, .v, .r, .l, .«ñ», .m, .«ṅ», .«ṇ», .n,
  .jh, .bh, .gh, .«ḍh», .dh, .j, .b, .g, .«ḍ», .d,
  .kh, .ph, .ch, .«ṭh», .th, .h,
  .c, .«ṭ», .t, .k, .p,
  .«ś», .«ṣ», .s,
  -- [227, 231)   ś14
  .«ś», .«ṣ», .s, .h
]

def chainEnds : List Nat := [42, 55, 59, 61, 93, 125, 156, 174, 194, 227, 231]

theorem chain_sizes :
    chainEnds.length = 11 ∧ chainEnds.Nodup ∧ chainSounds.length = 231 := by decide +kernel

/-- Entries give the original code and its new half-open interval [lo,hi). -/
private def windows : List (Code × Nat × Nat) := [
  ((.a, 14), 0, 42),
  ((.a, 10), 13, 42),
  ((.a, 7), 23, 42),
  ((.a, 6), 28, 42),
  ((.a, 5), 29, 42),
  ((.a, 4), 33, 42),
  ((.a, 2), 37, 42),
  ((.a, 1), 39, 42),
  ((.i, 6), 42, 55),
  ((.i, 4), 47, 55),
  ((.i, 2), 51, 55),
  ((.u, 2), 52, 55),
  ((.e, 4), 55, 59),
  ((.e, 3), 57, 59),
  ((.ai, 4), 59, 61),
  ((.y, 13), 61, 93),
  ((.y, 12), 64, 93),
  ((.m, 12), 69, 93),
  ((.«ṅ», 7), 90, 93),
  ((.v, 14), 93, 125),
  ((.kh, 13), 112, 125),
  ((.kh, 12), 115, 125),
  ((.ch, 11), 119, 125),
  ((.r, 14), 125, 156),
  ((.jh, 13), 133, 156),
  ((.jh, 12), 136, 156),
  ((.j, 10), 151, 156),
  ((.b, 10), 152, 156),
  ((.v, 10), 156, 174),
  ((.jh, 10), 164, 174),
  ((.jh, 9), 169, 174),
  ((.bh, 9), 170, 174),
  ((.h, 10), 174, 194),
  ((.y, 8), 183, 194),
  ((.y, 7), 185, 194),
  ((.y, 6), 190, 194),
  ((.h, 14), 194, 227),
  ((.jh, 14), 203, 227),
  ((.c, 13), 219, 227),
  ((.«ś», 13), 224, 227),
  ((.«ś», 14), 227, 231)
]

private theorem covered : ∀ p ∈ inventory, p ∈ windows.map Prod.fst := by decide +kernel

/-- Check that the endpoint is marked and both sets have the same members. -/
private def validWindow (w : Code × Nat × Nat) : Bool :=
  let want := decode w.1.1 w.1.2
  let got := (chainSounds.take w.2.2).drop w.2.1
  decide (w.2.2 ∈ chainEnds ∧ (∀ x ∈ want, x ∈ got) ∧ (∀ x ∈ got, x ∈ want))

private theorem verified : ∀ w ∈ windows, validWindow w = true := by decide +kernel

private theorem marked_window (p : Code) (lo hi : Nat)
    (h : validWindow (p, lo, hi) = true) : Marked chainSounds chainEnds (denote p) := by
  let got := (chainSounds.take hi).drop lo
  have ok : hi ∈ chainEnds ∧ (∀ x ∈ decode p.1 p.2, x ∈ got) ∧
      (∀ x ∈ got, x ∈ decode p.1 p.2) := of_decide_eq_true h
  refine ⟨lo, hi, ok.1, fun x => ?_⟩
  have same : denote p x ↔ x ∈ got := ⟨ok.2.1 x, ok.2.2 x⟩
  exact same.trans mem_slice_iff

theorem chain_represents : Represents chainSounds chainEnds := by
  intro p hp
  obtain ⟨⟨q, lo, hi⟩, hw, eq⟩ := List.mem_map.mp (covered p hp)
  change q = p at eq
  subst q
  exact marked_window p lo hi (verified _ hw)

end Panini
