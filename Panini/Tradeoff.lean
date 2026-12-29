import Panini.Optimality

/-!
# Shorter layouts with eleven, twelve and thirteen cuts

Overlapping the intervals for different cuts allows a single occurrence to
serve several chains. These are upper bounds for the sound counts. We do
not assume that the layouts are shortest for their respective cut counts.
-/

namespace Panini.Tradeoff

/-- Move k and p before ch, then repeat both after t. This lets chaV
and khaY end together while still allowing caR to start at c. -/
private def commonTail : List Sound := [
  .h, .y, .v, .r, .l, .«ñ», .m, .«ṅ», .«ṇ», .n,
  .jh, .bh, .gh, .«ḍh», .dh, .j, .b, .g, .«ḍ», .d,
  .kh, .ph, .k, .p, .ch, .«ṭh», .th, .c, .«ṭ», .t,
  .k, .p, .«ś», .«ṣ», .s, .h
]

private def vowels : List Sound := [.a, .i, .u, .«ṛ», .«ḷ», .e, .o, .ai, .au]

def thirteenSounds : List Sound := vowels ++ commonTail

def thirteenEnds : List Nat := [3, 5, 7, 9, 13, 14, 19, 21, 24, 29, 39, 44, 45]

/-- A second copy of h, y, v, r before the vowels lets aṬ end with aC. -/
def twelveSounds : List Sound := [.h, .y, .v, .r] ++ thirteenSounds

def twelveEnds : List Nat := [7, 9, 11, 13, 18, 23, 25, 28, 33, 43, 48, 49]

/-- The first cut now serves both yaÑ and yaṆ. A repeated i lets uK and
iK share the fourth cut, with aṆ₁ and aK sharing the fifth. -/
def elevenSounds : List Sound := [
  .jh, .bh, .«ñ», .m, .«ṅ», .«ṇ», .n, .l, .y, .v, .r,
  .h, .e, .o, .ai, .au, .i, .«ṛ», .«ḷ», .u, .i, .a
] ++ commonTail

def elevenEnds : List Nat := [11, 14, 16, 20, 22, 32, 37, 42, 52, 57, 58]

private abbrev Bounds := Nat × Nat
private abbrev Entry := Code × Bounds × Bounds × Bounds

/-- Half-open intervals in the eleven-, twelve- and thirteen-cut layouts,
respectively. All three columns use the same inventory. -/
private def windows : List Entry := [
  ((.a, 2), (17, 22), (4, 9), (0, 5)),
  ((.a, 4), (12, 22), (4, 13), (0, 9)),
  ((.a, 5), (8, 22), (0, 13), (0, 13)),
  ((.a, 1), (19, 22), (4, 7), (0, 3)),
  ((.a, 6), (7, 22), (4, 18), (0, 14)),
  ((.a, 7), (12, 32), (4, 23), (0, 19)),
  ((.a, 14), (12, 58), (4, 49), (0, 45)),
  ((.a, 10), (12, 42), (4, 33), (0, 29)),
  ((.i, 2), (16, 20), (5, 9), (1, 5)),
  ((.i, 4), (12, 20), (5, 13), (1, 9)),
  ((.i, 6), (7, 20), (5, 18), (1, 14)),
  ((.u, 2), (17, 20), (6, 9), (2, 5)),
  ((.e, 3), (12, 14), (9, 11), (5, 7)),
  ((.e, 4), (12, 16), (9, 13), (5, 9)),
  ((.ai, 4), (14, 16), (11, 13), (7, 9)),
  ((.kh, 12), (42, 52), (33, 43), (29, 39)),
  ((.kh, 13), (42, 57), (33, 48), (29, 44)),
  ((.«ṅ», 7), (29, 32), (20, 23), (16, 19)),
  ((.c, 13), (49, 57), (40, 48), (36, 44)),
  ((.ch, 11), (46, 52), (37, 43), (33, 39)),
  ((.j, 10), (37, 42), (28, 33), (24, 29)),
  ((.jh, 12), (32, 52), (23, 43), (19, 39)),
  ((.jh, 13), (32, 57), (23, 48), (19, 44)),
  ((.jh, 14), (32, 58), (23, 49), (19, 45)),
  ((.jh, 10), (32, 42), (23, 33), (19, 29)),
  ((.jh, 9), (32, 37), (23, 28), (19, 24)),
  ((.b, 10), (38, 42), (29, 33), (25, 29)),
  ((.bh, 9), (33, 37), (24, 28), (20, 24)),
  ((.m, 12), (28, 52), (19, 43), (15, 39)),
  ((.y, 8), (0, 11), (14, 25), (10, 21)),
  ((.y, 6), (7, 11), (14, 18), (10, 14)),
  ((.y, 7), (23, 32), (14, 23), (10, 19)),
  ((.y, 12), (23, 52), (14, 43), (10, 39)),
  ((.y, 13), (23, 57), (14, 48), (10, 44)),
  ((.r, 14), (25, 58), (16, 49), (12, 45)),
  ((.v, 14), (24, 58), (15, 49), (11, 45)),
  ((.v, 10), (24, 42), (15, 33), (11, 29)),
  ((.«ś», 13), (54, 57), (45, 48), (41, 44)),
  ((.«ś», 14), (54, 58), (45, 49), (41, 45)),
  ((.h, 14), (23, 58), (14, 49), (10, 45)),
  ((.h, 10), (22, 42), (13, 33), (9, 29))
]

private def valid (xs : List Sound) (marks : List Nat) (p : Code) (b : Bounds) : Bool :=
  let want := decode p.1 p.2
  let got := (xs.take b.2).drop b.1
  decide (b.2 ∈ marks ∧ (∀ x ∈ want, x ∈ got) ∧ (∀ x ∈ got, x ∈ want))

private theorem covered : windows.map Prod.fst = inventory := by rfl

private theorem check {xs : List Sound} {marks : List Nat} (col : Entry → Bounds)
    (ok : ∀ w ∈ windows, valid xs marks w.1 (col w) = true) :
    Represents xs marks := by
  intro p hp
  rw [← covered] at hp
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
  let b := col w
  let got := (xs.take b.2).drop b.1
  have h : b.2 ∈ marks ∧ (∀ x ∈ decode w.1.1 w.1.2, x ∈ got) ∧
      (∀ x ∈ got, x ∈ decode w.1.1 w.1.2) := of_decide_eq_true (ok w hw)
  refine ⟨b.1, b.2, h.1, fun x => ?_⟩
  have same : denote w.1 x ↔ x ∈ got := ⟨h.2.1 x, h.2.2 x⟩
  exact same.trans mem_slice_iff

theorem eleven_represents : Represents elevenSounds elevenEnds := by
  apply check (fun w => w.2.1)
  decide +kernel

theorem eleven_sizes :
    elevenEnds.length = 11 ∧ elevenEnds.Nodup ∧ elevenSounds.length = 58 := by
  decide +kernel

theorem twelve_represents : Represents twelveSounds twelveEnds := by
  apply check (fun w => w.2.2.1)
  decide +kernel

theorem twelve_sizes :
    twelveEnds.length = 12 ∧ twelveEnds.Nodup ∧ twelveSounds.length = 49 := by
  decide +kernel

theorem thirteen_represents : Represents thirteenSounds thirteenEnds := by
  apply check (fun w => w.2.2.2)
  decide +kernel

theorem thirteen_sizes :
    thirteenEnds.length = 13 ∧ thirteenEnds.Nodup ∧ thirteenSounds.length = 45 := by
  decide +kernel

end Panini.Tradeoff
