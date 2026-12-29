import Panini.Table

/-!
## Aṣṭādhyāyī 1.1.64–75

Rule numbers follow the sūtrapāṭha at
https://samagra.sanskritlibrary.org/grammatical/data/panini.html .
Interpretations and examples follow the Kāśikā entries, in particular
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.64.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.65.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.66.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.67.htm

Each list represents an already segmented domain. The caller chooses the
units (sounds, or entire grammatical constituents for 1.1.66–67), identifies
the case used to state a condition, and supplies the matching predicate.
These operations locate material. They do not prescribe its replacement.
-/

namespace Panini.Context

-- coverage: 1.1.64 | ti_iff | Computes the suffix from the last vowel using a supplied vowel test.
-- coverage: 1.1.65 | upadha_iff | Finds exactly the penultimate sound in a segmented domain.
-- coverage: 1.1.66 | locative_iff | Locative condition selects the immediately preceding unit.
-- coverage: 1.1.67 | ablative_iff | Ablative condition selects the immediately following unit.
-- coverage: 1.1.68 | form_iff | Literal reference uses form equality. Technical terms are tagged by the caller.
-- coverage: 1.1.69 | sound_extension_iff | Later Ṇ or u-marking licenses savarṇa extension given role and phonetics.
-- coverage: 1.1.70 | tapara_iff | A supplied tapara tag restricts an eligible extension to equal duration.
-- coverage: 1.1.71 | pratyahara_iff | Checks the selected Śivasūtra marker row and exact sound interval.
-- coverage: 1.1.72 | tadanta_iff | Tests nonempty suffixes when the qualifier permits this reading.
-- coverage: 1.1.73 | vrddha_initial_iff | Recognizes first vowel ā, ai or au in the local unaccented alphabet.
-- coverage: 1.1.74 | vrddha_of_tyadadi | Checks twelve normalized tyadādi stems without homonym disambiguation.
-- coverage: 1.1.75 | vrddha_place_iff | First vowel e or o with supplied eastern and place-name conditions.

variable {α : Type}

/-- 1.1.64. A later vowel takes precedence over the current sound. -/
def ti? (vowel : α → Bool) : List α → Option (List α)
  | [] => none
  | a :: xs => (ti? vowel xs).or (if vowel a then some (a :: xs) else none)

theorem ti_none_iff {vowel : α → Bool} {xs : List α} :
    ti? vowel xs = none ↔ ∀ x ∈ xs, vowel x = false := by
  induction xs with
  | nil => simp [ti?]
  | cons a xs ih => cases h : vowel a <;> simp [ti?, h, ih, Option.or_eq_none]

theorem ti_at_last_vowel {vowel : α → Bool} (pre : List α) {a : α} {post : List α}
    (ha : vowel a = true) (hp : ∀ x ∈ post, vowel x = false) :
    ti? vowel (pre ++ a :: post) = some (a :: post) := by
  induction pre with
  | nil => simp [ti?, ti_none_iff.mpr hp, ha]
  | cons x pre ih => simp [ti?, ih]

/-- Success characterizes the entire suffix from the last vowel, including
every following consonant. There is no restriction on earlier vowels. -/
theorem ti_iff {vowel : α → Bool} {xs part : List α} :
    ti? vowel xs = some part ↔
      ∃ pre a post, xs = pre ++ a :: post ∧ part = a :: post ∧
        vowel a = true ∧ ∀ x ∈ post, vowel x = false := by
  constructor
  · intro h
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      rw [ti?] at h
      cases ht : ti? vowel xs with
      | none =>
        cases hv : vowel x <;> simp [ht, hv] at h
        exact ⟨[], x, xs, rfl, h.symm, hv, ti_none_iff.mp ht⟩
      | some ys =>
        simp [ht] at h
        obtain ⟨pre, a, post, hx, rest⟩ := ih (ht.trans (congrArg some h))
        exact ⟨x :: pre, a, post, by rw [hx]; rfl, rest⟩
  · rintro ⟨pre, a, post, rfl, rfl, hv, hp⟩
    exact ti_at_last_vowel pre hv hp

/-- 1.1.65. The single sound immediately before the final sound. -/
def upadha? (xs : List α) : Option α := xs.dropLast.getLast?

theorem upadha_iff {xs : List α} {x : α} :
    upadha? xs = some x ↔ ∃ pre y, xs = pre ++ [x, y] := by
  constructor
  · intro h
    have hne : xs ≠ [] := by rintro rfl; contradiction
    obtain ⟨pre, hp⟩ := List.getLast?_eq_some_iff.mp h
    refine ⟨pre, xs.getLast hne, ?_⟩
    have he := xs.dropLast_concat_getLast hne
    rw [hp, List.append_assoc] at he
    exact he.symm
  · rintro ⟨pre, y, rfl⟩
    change upadha? (pre ++ ([x] ++ [y])) = some x
    rw [upadha?, ← List.append_assoc, List.dropLast_concat, List.getLast?_concat]

theorem upadha_none_iff {xs : List α} : upadha? xs = none ↔ xs.length < 2 := by
  rw [upadha?, List.getLast?_eq_none_iff, ← List.length_eq_zero_iff, List.length_dropLast]
  omega

inductive ConditionCase where
  | locative | ablative
  deriving DecidableEq, Repr

/-- 1.1.66–67. The index points to the unit named by the condition.
An absent or non-matching unit cannot license any target. -/
def target? (c : ConditionCase) (test : α → Bool) (xs : List α) (i : Nat) : Option α :=
  if xs[i]?.any test then
    match c, i with
    | .locative, 0 => none
    | .locative, j + 1 => xs[j]?
    | .ablative, j => xs[j + 1]?
  else none

theorem locative_start (test : α → Bool) (xs : List α) :
    target? .locative test xs 0 = none := by simp [target?]

theorem ablative_end (test : α → Bool) (pre : List α) (x : α) :
    target? .ablative test (pre ++ [x]) pre.length = none := by
  simp [target?, List.getElem?_eq_none (l := pre ++ [x]) (i := pre.length + 1) (by simp)]

theorem locative_iff {test : α → Bool} {xs : List α} {i : Nat} {x : α} :
    target? .locative test xs (i + 1) = some x ↔
      xs[i]? = some x ∧ ∃ y, xs[i + 1]? = some y ∧ test y = true := by
  cases h : xs[i + 1]? <;> simp [target?, h, and_comm]

theorem ablative_iff {test : α → Bool} {xs : List α} {i : Nat} {y : α} :
    target? .ablative test xs i = some y ↔
      xs[i + 1]? = some y ∧ ∃ x, xs[i]? = some x ∧ test x = true := by
  cases h : xs[i]? <;> simp [target?, h, and_comm]

/-- One adjacent pair gives the two reciprocal readings. -/
theorem adjacent_targets (pre post : List α) {x y : α} {left right : α → Bool}
    (hl : left x = true) (hr : right y = true) :
    target? .locative right (pre ++ x :: y :: post) (pre.length + 1) = some x ∧
    target? .ablative left (pre ++ x :: y :: post) pre.length = some y := by
  rw [locative_iff, ablative_iff]
  have h₁ : (pre ++ x :: y :: post)[pre.length]? = some x := by simp
  have h₂ : (pre ++ x :: y :: post)[pre.length + 1]? = some y := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rfl
  exact ⟨⟨h₁, y, h₂, hr⟩, ⟨h₂, x, h₁, hl⟩⟩

/-!
### Forms, technical terms and their scope

See the commentary at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.68.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.69.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.70.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.71.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.72.htm
-/

/-- 1.1.68. The caller distinguishes a cited form from a technical term.
A term is supplied with its grammatical extension. -/
inductive Reference (α : Type) where
  | form (cited : α)
  | term (denotation : α → Bool)

def denotes [DecidableEq α] : Reference α → α → Bool
  | .form cited, x => decide (x = cited)
  | .term test, x => test x

theorem form_iff [DecidableEq α] {cited x : α} :
    denotes (.form cited) x = true ↔ x = cited := by simp [denotes]

/-- 1.1.71. A reading includes the chosen marker occurrence. The spelling
must match this row and the start must be earlier than its end. This use
of the rule covers the Śivasūtras only. -/
def pratyahara (start : Sound) (stop : Marker) (row : Nat) : Reference Sound :=
  .term fun x => decide (row ∈ possibleRows start stop ∧ x ∈ decode start row)

theorem pratyahara_iff {start x : Sound} {stop : Marker} {row : Nat} :
    denotes (pratyahara start stop row) x = true ↔
      row ∈ markerRows stop ∧
        ∃ i, sounds.idxOf start ≤ i ∧ i < rowEnd row ∧ sounds[i]? = some x := by
  simp only [denotes, pratyahara, decide_eq_true_eq, mem_possibleRows, mem_decode_iff]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hm, i, hlo, hhi, hx⟩
    exact ⟨⟨hm, Nat.lt_of_le_of_lt hlo hhi⟩, i, hlo, hhi, hx⟩

theorem resolved_iff {start x : Sound} {stop : Marker} {row : Nat}
    (hr : row ∈ possibleRows start stop) :
    denotes (pratyahara start stop row) x = true ↔ x ∈ decode start row := by
  simp [pratyahara, denotes, hr]

/-- The underlying table sound, time measurement and savarṇa test are
parameters. This does not infer articulation, duration or accent. -/
structure Phonetics (α : Type) where
  base : α → Sound
  duration : α → Nat
  savarna : α → α → Bool

/-- The analysis of the rule expression supplies the markers. Here
apratyaya is read as 'not being prescribed' (avidhīyamāna), and tapara
covers the relevant t on either side. -/
structure SoundUse where
  prescribed : Bool := false
  uMarked : Bool := false
  tapara : Bool := false
  deriving DecidableEq, Repr

/-- 1.1.69–70. Use the later Ṇ in aṆ. In the tapara case retain
only equal-duration members of the otherwise licensed class. -/
def soundRef [DecidableEq α] (p : Phonetics α) (u : SoundUse) (a : α) : Reference α :=
  .term fun b =>
    denotes (.form a) b ||
    (!u.prescribed && (denotes (pratyahara .a .«Ṇ» 6) (p.base a) || u.uMarked) &&
      p.savarna a b && (!u.tapara || decide (p.duration b = p.duration a)))

theorem sound_self [DecidableEq α] (p : Phonetics α) (u : SoundUse) (a : α) :
    denotes (soundRef p u a) a = true := by simp [denotes, soundRef]

theorem sound_extension_iff [DecidableEq α] {p : Phonetics α} {u : SoundUse} {a b : α}
    (hne : b ≠ a) :
    denotes (soundRef p u a) b = true ↔
      u.prescribed = false ∧ (p.base a ∈ decode .a 6 ∨ u.uMarked = true) ∧
      p.savarna a b = true ∧ (u.tapara = true → p.duration b = p.duration a) := by
  have hr : 6 ∈ possibleRows .a .«Ṇ» := by decide
  cases ht : u.tapara <;> simp [soundRef, denotes, pratyahara, hr, hne, ht, and_assoc]

theorem prescribed_iff [DecidableEq α] {p : Phonetics α} {u : SoundUse} (hu : u.prescribed)
    {a b : α} : denotes (soundRef p u a) b = true ↔ b = a := by
  simp [soundRef, denotes, hu]

theorem tapara_iff [DecidableEq α] (p : Phonetics α) (u : SoundUse) (a b : α) :
    denotes (soundRef p {u with tapara := true} a) b = true ↔
      denotes (soundRef p {u with tapara := false} a) b = true ∧
      p.duration b = p.duration a := by
  by_cases h : b = a
  · subst b; simp [sound_self]
  · simp [sound_extension_iff h, and_assoc]

/-- 1.1.72. For a qualifying expression to which the tadanta reading
applies, test the entire domain and all nonempty suffixes. Exceptions
concerning which rules admit the reading are outside this operation. -/
def tadanta (qual : List α → Bool) : List α → Bool
  | [] => false
  | x :: xs => qual (x :: xs) || tadanta qual xs

theorem tadanta_iff {qual : List α → Bool} {xs : List α} :
    tadanta qual xs = true ↔
      ∃ pre a post, xs = pre ++ a :: post ∧ qual (a :: post) = true := by
  constructor
  · intro h
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      rcases Bool.or_eq_true_iff.mp h with hq | ht
      · exact ⟨[], x, xs, rfl, hq⟩
      · obtain ⟨pre, a, post, hx, hq⟩ := ih ht
        exact ⟨x :: pre, a, post, by rw [hx]; rfl, hq⟩
  · rintro ⟨pre, a, post, rfl, hq⟩
    induction pre with
    | nil => simp [tadanta, hq]
    | cons x pre ih => simp [tadanta, ih]

/-- A literal qualifier is equivalent to a nonempty list suffix. -/
theorem tadanta_form_iff [DecidableEq α] {part xs : List α} :
    tadanta (denotes (.form part)) xs = true ↔ part ≠ [] ∧ part <:+ xs := by
  rw [tadanta_iff]
  constructor
  · rintro ⟨pre, a, post, rfl, hq⟩
    rw [← form_iff.mp hq]
    exact ⟨List.cons_ne_nil _ _, List.suffix_append _ _⟩
  · rintro ⟨hne, pre, rfl⟩
    cases part with
    | nil => contradiction
    | cons a post => exact ⟨pre, a, post, rfl, form_iff.mpr rfl⟩

/-!
### Three grounds for the designation vṛddha

The first-vowel condition is inherited by 1.1.75 and skipped in 1.1.74.
For 1.1.75 we follow the geographical reading illustrated by the Kāśikā.
See
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.1.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.73.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.74.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.75.htm
and the enumeration at https://ashtadhyayi.github.io/sutra-details/?sutra=1.1.74 .
-/

/-- A local alphabet extending the table by ā ī ū ṝ. Each diphthong
remains a single sound. Accent, nasality and pluta are outside this alphabet. -/
inductive Letter where
  | listed (sound : Sound)
  | aa | ii | uu | rr
  deriving DecidableEq, Repr

def Letter.base : Letter → Sound
  | .listed sound => sound
  | .aa => .a
  | .ii => .i
  | .uu => .u
  | .rr => .«ṛ»

def vowel (a : Letter) : Bool := denotes (pratyahara .a .C 4) a.base

def vrddhi (a : Letter) : Bool := decide (a = .aa) || denotes (pratyahara .ai .C 4) a.base

def eN (a : Letter) : Bool := denotes (pratyahara .e .«Ṅ» 3) a.base

theorem vowel_iff (a : Letter) : vowel a = true ↔ a.base ∈ decode .a 4 :=
  resolved_iff (by decide)

theorem vrddhi_iff (a : Letter) :
    vrddhi a = true ↔ a = .aa ∨ a = .listed .ai ∨ a = .listed .au := by
  have hr : 4 ∈ possibleRows .ai .C := by decide
  have hd : decode .ai 4 = [.ai, .au] := by decide
  cases a <;> simp [vrddhi, Letter.base, resolved_iff hr, hd]

theorem eN_iff (a : Letter) : eN a = true ↔ a = .listed .e ∨ a = .listed .o := by
  have hr : 3 ∈ possibleRows .e .«Ṅ» := by decide
  have hd : decode .e 3 = [.e, .o] := by decide
  cases a <;> simp [eN, Letter.base, resolved_iff hr, hd]

/-- 1.1.73 and 1.1.75 examine only the first vowel. -/
def firstVowelIn (test : Letter → Bool) (xs : List Letter) : Bool :=
  (xs.find? vowel).any test

theorem firstVowelIn_iff {test : Letter → Bool} {xs : List Letter} :
    firstVowelIn test xs = true ↔
      ∃ a, test a = true ∧ vowel a = true ∧
        ∃ pre post, xs = pre ++ a :: post ∧ ∀ x ∈ pre, vowel x = false := by
  have h : firstVowelIn test xs = true ↔
      ∃ a, test a = true ∧ xs.find? vowel = some a := by
    cases h : xs.find? vowel <;> simp [firstVowelIn, h]
  simp only [h, List.find?_eq_some_iff_append, Bool.not_eq_true']

theorem vrddha_initial_iff {xs : List Letter} :
    firstVowelIn vrddhi xs = true ↔
      ∃ a, (a = .aa ∨ a = .listed .ai ∨ a = .listed .au) ∧
        ∃ pre post, xs = pre ++ a :: post ∧ ∀ x ∈ pre, vowel x = false := by
  rw [firstVowelIn_iff]
  constructor
  · rintro ⟨a, ha, _, h⟩
    exact ⟨a, (vrddhi_iff a).mp ha, h⟩
  · rintro ⟨a, ha, h⟩
    refine ⟨a, (vrddhi_iff a).mpr ha, ?_, h⟩
    rcases ha with rfl | rfl | rfl <;> decide

/-- 1.1.74. Stems in order, with the indicatory vowel of bhavat removed.
The input is a normalized stem. Homonymous entries are not distinguished. -/
def tyadadi : List (List Letter) :=
  let stems : List (List Sound) :=
    [[.t, .y, .a, .d], [.t, .a, .d], [.y, .a, .d], [.e, .t, .a, .d],
     [.i, .d, .a, .m], [.a, .d, .a, .s], [.e, .k, .a], [.d, .v, .i],
     [.y, .u, .«ṣ», .m, .a, .d], [.a, .s, .m, .a, .d], [.bh, .a, .v, .a, .t],
     [.k, .i, .m]]
  stems.map (List.map Letter.listed)

/-- The two semantic inputs are supplied independently of the spelling. -/
def vrddha (xs : List Letter) (eastern placeName : Bool) : Bool :=
  firstVowelIn vrddhi xs || decide (xs ∈ tyadadi) ||
    (eastern && placeName && firstVowelIn eN xs)

theorem vrddha_iff {xs : List Letter} {eastern placeName : Bool} :
    vrddha xs eastern placeName = true ↔
      firstVowelIn vrddhi xs = true ∨ xs ∈ tyadadi ∨
      eastern = true ∧ placeName = true ∧ firstVowelIn eN xs = true := by
  simp [vrddha, or_assoc, and_assoc]

theorem vrddha_of_tyadadi {xs : List Letter} (h : xs ∈ tyadadi) (east place : Bool) :
    vrddha xs east place = true := vrddha_iff.mpr (.inr (.inl h))

/-- All twelve lexical entries add genuine cases beyond 1.1.73. -/
theorem tyadadi_adds_twelve :
    tyadadi.Nodup ∧ tyadadi.length = 12 ∧
      ∀ xs ∈ tyadadi, firstVowelIn vrddhi xs = false := by decide

/-- 1.1.75. Once the earlier two grounds are excluded, only an eastern
place name whose first vowel is e or o passes the test. -/
theorem vrddha_place_iff {xs : List Letter} {east place : Bool}
    (hv : firstVowelIn vrddhi xs = false) (ht : xs ∉ tyadadi) :
    vrddha xs east place = true ↔ east = true ∧ place = true ∧
      (xs.find? vowel = some (.listed .e) ∨ xs.find? vowel = some (.listed .o)) := by
  rw [vrddha_iff, hv]
  cases h : xs.find? vowel <;> simp [ht, firstVowelIn, h, eN_iff]

/-! ### Checks on forms and boundary cases -/

theorem agnicit_ti :
    ti? vowel (([.a, .g, .n, .i, .c, .i, .t] : List Sound).map Letter.listed) =
      some [.listed .i, .listed .t] := by decide

theorem ti_boundaries :
    ti? vowel [.listed .k, .listed .t] = none ∧
    ti? vowel [.listed .a, .ii] = some [.ii] := by decide

theorem upadha_examples :
    upadha? ([.p, .a, .c] : List Sound) = some .a ∧
    upadha? ([.a, .n, .t] : List Sound) = some .n ∧
    upadha? ([.i] : List Sound) = none := by decide

/-- At the dadhi + udaka boundary a locative vowel condition selects i.
An intervening t in the second case prevents selection of the more distant i. -/
theorem locative_examples :
    target? .locative (denotes (pratyahara .a .C 4)) [.d, .a, .dh, .i, .u] 4 = some .i ∧
    target? .locative (denotes (pratyahara .a .C 4)) [.i, .t, .a] 2 = some .t ∧
    target? .locative (denotes (pratyahara .a .C 4)) [.i, .t, .a] 1 = none := by decide

theorem ablative_examples :
    target? .ablative (denotes (.form Sound.i)) [.a, .i, .k, .a] 1 = some .k ∧
    target? .ablative (denotes (.form Sound.i)) [.a, .i, .k, .a] 0 = none := by decide

theorem reference_examples :
    denotes (.form Sound.a) .i = false ∧
    denotes (pratyahara .a .C 4) .i = true ∧
    denotes (pratyahara .a .C 3) .i = false ∧
    denotes (pratyahara .a .«Ṇ» 1) .e = false ∧
    denotes (pratyahara .a .«Ṇ» 6) .e = true := by decide

/-- A small test fixture for a, ā and the velar stops. The general
results above allow arbitrary externally supplied phonetics. -/
private def sample : Phonetics Letter where
  base := Letter.base
  duration := fun a => if a = .aa then 2 else 1
  savarna := fun a b =>
    let ku : List Sound := [.k, .kh, .g, .gh, .«ṅ»]
    decide (a.base = b.base ∨ (a.base ∈ ku ∧ b.base ∈ ku))

theorem sound_examples :
    denotes (soundRef sample {} (.listed .a)) .aa = true ∧
    denotes (soundRef sample {tapara := true} (.listed .a)) .aa = false ∧
    denotes (soundRef sample {prescribed := true} (.listed .a)) .aa = false ∧
    denotes (soundRef sample {} (.listed .k)) (.listed .gh) = false ∧
    denotes (soundRef sample {uMarked := true} (.listed .k)) (.listed .gh) = true := by decide

theorem tadanta_examples :
    tadanta (denotes (.form [Sound.i])) [.i] = true ∧
    tadanta (denotes (.form [Sound.i])) [.c, .i] = true ∧
    tadanta (denotes (.form [Sound.i])) [.i, .c] = false := by decide

theorem vrddha_examples :
    vrddha [.listed .m, .aa, .listed .l, .aa] false false = true ∧
    vrddha [.listed .s, .listed .a, .listed .bh, .aa] false false = false ∧
    vrddha [.listed .t, .listed .a, .listed .d] false false = true := by decide

theorem gonarda_cases :
    let gonarda := ([.g, .o, .n, .a, .r, .d, .a] : List Sound).map Letter.listed
    vrddha gonarda true true = true ∧ vrddha gonarda false true = false ∧
      vrddha gonarda true false = false := by decide

end Panini.Context
