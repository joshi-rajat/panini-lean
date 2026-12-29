import Panini.Batch.B023
import Panini.Batch.B098
import Panini.Batch.B146
import Panini.Grammar.Visarga
import Panini.Grammar.VowelJunction

/-!
# Additive numerals with dvi, tri or aṣṭan

Take the dvandva reading of units plus tens, smaller member first, below
one hundred. The input is already ordered and compound formation is
chosen. Use the collective analysis, setting aside the alternative with
ellipsis, agreement, gender and accent. We give the uninflected spelling
used in counting, with daśa for ten and aṣṭa for the unchanged first member.
This is not a reconstruction of the n-final stem for all case endings.

The Nyāsa on 6.3.47 explicitly notes the long vowel by merger even when
the substitution is blocked before aśīti. On 6.3.48 it analyzes trayas
with final s and ru. We reuse the primary pada-edge sound calculations
for these contacts only. The independent-word interfaces of Visarga and
VowelJunction do not license compounds. Here B023 supplies the compound
analysis and B146 supplies the first member. We retain ordinary written
ḥ before p and sibilants, omitting phonetic variants and optional hiatus.
The counted-object comparison stops before the compound-final suffix.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.2.25.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.2.29.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.1.59.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.47.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.48.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.49.htm
* https://docs.filologi.no/sanskrit/Bucknell_Sanskrit_Manual.pdf#page=60
-/

namespace Panini.Derivation.NumeralCompound

open Batch Grammar

inductive Digit where
  | two | three | eight
  deriving DecidableEq, Repr

def Digit.unit : Digit → B146.UnitStem
  | .two => .dvi
  | .three => .tri
  | .eight => .astan

def Digit.value : Digit → Nat
  | .two => 2
  | .three => 3
  | .eight => 8

def digits : List Digit := [.two, .three, .eight]

theorem in_digits (d : Digit) : d ∈ digits := by cases d <;> decide

/-- k counts tens. Ten is primitive, and śata is outside this construction. -/
def tens (k : Nat) : List String :=
  if k = 1 then ["daśa"]
  else if k < 10 then B098.stems .nom .ordinary (.tens k) (.counting .association)
  else []

def readTens (s : String) : Option Nat :=
  if s = "daśa" then some 10 else B098.readDecade s

-- coverage: 5.1.59 | tens_value | For 20 through 90 use the collective decade vocabulary and recover its value, adjoining primitive ten separately.
theorem tens_value {s : String} {k : Nat} (h : s ∈ tens k) :
    1 ≤ k ∧ k < 10 ∧ readTens s = some (10 * k) := by
  unfold tens at h
  split at h
  · subst k
    simp only [List.mem_singleton] at h
    subst s
    exact ⟨by decide, by decide, rfl⟩
  · split at h
    · have lo := (B098.association_decades k).mp (List.ne_nil_of_mem h)
      have hr := B098.decade_round_trip h
      have ne : s ≠ "daśa" := by
        rintro rfl
        change none = some _ at hr
        contradiction
      exact ⟨by omega, by omega, by simp [readTens, ne, hr]⟩
    · contradiction

inductive Reading where
  | sum
  | groups (objects : Bool)

def request (d : Digit) (s : String) : Reading → B023.Request
  | .sum => .coordination [d.unit.basic, s] .samahara
  | .groups b => .estimate d.unit.basic s b

/-- At a supplied right member, use the compound category as the veto
on first-member substitution. An unlicensed analysis has no forms. -/
def first (d : Digit) (k : Nat) (s : String) (r : Reading) : List String :=
  match B023.analyze (request d s r) with
  | none => []
  | some (kind, _) => B146.numeral d.unit (decide (kind = .bahuvrihi)) (some k)

-- coverage: 2.2.29 | additive | The two-member collective dvandva permits the ordinary numeral choices.
-- connects: Panini.Batch.B023 | Panini.Batch.B146 | additive | Supply the category of the licensed coordination to the numeral substitution.
theorem additive (d : Digit) (k : Nat) (s : String) :
    first d k s .sum = B146.numeral d.unit false (some k) := by
  have hc := (B023.conjunctive_readings [d.unit.basic, s] .samahara).mpr
    ⟨by simp, Or.inr rfl⟩
  unfold first request
  rw [hc]
  rfl

-- coverage: 2.2.25 | group_contrast | The counted-object reading of dvi or tri with daśa yields bahuvrīhi and preserves the first member. Reject the same request without that reading.
-- connects: Panini.Batch.B023 | Panini.Batch.B146 | group_contrast | Compare first members in dvādaśa and trayodaśa with the groups of ten before the final suffix.
theorem group_contrast (d : Digit) (h : d ≠ .eight) :
    first d 1 "daśa" .sum = [d.unit.alternate] ∧
    first d 1 "daśa" (.groups true) = [d.unit.basic] ∧
    first d 1 "daśa" (.groups false) = [] ∧ d.unit.basic ≠ d.unit.alternate := by
  cases d <;> first | contradiction | decide

/-- Only aśīti is vowel initial here. The first of the available
visarga spellings uses the conventional ḥ where optional. -/
def join (left right : String) : List String :=
  if left = "trayas" then (Visarga.pair left right).take 1
  else
    match left.toList.reverse, right.toList with
    | 'i' :: xs, 'a' :: ys =>
      (VowelJunction.primary .word .i .a).map (·.surface (String.mk xs.reverse) (String.mk ys))
    | 'a' :: xs, 'a' :: ys =>
      (VowelJunction.primary .word .a .a).map (·.surface (String.mk xs.reverse) (String.mk ys))
    | _, _ => [left ++ right]

def forms (d : Digit) (k : Nat) : List String :=
  (tens k).flatMap fun s => (first d k s .sum).flatMap (join · s)

-- coverage: 6.3.47 | early | Two and eight obligatorily change before the first three tens in the additive reading.
-- coverage: 6.3.48 | early | Three supplies trayas before the first three tens, including both voiced and voiceless onsets.
-- connects: Panini.Batch.B098 | Panini.Batch.B146 | early | Every admitted early decade combines with exactly the substituted first member.
theorem early (d : Digit) (k : Nat) (lo : 1 ≤ k) (hi : k < 4) :
    forms d k = (tens k).flatMap (join d.unit.alternate) := by
  have he : B146.numeral d.unit false (some k) = [d.unit.alternate] := by
    cases d
    · exact (B146.twoAndEight k lo hi).1
    · exact (B146.threeSubstitution k lo hi).1
    · exact (B146.twoAndEight k lo hi).2
  simp [forms, additive, he]

-- coverage: 6.3.49 | later | From forty through ninety apart from eighty, admit the unchanged and substituted members and render both contacts.
-- connects: Panini.Batch.B098 | Panini.Batch.B146 | later | Combine the optional pair with the lexical decade in its original order.
theorem later (d : Digit) (k : Nat) (lo : 4 ≤ k) (hi : k < 10) (ne : k ≠ 8) :
    forms d k = (tens k).flatMap fun s =>
      join d.unit.basic s ++ join d.unit.alternate s := by
  simp [forms, additive, (B146.choiceInLaterTens d.unit k lo hi ne).1]

-- coverage: 6.1.77 | eighty | The unchanged i of dvi and tri becomes y before the initial a of aśīti.
-- coverage: 6.1.101 | eighty | The unchanged short a of aṣṭa coalesces with the a of aśīti, even though the first-member substitution is excluded.
-- connects: Panini.Batch.B146 | Panini.Grammar.VowelJunction | eighty | Separate the blocked substitution from the independent vowel operation at eighty.
theorem eighty (d : Digit) :
    first d 8 "aśīti" .sum = [d.unit.basic] ∧
    forms d 8 = [match d with
      | .two => "dvyaśīti"
      | .three => "tryaśīti"
      | .eight => "aṣṭāśīti"] := by
  cases d <;> decide +kernel

-- connects: Panini.Batch.B146 | Panini.Grammar.Visarga | trayas_contacts | Recover the different realizations of the substitute in all eight eligible tens.
theorem trayas_contacts :
    ([1, 2, 3, 4, 5, 6, 7, 9].map fun k => (forms .three k).getLast?) =
      ["trayodaśa", "trayoviṃśati", "trayastriṃśat", "trayaścatvāriṃśat",
       "trayaḥpañcāśat", "trayaḥṣaṣṭi", "trayaḥsaptati", "trayonavati"].map some := by
  decide +kernel

/-- Both choices survive the contact wherever optional. The domain excludes
bare units and combinations with śata or a larger second member. -/
theorem forms_count (d : Digit) (k : Nat) :
    (forms d k).length = if k = 0 ∨ 10 ≤ k then 0
      else if k < 4 ∨ k = 8 then 1 else 2 := by
  by_cases h : k < 10
  · have test : ∀ u ∈ digits, ∀ t ∈ List.range 10, (forms u t).length =
        if t = 0 then 0 else if t < 4 ∨ t = 8 then 1 else 2 := by decide +kernel
    simpa [Nat.not_le.mpr h] using test d (in_digits d) k (List.mem_range.mpr h)
  · simp [forms, tens, h, show k ≠ 1 by omega, Nat.le_of_not_lt h]

/-! ## Recover the pre-contact analysis, including the optional choice -/

structure Analysis where
  digit : Digit
  decade : Nat
  left : String
  right : String
  deriving DecidableEq, Repr

def Analysis.value (a : Analysis) := 10 * a.decade + a.digit.value

/-- Build an index solely from the lexical rules and their sound operations. -/
def index : List (String × Analysis) :=
  (List.range 10).flatMap fun k =>
    digits.flatMap fun d =>
      (tens k).flatMap fun s =>
        (first d k s .sum).flatMap fun x =>
          (join x s).map fun w => (w, ⟨d, k, x, s⟩)

def analyze? (w : String) := index.lookup w

theorem no_collisions : index.length = 42 ∧ (index.map Prod.fst).Nodup := by
  decide +kernel

private theorem unique_lookup {A : Type} (xs : List (String × A))
    (h : (xs.map Prod.fst).Nodup) (w : String) (a : A) :
    xs.lookup w = some a ↔ (w, a) ∈ xs := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨s, x⟩ := p
    rw [List.map_cons, List.nodup_cons] at h
    by_cases e : w = s
    · subst s
      have hn : (w, a) ∉ xs := fun hm => h.1 (List.mem_map.mpr ⟨_, hm, rfl⟩)
      simp [List.lookup_cons, hn, eq_comm]
    · simp [List.lookup_cons, e, beq_eq_false_iff_ne.mpr e, ih h.2]

theorem analyze_iff (w : String) (a : Analysis) :
    analyze? w = some a ↔
    a.right ∈ tens a.decade ∧
    a.left ∈ first a.digit a.decade a.right .sum ∧
    w ∈ join a.left a.right := by
  rw [analyze?, unique_lookup index no_collisions.2]
  simp only [index, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨k, _, d, _, s, hs, x, hx, y, hy, rfl, rfl⟩
    exact ⟨hs, hx, hy⟩
  · rintro ⟨hs, hx, hw⟩
    exact ⟨_, (tens_value hs).2.1, _, in_digits a.digit, _, hs, _, hx, _, hw, rfl, rfl⟩

theorem recover (w : String) (d : Digit) (k : Nat) :
    w ∈ forms d k ↔ ∃ x s, analyze? w = some ⟨d, k, x, s⟩ := by
  simp only [forms, List.mem_flatMap, analyze_iff]
  constructor
  · rintro ⟨s, hs, x, hx, hw⟩
    exact ⟨x, s, hs, hx, hw⟩
  · rintro ⟨x, s, hs, hx, hw⟩
    exact ⟨s, hs, x, hx, hw⟩

/-- Recover the number from the actual lexical right member. -/
def read? (w : String) : Option Nat := do
  let a ← analyze? w
  let t ← readTens a.right
  return t + a.digit.value

-- connects: Panini.Batch.B098 | Panini.Batch.B146 | read_value | The lexical decade read from the recovered split contributes precisely ten times its index to the sum.
theorem read_value {w : String} {a : Analysis} (h : analyze? w = some a) :
    read? w = some a.value := by
  have ht := (tens_value ((analyze_iff w a).mp h).1).2.2
  simp [read?, h, ht, Analysis.value]

/-- Split the supplied number arithmetically, without consulting the index. -/
def spell (n : Nat) : List String :=
  digits.flatMap fun d =>
    if n % 10 = d.value then forms d (n / 10) else []

private theorem spell_iff (w : String) (n : Nat) :
    w ∈ spell n ↔ ∃ d k, n = 10 * k + Digit.value d ∧ w ∈ forms d k := by
  rw [spell, List.mem_flatMap]
  constructor
  · rintro ⟨d, _, hw⟩
    split at hw
    · exact ⟨d, n / 10, by omega, hw⟩
    · contradiction
  · rintro ⟨d, k, rfl, hw⟩
    have hd : d.value < 10 := by cases d <;> decide
    refine ⟨d, in_digits d, ?_⟩
    rw [if_pos (by omega), show (10 * k + d.value) / 10 = k by omega]
    exact hw

/-- Exact inverse, including both alternatives, for arbitrary text and Nat.
Unknown spellings and unsupported numbers yield no additional pairs. -/
theorem round_trip (w : String) (n : Nat) : read? w = some n ↔ w ∈ spell n := by
  rw [spell_iff]
  constructor
  · intro hw
    cases h : analyze? w with
    | none => simp [read?, h] at hw
    | some a =>
      rw [read_value h, Option.some.injEq] at hw
      exact ⟨a.digit, a.decade, hw.symm,
        (recover w a.digit a.decade).mpr ⟨a.left, a.right, h⟩⟩
  · rintro ⟨d, k, rfl, hw⟩
    obtain ⟨x, s, h⟩ := (recover w d k).mp hw
    exact read_value h

example : spell 12 = ["dvādaśa"] ∧ spell 42 = ["dvicatvāriṃśat", "dvācatvāriṃśat"] ∧
    spell 53 = ["tripañcāśat", "trayaḥpañcāśat"] ∧
    spell 58 = ["aṣṭapañcāśat", "aṣṭāpañcāśat"] ∧
    spell 11 = [] ∧ spell 102 = [] := by decide +kernel

example : analyze? "aṣṭāśīti" = some ⟨.eight, 8, "aṣṭa", "aśīti"⟩ ∧
    analyze? "trayoviṃśati" = some ⟨.three, 2, "trayas", "viṃśati"⟩ ∧
    read? "dvāaśīti" = none ∧ read? "tridaśa" = none ∧
    read? "tripañcāśat" = some 53 ∧ read? "trayaḥpañcāśat" = some 53 := by
  decide +kernel

end Panini.Derivation.NumeralCompound
