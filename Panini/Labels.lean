import Panini.Table

/-!
# Designations and the singleton principle, Aṣṭādhyāyī 1.1.20–26

Numbering follows the Ashtadhyayi.com sūtrapāṭha. The Kāśikā and Nyāsa
passages linked below specify the readings. Inputs are already analyzed.
Root and affix identity, senses of ambiguous words and the ordinary numeral
lexicon are supplied by the caller. These functions do not analyze a surface
string, infer word meanings, or perform the later inflectional rules.
-/

namespace Panini.Labels

/-! ## 1.1.20 दाधा घ्वदाप्

The Kāśikā lists four dā and two dhā roots after exclusion. We retain
dāp and daip as separate candidates in the dā family. Family membership
records a possible form of the root, independently of its present spelling.
See https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.20.htm
and https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.20/ .
-/

/-- The eight relevant Dhātupāṭha identities, with a residual class. -/
inductive Root where
  | «ḍudāñ» | «dāṇ» | «do» | «deṅ» | «ḍudhāñ» | «dheṭ» | «dāp» | daip | other
  deriving DecidableEq, Repr

inductive Family where
  | da | dha | other
  deriving DecidableEq, Repr

def family : Root → Family
  | .«ḍudāñ» | .«dāṇ» | .«do» | .«deṅ» | .«dāp» | .daip => .da
  | .«ḍudhāñ» | .«dheṭ» => .dha
  | .other => .other

def ghu (r : Root) : Bool :=
  (family r == .da || family r == .dha) && r != .«dāp» && r != .daip

-- coverage: 1.1.20 | ghu_iff | Six ghu roots by lexical identity after excluding dāp and daip.
theorem ghu_iff (r : Root) :
    ghu r = true ↔
      r ∈ [.«ḍudāñ», .«dāṇ», .«do», .«deṅ», .«ḍudhāñ», .«dheṭ»] := by
  cases r <;> decide

theorem ghu_exclusions (r : Root) :
    family r ≠ .other ∧ ghu r = false ↔ r = .«dāp» ∨ r = .daip := by
  cases r <;> decide

/-! ## 1.1.21 आद्यन्तवदेकस्मिन्

The Kāśikā gives separate initial and final operations on single sounds.
We model either operation as an arbitrary replacement of one list element.
There is no claim that both must apply or that this rule orders them.
See https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.21.htm .
-/

variable {α : Type}

def atInitial (f : α → α) (xs : List α) : List α := xs.modify 0 f

def atFinal (f : α → α) (xs : List α) : List α := xs.modify (xs.length - 1) f

-- coverage: 1.1.21 | singleton_endpoints | A singleton admits either initial or final replacement independently.
theorem singleton_endpoints (f g : α → α) (x : α) :
    atInitial f [x] = [f x] ∧ atFinal g [x] = [g x] := by
  constructor <;> rfl

/-- On longer inputs the two operations always commute, even when the
initial and final elements have the same value. On a singleton, the order
matters exactly when the replacements disagree under composition there. -/
theorem endpoint_order_iff (f g : α → α) (xs : List α) :
    atInitial f (atFinal g xs) ≠ atFinal g (atInitial f xs) ↔
    ∃ x, xs = [x] ∧ f (g x) ≠ g (f x) := by
  match xs with
  | [] => simp [atInitial, atFinal]
  | [x] => simp [atInitial, atFinal]
  | x :: y :: ys => simp [atInitial, atFinal, List.modify]

/-! ## 1.1.22 तरप्तमपौ घः and 1.1.26 क्तक्तवतू निष्ठा

Affix identities include their indicatory letters. This test is on an
affix itself, as distinct from the stem bearing an affix in 1.1.23–25.
See https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.22/ and
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.26.htm .
-/

inductive Affix where
  | tarap | tamap | kta | ktavatu | other
  deriving DecidableEq, Repr

inductive AffixLabel where
  | gha | nistha
  deriving DecidableEq, Repr

def affixLabel : Affix → Option AffixLabel
  | .tarap | .tamap => some .gha
  | .kta | .ktavatu => some .nistha
  | .other => none

-- coverage: 1.1.22 | gha_iff | Gha classifies the affixes tarap and tamap by identity.
theorem gha_iff (a : Affix) :
    affixLabel a = some .gha ↔ a = .tarap ∨ a = .tamap := by
  cases a <;> decide

-- coverage: 1.1.26 | nistha_iff | Niṣṭhā classifies the affixes kta and ktavatu by identity.
theorem nistha_iff (a : Affix) :
    affixLabel a = some .nistha ↔ a = .kta ∨ a = .ktavatu := by
  cases a <;> decide

theorem gha_nistha_disjoint (a : Affix) :
    ¬ (affixLabel a = some .gha ∧ affixLabel a = some .nistha) := by
  simp_all

/-! ## 1.1.23 बहुगणवतुडति संख्या, 1.1.24 ष्णान्ता षट्, 1.1.25 डति च

* The Kāśikā restricts bahu and gaṇa to number senses. Ordinary numerals
  are already available alongside the four cases of 1.1.23. We omit the
  additional vārttika about compounds beginning in ardha.
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.23.htm
* The final ṣ or dental n of 1.1.24 is checked in the original stem.
  A later addition or loss of n has no effect on this test.
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.24.htm
* Following the Nyāsa, the taddhita ḍati of kati counts. The homonymous
  kṛt affix in pati does not.
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.25.htm
-/

inductive Sense where
  | number | other
  deriving DecidableEq, Repr

inductive DatiKind where
  | taddhita | krt
  deriving DecidableEq, Repr

/-- Disjoint analyses for this fragment. A lexical entry outside the
special cases supplies a nonempty stem and its ordinary numeral status.
Derived entries supply the segment sequence preceding the suffix. -/
inductive Stem where
  | ordinaryNumeral (first : Sound) (rest : List Sound)
  | other (first : Sound) (rest : List Sound)
  | bahu (sense : Sense)
  | gana (sense : Sense)
  | vatup (body : List Sound)
  | dati (kind : DatiKind) (body : List Sound)
  deriving DecidableEq, Repr

/-- A projection of the uninflected stem to the table's sound classes.
Only the final consonant matters. Vowel length is ignored. For the two
suffixes the surviving segments are vat and ati. -/
def original : Stem → List Sound
  | .ordinaryNumeral x xs | .other x xs => x :: xs
  | .bahu _ => [.b, .a, .h, .u]
  | .gana _ => [.g, .a, .«ṇ», .a]
  | .vatup body => body ++ [.v, .a, .t]
  | .dati _ body => body ++ [.a, .t, .i]

/-- The extension made by 1.1.23 alone. -/
def from23 : Stem → Bool
  | .bahu .number | .gana .number | .vatup _ | .dati .taddhita _ => true
  | _ => false

def samkhya : Stem → Bool
  | .ordinaryNumeral _ _ => true
  | s => from23 s

def from24 (s : Stem) : Bool :=
  samkhya s && ((original s).getLast? == some .«ṣ» || (original s).getLast? == some .n)

def from25 (s : Stem) : Bool :=
  samkhya s && match s with
    | .dati _ _ => true
    | _ => false

/-- The two licenses for the designation ṣaṭ. -/
def sat (s : Stem) : Bool := from24 s || from25 s

-- coverage: 1.1.23 | from23_iff | Numeral uses of bahu and gaṇa plus vatup and taddhita ḍati stems.
theorem from23_iff (s : Stem) :
    from23 s = true ↔ s = .bahu .number ∨ s = .gana .number ∨
      (∃ body, s = .vatup body) ∨ (∃ body, s = .dati .taddhita body) := by
  cases s with
  | bahu sense | gana sense => cases sense <;> simp [from23]
  | dati kind _ => cases kind <;> simp [from23]
  | _ => simp [from23]

theorem samkhya_iff (s : Stem) :
    samkhya s = true ↔ (∃ x xs, s = .ordinaryNumeral x xs) ∨ from23 s = true := by
  cases s <;> simp [samkhya]

-- coverage: 1.1.24 | from24_iff | A numeral ending in ṣ or dental n in its original stem.
/-- A specification in terms of a decomposition into a prefix and the
required last segment, independent of how the program reads the end. -/
theorem from24_iff (s : Stem) :
    from24 s = true ↔ samkhya s = true ∧
      ((∃ xs, original s = xs ++ [.«ṣ»]) ∨ (∃ xs, original s = xs ++ [.n])) := by
  simp [from24, List.getLast?_eq_some_iff]

-- coverage: 1.1.25 | from25_iff | Taddhita ḍati gives ṣaṭ. The homonymous kṛt suffix is excluded.
theorem from25_iff (s : Stem) :
    from25 s = true ↔ ∃ body, s = .dati .taddhita body := by
  cases s with
  | dati kind _ => cases kind <;> simp [from25, samkhya, from23]
  | _ => simp [from25]

theorem sat_implies_samkhya (s : Stem) (h : sat s = true) : samkhya s = true := by
  simp only [sat, from24, from25, Bool.or_eq_true, Bool.and_eq_true] at h
  exact h.elim And.left And.left

/-- None of the four additions in 1.1.23 ends in ṣ or n. In particular
1.1.24 cannot establish the designation needed for kati. -/
theorem from23_excludes_from24 (s : Stem) (h : from23 s = true) : from24 s = false := by
  rcases (from23_iff s).mp h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp [from24, original, List.getLast?_append]

theorem sat_among_additions (s : Stem) (h : from23 s = true) :
    sat s = true ↔ ∃ body, s = .dati .taddhita body := by
  rw [sat, from23_excludes_from24 s h, Bool.false_or, from25_iff]

theorem sat_unique_rule (s : Stem) :
    ¬ (from24 s = true ∧ from25 s = true) := by
  rintro ⟨h24, h25⟩
  obtain ⟨body, rfl⟩ := (from25_iff s).mp h25
  exact Bool.noConfusion (h24.symm.trans (from23_excludes_from24 _ rfl))

/-- Examples include pañcan and ṣaṣ, śata and a nonnumeral ending in n.
The two ḍati examples use kati and pati. -/
theorem numeral_examples :
    sat (.ordinaryNumeral .p [.a, .«ñ», .c, .a, .n]) = true ∧
    sat (.ordinaryNumeral .«ṣ» [.a, .«ṣ»]) = true ∧
    sat (.ordinaryNumeral .«ś» [.a, .t, .a]) = false ∧
    sat (.other .p [.a, .m, .a, .n]) = false ∧
    sat (.dati .taddhita [.k]) = true ∧ sat (.dati .krt [.p]) = false ∧
    samkhya (.vatup [.t, .a]) = true ∧ sat (.vatup [.t, .a]) = false ∧
    samkhya (.bahu .number) = true ∧ samkhya (.bahu .other) = false ∧
    samkhya (.gana .number) = true ∧ samkhya (.gana .other) = false := by decide

end Panini.Labels
