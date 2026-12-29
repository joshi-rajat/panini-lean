import Std

/-!
# Local sandhi operations, Aṣṭādhyāyī 6.1.101–120

The input is already in saṃhitā. A letter is a single SLP1 character, so e.g.
ā ī ū ṛ ṝ au kh ṅ ṇ ṣ dh are A I U f F O K N R z D. A list carries the actual
sounds undergoing a rewrite. Morpheme identity, grammatical gender, derivational
origin, quantity, prosodic boundaries and pitch are supplied where relevant.
We check intermediate forms, before final s treatment and other later operations.
No unrestricted derivation order, accent assignment or text segmentation is claimed.

## Sources for the restricted analyses and examples
* Sūtrapāṭha at https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
* Kāśikā and Nyāsa, ad 6.1.101–120, using the individual pages numbered by
  sūtra (some internal edition numbers differ from the URL numbers).
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.106.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.108.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.112.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.115.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.120.htm
* Padamañjarī on the two independent environments of 6.1.119
  https://ashtadhyayi.github.io/suutra/6.1/6.1.119/
* Kāśikā on the stem operations deferred below
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.109.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.110.htm
-/
namespace Panini.Batch.B128

abbrev Segments := List Char

inductive Series where
  | a | i | u | r
  deriving DecidableEq

inductive Qty where
  | short | long
  deriving DecidableEq

def vocalic : Series → Qty → Char
  | .a, .short => 'a'
  | .a, .long => 'A'
  | .i, .short => 'i'
  | .i, .long => 'I'
  | .u, .short => 'u'
  | .u, .long => 'U'
  | .r, .short => 'f'
  | .r, .long => 'F'

/-- The ordinary merger, away from more specific rules. The rare ḷ and
    its alternative treatments with ṛ, as well as pluta, are outside this type. -/
def homogeneous (l : Segments) (x : Series) (m : Qty) (y : Series) (n : Qty)
    (r : Segments) : Segments :=
  if x = y then l ++ vocalic x .long :: r
  else l ++ vocalic x m :: vocalic y n :: r

-- coverage: 6.1.101 | homogeneous_contracts | Equal a i u ṛ series merge to the same long vowel for both input quantities, with arbitrary context.
theorem homogeneous_contracts (l r : Segments) (x : Series) (m n : Qty) :
    homogeneous l x m x n r = l ++ vocalic x .long :: r ∧
    (homogeneous l x m x n r).length + 1 =
      (l ++ vocalic x m :: vocalic x n :: r).length := by
  simp [homogeneous]
  omega

theorem homogeneous_exact (l r : Segments) (x y : Series) (m n : Qty) :
    (homogeneous l x m y n r).length = l.length + r.length + 1 ↔ x = y := by
  by_cases h : x = y <;> simp [homogeneous, h] <;> omega

/-! ## 6.1.102–107. Nominative and accusative local candidates

An unchanged sequence means that this step leaves the input for other rules.
For example a + au is still available for vṛddhi, and ī + as for yaṇ.
The endings are supplied after it deletion. śī is a substituted dual.
We defer short i/u before jas and ṛ before the strong cases to stem operations
under 7.3.109–110. The modeled genders are masculine and feminine.
No attempt is made to license particular stem/ending combinations.
-/

inductive Sup where
  | su | au | jas | am | aut | shas | shi | ngasi | ngas
  deriving DecidableEq

def Sup.letters : Sup → Segments
  | .su => ['s']
  | .au | .aut => ['O']
  | .shi => ['I']
  | .am => ['a', 'm']
  | .jas | .shas | .ngasi | .ngas => ['a', 's']

def Sup.oblique : Sup → Bool
  | .ngasi | .ngas => true
  | _ => false

inductive Gender where
  | masc | fem
  deriving DecidableEq

inductive Register where
  | ordinary | vedic
  deriving DecidableEq

/-- The long vowel and its residual ending. The substitution of n requires
    this particular operation and a masculine śas. -/
def firstLong (x : Series) (s : Sup) (g : Gender) : Segments :=
  vocalic x .long ::
    (if s = .shas ∧ g = .masc then ['n'] else s.letters.drop 1)

def nominal (x : Series) (q : Qty) (s : Sup) (g : Gender) (reg : Register) :
    List Segments :=
  let raw := vocalic x q :: s.letters
  let ic := s.letters.head? = some 'O' ∨ s.letters.head? = some 'I'
  let merged := firstLong x s g
  if s.oblique ∨ s = .su then [raw]
  else if x = .r ∧ q = .short ∧ s ≠ .shas then [raw]
  else if s = .am then
    let kept := [vocalic x q, 'm']
    if reg = .vedic then [kept, raw] else [kept]
  else if x = .a ∧ ic then [raw]
  else if q = .short ∧ x ≠ .a ∧ s = .jas then [raw]
  else if q = .long ∧ (s = .jas ∨ ic) then
    if reg = .vedic then [raw, merged] else [raw]
  else [merged]

-- coverage: 6.1.102 | short_duals | Short i and u merge with both au endings into a single long vowel of the stem series.
theorem short_duals (x : Series) (h : x = .i ∨ x = .u) (g : Gender) (r : Register) :
    nominal x .short .au g r = [[vocalic x .long]] ∧
    nominal x .short .aut g r = [[vocalic x .long]] := by
  rcases h with rfl | rfl <;> simp [nominal, Sup.oblique, Sup.letters, firstLong]

theorem a_plural_and_singular (g : Gender) (r : Register) :
    nominal .a .short .jas g r = [['A', 's']] ∧
    nominal .a .short .su g r = [['a', 's']] := by
  simp [nominal, Sup.oblique, Sup.letters, firstLong, vocalic]

-- coverage: 6.1.103 | shas_gender | After merger of the stem vowel with śas, only the masculine changes the suffix s to n.
theorem shas_gender (x : Series) (q : Qty) (r : Register) :
    nominal x q .shas .masc r = [[vocalic x .long, 'n']] ∧
    nominal x q .shas .fem r = [[vocalic x .long, 's']] := by
  simp [nominal, Sup.oblique, Sup.letters, firstLong]

-- coverage: 6.1.104 | a_blocks_ic | The a series blocks this long merger before au and substituted dual ī in ordinary usage.
theorem a_blocks_ic (q : Qty) (g : Gender) :
    nominal .a q .au g .ordinary = [[vocalic .a q, 'O']] ∧
    nominal .a q .aut g .ordinary = [[vocalic .a q, 'O']] ∧
    nominal .a q .shi g .ordinary = [[vocalic .a q, 'I']] := by
  simp [nominal, Sup.oblique, Sup.letters]

-- coverage: 6.1.105 | long_blocks | Long vowels prevent the ordinary pūrvasavarṇa step before jas and dual au.
theorem long_blocks (x : Series) (g : Gender) :
    nominal x .long .jas g .ordinary = [[vocalic x .long, 'a', 's']] ∧
    nominal x .long .au g .ordinary = [[vocalic x .long, 'O']] := by
  by_cases h : x = .a <;> simp [nominal, Sup.oblique, Sup.letters, h]

-- coverage: 6.1.106 | vedic_alternatives | In Vedic long ī and ū before jas or dual au allow both the unmerged and the merged candidate.
theorem vedic_alternatives (x : Series) (hx : x = .i ∨ x = .u) (g : Gender) :
    nominal x .long .jas g .vedic =
      [[vocalic x .long, 'a', 's'], [vocalic x .long, 's']] ∧
    nominal x .long .au g .vedic =
      [[vocalic x .long, 'O'], [vocalic x .long]] := by
  rcases hx with rfl | rfl <;> simp [nominal, Sup.oblique, Sup.letters, firstLong]

-- coverage: 6.1.107 | am_keeps_quantity | Before ordinary am the a i u series retain their quantity and the final m remains.
theorem am_keeps_quantity (x : Series) (hx : x ≠ .r) (q : Qty) (g : Gender) :
    nominal x q .am g .ordinary = [[vocalic x q, 'm']] := by
  simp [nominal, Sup.oblique, hx]

theorem r_deferred_in_strong_cases :
    nominal .r .short .au .masc .ordinary = [['f', 'O']] ∧
    nominal .r .short .am .masc .ordinary = [['f', 'a', 'm']] ∧
    nominal .r .short .jas .masc .ordinary = [['f', 'a', 's']] ∧
    nominal .r .short .shas .masc .ordinary = [['F', 'n']] := by
  decide

theorem same_as_distinct_endings :
    Sup.jas.letters = Sup.shas.letters ∧
    nominal .a .short .jas .masc .ordinary ≠ nominal .a .short .shas .masc .ordinary ∧
    nominal .a .short .ngas .masc .ordinary = [['a', 'a', 's']] := by
  decide

/-! ## 6.1.108. The immediate sound after a licensed samprasāraṇa

The three glides y, v, r cover the local vocalizations in yaj, vap and grah.
The Nyāsa distinguishes a vowel in the same root from one added later.
The rule licensing the vocalization is assumed, and Vedic alternatives are omitted.
-/

inductive Glide where
  | y | v | r
  deriving DecidableEq

def Glide.vowel : Glide → Char
  | .y => 'i'
  | .v => 'u'
  | .r => 'f'

inductive Contact where
  | root | later
  deriving DecidableEq

def samprasarana (g : Glide) (j : Contact) (next : Char) (tail : Segments) : Segments :=
  if j = .root ∧ next ∈ "aAiIuUfFxeEoO".toList then
    g.vowel :: tail
  else g.vowel :: next :: tail

-- coverage: 6.1.108 | vocalized_glide_kept | Root-internal a after vocalized y v r disappears, while a later external a survives this step.
theorem vocalized_glide_kept (g : Glide) (tail : Segments) :
    samprasarana g .root 'a' tail = g.vowel :: tail ∧
    samprasarana g .later 'a' tail = g.vowel :: 'a' :: tail := by
  have h : 'a' ∈ "aAiIuUfFxeEoO".toList := by decide
  simp [samprasarana, h]

theorem glide_examples :
    samprasarana .y .root 'a' ['j'] = ['i', 'j'] ∧
    samprasarana .v .root 'a' ['p'] = ['u', 'p'] ∧
    ['g'] ++ samprasarana .r .root 'a' ['h'] = ['g', 'f', 'h'] ∧
    samprasarana .v .root 'p' [] = ['u', 'p'] := by
  decide

/-! ## 6.1.109 with 6.1.115–120. Word-final e and o

We take the Kāśikā reading of 6.1.115, internal to a ṛc pāda. A junction
across pādas can be passed to the default operation. The Yajus inputs are
unmetrical here. The list for 6.1.116 uses attested word forms in the
Kāśikā examples, before further external changes. For 6.1.118 only the
first four words are covered, leaving the special vocative sequence aside.
Pitch describes the initial short a of the next word. Only 6.1.120 uses
the pitch argument. Example inputs for all other rules make no claim
about actual Vedic pitch. We exclude overriding rules outside this batch,
such as independent pragṛhya conditions.
-/

inductive Eng where
  | e | o
  deriving DecidableEq

def Eng.letter : Eng → Char
  | .e => 'e'
  | .o => 'o'

inductive Boundary where
  | within | word
  deriving DecidableEq

inductive Passage where
  | ordinary | insideRk | yajus
  deriving DecidableEq

inductive Tone where
  | low | high | svarita
  deriving DecidableEq

def rkWords : List Segments :=
  ["avyAt", "avadyAt", "avakramuH", "avratAH", "ayam", "avantu", "avasyavaH"].map
    String.toList

def rkHiatus (tail : Segments) : Bool :=
  match tail with
  | [] => true
  | c :: _ => if c = 'v' ∨ c = 'y' then rkWords.contains ('a' :: tail) else true

def yajusWords : List Segments :=
  ["Apo", "juzARo", "vfzRo", "varzizWe"].map String.toList

def lowKOrDh (tone : Tone) (tail : Segments) : Bool :=
  match tail with
  | [] => false
  | c :: _ => decide (tone = .low ∧ c ∈ ['k', 'K', 'g', 'G', 'N', 'D'])

/-- Both sides of short a are available to the lexical tests. For 6.1.119
    either aṅge on the left or aṅge on the right suffices independently. -/
def hiatus (passage : Passage) (left : Segments) (t : Tone) (tail : Segments) : Bool :=
  match passage with
  | .ordinary => false
  | .insideRk => rkHiatus tail
  | .yajus =>
      left == "uro".toList || yajusWords.contains left ||
      left == "aNge".toList || ('a' :: tail) == "aNge".toList || lowKOrDh t tail

def engStep (l : Segments) (x : Eng) (j : Boundary) (p : Passage) (t : Tone)
    (right : Segments) : Segments :=
  let left := l ++ [x.letter]
  match j, right with
  | .word, 'a' :: tail =>
    if hiatus p left t tail then left ++ right else left ++ tail
  | _, _ => left ++ right

-- coverage: 6.1.109 | word_final_eng | Ordinary word-final e or o consumes short a while the same internal contact and long ā are unchanged here.
theorem word_final_eng (l r : Segments) (x : Eng) (t : Tone) :
    engStep l x .word .ordinary t ('a' :: r) = l ++ x.letter :: r ∧
    engStep l x .within .ordinary t ('a' :: r) = l ++ x.letter :: 'a' :: r ∧
    engStep l x .word .ordinary t ('A' :: r) = l ++ x.letter :: 'A' :: r := by
  simp [engStep, hiatus]

/-- The context decides precisely whether the second vowel survives. -/
theorem hiatus_length (l r : Segments) (x : Eng) (p : Passage) (t : Tone) :
    (engStep l x .word p t ('a' :: r)).length = l.length + r.length + 2 ↔
      hiatus p (l ++ [x.letter]) t r = true := by
  simp only [engStep]
  split <;> simp_all <;> omega

-- coverage: 6.1.115 | inside_rk_preserves | In a single ṛc pāda e or o and short a both survive when the next sound is neither v nor y.
theorem inside_rk_preserves (l r : Segments) (x : Eng) (t : Tone) (c : Char)
    (hv : c ≠ 'v') (hy : c ≠ 'y') :
    engStep l x .word .insideRk t ('a' :: c :: r) =
      l ++ x.letter :: 'a' :: c :: r := by
  simp [engStep, hiatus, rkHiatus, hv, hy]

-- coverage: 6.1.116 | rk_exceptions | Within the pāda, ayam and avyāt preserve initial a despite y or v, in contrast to avadan and ayasmayam.
theorem rk_exceptions (l : Segments) (x : Eng) (t : Tone) :
    engStep l x .word .insideRk t "ayam".toList = l ++ x.letter :: "ayam".toList ∧
    engStep l x .word .insideRk t "avyAt".toList = l ++ x.letter :: "avyAt".toList ∧
    engStep l x .word .insideRk t "avadan".toList = l ++ x.letter :: "vadan".toList ∧
    engStep l x .word .insideRk t "ayasmayam".toList = l ++ x.letter :: "yasmayam".toList := by
  have eqn (r : Segments) :
      engStep l x .word .insideRk t ('a' :: r) =
        l ++ x.letter :: (if rkHiatus r then 'a' :: r else r) := by
    simp only [engStep, hiatus]
    split <;> simp
  have h₁ : rkHiatus "yam".toList = true := by decide
  have h₂ : rkHiatus "vyAt".toList = true := by decide
  have h₃ : rkHiatus "vadan".toList = false := by decide
  have h₄ : rkHiatus "yasmayam".toList = false := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (eqn "yam".toList).trans (by rw [h₁]; rfl)
  · exact (eqn "vyAt".toList).trans (by rw [h₂]; rfl)
  · exact (eqn "vadan".toList).trans (by rw [h₃]; rfl)
  · exact (eqn "yasmayam".toList).trans (by rw [h₄]; rfl)

theorem rk_other_attestations :
    engStep "mitramah".toList .o .word .insideRk .high "avadyAt".toList =
      "mitramahoavadyAt".toList ∧
    engStep "SivAs".toList .o .word .insideRk .high "avakramuH".toList =
      "SivAsoavakramuH".toList ∧
    engStep ['n'] .o .word .insideRk .high "avratAH".toList = "noavratAH".toList ∧
    engStep ['n'] .o .word .insideRk .high "avantu".toList = "noavantu".toList ∧
    engStep "kuSikAs".toList .o .word .insideRk .high "avasyavaH".toList =
      "kuSikAsoavasyavaH".toList := by
  decide

-- coverage: 6.1.117 | uro_yajus | Yajus uro preserves a following short a, which the ordinary operation consumes.
theorem uro_yajus (r : Segments) (t : Tone) :
    engStep ['u', 'r'] .o .word .yajus t ('a' :: r) = ['u', 'r', 'o', 'a'] ++ r ∧
    engStep ['u', 'r'] .o .word .ordinary t ('a' :: r) = ['u', 'r', 'o'] ++ r := by
  simp [engStep, Eng.letter, hiatus]

-- coverage: 6.1.118 | yajus_four | The four Yajus forms āpo juṣāṇo vṛṣṇo varṣiṣṭhe retain both vowels before short a.
theorem yajus_four (r : Segments) (t : Tone) :
    engStep "Ap".toList .o .word .yajus t ('a' :: r) = "Apo".toList ++ 'a' :: r ∧
    engStep "juzAR".toList .o .word .yajus t ('a' :: r) = "juzARo".toList ++ 'a' :: r ∧
    engStep "vfzR".toList .o .word .yajus t ('a' :: r) = "vfzRo".toList ++ 'a' :: r ∧
    engStep "varzizW".toList .e .word .yajus t ('a' :: r) = "varzizWe".toList ++ 'a' :: r := by
  have keep (l : Segments) (x : Eng) (h : yajusWords.contains (l ++ [x.letter]) = true) :
      engStep l x .word .yajus t ('a' :: r) = (l ++ [x.letter]) ++ 'a' :: r := by
    simp only [engStep, hiatus, h, Bool.or_true, Bool.true_or, if_true]
  exact ⟨keep "Ap".toList .o (by decide), keep "juzAR".toList .o (by decide),
    keep "vfzR".toList .o (by decide), keep "varzizW".toList .e (by decide)⟩

-- coverage: 6.1.119 | ange_either_side | Yajus aṅge retains hiatus independently before another short a and after any final e or o.
theorem ange_either_side (l r : Segments) (x : Eng) (t : Tone) :
    engStep ['a', 'N', 'g'] .e .word .yajus t ('a' :: r) =
      ['a', 'N', 'g', 'e', 'a'] ++ r ∧
    engStep l x .word .yajus t ['a', 'N', 'g', 'e'] =
      l ++ x.letter :: ['a', 'N', 'g', 'e'] := by
  simp [engStep, Eng.letter, hiatus]

-- coverage: 6.1.120 | low_k_or_dh | Yajus short anudātta a followed by any guttural stop or nasal, or dh, survives after both e and o.
theorem low_k_or_dh (l r : Segments) (x : Eng) (c : Char)
    (hc : c ∈ ['k', 'K', 'g', 'G', 'N', 'D']) :
    engStep l x .word .yajus .low ('a' :: c :: r) = l ++ x.letter :: 'a' :: c :: r := by
  have h : lowKOrDh .low (c :: r) = true := by
    simp only [lowKOrDh, hc, true_and, decide_true]
  simp [engStep, hiatus, h]

theorem yajus_pitch_controls :
    engStep ['s'] .o .word .yajus .low "agniH".toList = "soagniH".toList ∧
    engStep ['s'] .o .word .yajus .low "aDvaraH".toList = "soaDvaraH".toList ∧
    engStep "aD".toList .o .word .yajus .high "agre".toList = "aDogre".toList ∧
    engStep ['s'] .o .word .yajus .low "ayam".toList = "soyam".toList := by
  decide

/-! ## 6.1.110–112. Internal contact with the ablative and genitive singular

These endings both supply as but differ morphologically from jas and śas.
The stem is supplied after any guṇa or yaṇ required by earlier operations.
The ṛ case includes the immediate r accompaniment of 1.1.51, retaining
the suffix s before 8.2.24. For 6.1.112 only the suffix vowel changes.
The original quantity of i/ī is recorded even though both now surface as y.
-/

inductive StemEnd where
  | eng (x : Eng)
  | simple (x : Series) (q : Qty)
  | yanI (preceding : Char) (q : Qty)
  | consonant (c : Char)
  deriving DecidableEq

def StemEnd.letters : StemEnd → Segments
  | .eng x => [x.letter]
  | .simple x q => [vocalic x q]
  | .yanI c _ => [c, 'y']
  | .consonant c => [c]

def oblique (l : Segments) (x : StemEnd) (s : Sup) : Segments :=
  let raw := l ++ x.letters ++ s.letters
  if s.oblique then
    match x with
    | .eng v => l ++ [v.letter, 's']
    | .simple .r .short => l ++ ['u', 'r', 's']
    | .yanI c _ => if c = 'K' ∨ c = 't' then l ++ [c, 'y', 'u', 's'] else raw
    | _ => raw
  else raw

-- coverage: 6.1.110 | oblique_eng | Internal e and o absorb a of ṅasi and ṅas, without treating the homophonous jas the same way.
theorem oblique_eng (l : Segments) (x : Eng) :
    oblique l (.eng x) .ngasi = l ++ [x.letter, 's'] ∧
    oblique l (.eng x) .ngas = l ++ [x.letter, 's'] ∧
    oblique l (.eng x) .jas = l ++ [x.letter, 'a', 's'] := by
  simp [oblique, Sup.oblique, StemEnd.letters, Sup.letters]

-- coverage: 6.1.111 | oblique_r | Stem-final ṛ with the initial a of ṅasi or ṅas gives u with r accompaniment, before s deletion.
theorem oblique_r (l : Segments) :
    oblique l (.simple .r .short) .ngasi = l ++ ['u', 'r', 's'] ∧
    oblique l (.simple .r .short) .ngas = l ++ ['u', 'r', 's'] ∧
    oblique l (.simple .r .short) .shas = l ++ ['f', 'a', 's'] := by
  simp [oblique, Sup.oblique, StemEnd.letters, Sup.letters, vocalic]

-- coverage: 6.1.112 | oblique_after_yan | After kh or t and y from i or ī, only the oblique a changes to u, with plain y as a negative control.
theorem oblique_after_yan (l : Segments) (q : Qty) (s : Sup)
    (hs : s = .ngasi ∨ s = .ngas) :
    oblique l (.yanI 'K' q) s = l ++ ['K', 'y', 'u', 's'] ∧
    oblique l (.yanI 't' q) s = l ++ ['t', 'y', 'u', 's'] ∧
    oblique (l ++ ['K']) (.consonant 'y') s = l ++ ['K', 'y', 'a', 's'] ∧
    oblique l (.yanI 'd' q) s = l ++ ['d', 'y', 'a', 's'] := by
  rcases hs with rfl | rfl <;> simp [oblique, Sup.oblique, StemEnd.letters, Sup.letters]

theorem oblique_examples :
    oblique "agn".toList (.eng .e) .ngas = "agnes".toList ∧
    oblique "hot".toList (.simple .r .short) .ngasi = "hoturs".toList ∧
    oblique "sa".toList (.yanI 'K' .short) .ngas = "saKyus".toList ∧
    oblique "pa".toList (.yanI 't' .short) .ngasi = "patyus".toList := by
  decide

/-! ## 6.1.113–114. The marked r of ru

We distinguish this r from lexical r. A separate flag on each side
represents pluta without conflating it with ordinary long ā. Haś is
expanded in the order of the Śivasūtras, omitting their markers.
For a short a before r and a non-pluta right neighbour, the second
operation also realizes a + u as o (6.1.87) and consults the preceding
external sandhi operation. A retained r awaits other rules.
-/

inductive RSource where
  | ru | lexical
  deriving DecidableEq

def hashLetters : Segments := "hyvrlYmNRnJBGQDjbgqd".toList

def ruLetter (before : Char) (leftPluta : Bool) (origin : RSource)
    (after : Char) (rightPluta : Bool) : Char :=
  if before = 'a' ∧ leftPluta = false ∧ origin = .ru ∧
      ((after = 'a' ∧ rightPluta = false) ∨ after ∈ hashLetters) then 'u'
  else 'r'

-- coverage: 6.1.113 | between_a | Between two a vowels exactly the marked r with neither a pluta changes to u.
theorem between_a (leftPluta rightPluta : Bool) (src : RSource) :
    ruLetter 'a' leftPluta src 'a' rightPluta = 'u' ↔
      leftPluta = false ∧ src = .ru ∧ rightPluta = false := by
  cases leftPluta <;> cases rightPluta <;> cases src <;> decide

theorem ru_vowel_controls :
    ruLetter 'A' false .ru 'a' false = 'r' ∧
    ruLetter 'a' false .ru 'A' false = 'r' ∧
    ruLetter 'i' false .ru 'a' false = 'r' ∧
    ruLetter 'a' false .ru 'i' false = 'r' ∧
    ruLetter 'a' false .ru 'k' false = 'r' := by
  decide

def ruJoin (l : Segments) (src : RSource) (c : Char) (r : Segments)
    (p : Passage) (t : Tone) : Segments :=
  if ruLetter 'a' false src c false = 'u' then
    if c = 'a' then engStep l .o .word p t ('a' :: r)
    else l ++ 'o' :: c :: r
  else l ++ 'a' :: 'r' :: c :: r

-- coverage: 6.1.114 | before_hash | Every haś consonant after short a and marked ru produces u, yielding o with guṇa, while lexical r is unchanged.
theorem before_hash (l r : Segments) (c : Char) (hc : c ∈ hashLetters)
    (p : Passage) (t : Tone) :
    ruLetter 'a' false .ru c false = 'u' ∧
    ruJoin l .ru c r p t = l ++ 'o' :: c :: r ∧
    ruJoin l .lexical c r p t = l ++ 'a' :: 'r' :: c :: r := by
  have h : c ≠ 'a' := by
    intro eq
    subst c
    exact (by decide : 'a' ∉ hashLetters) hc
  simp [ruJoin, ruLetter, hc, h]

theorem ru_feeds_external (l r : Segments) (t : Tone) :
    ruJoin l .ru 'a' r .ordinary t = l ++ 'o' :: r ∧
    ruJoin ['u', 'r'] .ru 'a' r .yajus t = ['u', 'r', 'o', 'a'] ++ r := by
  have h := (between_a false false .ru).2 ⟨rfl, rfl, rfl⟩
  simp only [ruJoin, h, if_true]
  exact ⟨(word_final_eng l r .o t).1, (uro_yajus r t).1⟩

theorem ru_examples :
    ruJoin "vfkz".toList .ru 'a' "tra".toList .ordinary .high = "vfkzotra".toList ∧
    ruJoin "puruz".toList .ru 'h' "asati".toList .ordinary .high = "puruzohasati".toList ∧
    ruJoin ['n'] .ru 'a' "vyAt".toList .insideRk .high = "noavyAt".toList ∧
    ruJoin ['u', 'r'] .ru 'a' "ntarikzam".toList .yajus .high = "uroantarikzam".toList := by
  decide

end Panini.Batch.B128
