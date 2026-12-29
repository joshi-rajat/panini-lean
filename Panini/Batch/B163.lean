import Panini.Table

/-!
# Local stem changes in 7.1.65–84

These functions take an analysed stem and a following morphological context.
Their outputs are stem alternatives at the indicated step, prior to attaching
the ending. In particular, n is still dental. Later homorganic assimilation,
lengthening, deletion, guṇa, and changes to earlier accents lie outside this
model. An accent index records only an udātta introduced by a substitution.

The readings and contrastive examples follow the Kāśikāvṛtti ad 7.1.65–84
and, for the order of operations, the Nyāsa ad 7.1.65, 75, 77, 83 and 84.
The pages at Sanskrit Documents are numbered by sūtra, for example
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.69.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.74.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.80.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.84.htm

Lexical analysis, eligibility of affixes, register, and semantic readings
are supplied. The local operations do not license arbitrary combinations.
-/

namespace Panini.Batch.B163

open Sound

inductive Phone where
  | listed (sound : Sound)
  | aa | ii | uu | rr
  deriving DecidableEq, Repr

open Phone
local instance : Coe Sound Phone := ⟨Phone.listed⟩

abbrev Stem := List Phone

def Phone.base : Phone → Sound
  | listed x => x
  | aa => a
  | ii => i
  | uu => u
  | rr => «ṛ»

def vowel (x : Phone) : Bool := (decode .a 4).contains x.base
def ik (x : Phone) : Bool := (decode .i 2).contains x.base
def jhal (x : Phone) : Bool := (decode .jh 14).contains x.base

/-- Placement of a mit augment by 1.1.47. A vowelless input is unchanged.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.47.htm -/
def insertAfterVowel (inserted : Phone) : Stem → Stem
  | [] => []
  | x :: xs =>
    if xs.any vowel then x :: insertAfterVowel inserted xs
    else if vowel x then x :: inserted :: xs
    else x :: xs

def num : Stem → Stem := insertAfterVowel n

theorem insert_at_last_vowel (before after : Stem) (x y : Phone)
    (hx : vowel x = true) (ha : after.any vowel = false) :
    insertAfterVowel y (before ++ x :: after) = before ++ x :: y :: after := by
  induction before with
  | nil => simp [insertAfterVowel, hx, ha]
  | cons z zs ih => simp [insertAfterVowel, List.any_append, hx, ih]

theorem num_at_last_vowel (before after : Stem) (x : Phone)
    (hx : vowel x = true) (ha : after.any vowel = false) :
    num (before ++ x :: after) = before ++ x :: (n : Phone) :: after :=
  insert_at_last_vowel before after x n hx ha

theorem num_length (xs : Stem) (hv : xs.any vowel = true) :
    (num xs).length = xs.length + 1 := by
  unfold num
  induction xs with
  | nil => simp at hv
  | cons x xs ih =>
    cases ht : xs.any vowel with
    | false =>
      have hx : vowel x = true := by simpa [ht] using hv
      simp [insertAfterVowel, ht, hx]
    | true => simp [insertAfterVowel, ht, ih ht]

theorem num_preserves_vowels (xs : Stem) :
    (num xs).filter vowel = xs.filter vowel := by
  have hn : vowel n = false := by decide
  unfold num
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : vowel x <;> cases ht : xs.any vowel <;>
      simp [insertAfterVowel, hx, ht, hn, ih]

structure Form where
  body : Stem
  newUdatta : Option Nat := none
  deriving DecidableEq, Repr

def one (xs : Stem) : List Form := [⟨xs, none⟩]
def both (xs : Stem) : List Form := one xs ++ one (num xs)

/-- 1.1.53 makes even the two-sound substitution an replace the final
sound only. The first sound of each replacement here bears the accent.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.53.htm -/
def accented (xs repl : Stem) : List Form :=
  [⟨xs.dropLast ++ repl, some xs.dropLast.length⟩]

theorem alternatives_distinct (before after : Stem) (x : Phone)
    (hx : vowel x = true) (ha : after.any vowel = false) :
    num (before ++ x :: after) ≠ before ++ x :: after := by
  rw [num_at_last_vowel before after x hx ha]
  intro heq
  have hlen := congrArg List.length heq
  simp at hlen

/-! ## 7.1.65–69. Labh

Prefixes are genuine upasargas, nearest first. An independent particle
is absent from this list. The y-context is prospective, before choosing
the actual suffix. The restricted optionality in 7.1.69 follows the
Kāśikā's vyavasthitavibhāṣā. These tests stop before vṛddhi.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.68.htm
-/

inductive Preverb where
  | ang | upa | su | dur | pra | vi | ati
  deriving DecidableEq, Repr

inductive LabhSuffix where
  | initialY | khal | ghan | cin | namul
  deriving DecidableEq, Repr

def labh : Stem := [l, a, bh]

def labhForms (ps : List Preverb) (praise : Bool) : LabhSuffix → List Form
  | .initialY =>
    match ps with
    | .ang :: _ => one (num labh)
    | .upa :: _ => if praise then one (num labh) else one labh
    | _ => one labh
  | .khal | .ghan =>
    if ps = [] ∨ ps = [.su] ∨ ps = [.dur] then one labh else one (num labh)
  | .cin | .namul =>
    if ps = [] then both labh else one (num labh)

-- coverage: 7.1.65 | ang_before_y | Classical labh before prospective y with and without the prefix āṅ.
theorem ang_before_y (rest : List Preverb) (praise : Bool) :
    labhForms (.ang :: rest) praise .initialY = one [l, a, n, bh] ∧
    labhForms [] praise .initialY = one [l, a, bh] := by
  exact ⟨rfl, rfl⟩

-- coverage: 7.1.66 | upa_praise | Praise distinguishes two prospective y contexts of upa plus labh.
theorem upa_praise (rest : List Preverb) :
    labhForms (.upa :: rest) true .initialY = one [l, a, n, bh] ∧
    labhForms (.upa :: rest) false .initialY = one [l, a, bh] := by
  exact ⟨rfl, rfl⟩

-- coverage: 7.1.67 | khal_ghan_exact | Both suffixes yield nasal labh exactly with a nonempty prefix list outside the two exceptions.
theorem khal_ghan_exact (ps : List Preverb) (praise : Bool) :
    (labhForms ps praise .khal = one [l, a, n, bh] ∧
     labhForms ps praise .ghan = one [l, a, n, bh]) ↔
      ps ≠ [] ∧ ps ≠ [.su] ∧ ps ≠ [.dur] := by
  simp only [labhForms]
  split
  · rename_i h
    rcases h with rfl | rfl | rfl <;> decide
  · rename_i h
    have hp : ps ≠ [] ∧ ps ≠ [.su] ∧ ps ≠ [.dur] := by simpa [not_or] using h
    exact ⟨fun _ => hp, fun _ => ⟨rfl, rfl⟩⟩

theorem khal_ghan_prefix (rest : List Preverb) (praise : Bool) :
    labhForms (.pra :: rest) praise .khal = one [l, a, n, bh] ∧
    labhForms (.pra :: rest) praise .ghan = one [l, a, n, bh] ∧
    labhForms [] praise .khal = one labh ∧
    labhForms [] praise .ghan = one labh := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 7.1.68 | isolated_su_dur | Singleton su or dur blocks both suffixes while a second prefix restores num.
theorem isolated_su_dur (p q : Preverb) (rest : List Preverb) (hp : p = .su ∨ p = .dur) :
    labhForms [p] false .khal = one labh ∧
    labhForms [p] false .ghan = one labh ∧
    labhForms (p :: q :: rest) false .khal = one [l, a, n, bh] ∧
    labhForms (p :: q :: rest) false .ghan = one [l, a, n, bh] := by
  rcases hp with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 7.1.69 | cin_namul | Both unprefixed alternatives and compulsory prefixed num before ciṇ and ṇamul.
theorem cin_namul (p : Preverb) (rest : List Preverb) (praise : Bool) :
    labhForms [] praise .cin = one [l, a, bh] ++ one [l, a, n, bh] ∧
    labhForms [] praise .namul = one [l, a, bh] ++ one [l, a, n, bh] ∧
    labhForms (p :: rest) praise .cin = one [l, a, n, bh] ∧
    labhForms (p :: rest) praise .namul = one [l, a, n, bh] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 7.1.70–74. Strong endings and neuter stems

The ending names are prior to substitution. In the neuter, jas and śas
yield short śi, while au and auṭ yield long śī. Only the former is strong.
The zero singular here is for neuter stems outside the short-a class.
The non-case suffixes aṇ, matup and feminine ṅī test the scope of vibhakti.
See Kāśikā ad 1.1.42–43 and 7.1.19–20
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.43.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.20.htm
-/

inductive Ending where
  | su | au | jas | am | auT | shas
  | taa | bhyaam | bhis | ne | os
  | aN | matup | ngii
  deriving DecidableEq, Repr

def strong (neuter : Bool) : Ending → Bool
  | .jas => true
  | .shas => neuter
  | .su | .au | .am | .auT => !neuter
  | _ => false

def Ending.oblique : Ending → Bool
  | .taa | .bhyaam | .bhis | .ne | .os => true
  | _ => false

def Ending.vibhakti : Ending → Bool
  | .aN | .matup | .ngii => false
  | _ => true

def Ending.neuterInitial : Ending → Option Phone
  | .su | .am => none
  | .au | .auT | .ngii => some ii
  | .jas | .shas => some i
  | .taa => some aa
  | .bhyaam | .bhis => some bh
  | .ne => some e
  | .os => some o
  | .aN => some a
  | .matup => some m

def Ending.vowelCase (ending : Ending) : Bool :=
  ending.vibhakti && ending.neuterInitial.any vowel

/-- An already analysed affix, ordinary root, añc with prior nasal loss,
or a yuj root. The last retains its marker and compound status.
No denominal roots or competing rules of 7.1.78ff are in this domain. -/
inductive Origin where
  | affix (marker : Option Sound)
  | root (marker : Option Sound)
  | anc
  | yuj (marker : Option Sound) (compound : Bool)
  deriving DecidableEq, Repr

def Origin.eligible : Origin → Bool
  | .affix (some marker) => (decode .u 2).contains marker
  | .anc => true
  | .yuj (some .i) compound => !compound
  | _ => false

def nonNeuter (xs : Stem) (origin : Origin) (ending : Ending) : List Form :=
  if strong false ending && origin.eligible then one (num xs) else one xs

-- coverage: 7.1.70 | ugit_and_anc | Non-neuter uk-marked affix versus root, strong au versus weak śas, and nasal restoration in prāc.
theorem ugit_and_anc (xs : Stem) (marker : Sound) (hk : marker ∈ decode .u 2) :
    nonNeuter xs (.affix (some marker)) .au = one (num xs) ∧
    nonNeuter xs (.root (some marker)) .au = one xs ∧
    nonNeuter xs (.affix (some marker)) .shas = one xs ∧
    nonNeuter [p, r, aa, c] .anc .au = one [p, r, aa, n, c] := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [nonNeuter, strong, Origin.eligible, hk]

-- coverage: 7.1.71 | yuj_au | Strong dual of independent i-marked yuj excludes aśvayuj and the homonymous unmarked root.
theorem yuj_au :
    nonNeuter [y, u, j] (.yuj (some i) false) .au = one [y, u, n, j] ∧
    nonNeuter [a, «ś», v, a, y, u, j] (.yuj (some i) true) .au =
      one [a, «ś», v, a, y, u, j] ∧
    nonNeuter [y, u, j] (.yuj none false) .au = one [y, u, j] ∧
    nonNeuter [y, u, j] (.yuj (some i) false) .shas = one [y, u, j] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Ordinary neuters. Even if both triggers hold, insert only once.
The debated bahūrj case and competing nuṭ are outside this sample. -/
def neuterBase (xs : Stem) (ending : Ending) : List Form :=
  if (strong true ending && xs.getLast?.any (fun x => jhal x || vowel x)) ||
      (ending.vowelCase && xs.getLast?.any ik) then
    one (num xs)
  else one xs

-- coverage: 7.1.72 | neuter_strong | Both direct plurals have one num after a jhal-final or vowel-final ordinary neuter.
theorem neuter_strong (front : Stem) (x : Phone)
    (hx : x.base ∈ decode .jh 14 ∨ x.base ∈ decode .a 4) :
    neuterBase (front ++ [x]) .jas = one (num (front ++ [x])) ∧
    neuterBase (front ++ [x]) .shas = one (num (front ++ [x])) := by
  rcases hx with hj | hv
  · simp [neuterBase, strong, List.getLast?_append, jhal, hj]
  · simp [neuterBase, strong, List.getLast?_append, vowel, hv]

theorem neuter_plural_examples :
    neuterBase [y, a, «ś», a, s] .jas = one [y, a, «ś», a, n, s] ∧
    neuterBase [v, a, n, a] .jas = one [v, a, n, a, n] ∧
    neuterBase [b, a, h, u, p, u, r] .jas = one [b, a, h, u, p, u, r] ∧
    neuterBase [y, a, «ś», a, s] .au = one [y, a, «ś», a, s] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 7.1.73 | ik_paradigm | Complete num output for ordinary ik stems across the modeled endings, with a single insertion even before śi.
theorem ik_paradigm (front : Stem) (x : Phone) (hx : x.base ∈ decode .i 2)
    (ending : Ending) :
    neuterBase (front ++ [x]) ending =
      if ending ∈ [Ending.au, .auT, .jas, .shas, .taa, .ne, .os] then
        one (front ++ [x, n])
      else one (front ++ [x]) := by
  have subset : ∀ z ∈ decode .i 2, z ∈ decode .a 4 := by decide
  have hv : vowel x = true := by simp [vowel, subset x.base hx]
  have hi : ik x = true := by simp [ik, hx]
  have hnum : num (front ++ [x]) = front ++ [x, n] :=
    num_at_last_vowel front [] x hv rfl
  have hc : (strong true ending || ending.vowelCase) =
      decide (ending ∈ [Ending.au, .auT, .jas, .shas, .taa, .ne, .os]) := by
    cases ending <;> decide
  simp [neuterBase, List.getLast?_append, hv, hi, hnum, hc]

theorem ik_case (front : Stem) (x : Phone) (hx : x.base ∈ decode .i 2) :
    neuterBase (front ++ [x]) .ne = one (front ++ [x, n]) ∧
    neuterBase (front ++ [x]) .bhyaam = one (front ++ [x]) ∧
    neuterBase (front ++ [x]) .aN = one (front ++ [x]) := by
  simp [ik_paradigm front x hx]

inductive School where
  | ordinary | galava
  deriving DecidableEq, Repr

/-- Only the consequences for num of Gālava's masculine treatment.
The short-vowel example śuci avoids a separate quantity alternation. -/
def commonNeuter (xs : Stem) (alsoMasculine : Bool) (school : School)
    (ending : Ending) : List Form :=
  if school == .galava && alsoMasculine && ending.oblique && ending.vowelCase &&
      xs.getLast?.any ik then one xs
  else neuterBase xs ending

-- coverage: 7.1.74 | galava_exact | Gālava changes num on an ordinary ik stem exactly for common-gender usage before ṭā, ṅe or os among the modeled endings.
theorem galava_exact (front : Stem) (x : Phone) (hx : x.base ∈ decode .i 2)
    (shared : Bool) (ending : Ending) :
    commonNeuter (front ++ [x]) shared .galava ending ≠
      commonNeuter (front ++ [x]) shared .ordinary ending ↔
      shared = true ∧ (ending = .taa ∨ ending = .ne ∨ ending = .os) := by
  have hi : ik x = true := by simp [ik, hx]
  have hc : ∀ z : Ending, z.vowelCase =
      decide (z ∈ [Ending.au, .auT, .jas, .shas, .taa, .ne, .os]) := by
    intro z
    cases z <;> decide
  cases ending <;>
    simp [commonNeuter, Ending.oblique, List.getLast?_append, hi, hc,
      ik_paradigm front x hx, one]

theorem galava_dative :
    commonNeuter [«ś», u, c, i] true .galava .ne = one [«ś», u, c, i] ∧
    commonNeuter [«ś», u, c, i] true .ordinary .ne = one [«ś», u, c, i, n] ∧
    commonNeuter [«ś», u, c, i] true .galava .au = one [«ś», u, c, i, n] ∧
    commonNeuter [t, r, a, p, u] false .galava .ne = one [t, r, a, p, u, n] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 7.1.75–77. Four neuter i-stems

We model the simple words only. The Vedic extension of anaṅ is restricted
to contexts illustrated by the Kāśikā. Vedic ī is tested on akṣi before
au and bhyām. There is no reapplication of num after that substitution.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.75.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.76.htm
-/

inductive Four where
  | asthi | dadhi | sakthi | aksi
  deriving DecidableEq, Repr

def Four.front : Four → Stem
  | .asthi => [a, s, th]
  | .dadhi => [d, a, dh]
  | .sakthi => [s, a, k, th]
  | .aksi => [a, k, «ṣ»]

inductive Register where
  | ordinary | vedic
  deriving DecidableEq, Repr

def attestedAn : Four → Ending → Bool
  | .asthi, .bhis | .aksi, .bhis
  | .asthi, .shas
  | .asthi, .matup | .aksi, .matup => true
  | _, _ => false

def fourForms (lex : Four) (reg : Register) (ending : Ending) : List Form :=
  let xs := lex.front ++ ([i] : Stem)
  if reg == .vedic && lex == .aksi && (ending == .au || ending == .bhyaam) then
    accented xs [ii]
  else if (ending.oblique && ending.vowelCase) || (reg == .vedic && attestedAn lex ending) then
    accented xs [a, n]
  else neuterBase xs ending

-- coverage: 7.1.75 | four_anaN | All four simple neuters replace final i by accented an before ṭā and ṅe with direct dual and bhyām controls.
theorem four_anaN (lex : Four) :
    fourForms lex .ordinary .taa = [⟨lex.front ++ ([a, n] : Stem), some lex.front.length⟩] ∧
    fourForms lex .ordinary .ne = [⟨lex.front ++ ([a, n] : Stem), some lex.front.length⟩] ∧
    fourForms lex .ordinary .au = one (lex.front ++ ([i, n] : Stem)) ∧
    fourForms lex .ordinary .bhyaam = one (lex.front ++ ([i] : Stem)) := by
  cases lex <;> exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 7.1.76 | vedic_anaN | Attested Vedic extensions to bhis, śas and matup, contrasted with ordinary asthi.
theorem vedic_anaN :
    fourForms .asthi .vedic .bhis = [⟨[a, s, th, a, n], some 3⟩] ∧
    fourForms .asthi .ordinary .bhis = one [a, s, th, i] ∧
    fourForms .asthi .vedic .shas = [⟨[a, s, th, a, n], some 3⟩] ∧
    fourForms .asthi .ordinary .shas = one [a, s, th, i, n] ∧
    fourForms .aksi .vedic .matup = [⟨[a, k, «ṣ», a, n], some 3⟩] ∧
    fourForms .aksi .ordinary .matup = one [a, k, «ṣ», i] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 7.1.77 | vedic_aksi_dual | Accented ī in akṣi before au or bhyām, preempting ordinary dual num before au.
theorem vedic_aksi_dual :
    fourForms .aksi .vedic .au = [⟨[a, k, «ṣ», ii], some 3⟩] ∧
    fourForms .aksi .vedic .bhyaam = [⟨[a, k, «ṣ», ii], some 3⟩] ∧
    fourForms .aksi .ordinary .au = one [a, k, «ṣ», i, n] ∧
    fourForms .aksi .ordinary .bhyaam = one [a, k, «ṣ», i] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 7.1.78–81. Śatṛ

The base is supplied immediately before śatṛ, with earlier operations such
as loss in dad already performed. A final a or ā of the base is retained
before t in our examples. A consonant-final base receives at. This keeps
the distinction between a belonging to the base and a belonging to śatṛ.
Abhyasta status and the derivational class of the theme are input analyses.
The feminine context is restricted to ṅī.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.79.htm
* https://avg-sanskrit.org/sutras/7-1-81.html
-/

inductive Theme where
  | shap | shyan | sha | other
  deriving DecidableEq, Repr

def endsInA (xs : Stem) : Bool := xs.getLast?.any (fun x => x.base == .a)

def satrStem (xs : Stem) : Stem :=
  xs ++ (if endsInA xs then ([t] : Stem) else ([a, t] : Stem))

def shiiOrNadi (neuter : Bool) : Ending → Bool
  | .au | .auT => neuter
  | .ngii => !neuter
  | _ => false

def satr (base : Stem) (theme : Theme) (abhyasta neuter : Bool) (ending : Ending) :
    List Form :=
  let xs := satrStem base
  if abhyasta && strong neuter ending then
    if neuter then both xs else one xs
  else if shiiOrNadi neuter ending && endsInA base then
    match theme with
    | .shap | .shyan => one (num xs)
    | _ => both xs
  else if neuter then neuterBase xs ending
  else nonNeuter xs (.affix (some .«ṛ»)) ending

/-- The two optional candidates differ on every input of the śatṛ model. -/
theorem distinct_participle_forms (base : Stem) :
    one (satrStem base) ≠ one (num (satrStem base)) := by
  have hv : (satrStem base).any vowel = true := by
    have ha : vowel a = true := by decide
    rw [← List.reverse_reverse base]
    cases base.reverse with
    | nil => decide
    | cons x xs =>
      rw [List.reverse_cons]
      by_cases h : x.base = .a
      · have hx : vowel x = true := by simp [vowel, h, decode_aC]
        simp [satrStem, List.any_append, hx]
      · simp [satrStem, endsInA, List.getLast?_append, h, List.any_append, ha]
  intro h
  have he : satrStem base = num (satrStem base) := by simpa [one] using h
  have hl := congrArg List.length he
  rw [num_length _ hv] at hl
  omega

/-- The two environments of optionality are disjoint. In particular the
neuter direct plural cannot be mistaken for the long-ī dual. -/
theorem strong_excludes_shii (neuter : Bool) (ending : Ending) :
    (strong neuter ending && shiiOrNadi neuter ending) = false := by
  cases neuter <;> cases ending <;> decide

theorem satr_alternates_iff (base : Stem) (theme : Theme) (abhyasta neuter : Bool)
    (ending : Ending) :
    (satr base theme abhyasta neuter ending).length = 2 ↔
      ((abhyasta && strong neuter ending) = true ∧ neuter = true) ∨
      ((shiiOrNadi neuter ending && endsInA base) = true ∧
        (theme = .sha ∨ theme = .other)) := by
  by_cases hb : (abhyasta && strong neuter ending) = true
  · obtain ⟨ha, hs⟩ := Bool.and_eq_true _ _ |>.mp hb
    have he : shiiOrNadi neuter ending = false := by
      simpa [hs] using strong_excludes_shii neuter ending
    cases neuter <;> simp [satr, ha, hs, he, both, one]
  · simp only [satr, hb, Bool.false_eq_true, if_false, false_and, false_or]
    by_cases hi : (shiiOrNadi neuter ending && endsInA base) = true
    · cases theme <;> simp only [hi, if_true, true_and] <;> simp [both, one]
    · simp only [hi, Bool.false_eq_true, if_false, false_and]
      split
      · unfold neuterBase
        split <;> simp [one]
      · unfold nonNeuter
        split <;> simp [one]

-- coverage: 7.1.78 | abhyasta_blocks | An abhyasta base blocks the non-neuter strong dual num otherwise due to śatṛ.
theorem abhyasta_blocks (base : Stem) (theme : Theme) :
    satr base theme true false .au = one (satrStem base) ∧
    satr base theme false false .au = one (num (satrStem base)) ∧
    satr [d, a, d] .other true false .au = one [d, a, d, a, t] ∧
    satr [p, a, c, a] .shap false false .au = one [p, a, c, a, n, t] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 7.1.79 | abhyasta_neuter | Both direct plurals of a neuter abhyasta participle allow both stem shapes, unlike the dative of dadat.
theorem abhyasta_neuter (base : Stem) (theme : Theme) :
    satr base theme true true .jas =
      one (satrStem base) ++ one (num (satrStem base)) ∧
    satr base theme true true .shas =
      one (satrStem base) ++ one (num (satrStem base)) ∧
    satr [d, a, d] .other true true .jas =
      one [d, a, d, a, t] ++ one [d, a, d, a, n, t] ∧
    satr [d, a, d] .other true true .ne = one [d, a, d, a, t] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem satr_after_a (front : Stem) (x : Phone) (hx : x.base = .a) :
    satrStem (front ++ [x]) = front ++ [x, t] ∧
    num (satrStem (front ++ [x])) = front ++ [x, n, t] := by
  have ha : endsInA (front ++ [x]) = true := by
    simp [endsInA, List.getLast?_append, hx]
  have hs : satrStem (front ++ [x]) = front ++ [x, t] := by
    simp [satrStem, ha]
  have hv : vowel x = true := by simp [vowel, hx, decode_aC]
  refine ⟨hs, ?_⟩
  rw [hs]
  exact num_at_last_vowel front [t] x hv (by decide)

-- coverage: 7.1.80 | optional_before_ii | Short or long a before śatṛ gives both variants before neuter śī and feminine ṅī with śa or no special theme.
theorem optional_before_ii (front : Stem) (x : Phone) (hx : x.base = .a) :
    satr (front ++ [x]) .sha false true .au =
      one (front ++ [x, t]) ++ one (front ++ [x, n, t]) ∧
    satr (front ++ [x]) .other false false .ngii =
      one (front ++ [x, t]) ++ one (front ++ [x, n, t]) := by
  have ha : endsInA (front ++ [x]) = true := by
    simp [endsInA, List.getLast?_append, hx]
  obtain ⟨hs, hn⟩ := satr_after_a front x hx
  rw [hs] at hn
  simp [satr, shiiOrNadi, ha, both, hn, hs]

theorem participle_boundaries :
    satr [t, u, d, a] .sha false true .au =
      one [t, u, d, a, t] ++ one [t, u, d, a, n, t] ∧
    satr [y, aa] .other false false .ngii =
      one [y, aa, t] ++ one [y, aa, n, t] ∧
    satr [k, u, r, v] .other false false .ngii = one [k, u, r, v, a, t] ∧
    satr [t, u, d, a] .sha false true .jas = one [t, u, d, a, n, t] ∧
    satr [t, u, d, a] .sha false true .os = one [t, u, d, a, t] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 7.1.81 | compulsory_before_ii | Śap and śyan require num in both the neuter direct dual and the feminine ṅī contexts.
theorem compulsory_before_ii (front : Stem) (x : Phone) (hx : x.base = .a)
    (theme : Theme) (ht : theme = .shap ∨ theme = .shyan) :
    satr (front ++ [x]) theme false true .au = one (front ++ [x, n, t]) ∧
    satr (front ++ [x]) theme false true .auT = one (front ++ [x, n, t]) ∧
    satr (front ++ [x]) theme false false .ngii = one (front ++ [x, n, t]) := by
  have ha : endsInA (front ++ [x]) = true := by
    simp [endsInA, List.getLast?_append, hx]
  have hn := (satr_after_a front x hx).2
  rcases ht with rfl | rfl <;> simp [satr, shiiOrNadi, ha, hn]

theorem pacat_and_divyat :
    satr [p, a, c, a] .shap false true .au = one [p, a, c, a, n, t] ∧
    satr [d, ii, v, y, a] .shyan false false .ngii = one [d, ii, v, y, a, n, t] ∧
    satr [p, a, c, a] .shap false true .os = one [p, a, c, a, t] := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 7.1.82–84. Special operations before su

We follow the ordering discussed in the Kāśikā and Bālamanoramā on
7.1.82. Ām or vocative am contributes its vowel before num. The resulting
stems here still precede yaṇ, cluster simplification and final sandhi.
Īdṛś is the illustrative dṛk-class member before deletion of ś. The
marked verb div supplies a lexical control for the bare noun div.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.98.htm
* https://ashtadhyayi.com/sutraani/7/1/83
-/

inductive SuLexeme where
  | anaduh | idrs | svavas | svatavas | divNoun | divRoot
  deriving DecidableEq, Repr

def SuLexeme.body : SuLexeme → Stem
  | .anaduh => [a, n, a, «ḍ», u, h]
  | .idrs => [ii, d, «ṛ», «ś»]
  | .svavas => [s, v, a, v, a, s]
  | .svatavas => [s, v, a, t, a, v, a, s]
  | .divNoun | .divRoot => [d, i, v]

def suStem (lex : SuLexeme) (reg : Register) (ending : Ending) (vocative := false) :
    Stem :=
  let xs := if lex == .anaduh && strong false ending then
      insertAfterVowel (if vocative then (a : Phone) else aa) lex.body
    else lex.body
  if ending != .su then xs
  else match lex with
    | .anaduh => num xs
    | .idrs | .svavas | .svatavas => if reg == .vedic then num xs else xs
    | .divNoun => xs.dropLast ++ ([au] : Stem)
    | .divRoot => xs

-- coverage: 7.1.82 | anaduh_su | Num follows the prior ā or vocative a in anaduh before su and is absent in the strong dual.
theorem anaduh_su (reg : Register) :
    suStem .anaduh reg .su = ([a, n, a, «ḍ», u, aa, n, h] : Stem) ∧
    suStem .anaduh reg .su true = ([a, n, a, «ḍ», u, a, n, h] : Stem) ∧
    suStem .anaduh reg .au = ([a, n, a, «ḍ», u, aa, h] : Stem) := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 7.1.83 | vedic_su | Vedic-only pre-su nasal insertion for īdṛś, svavas and svatavas, with register and dual controls.
theorem vedic_su :
    suStem .idrs .vedic .su = [ii, d, «ṛ», n, «ś»] ∧
    suStem .svavas .vedic .su = ([s, v, a, v, a, n, s] : Stem) ∧
    suStem .svatavas .vedic .su = ([s, v, a, t, a, v, a, n, s] : Stem) ∧
    suStem .idrs .ordinary .su = SuLexeme.idrs.body ∧
    suStem .svavas .vedic .au = SuLexeme.svavas.body ∧
    suStem .svatavas .ordinary .su = SuLexeme.svatavas.body := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 7.1.84 | div_su | Final v becomes au before su for the unmarked noun div, excluding the marked root and the dual.
theorem div_su (reg : Register) :
    suStem .divNoun reg .su = ([d, i, au] : Stem) ∧
    suStem .divNoun reg .au = ([d, i, v] : Stem) ∧
    suStem .divRoot reg .su = ([d, i, v] : Stem) := by
  exact ⟨rfl, rfl, rfl⟩

end Panini.Batch.B163
