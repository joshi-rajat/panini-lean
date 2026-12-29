import Std

/-!
# Local udātta placement, Aṣṭādhyāyī 6.1.201–220

References

* Sūtras and inherited terms in the project's pinned transcription,
  https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
* Kāśikāvṛtti on 6.1.201–220, including the counterexamples and the
  two interpretations of 6.1.210,
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/

The input consists of morphologically analysed words and their semantic or
textual contexts. Each function handles one local group of rules. In
particular, the conflicts at rikta and veṇu are resolved as in the Kāśikā.
No global accent precedence, sandhi or dependent svarita is inferred.

Forms use unaccented, precomposed IAST, restricted to words without ai or
au (one character per vowel). Positions count vowels starting at zero.
A list of positions gives alternatives, one udātta per output. The empty
list leaves the decision to other rules, including 6.1.185 for tit affixes.
The Boolean annotations below record only whether the vowel bears udātta.
-/

namespace Panini.Batch.B133

def isVowel (c : Char) : Bool :=
  "aāiīuūṛṝḷḹeo".toList.contains c

def nuclei (w : List Char) : List Char := w.filter isVowel

abbrev Tier := List (Char × Bool)

def unmarked (vs : List Char) : Tier := vs.map (fun c => (c, false))

def accent : Nat → List Char → Tier
  | _, [] => []
  | 0, v :: vs => (v, true) :: unmarked vs
  | i + 1, v :: vs => (v, false) :: accent i vs

def realize (w : List Char) (sites : List Nat) : List Tier :=
  sites.map (fun i => accent i (nuclei w))

/-- Projection to the vowel tier is preserved by every accent placement. -/
theorem eraseAccent (i : Nat) (vs : List Char) :
    (accent i vs).map Prod.fst = vs := by
  induction vs generalizing i with
  | nil => simp [accent]
  | cons x xs ih =>
    cases i <;> simp [accent, unmarked, Function.comp_def, ih]

/-- A valid site marks exactly the specified vowel and leaves both flanks bare. -/
theorem accentAt (left right : List Char) (v : Char) :
    accent left.length (left ++ v :: right) =
      unmarked left ++ (v, true) :: unmarked right := by
  induction left with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons, List.cons_append, accent, ih]
    rfl

/-! ## Initial accent and lexical meaning, 6.1.201–203 and 6.1.206–207

The same written lemma can have different semantic uses. The vṛṣādi
sample is restricted to unqualified examples in the commentary. Its
ākṛtigaṇa is open, so a failed lookup makes no claim of exclusion.
-/

inductive Use where
  | dwelling | instrument | agent | patient | event | other
  deriving DecidableEq

def byMeaning (w : String) (use : Use) : List Nat :=
  if (w == "kṣaya" && use == .dwelling) ||
      (w == "jaya" && use == .instrument) ||
      (w == "āśita" && use == .agent) then [0] else []

-- coverage: 6.1.201 | kshayaDwelling | Accent the first vowel of kṣaya under the dwelling interpretation alone among six uses.
theorem kshayaDwelling (u : Use) :
    realize "kṣaya".toList (byMeaning "kṣaya" u) =
      [[('a', true), ('a', false)]] ↔ u = .dwelling := by
  cases u <;> decide

-- coverage: 6.1.202 | jayaInstrument | Distinguish jaya as a means of victory from the event and other interpretations.
theorem jayaInstrument (u : Use) :
    realize "jaya".toList (byMeaning "jaya" u) =
      [[('a', true), ('a', false)]] ↔ u = .instrument := by
  cases u <;> decide

-- coverage: 6.1.207 | ashitaAgent | Only agentive āśita receives initial udātta here, excluding the patient and event readings.
theorem ashitaAgent (u : Use) :
    realize "āśita".toList (byMeaning "āśita" u) =
      [[('ā', true), ('i', false), ('a', false)]] ↔ u = .agent := by
  cases u <;> decide

def vrshaSample : List String :=
  ["vṛṣa", "jana", "jvara", "graha", "haya", "gaya", "naya", "taya", "aya",
   "aṃśa", "veda", "aśa", "dava", "sūda", "guhā", "mantra", "śānti", "kāma",
   "yāma", "ārā", "dhārā", "kārā", "kalpa", "pāda"]

def lexical (w : String) : List Nat :=
  if w ∈ vrshaSample ∨ w ∈ ["śuṣka", "dhṛṣṭa"] then [0] else []

-- coverage: 6.1.203 | vrshaInitial | Verify the entire two-vowel udātta pattern for 24 attested members of the open vṛṣādi group.
theorem vrshaInitial (w : String) (h : w ∈ vrshaSample) :
    (realize w.toList (lexical w)).map (List.map Prod.snd) = [[true, false]] := by
  have vowels : vrshaSample.all (fun s => (nuclei s.toList).length == 2) = true := by
    decide
  have hw := (List.all_eq_true.mp vowels) w h
  have len : (nuclei w.toList).length = 2 := by simpa using hw
  simp only [lexical, if_pos (Or.inl h), realize, List.map_cons, List.map_nil]
  match he : nuclei w.toList with
  | [_, _] => rfl
  | [] | [_] | _ :: _ :: _ :: _ => rw [he] at len <;> simp at len

-- coverage: 6.1.206 | twoLexicalParticiples | Compute actual initial accent on śuṣka and dhṛṣṭa even without name status, with a negative control.
theorem twoLexicalParticiples :
    realize "śuṣka".toList (lexical "śuṣka") = [[('u', true), ('a', false)]] ∧
    realize "dhṛṣṭa".toList (lexical "dhṛṣṭa") = [[('ṛ', true), ('a', false)]] ∧
    lexical "kṛta" = [] := by decide

/-! ## Naming and optionality, 6.1.204–205, 6.1.208–210 and 6.1.215–216

In 6.1.205 the Kāśikā requires name use independently of comparison. Its
trāta counterexample makes the exclusion sensitive to the first vowel
even after a consonant cluster. Forms here are normalized stems.
-/

inductive Formation where
  | kta | ktavatu | other
  deriving DecidableEq

def forName (w : String) (named comparison : Bool) (f : Formation) : List Nat :=
  let vs := nuclei w.toList
  if named = true ∧ (comparison = true ∨
      (f ∈ [Formation.kta, .ktavatu] ∧ vs.length = 2 ∧ vs.head? ≠ some 'ā'))
    then [0] else []

-- coverage: 6.1.204 | comparisonName | On non-niṣṭhā comparison standards, require use as a name and realize initial udātta on any nonempty vowel tier.
theorem comparisonName (w : String) (named comparison : Bool) (v : Char) (vs : List Char)
    (h : nuclei w.toList = v :: vs) :
    realize w.toList (forName w named comparison .other) =
      [(v, true) :: unmarked vs] ↔ named = true ∧ comparison = true := by
  simp only [realize, h]
  cases named <;> cases comparison <;> simp [forName, accent]

-- coverage: 6.1.205 | nisthaName | For names outside comparison use, compute the two-vowel and non-ā-initial restrictions and the niṣṭhā affix test.
theorem nisthaName (w : String) (named : Bool) (f : Formation) :
    forName w named false f = [0] ↔ named = true ∧
      (f = .kta ∨ f = .ktavatu) ∧ (nuclei w.toList).length = 2 ∧
      (nuclei w.toList).head? ≠ some 'ā' := by
  simp [forName]

theorem nisthaBoundaries :
    forName "datta" true false .kta = [0] ∧
    forName "gupta" true false .kta = [0] ∧
    forName "buddha" true false .kta = [0] ∧
    forName "trāta" true false .kta = [] ∧
    forName "āpta" true false .kta = [] ∧
    forName "rakṣita" true false .kta = [] ∧
    forName "deva" true false .other = [] ∧
    forName "kṛta" false false .kta = [] := by decide

inductive IndhanaSuffix where
  | canash | shanac
  deriving DecidableEq

/-- The noninitial alternative on indhāna depends on the derivation.
For rikta and veṇu the relevant obligatory naming rule has priority. -/
def optionalLexeme (w : String) (named comparison : Bool) (s : IndhanaSuffix) : List Nat :=
  if w = "rikta" ∨ w = "veṇu" then
    let f := if w = "rikta" then Formation.kta else .other
    let fixed := forName w named comparison f
    if fixed.isEmpty then [0, 1] else fixed
  else if w = "indhāna" then
    match s with
    | .canash => [0, 2]
    | .shanac => [0, 1]
  else if w ∈ ["tyāga", "rāga", "hāsa", "kuha", "śvaṭha", "kratha"] then
    [0, 1]
  else []

-- coverage: 6.1.208 | riktaPriority | Compute both rikta accents for common use and only the obligatory 6.1.205 accent for names.
theorem riktaPriority (named comparison : Bool) (s : IndhanaSuffix) :
    optionalLexeme "rikta" named comparison s =
      if named then [0] else [0, 1] := by
  cases named <;> cases comparison <;> cases s <;> decide

-- coverage: 6.1.215 | venuAndIndhana | Resolve the 6.1.204 exception for veṇu and distinguish middle and final alternatives on indhāna by formation.
theorem venuAndIndhana (named comparison : Bool) :
    (optionalLexeme "veṇu" named comparison .canash =
      if named && comparison then [0] else [0, 1]) ∧
    optionalLexeme "indhāna" false false .canash = [0, 2] ∧
    optionalLexeme "indhāna" false false .shanac = [0, 1] := by
  cases named <;> cases comparison <;> decide

-- coverage: 6.1.216 | sixOptional | Both accent contours computed on all six named disyllables in their ordinary uses.
theorem sixOptional :
    ["tyāga", "rāga", "hāsa", "kuha", "śvaṭha", "kratha"].all (fun w =>
      (realize w.toList (optionalLexeme w false false .canash)).map
        (List.map Prod.snd) == [[true, false], [false, true]]) = true ∧
    optionalLexeme "jaya" false false .canash = [] := by decide

inductive Register where
  | speech | nonMantraVedic | mantra
  deriving DecidableEq

inductive Reading where
  | both | jushtaOnly
  deriving DecidableEq

/-- For the two ordinary, non-name forms, the final site is supplied by
the affix accent in the absence of an initial override (Kāśikā 6.1.209). -/
def vedic (w : String) (r : Register) (interpretation : Reading) : List Nat :=
  if w ∈ ["juṣṭa", "arpita"] then
    let last := (nuclei w.toList).length - 1
    match r with
    | .speech => [last]
    | .nonMantraVedic => [0, last]
    | .mantra =>
      if interpretation = .both ∨ w = "juṣṭa" then [0] else [0, last]
  else []

-- coverage: 6.1.209 | vedicChoice | In non-mantra Vedic use add an initial variant to each distinct final position and exclude ordinary speech.
theorem vedicChoice (i : Reading) :
    vedic "juṣṭa" .nonMantraVedic i = [0, 1] ∧
    vedic "arpita" .nonMantraVedic i = [0, 2] ∧
    vedic "juṣṭa" .speech i = [1] ∧ vedic "arpita" .speech i = [2] ∧
    vedic "rikta" .nonMantraVedic i = [] := by cases i <;> decide

-- coverage: 6.1.210 | mantraOverride | In mantras enforce initial accent on juṣṭa and show the two recorded readings for arpita.
theorem mantraOverride (i : Reading) :
    vedic "juṣṭa" .mantra i = [0] ∧
    vedic "arpita" .mantra i = (if i = .both then [0] else [0, 2]) := by
  cases i <;> decide

/-! ## Pronouns and derivatives, 6.1.211–214

The genitive ṅas and dative ṅe are each available to both stems. We
supply the four singular allomorphs given by the Kāśikā, leaving clitics
and the phonological derivation of those allomorphs outside the model.
-/

inductive Ending where
  | genitiveSg | dativeSg | other
  deriving DecidableEq

def pronounForm (stem : String) (e : Ending) : Option String :=
  match e with
  | .genitiveSg =>
    if stem = "yuṣmad" then some "tava"
    else if stem = "asmad" then some "mama" else none
  | .dativeSg =>
    if stem = "yuṣmad" then some "tubhyam"
    else if stem = "asmad" then some "mahyam" else none
  | .other => none

def pronoun (stem : String) (e : Ending) : Option Tier :=
  (pronounForm stem e).map (fun form => accent 0 (nuclei form.toList))

-- coverage: 6.1.211 | genitivePair | Accent the initial vowel of both tava and mama with ṅas and exclude other stems.
theorem genitivePair (stem : String) :
    pronoun stem .genitiveSg = some [('a', true), ('a', false)] ↔
      stem = "yuṣmad" ∨ stem = "asmad" := by
  by_cases hy : stem = "yuṣmad"
  · subst stem
    decide
  by_cases ha : stem = "asmad"
  · subst stem
    decide
  simp [pronoun, pronounForm, hy, ha]

-- coverage: 6.1.212 | dativePair | Compute the distinct initially accented tiers of tubhyam and mahyam with ṅe and exclude unrelated endings.
theorem dativePair (stem : String) :
    (pronoun stem .dativeSg = some [('u', true), ('a', false)] ↔ stem = "yuṣmad") ∧
    (pronoun stem .dativeSg = some [('a', true), ('a', false)] ↔ stem = "asmad") ∧
    pronoun stem .other = none := by
  by_cases hy : stem = "yuṣmad"
  · subst stem
    decide
  by_cases ha : stem = "asmad"
  · subst stem
    decide
  simp [pronoun, pronounForm, hy, ha]

inductive Derivative where
  | yat | nyat | other
  deriving DecidableEq

/-- Affix identity is morphological. The disyllabic condition inherited
from 6.1.205 in the Kāśikā applies to yat. The root vṛṅ is distinguished
from vṛñ. The supplied stem and derivative are assumed to correspond. -/
def derivative (base form : String) (suffix : Derivative) : List Nat :=
  match suffix with
  | .yat =>
    if base ≠ "nau" ∧ (nuclei form.toList).length = 2 then [0] else []
  | .nyat =>
    if base ∈ ["īḍ", "vand", "vṛṅ", "śaṃs", "duh"] then [0] else []
  | .other => []

-- coverage: 6.1.213 | yatPrecisely | Require two surface vowels in a yat derivative, checking the nau exception on the underlying base.
theorem yatPrecisely (base form : String) :
    derivative base form .yat = [0] ↔
      base ≠ "nau" ∧ (nuclei form.toList).length = 2 := by
  simp [derivative]

theorem yatExamples :
    derivative "ci" "ceyam" .yat = [0] ∧
    derivative "oṣṭha" "oṣṭhyam" .yat = [0] ∧
    derivative "nau" "nāvyam" .yat = [] ∧
    derivative "lalāṭa" "lalāṭyam" .yat = [] := by decide

-- coverage: 6.1.214 | nyatExamples | Compute the five ṇyat outputs with each initial vowel marked, rejecting vṛñ and an unlisted disyllable.
theorem nyatExamples :
    [("īḍ", "īḍyam"), ("vand", "vandyam"), ("vṛṅ", "vāryam"),
     ("śaṃs", "śaṃsyam"), ("duh", "dohyā")].map
       (fun (base, form) => realize form.toList (derivative base form .nyat)) =
    [[[('ī', true), ('a', false)]], [[('a', true), ('a', false)]],
     [[('ā', true), ('a', false)]], [[('a', true), ('a', false)]],
     [[('o', true), ('ā', false)]]] ∧
    derivative "vṛñ" "vāryam" .nyat = [] ∧
    derivative "kṛ" "kāryam" .nyat = [] := by decide

/-! ## Noninitial positions, 6.1.217–220

The upottama in the commentary presupposes at least three vowels.
For caṅ the accent domain ends at caṅ, before subsequent personal
endings. We model the case where caṅ itself supplies the other accent.
-/

inductive FinalAffix where
  | rit | cang | other
  deriving DecidableEq

def penultimate (w : List Char) (affix : FinalAffix) : List Nat :=
  let n := (nuclei w).length
  if 3 ≤ n then
    match affix with
    | .rit => [n - 2]
    | .cang => [n - 2, n - 1]
    | .other => []
  else []

-- coverage: 6.1.217 | ritPlacement | For every r-it form with at least three vowels, mark just the penultimate vowel of the stem.
theorem ritPlacement (w pre : List Char) (a b : Char)
    (hne : pre ≠ []) (h : nuclei w = pre ++ [a, b]) :
    realize w (penultimate w .rit) =
      [unmarked pre ++ [(a, true), (b, false)]] := by
  have hp : 0 < pre.length := List.length_pos_iff.mpr hne
  have hn : (nuclei w).length = pre.length + 2 := by simp [h]
  have hsite : penultimate w .rit = [pre.length] := by
    simp [penultimate, hn, show 3 ≤ pre.length + 2 by omega]
  rw [hsite]
  simp only [realize, List.map_cons, List.map_nil, h, accentAt]
  rfl

-- coverage: 6.1.218 | cangChoice | Characterize both distinct caṅ sites in long stems and exclude shorter domains.
theorem cangChoice (w : List Char) (i : Nat) :
    i ∈ penultimate w .cang ↔
      3 ≤ (nuclei w).length ∧
        (i + 2 = (nuclei w).length ∨ i + 1 = (nuclei w).length) := by
  by_cases h : 3 ≤ (nuclei w).length
  · simp [penultimate, h]
    omega
  · simp [penultimate, h]

theorem penultimateExamples :
    realize "karaṇīyam".toList (penultimate "karaṇīyam".toList .rit) =
      [[('a', false), ('a', false), ('ī', true), ('a', false)]] ∧
    realize "cīkara".toList (penultimate "cīkara".toList .cang) =
      [[('ī', false), ('a', true), ('a', false)],
       [('ī', false), ('a', false), ('a', true)]] ∧
    penultimate "dadhat".toList .cang = [] ∧
    penultimate "cīkara".toList .other = [] := by decide

/-- Inspect the boundary before final n deletion. In 6.1.219 it must
contain a long ā directly before matup. For 6.1.220 consider the split
short a + vatī. A form like rājan + vatī fails this latter test. -/
def feminine (base ending : List Char) (matup named female : Bool) : List Nat :=
  if named && female then
    if base.reverse.head? = some 'ā' ∧ matup = true then
      [(nuclei base).length - 1]
    else if base.reverse.head? = some 'a' ∧ ending = ['v', 'a', 't', 'ī'] then
      [(nuclei (base ++ ending)).length - 1]
    else []
  else []

theorem nucleiAppend (w v : List Char) : nuclei (w ++ v) = nuclei w ++ nuclei v := by
  simp [nuclei]

-- coverage: 6.1.219 | beforeMatup | For feminine names mark the actual long ā immediately before matup for any preceding string and realized suffix.
theorem beforeMatup (w suffix : List Char) :
    realize ((w ++ ['ā']) ++ suffix)
      (feminine (w ++ ['ā']) suffix true true true) =
      [unmarked (nuclei w) ++ ('ā', true) :: unmarked (nuclei suffix)] := by
  have hv : nuclei (w ++ ['ā']) = nuclei w ++ ['ā'] := by
    rw [nucleiAppend]
    rfl
  have hs : feminine (w ++ ['ā']) suffix true true true = [(nuclei w).length] := by
    simp [feminine, hv]
  rw [hs]
  simp only [realize, List.map_cons, List.map_nil]
  rw [nucleiAppend, hv, List.append_assoc, List.singleton_append, accentAt]

-- coverage: 6.1.220 | finalAvati | Realize final ī udātta for every feminine name split as short-a-final base plus vatī.
theorem finalAvati (w : List Char) (matup : Bool) :
    realize ((w ++ ['a']) ++ ['v', 'a', 't', 'ī'])
      (feminine (w ++ ['a']) ['v', 'a', 't', 'ī'] matup true true) =
      [unmarked (nuclei w ++ ['a', 'a']) ++ [('ī', true)]] := by
  have hv : nuclei ((w ++ ['a']) ++ ['v', 'a', 't', 'ī']) =
      (nuclei w ++ ['a', 'a']) ++ ['ī'] := by
    simp only [nucleiAppend, List.append_assoc]
    rfl
  have hs : feminine (w ++ ['a']) ['v', 'a', 't', 'ī'] matup true true =
      [(nuclei w ++ ['a', 'a']).length] := by
    simp only [feminine, hv]
    simp
  rw [hs]
  simp only [realize, List.map_cons, List.map_nil, hv, accentAt]
  rfl

theorem feminineBoundaries :
    feminine "śarā".toList "vatī".toList true true true = [1] ∧
    feminine "haṃsa".toList "vatī".toList true true true = [3] ∧
    feminine "rājan".toList "vatī".toList true true true = [] ∧
    feminine "śarā".toList "vān".toList true true false = [] ∧
    feminine "khaṭvā".toList "vatī".toList true false true = [] ∧
    feminine "gavā".toList "dinī".toList false true true = [] ∧
    feminine "ikṣu".toList "matī".toList true true true = [] := by decide

end Panini.Batch.B133
