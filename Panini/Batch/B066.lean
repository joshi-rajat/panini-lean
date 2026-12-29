import Std

/-!
# Feminine suffix selection, Aṣṭādhyāyī 4.1.51–70

These are local operations on analysed nominal bases in a feminine context.
The base as a whole is assumed to be anupasarjana. Its **last constituent**
can still be subordinate (4.1.54). Compound analysis, semantic class, accent
and register are inputs. No general Sanskrit parser or accent derivation is
assumed. For short-a stems below, ṭāp represents the ordinary alternative
under 4.1.4, with competing prescriptions outside the fragment set aside.
An empty Option means that this particular group grants no suffix.

Sources are the Kāśikā and the other commentaries under the respective
sūtras at https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.51.htm
(replace 51 by the sūtra number), and Siddhānta-kaumudī §§507–525 at
https://www.premabase.com/siddhanta-kaumudi/p15/textbook/index.html .
The model distinguishes ṅīṣ and ṅīp even where the segmental forms agree.
It does not model inflection, the full gaṇas, or all vārttika extensions.
-/

namespace Panini.Batch.B066

inductive Affix where
  | ngis | ngip | ung | tap
  deriving DecidableEq, Repr

/-- Display the result for the simple replacements a → ā/ī, i → ī and
u → ū. The caller supplies an already joined stem. -/
def vocalicForm (stem : String) (s : Affix) : String :=
  String.mk stem.toList.dropLast ++
    match s with
    | .tap => "ā"
    | .ngis | .ngip => "ī"
    | .ung => "ū"

/-!
## Compounds ending in an a-final participle

The instrumental first member of 4.1.50 persists into 4.1.51.
The independent prescription for krīta itself lies outside this test.
For 4.1.52–53 we take the ordinary jāti-initial bahuvrīhis discussed by
the Kāśikā, excluding jāta, pāṇigṛhīta and constructions needing special
vārttikas. The accent is that of the whole compound.
https://ashtadhyayi.github.io/sutra-details/?sutra=4.1.53
-/

inductive CompoundReading where
  | tatpurusa (means slight : Bool)
  | bahuvrihi (finalAcute firstBodyPart : Bool)
  deriving Repr

def participle (kta : Bool) (r : CompoundReading) : List Affix :=
  if !kta then [.tap] else
    match r with
    | .tatpurusa means slight =>
        if means && slight then [.ngis] else [.tap]
    | .bahuvrihi acute part =>
        if !acute then [.tap] else if part then [.ngis] else [.ngis, .tap]

-- coverage: 4.1.51 | instrumental_iff | Restrict to a-final tatpuruṣas with ordinary ṭāp as fallback.
theorem instrumental_iff (kta means slight : Bool) :
    .ngis ∈ participle kta (.tatpurusa means slight) ↔
      kta = true ∧ means = true ∧ slight = true := by
  cases kta <;> cases means <;> cases slight <;> decide

-- coverage: 4.1.52 | obligatory_bahuvrihi_iff | Regular jāti-initial a-final bahuvrīhis, excluding special lexical cases.
theorem obligatory_bahuvrihi_iff (kta acute part : Bool) :
    participle kta (.bahuvrihi acute part) = [.ngis] ↔
      kta = true ∧ acute = true ∧ part = true := by
  cases kta <;> cases acute <;> cases part <;> decide

-- coverage: 4.1.53 | optional_bahuvrihi_iff | The non-body-part first member makes ṅīṣ optional only under the inherited conditions.
theorem optional_bahuvrihi_iff (kta acute part : Bool) :
    participle kta (.bahuvrihi acute part) = [.ngis, .tap] ↔
      kta = true ∧ acute = true ∧ part = false := by
  cases kta <;> cases acute <;> cases part <;> decide

example :
    (participle true (.tatpurusa true true)).map (vocalicForm "abhravilipta") =
      ["abhraviliptī"] ∧
    (participle true (.bahuvrihi true true)).map (vocalicForm "ūrubhinna") =
      ["ūrubhinnī"] ∧
    (participle true (.bahuvrihi true false)).map (vocalicForm "surāpīta") =
      ["surāpītī", "surāpītā"] ∧
    participle true (.bahuvrihi false false) = [.tap] := by decide

/-!
## Compounds with a body-part word as final member

Each IAST token here encodes one sound, including aspirated stops.
The final member is given in its compound form after shortening of final ā.
Only kroḍā and śapha from the open kroḍādi class are used. For nakha and
mukha we follow the contrast in 4.1.58 and Haradatta on 4.1.56.

Kāśikā 4.1.55, 4.1.58–59 and Padamañjarī on 4.1.55–60, especially
the restriction of 4.1.60 to places where ṅīṣ was possible:
https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/चतुर्थोऽध्यायः/प्रथमः_पादः
-/

inductive Part where
  | mukha | nakha | kesa | gulpha | jihva
  | kroda | sapha | jaghana | lalata
  | nasika | udara | ostha | jangha | danta | karna | srnga
  deriving DecidableEq, Repr

def sounds : Part → List String
  | .mukha   => ["m", "u", "kh", "a"]
  | .nakha   => ["n", "a", "kh", "a"]
  | .kesa    => ["k", "e", "ś", "a"]
  | .gulpha  => ["g", "u", "l", "ph", "a"]
  | .jihva   => ["j", "i", "h", "v", "a"]
  | .kroda   => ["k", "r", "o", "ḍ", "a"]
  | .sapha   => ["ś", "a", "ph", "a"]
  | .jaghana => ["j", "a", "gh", "a", "n", "a"]
  | .lalata  => ["l", "a", "l", "ā", "ṭ", "a"]
  | .nasika  => ["n", "ā", "s", "i", "k", "a"]
  | .udara   => ["u", "d", "a", "r", "a"]
  | .ostha   => ["o", "ṣ", "ṭh", "a"]
  | .jangha  => ["j", "a", "ṅ", "gh", "a"]
  | .danta   => ["d", "a", "n", "t", "a"]
  | .karna   => ["k", "a", "r", "ṇ", "a"]
  | .srnga   => ["ś", "ṛ", "ṅ", "g", "a"]

def isVowel (x : String) : Bool :=
  ["a", "ā", "i", "ī", "u", "ū", "ṛ", "ṝ", "ḷ", "e", "ai", "o", "au"].contains x

def vowelCount (p : Part) : Nat := ((sounds p).filter isVowel).length

def cluster (p : Part) : Bool :=
  match (sounds p).reverse with
  | _ :: x :: y :: _ => !isVowel x && !isVowel y
  | _ => false

def krodaGroup : List Part := [.kroda, .sapha]

def seven : List Part := [.nasika, .udara, .ostha, .jangha, .danta, .karna, .srnga]

def ordinaryPart (p : Part) : Bool :=
  !cluster p && decide (vowelCount p ≤ 2) && !krodaGroup.contains p

inductive First where
  | other | direction | dirgha | saha | nan | vidyamana
  deriving DecidableEq, Repr

inductive Sense where
  | subordinatePart | principalPart | nonAnatomical
  deriving DecidableEq, Repr

def body (f : First) (p : Part) (sense : Sense) (name vedic : Bool) : List Affix :=
  if sense ≠ .subordinatePart ∨ f ∈ [First.saha, .nan, .vidyamana] ∨
      (name = true ∧ p ∈ [Part.nakha, .mukha]) then [.tap]
  else if f = .dirgha ∧ p = .jihva ∧ name = true ∧ vedic = true then [.ngis]
  else if ordinaryPart p || seven.contains p then
    [if f = .direction then .ngip else .ngis, .tap]
  else [.tap]

-- coverage: 4.1.54 | body_regular_iff | Ordinary initial and descriptive use, testing subordinate status and sounds outside the seven exceptions.
theorem body_regular_iff (p : Part) (s : Sense) (h : p ∉ seven) :
    .ngis ∈ body .other p s false false ↔
      s = .subordinatePart ∧ cluster p = false ∧ vowelCount p ≤ 2 ∧ p ∉ krodaGroup := by
  cases s <;> simp [body, ordinaryPart, h, and_assoc]
  split <;> simp_all

example :
    body .other .mukha .subordinatePart false false = [.ngis, .tap] ∧
    body .other .mukha .nonAnatomical false false = [.tap] ∧
    body .other .kesa .principalPart false false = [.tap] ∧
    body .other .gulpha .subordinatePart false false = [.tap] := by decide

-- coverage: 4.1.55 | seven_restore | All seven endings overcome a cluster or more than two vowels in the ordinary descriptive context.
theorem seven_restore (p : Part) (h : p ∈ seven) :
    (cluster p = true ∨ 2 < vowelCount p) ∧
    body .other p .subordinatePart false false = [.ngis, .tap] := by
  simp [seven] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- coverage: 4.1.56 | blocked_by_kroda_or_vowels | Two kroḍādi exemplars and the computed vowel-count block outside the seven.
theorem blocked_by_kroda_or_vowels (p : Part) (h : p ∉ seven)
    (block : p ∈ krodaGroup ∨ 2 < vowelCount p) :
    body .other p .subordinatePart false false = [.tap] := by
  rcases block with k | long
  · simp [body, ordinaryPart, h, k]
  · simp [body, ordinaryPart, h, Nat.not_le.mpr long]

example :
    cluster .kroda = false ∧ vowelCount .kroda = 2 ∧
    body .other .kroda .subordinatePart false false = [.tap] ∧
    vowelCount .jaghana = 3 ∧ body .other .jaghana .subordinatePart false false = [.tap] := by
  decide

-- coverage: 4.1.57 | three_initials_block | Outer first member blocks ṅīṣ even with one of the seven privileged endings.
theorem three_initials_block (f : First) (p : Part) (name vedic : Bool)
    (h : f ∈ [First.saha, .nan, .vidyamana]) :
    body f p .subordinatePart name vedic = [.tap] := by
  unfold body
  rw [if_pos (Or.inr (Or.inl h))]

-- coverage: 4.1.58 | name_boundary | The same nakha or mukha permits two suffixes descriptively but only ṭāp in a name.
theorem name_boundary (p : Part) (h : p ∈ [Part.nakha, .mukha]) :
    body .other p .subordinatePart true false = [.tap] ∧
    body .other p .subordinatePart false false = [.ngis, .tap] := by
  simp at h
  rcases h with rfl | rfl <;> decide

-- coverage: 4.1.59 | dirghajihvi | Vedic proper-name nipātana requires ṅīṣ despite the cluster and removes the usual option.
theorem dirghajihvi (name vedic : Bool) :
    (body .dirgha .jihva .subordinatePart name vedic).map (vocalicForm "dīrghajihva") =
      if name && vedic then ["dīrghajihvī"] else ["dīrghajihvā"] := by
  cases name <;> cases vedic <;> decide

def directionalReplacement : Affix → Affix
  | .ngis => .ngip
  | x => x

-- coverage: 4.1.60 | direction_preserves_blocks | A direction replaces just the available ṅīṣ option, preserving prohibitions and ṭāp.
theorem direction_preserves_blocks (p : Part) (s : Sense) (name vedic : Bool) :
    body .direction p s name vedic =
      (body .other p s name vedic).map directionalReplacement := by
  simp [body]
  split
  · rfl
  · split <;> rfl

example :
    body .direction .mukha .subordinatePart false false = [.ngip, .tap] ∧
    body .direction .gulpha .subordinatePart false false = [.tap] ∧
    body .direction .jaghana .subordinatePart false false = [.tap] := by decide

/-!
## Segmented bases, vāh and the two spoken-language forms

Constituents are lexical keys in IAST, with nañ for the negative particle.
We use the Kāśikā's ṅīṣ analysis of 4.1.61–62 and the Nyāsa's distinction
between the possessive and the determinative readings of aśiśu.
For 4.1.61 we restrict to upapada compounds with a short-a first member
and ṇvi-derived vāh. The spelling also folds in the local result of
6.4.132, 6.1.108 and 6.1.89, as in Vasu's derivation of dityauhī.
For 4.1.62 we compute the bhāṣā prescription only. An absent result
does not exclude occurrences in the Vedas.
https://sanskritvidya.com/panini/4/1/61
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.62.htm
-/

inductive Formation where
  | upapada | possessive | determinative
  deriving DecidableEq, Repr

inductive Base where
  | simple (word : String)
  | compound (kind : Formation) (first last : String)
  deriving Repr

inductive Register where
  | bhasa | chandas
  deriving DecidableEq, Repr

def lexical (r : Register) : Base → Option (Affix × String)
  | .compound .upapada a z =>
      if z = "vāh" ∧ a.toList.getLast? = some 'a' then
        some (.ngis, String.mk a.toList.dropLast ++ "auhī")
      else none
  | .simple w =>
      if r = .bhasa ∧ w = "sakhi" then some (.ngis, vocalicForm w .ngis) else none
  | .compound .possessive a z =>
      if r = .bhasa ∧ a = "nañ" ∧ z = "śiśu" then
        some (.ngis, "a" ++ String.mk z.toList.dropLast ++ "vī")
      else none
  | .compound .determinative _ _ => none

-- coverage: 4.1.61 | vah_output | Short-a plus ṇvi-derived vāh in an upapada compound gives ṅīṣ and the local auhī ending.
theorem vah_output (r : Register) (a z : String) :
    lexical r (.compound .upapada a z) =
      some (.ngis, String.mk a.toList.dropLast ++ "auhī") ↔
      z = "vāh" ∧ a.toList.getLast? = some 'a' := by
  unfold lexical
  split <;> simp_all

example :
    lexical .chandas (.compound .upapada "ditya" "vāh") = some (.ngis, "dityauhī") ∧
    lexical .chandas (.compound .upapada "praṣṭha" "vāh") = some (.ngis, "praṣṭhauhī") ∧
    lexical .chandas (.compound .upapada "ditya" "vāha") = none := by decide

-- coverage: 4.1.62 | spoken_forms | Spoken sakhi and possessive nañ-śiśu with the determinative reading excluded.
theorem spoken_forms :
    lexical .bhasa (.simple "sakhi") = some (.ngis, "sakhī") ∧
    lexical .bhasa (.compound .possessive "nañ" "śiśu") = some (.ngis, "aśiśvī") ∧
    lexical .bhasa (.compound .determinative "nañ" "śiśu") = none ∧
    lexical .bhasa (.compound .possessive "su" "śiśu") = none ∧
    lexical .chandas (.simple "sakhi") = none := by decide

/-!
## Jāti and the final vowel

The caller supplies whether the sense denotes a jāti and whether the
same sense is limited to feminine use. Here a, i, u and penultimate y
are literal IAST characters in the final constituent. We use the
non-exceptional vocabulary of 4.1.63, leaving aside the haya etc.
vārttika and later overrides. For 4.1.64 we use vāla per the pinned text.
The puṣpa, phala and mūla exceptions follow the Mahābhāṣya there.
https://sanskritvidya.com/panini/4/1/64
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.65.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.66.htm
-/

inductive Denotation where
  | humanClass | otherClass | nonClass
  deriving DecidableEq, Repr

def Base.lastWord : Base → String
  | .simple w => w
  | .compound _ _ z => z

def Base.finalSound (w : Base) : Option Char := w.lastWord.toList.getLast?
def Base.penult (w : Base) : Option Char := w.lastWord.toList.dropLast.getLast?

def pakaEnd : Base → Bool
  | .simple _ => false
  | .compound _ _ z =>
    ["pāka", "karṇa", "parṇa", "puṣpa", "phala", "mūla", "vāla"].contains z

def ajadiException : Base → Bool
  | .simple _ => false
  | .compound _ a z =>
    (z == "puṣpa" && ["sat", "prāk", "pratyak", "kāṇḍa", "prānta", "śata", "eka"].contains a) ||
    (z == "phala" && ["sam", "bhastrā", "ajina", "śaṇa", "piṇḍa", "śveta", "tri"].contains a) ||
    (z == "mūla" && a == "nañ")

def classAffix (w : Base) (meaning : Denotation) (feminineOnly : Bool) : Option Affix :=
  match w.finalSound with
  | some 'a' =>
    if meaning ≠ .nonClass ∧ ajadiException w = false ∧
        (pakaEnd w = true ∨ (feminineOnly = false ∧ w.penult ≠ some 'y'))
    then some .ngis else none
  | some 'i' => if meaning = .humanClass then some .ngis else none
  | some 'u' => if meaning = .humanClass ∧ w.penult ≠ some 'y' then some .ung else none
  | _ => none

-- coverage: 4.1.63 | class_a_iff | Ordinary short-a class terms, checking gender restriction and the actual penultimate letter.
theorem class_a_iff (w : Base) (j : Denotation) (f : Bool)
    (a : w.finalSound = some 'a') (ordinary : pakaEnd w = false)
    (unlisted : ajadiException w = false) :
    classAffix w j f = some .ngis ↔ j ≠ .nonClass ∧ f = false ∧ w.penult ≠ some 'y' := by
  simp [classAffix, a, ordinary, unlisted]

example :
    (classAffix (.simple "kukkuṭa") .otherClass false).map (vocalicForm "kukkuṭa") =
      some "kukkuṭī" ∧
    classAffix (.simple "muṇḍa") .nonClass false = none ∧
    classAffix (.simple "makṣika") .otherClass true = none ∧
    classAffix (.simple "kṣatriya") .humanClass false = none := by decide

-- coverage: 4.1.64 | feminine_class_iff | For feminine-only a-final class terms, require a listed compound final and respect the ajādi exclusions.
theorem feminine_class_iff (w : Base) (j : Denotation) (a : w.finalSound = some 'a') :
    classAffix w j true = some .ngis ↔
      j ≠ .nonClass ∧ ajadiException w = false ∧ pakaEnd w = true := by
  simp [classAffix, a]

example :
    classAffix (.compound .possessive "śāla" "parṇa") .otherClass true = some .ngis ∧
    classAffix (.simple "parṇa") .otherClass true = none ∧
    classAffix (.compound .possessive "śaṅkha" "puṣpa") .otherClass true = some .ngis ∧
    classAffix (.compound .possessive "bahu" "puṣpa") .nonClass true = none ∧
    classAffix (.compound .possessive "sat" "puṣpa") .otherClass true = none ∧
    classAffix (.compound .possessive "tri" "phala") .otherClass true = none ∧
    classAffix (.compound .possessive "nañ" "mūla") .otherClass true = none := by decide

-- coverage: 4.1.65 | human_i_iff | Short-i class terms take ṅīṣ for humans even after y.
theorem human_i_iff (w : Base) (j : Denotation) (f : Bool) (i : w.finalSound = some 'i') :
    classAffix w j f = some .ngis ↔ j = .humanClass := by
  simp [classAffix, i]

-- coverage: 4.1.66 | human_u_iff | Short-u class terms take ūṅ only for human classes without penultimate y.
theorem human_u_iff (w : Base) (j : Denotation) (f : Bool) (u : w.finalSound = some 'u') :
    classAffix w j f = some .ung ↔ j = .humanClass ∧ w.penult ≠ some 'y' := by
  simp [classAffix, u]

example :
    (classAffix (.simple "audameyi") .humanClass false).map (vocalicForm "audameyi") =
      some "audameyī" ∧
    classAffix (.simple "tittiri") .otherClass false = none ∧
    (classAffix (.simple "kuru") .humanClass false).map (vocalicForm "kuru") =
      some "kurū" ∧
    classAffix (.simple "adhvaryu") .humanClass false = none ∧
    classAffix (.simple "kṛkavāku") .otherClass false = none := by decide

/-!
## Additional ūṅ environments

Here name means saṃjñā and comparison means that the **first** member
supplies the standard of comparison. The Nyāsa on 4.1.69 requires ūru
as a constituent, so a longer final member ending in ūru is insufficient.
We omit the extensions to sahita and saha from the vārttika on 4.1.70.
https://sanskritvidya.com/panini/4/1/67
https://sanskritvidya.com/panini/4/1/68
https://sanskritvidya.com/panini/4/1/69
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.70.htm
-/

def four : List String := ["saṃhita", "śapha", "lakṣaṇa", "vāma"]

def additionalU (name comparison : Bool) : Base → Option Affix
  | .simple w => if w = "paṅgu" then some .ung else none
  | .compound _ a z =>
    if (z = "bāhu" ∧ name = true) ∨
        (z = "ūru" ∧ (comparison = true ∨ a ∈ four)) then some .ung else none

-- coverage: 4.1.67 | bahu_name_iff | The bāhu-final compound has ūṅ precisely in name use in this non-jāti fragment.
theorem bahu_name_iff (a : String) (name comparison : Bool) :
    additionalU name comparison (.compound .possessive a "bāhu") = some .ung ↔
      name = true := by
  simp [additionalU]

-- coverage: 4.1.68 | pangu_iff | Simple lexical paṅgu takes ūṅ without the preceding name condition.
theorem pangu_iff (w : String) (name comparison : Bool) :
    additionalU name comparison (.simple w) = some .ung ↔ w = "paṅgu" := by
  simp [additionalU]

-- coverage: 4.1.69 | comparison_iff | Outside the four exceptional initials, an ūru-final possessive needs comparison.
theorem comparison_iff (a : String) (h : a ∉ four) (name comparison : Bool) :
    additionalU name comparison (.compound .possessive a "ūru") = some .ung ↔
      comparison = true := by
  simp [additionalU, h]

-- coverage: 4.1.70 | four_without_comparison | Four lexical initials license ūṅ on ūru even without comparison.
theorem four_without_comparison (a : String) (name : Bool) :
    additionalU name false (.compound .possessive a "ūru") = some .ung ↔
      a = "saṃhita" ∨ a = "śapha" ∨ a = "lakṣaṇa" ∨ a = "vāma" := by
  simp [additionalU, four]
  by_cases h₁ : a = "saṃhita"
  · simp [h₁]
  by_cases h₂ : a = "śapha"
  · simp [h₂]
  by_cases h₃ : a = "lakṣaṇa" <;> simp [h₁, h₂, h₃]

example :
    (additionalU true false (.compound .possessive "bhadra" "bāhu")).map
      (vocalicForm "bhadrabāhu") = some "bhadrabāhū" ∧
    additionalU false false (.compound .possessive "vṛtta" "bāhu") = none ∧
    (additionalU false false (.simple "paṅgu")).map (vocalicForm "paṅgu") = some "paṅgū" ∧
    (additionalU false true (.compound .possessive "karabha" "ūru")).map
      (vocalicForm "karabhoru") = some "karabhorū" ∧
    additionalU false true (.compound .possessive "hasti" "svāmyūru") = none ∧
    additionalU false false (.compound .possessive "vṛtta" "ūru") = none ∧
    (additionalU false false (.compound .possessive "vāma" "ūru")).map
      (vocalicForm "vāmoru") = some "vāmorū" := by decide

end Panini.Batch.B066
