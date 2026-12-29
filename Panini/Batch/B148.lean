import Std

/-!
# Local compound substitutions, 6.3.79–98

Sūtrapāṭha and inherited terms, entries 2941–2960 of
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Primary guide for the readings, examples and contrasts in each section below
is the Kāśikāvṛtti, ad 6.3.79–98, especially K.5.280–293, available at
https://sa.wikisource.org/wiki/काशिका/षष्ठोऽध्यायः/तृतीयः_पादः
and by individual rule, e.g. https://sanskritvidya.com/panini/6/3/83 .

Inputs are analyzed constituents in unaccented, precomposed IAST. An upstream
analysis supplies the compound type, semantic relation, register and suffix.
The operations return the changed member, or a list of its possible shapes.
Unchanged spelling means this local operation contributes no change. It makes
no assertion that an arbitrary input is a licit compound. No global priority
among these rules, other substitutions or competing commentarial analyses
is assumed. A few separate renderers apply only the boundary changes needed
to check the examples, with their endings supplied explicitly.
-/

namespace Panini.Batch.B148

inductive Register where
  | ordinary | vedic
  deriving DecidableEq, Repr

/-!
## Saha

Cases from the Kāśikā ad 6.3.79–83. The *extent* reading with a text end
takes priority over the temporal restriction in 81. An inferred secondary
associate, a blessing and an ordinary overt companion are considered
separately. In 82 the two members of the immediate bahuvrīhi are both
subordinate. An inner *saha* in a different compound does not qualify
merely because the outer compound is a bahuvrīhi.

The last case is reserved for simple contexts outside 79–83, including
the Vedic collocations of 96. We set aside proper names (78). Time words
are represented by three sample stems, with their ordinary time sense.
-/

inductive Accompaniment where
  | overt | inferred | blessing
  deriving DecidableEq, Repr

inductive SahaFrame where
  | avyayibhava (endOfWork : Bool)
  | excess
  | bahuvrihi (useCase : Accompaniment)
  | other (register : Register)
  deriving DecidableEq, Repr

def timeSample : List String := ["kalā", "muhūrta", "pūrvāhṇa"]

def blessingExceptions : List String := ["go", "vatsa", "hala"]

def sahaLeft (frame : SahaFrame) (w : String) : List String :=
  match frame with
  | .avyayibhava endOfWork =>
      if endOfWork ∨ w ∉ timeSample then ["sa"] else ["saha"]
  | .excess => ["sa"]
  | .bahuvrihi mode =>
      if mode = .inferred then ["sa"]
      else if mode = .blessing ∧ w ∉ blessingExceptions then ["saha"]
      else ["sa", "saha"]
  | .other reg =>
      if reg = .vedic ∧ (w = "māda" ∨ w = "stha") then ["sadha"] else ["saha"]

/-- Keep the same final member for every competing first member.
The boundary is left visible, before sandhi. -/
def pairWith (w : String) (lefts : List String) : List (String × String) :=
  lefts.map fun l => (l, w)

theorem pairWith_iff (w l r : String) (lefts : List String) :
    (l, r) ∈ pairWith w lefts ↔ l ∈ lefts ∧ w = r := by
  simp only [pairWith, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, he⟩
    exact ⟨ha, he⟩
  · rintro ⟨hl, he⟩
    exact ⟨l, hl, rfl, he⟩

-- coverage: 6.3.79 | textEndAndExcess | Saha to sa at a text endpoint even with a time word, and for excess quantity.
theorem textEndAndExcess (w : String) :
    sahaLeft (.avyayibhava true) w = ["sa"] ∧
    sahaLeft .excess w = ["sa"] ∧
    sahaLeft (.avyayibhava false) "muhūrta" = ["saha"] := by
  refine ⟨?_, rfl, by decide⟩
  simp [sahaLeft]

-- coverage: 6.3.80 | inferredAssociate | Inferred subordinate companion forces sa in the contrast with ordinary overt accompaniment.
theorem inferredAssociate (w : String) :
    pairWith w (sahaLeft (.bahuvrihi .inferred) w) = [("sa", w)] ∧
    ("saha", w) ∈ pairWith w (sahaLeft (.bahuvrihi .overt) w) := by
  simp [sahaLeft, pairWith]

-- coverage: 6.3.81 | temporalBoundary | Ordinary avyayibhava with saha shortens exactly outside the three time stems in this lexicon.
theorem temporalBoundary (w : String) :
    sahaLeft (.avyayibhava false) w = ["sa"] ↔ w ∉ timeSample := by
  by_cases ht : w ∈ timeSample <;> simp [sahaLeft, ht]

-- coverage: 6.3.82 | ordinaryPair | An immediate ordinary accompaniment bahuvrihi admits precisely sa or saha, unlike an ordinary non-bahuvrihi control.
theorem ordinaryPair (l r w : String) :
    ((l, r) ∈ pairWith w (sahaLeft (.bahuvrihi .overt) w) ↔
      (l = "sa" ∨ l = "saha") ∧ w = r) ∧
    sahaLeft (.other .ordinary) w = ["saha"] := by
  simp [pairWith_iff, sahaLeft]

-- coverage: 6.3.83 | blessingRestriction | A blessing preserves saha and permits sa as an alternative only with go, vatsa and hala.
theorem blessingRestriction (w : String) :
    "saha" ∈ sahaLeft (.bahuvrihi .blessing) w ∧
    ("sa" ∈ sahaLeft (.bahuvrihi .blessing) w ↔
      w = "go" ∨ w = "vatsa" ∨ w = "hala") := by
  by_cases hw : w ∈ blessingExceptions
  · have h := hw
    simp [blessingExceptions] at h
    simp [sahaLeft, hw, h]
  · have h := hw
    simp [blessingExceptions] at h
    simp [sahaLeft, hw, h]

theorem sahaExamples :
    pairWith "droṇa" (sahaLeft .excess "droṇa") = [("sa", "droṇa")] ∧
    sahaLeft (.bahuvrihi .inferred) "piśāca" = ["sa"] ∧
    sahaLeft (.avyayibhava false) "cakra" = ["sa"] ∧
    sahaLeft (.avyayibhava false) "pūrvāhṇa" = ["saha"] ∧
    sahaLeft (.bahuvrihi .blessing) "putra" = ["saha"] ∧
    sahaLeft (.bahuvrihi .blessing) "go" = ["sa", "saha"] := by decide

/-!
## Samāna before ordinary nominal members

The Vedic domain of 84 has three individually named exclusions. Its
illustrations below concern bare compounds only. For ordinary speech
we distinguish bare, common school (caraṇa), and impending y-derivation
readings. In 87–88 we follow the examples of Kāśikā ad loc., 4.4.107–108.
The y-derivation concerns the compound as a whole. We abstract over the
exact choice of y-initial affix and the timing of its introduction.
See also https://ashtadhyayi.github.io/suutra/6.3/6.3.87/ .
-/

def vedicExceptions : List String := ["mūrdhan", "prabhṛti", "udarka"]

def twelve : List String :=
  ["jyotis", "janapada", "rātri", "nābhi", "nāman", "gotra",
   "rūpa", "sthāna", "varṇa", "vayas", "vacana", "bandhu"]

inductive SameReading where
  | bare (reg : Register)
  | sharedSchool
  | yDerivative
  deriving DecidableEq, Repr

def samanaLeft (reading : SameReading) (w : String) : List String :=
  match reading with
  | .bare .vedic =>
      if w ∈ vedicExceptions then ["samāna"] else ["sa"]
  | .bare .ordinary =>
      if w ∈ twelve then ["sa"] else ["samāna"]
  | .sharedSchool =>
      if w = "brahmacārin" then ["sa"] else ["samāna"]
  | .yDerivative =>
      if w = "tīrtha" then ["sa"]
      else if w = "udara" then ["sa", "samāna"] else ["samāna"]

-- coverage: 6.3.84 | vedicSamana | In the bare Vedic domain samana stays before precisely murdhan, prabhrti and udarka.
theorem vedicSamana (w : String) :
    (samanaLeft (.bare .vedic) w = ["samāna"] ↔
      w = "mūrdhan" ∨ w = "prabhṛti" ∨ w = "udarka") ∧
    (samanaLeft (.bare .vedic) w = ["sa"] ↔ w ∉ vedicExceptions) := by
  constructor
  · have h : w ∈ vedicExceptions ↔ w = "mūrdhan" ∨ w = "prabhṛti" ∨ w = "udarka" := by
      simp [vedicExceptions]
    rw [← h]
    by_cases he : w ∈ vedicExceptions <;> simp [samanaLeft, he]
  · by_cases h : w ∈ vedicExceptions <;> simp [samanaLeft, h]

-- coverage: 6.3.85 | ordinarySamana | Exact shortening boundary for twelve named ordinary second members, with the right member unchanged.
theorem ordinarySamana (r w : String) :
    ("sa", r) ∈ pairWith w (samanaLeft (.bare .ordinary) w) ↔
      w ∈ twelve ∧ w = r := by
  by_cases h : w ∈ twelve <;> simp [pairWith_iff, samanaLeft, h]

theorem ordinarySamanaExamples :
    twelve.Nodup ∧ twelve.length = 12 ∧
    samanaLeft (.bare .ordinary) "varṇa" = ["sa"] ∧
    samanaLeft (.bare .ordinary) "garbha" = ["samāna"] ∧
    samanaLeft (.bare .vedic) "garbha" = ["sa"] := by decide

-- coverage: 6.3.86 | sharedSchool | Brahmacarin selects sa under a shared-school reading, contrasted with an ordinary bare compound.
theorem sharedSchool (w : String) :
    (samanaLeft .sharedSchool w = ["sa"] ↔ w = "brahmacārin") ∧
    samanaLeft (.bare .ordinary) "brahmacārin" = ["samāna"] := by
  refine ⟨?_, by decide⟩
  by_cases h : w = "brahmacārin" <;> simp [samanaLeft, h]

def omitLast (s : String) := String.mk s.toList.dropLast

def omitFirst (s : String) := String.mk s.toList.tail

/-- Render just the two y-derivatives. Remove the stem-final a before ya,
and coalesce the internal a + u of the udara compound to o. -/
def yExamples (w : String) : List String :=
  if w ∈ ["tīrtha", "udara"] then
    (samanaLeft .yDerivative w).map fun l =>
      let base := if w.toList.head? = some 'u' then omitLast l ++ "o" ++ omitFirst w else l ++ w
      omitLast base ++ "ya"
  else []

-- coverage: 6.3.87 | tirthaBeforeY | Derive satirthya with compulsory sa in the y construction, versus bare tirtha.
theorem tirthaBeforeY :
    yExamples "tīrtha" = ["satīrthya"] ∧
    samanaLeft (.bare .ordinary) "tīrtha" = ["samāna"] ∧
    yExamples "tīra" = [] := by decide

-- coverage: 6.3.88 | udaraBeforeY | Both sodarya and samanodarya result in the y construction, with no such choice in the bare sample.
theorem udaraBeforeY :
    yExamples "udara" = ["sodarya", "samānodarya"] ∧
    samanaLeft (.bare .ordinary) "udara" = ["samāna"] := by decide

/-!
## Comparison and quantity

The Kāśikā ad 6.3.89 and the Nyāsa ad loc. explain that the mention
of vatu is for the following rules. There is no samāna + vatup here.
See https://sa.wikisource.org/wiki/काशिकाविवरणपञ्जिका/षष्ठोऽध्यायः/तृतीयः_पादः
and https://sanskritvidya.com/panini/6/3/90 .
We omit the vārttika on dṛkṣa. The returned value is the *left*
constituent, with a marker removed in īś and a + ā contracted in
ta + ā and ya + ā. No later treatment of vatup is attempted.
-/

inductive ComparisonEnd where
  | drk | drsa | vatup
  deriving DecidableEq, Repr

def ComparisonEnd.spelling : ComparisonEnd → String
  | .drk => "dṛk"
  | .drsa => "dṛśa"
  | .vatup => "vatup"

def finalLongA (w : String) : String :=
  let stem := omitLast w
  if stem.toList.getLast? = some 'a' then omitLast stem ++ "ā" else stem ++ "ā"

/-- The two special pronouns have priority over the general operation.
Here the inventory of sarvanāmans is deliberately limited to four. -/
def comparisonLeft (w : String) (ending : ComparisonEnd) : Option String :=
  if w = "samāna" then
    if ending = .vatup then none else some "sa"
  else if w = "idam" then some "ī"
  else if w = "kim" then some "kī"
  else if w ∈ ["tad", "yad", "idam", "kim"] then some (finalLongA w)
  else none

def comparisonPair (w : String) (ending : ComparisonEnd) : Option (String × String) :=
  (comparisonLeft w ending).map fun l => (l, ending.spelling)

-- coverage: 6.3.89 | samanaComparison | Samana shortens before drk and drsa, with vatup reserved for later pronoun rules.
theorem samanaComparison (e : ComparisonEnd) :
    (comparisonLeft "samāna" e = some "sa" ↔ e ≠ .vatup) ∧
    (comparisonLeft "samāna" e = none ↔ e = .vatup) := by
  cases e <;> decide

-- coverage: 6.3.90 | specialPronouns | Idam and kim respectively give long i and ki before all three comparison or quantity endings.
theorem specialPronouns (e : ComparisonEnd) :
    comparisonPair "idam" e = some ("ī", e.spelling) ∧
    comparisonPair "kim" e = some ("kī", e.spelling) ∧
    comparisonLeft "kim" e ≠ some (finalLongA "kim") := by
  cases e <;> decide

-- coverage: 6.3.91 | finalReplacement | Replace final d and contract a plus long a for tad and yad in the three environments.
theorem finalReplacement (e : ComparisonEnd) :
    comparisonPair "tad" e = some ("tā", e.spelling) ∧
    comparisonPair "yad" e = some ("yā", e.spelling) ∧
    comparisonLeft "deva" e = none := by
  cases e <;> decide

/-!
## The final vowel and what follows it (ṭi), and añc compounds

The right member for 6.3.92–95 is limited to añc with elided kvin.
This is the common example for the pinned apratyaye and Kāśikā's
vapratyaye, see https://ashtadhyayi.com/sutraani/6/3/92 .
The survival of initial a describes the relevant stem grade, separately
from deletion of the suffix. The two pronouns here are tad and yad.
The Vedic feminine variation discussed by the commentary is excluded.

We use 1.1.64 on a character encoding in which every modeled vowel is
a single character. Diphthongs ai and au, accents and pluta are outside
the encoding. The proof of the cut works for arbitrary consonant tails.
-/

def vowel (c : Char) : Bool :=
  ['a','ā','i','ī','u','ū','ṛ','ṝ','ḷ','e','o'].contains c

/-- Return precisely the prefix preceding the last vowel, if there is one. -/
def beforeTi : List Char → Option (List Char)
  | [] => none
  | c :: rest =>
    match beforeTi rest with
    | some initial => some (c :: initial)
    | none => if vowel c then some [] else none

theorem noTi (tail : List Char) (ht : ∀ c ∈ tail, vowel c = false) :
    beforeTi tail = none := by
  induction tail with
  | nil => rfl
  | cons c rest ih =>
    have hc := ht c (by simp)
    have hr := ih (fun x hx => ht x (by simp [hx]))
    simp [beforeTi, hr, hc]

theorem beforeTi_spec (pre tail : List Char) (a : Char)
    (ha : vowel a = true) (ht : ∀ c ∈ tail, vowel c = false) :
    beforeTi (pre ++ a :: tail) = some pre := by
  induction pre with
  | nil => simp [beforeTi, noTi tail ht, ha]
  | cons c rest ih => simp [beforeTi, ih]

def adri (w : String) : String :=
  match beforeTi w.toList with
  | some pre => String.mk pre ++ "adri"
  | none => w

inductive Following where
  | ancKvin (initialA : Bool)
  | ancOvert
  | unrelated
  deriving DecidableEq, Repr

def adriBases : List String := ["viṣvak", "deva", "tad", "yad"]

def directionalLeft (w : String) (right : Following) : String :=
  match right with
  | .ancKvin hasA =>
    if w ∈ adriBases then adri w
    else if w = "sam" then "sami"
    else if w = "tiras" ∧ hasA then "tiri"
    else if w = "saha" then "sadhri"
    else w
  | _ => w

-- coverage: 6.3.92 | adriReplacesTi | With elided kvin on anc the selected viṣvak, deva, tad and yad lose the entire final-vowel suffix to adri.
theorem adriReplacesTi (pre tail : List Char) (a : Char) (hasA : Bool)
    (ha : vowel a = true) (ht : ∀ c ∈ tail, vowel c = false)
    (hw : String.mk (pre ++ a :: tail) ∈ adriBases) :
    directionalLeft (String.mk (pre ++ a :: tail)) (.ancKvin hasA) =
      String.mk pre ++ "adri" := by
  simp [directionalLeft, hw, adri, beforeTi_spec pre tail a ha ht]

theorem adriTests :
    adriBases.map (fun w => directionalLeft w (.ancKvin true)) =
      ["viṣvadri", "devadri", "tadri", "yadri"] ∧
    directionalLeft "aśva" (.ancKvin true) = "aśva" ∧
    directionalLeft "viṣvak" .ancOvert = "viṣvak" := by decide

theorem outsideKvin (w : String) :
    directionalLeft w .ancOvert = w ∧ directionalLeft w .unrelated = w :=
  ⟨rfl, rfl⟩

/-- For the cited strong dual examples only, i becomes y before añcau. -/
def directionalDual (w : String) : String :=
  let l := directionalLeft w (.ancKvin true)
  (if l.toList.getLast? = some 'i' then omitLast l ++ "y" else l) ++ "añcau"

-- coverage: 6.3.93 | samBeforeAnc | Sam changes to sami with elided kvin, independent of initial-a retention, giving samyancau in the strong dual.
theorem samBeforeAnc (r : Following) :
    (directionalLeft "sam" r = "sami" ↔ ∃ b, r = .ancKvin b) ∧
    directionalDual "sam" = "samyañcau" := by
  constructor
  · cases r <;> simp [directionalLeft, adriBases]
  · decide

-- coverage: 6.3.94 | tirasNeedsA | Tiras changes to tiri exactly in the elided-kvin case retaining initial a, yielding tiryancau.
theorem tirasNeedsA (r : Following) :
    (directionalLeft "tiras" r = "tiri" ↔ r = .ancKvin true) ∧
    directionalLeft "tiras" (.ancKvin false) = "tiras" ∧
    directionalDual "tiras" = "tiryañcau" := by
  cases r with
  | ancKvin a => cases a <;> decide
  | ancOvert | unrelated => decide

-- coverage: 6.3.95 | sahaBeforeAnc | Both grades of anc with elided kvin give sadhri, unlike the retained-a restriction on tiras.
theorem sahaBeforeAnc (a : Bool) :
    directionalLeft "saha" (.ancKvin a) = "sadhri" ∧
    directionalLeft "saha" .ancOvert = "saha" ∧
    directionalDual "saha" = "sadhryañcau" := by
  cases a <;> decide

-- coverage: 6.3.96 | vedicSadha | In the residual saha contexts, sadha occurs precisely with Vedic mada or stha.
theorem vedicSadha (reg : Register) (w : String) :
    sahaLeft (.other reg) w = ["sadha"] ↔
      reg = .vedic ∧ (w = "māda" ∨ w = "stha") := by
  by_cases h : reg = .vedic ∧ (w = "māda" ∨ w = "stha") <;>
    simp [sahaLeft, h]

/-!
## The second member ap

The Kāśikā on 6.3.97–98 gives the contrast anūpa / anvīpa, with
samīpa, vīpa and nīpa for the general rule. Cf.
https://sanskritvidya.com/panini/6/3/97 .
The input ap is assumed to be the eligible water member in a compound.
The prefix sample excludes the debated a-final cases and the special
name samāpa. The renderer supplies the final compound a and implements
only i + ī, u + ū and u + ī at the boundary.
-/

def apTriggers : List String := ["dvi", "antar", "ni", "vi", "sam", "anu"]

def apRight (l r : String) (locality : Bool) : String :=
  if r = "ap" then
    if l = "anu" ∧ locality then "ū" ++ omitFirst r
    else if l ∈ apTriggers then "ī" ++ omitFirst r
    else r
  else r

def apStem (l : String) (locality : Bool) : String :=
  let r := apRight l "ap" locality
  let joint := match l.toList.getLast?, r.toList.head? with
    | some 'i', some 'ī' | some 'u', some 'ū' => omitLast l ++ r
    | some 'u', some 'ī' => omitLast l ++ "v" ++ r
    | _, _ => l ++ r
  joint ++ "a"

-- coverage: 6.3.97 | apGeneral | Ap receives long i after dvi, antar or four sample prefixes except the local anu case.
theorem apGeneral (l : String) (locality : Bool) :
    apRight l "ap" locality = "īp" ↔
      l ∈ apTriggers ∧ ¬ (l = "anu" ∧ locality = true) := by
  by_cases h : l = "anu" ∧ locality = true
  · simp [apRight, h, omitFirst]
  · by_cases ht : l ∈ apTriggers <;> simp [apRight, h, ht, omitFirst]

theorem apControls (l r : String) (locality : Bool) (hr : r ≠ "ap") :
    apRight l r locality = r := by
  simp [apRight, hr]

theorem apStems :
    apTriggers.map (fun l => apStem l false) =
      ["dvīpa", "antarīpa", "nīpa", "vīpa", "samīpa", "anvīpa"] ∧
    apRight "deva" "ap" false = "ap" := by decide

-- coverage: 6.3.98 | anuLocality | With anu and ap the locality sense changes the vowel to long u, deriving anupa versus anvipa.
theorem anuLocality (locality : Bool) :
    (apRight "anu" "ap" locality = "ūp" ↔ locality = true) ∧
    apStem "anu" locality = (if locality then "anūpa" else "anvīpa") := by
  cases locality <;> decide

end Panini.Batch.B148
