import Std

/-!
# Feminine affix selection in Aṣṭādhyāyī 4.1.11–30

These are local rules for **already analysed** stems under 4.1.3. An output
records the affix path before marker removal. In particular, ṅīp and ṅīṣ
remain distinguishable. A list gives alternative paths in no preference order.
The defaults used here are ṭāp after short a (4.1.4) and ṅīp after n (4.1.5).
Only the contrasts described in each section are in scope. No general stem
parser, accent computation, or resolution of other competing rules is assumed.

The sūtrapāṭha follows rows 1261–1280 of
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt .
Readings follow the Kāśikāvṛtti and the Padamañjarī on this pāda, especially
the explanations of 4.1.23, 4.1.26 and the limited carryover in 4.1.27.

* https://ashtadhyayi.com/kashika/14
* https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/चतुर्थोऽध्यायः/प्रथमः_पादः
-/

namespace Panini.Batch.B064

/-- The long route uses the taddhita ṣpha followed by ṅīṣ. `bare` means
inflection of the stem without an additional feminine suffix. -/
inductive Route where
  | bare | dap | tap | ngip | ngis | sphaNgis
  deriving DecidableEq, Repr

inductive Usage where
  | ordinary | name | vedic
  deriving DecidableEq, Repr

/-!
## The earlier n-stem options

The input is the IAST spelling of the last member, or the whole simple
stem. This stage precedes 4.1.25–29. The separate -van treatment under
4.1.7 and its extensions is excluded.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.13.htm
-/

def endsMan (s : String) : Bool :=
  match s.toList.reverse with
  | 'n' :: 'a' :: 'm' :: _ => true
  | _ => false

def endsAn (s : String) : Bool :=
  match s.toList.reverse with
  | 'n' :: 'a' :: _ => true
  | _ => false

def nBase (bahuvrihi : Bool) (last : String) : List Route :=
  if endsMan last || (bahuvrihi && endsAn last) then
    [.dap, .bare]
  else [.ngip]

-- coverage: 4.1.11 | man_blocks | A final -man excludes default ṅīp at the n-stem stage regardless of compound status.
theorem man_blocks (b : Bool) (s : String) (h : endsMan s = true) :
    Route.ngip ∉ nBase b s := by
  simp [nBase, h]

-- coverage: 4.1.12 | an_compound_contrast | For -an outside -man, only the bahuvrīhi blocks ṅīp at the early stage.
theorem an_compound_contrast (b : Bool) (s : String)
    (ha : endsAn s = true) (hm : endsMan s = false) :
    Route.ngip ∉ nBase b s ↔ b = true := by
  cases b <;> simp [nBase, ha, hm]

-- coverage: 4.1.13 | dap_bare_iff | Optional ḍāp and the bare alternative occur together exactly for the two blocked classes.
theorem dap_bare_iff (b : Bool) (s : String) :
    (Route.dap ∈ nBase b s ∧ Route.bare ∈ nBase b s) ↔
      endsMan s = true ∨ (b = true ∧ endsAn s = true) := by
  simp only [nBase, Bool.or_eq_true, Bool.and_eq_true]
  split <;> simp_all

example : nBase false "sīman" = [.dap, .bare] ∧
    nBase true "rājan" = [.dap, .bare] ∧
    nBase false "rājan" = [.ngip] := by decide

/-!
## Short-a stems and the restriction of 4.1.14

The origin and sense are morphological inputs. `tit` refers to a relevant
ṭ marker of the affix, excluding an augment and substitutions for laṭ.
The named suffixes use the pinned reading of 4.1.15. The yañ examples
for 4.1.18 are restricted to the endpoints lohita and kata. Inputs from
the rest of the gaṇa, including disputed śakala, are out of scope.
Ordinary sources are exemplified by garga and vatsa. We treat
Prācām as one school's derivation and retain the ordinary derivation
separately. No other school-specific exceptions are included.

* https://avg-sanskrit.org/sutras/4-1-15.html
* https://avg-sanskrit.org/sutras/4-1-16.html
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.19.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.20.htm
* https://avg-sanskrit.org/sutras/4-1-30.html
-/

inductive School where
  | general | eastern
  deriving DecidableEq, Repr

inductive Sense where
  | offspring | earlyAge | inferredAge | oldAge | other
  deriving DecidableEq, Repr

structure AStem where
  stem : String
  suffixName : String := ""
  source : String := ""
  tit : Bool := false
  sense : Sense := .other
  deriving Repr

def namedSuffixes : List String :=
  ["ḍha", "aṇ", "añ", "dvayasac", "daghnañ", "mātrac", "tayap",
   "ṭhak", "ṭhañ", "kañ", "kvarap"]

def fromSuffix (suffixName : String) (tit : Bool) : Route :=
  if tit || namedSuffixes.contains suffixName then .ngip else .tap

def yanChoice (school : School) (source : String) (sense : Sense) : Route :=
  if sense ≠ .offspring then .tap
  else if school = .eastern ∨ source = "lohita" ∨ source = "kata" then .sphaNgis
  else .ngip

def kevalaGroup : List String :=
  ["kevala", "māmaka", "bhāgadheya", "pāpa", "apara", "samāna", "āryakṛta",
   "sumaṅgala", "bheṣaja"]

/-- The subordinate flag describes the trigger within the a-stem. A
subordinate trigger leaves 4.1.4 in force. The lexical restriction of
4.1.30 takes priority even for an aṇ derivative such as māmaka. -/
def aChoice (subordinate : Bool) (school : School) (u : Usage) (a : AStem) : Route :=
  if subordinate then .tap
  else if a.stem ∈ kevalaGroup then
    if u = .ordinary then .tap else .ngip
  else if a.sense = .offspring ∧ (a.stem = "kauravya" ∨ a.stem = "māṇḍūka") then
    .sphaNgis
  else if a.suffixName = "yañ" then yanChoice school a.source a.sense
  else if a.sense = .earlyAge then .ngip
  else fromSuffix a.suffixName a.tit

-- coverage: 4.1.14 | subordinate_blocks | Within these a-stem rules a subordinate trigger leaves ṭāp, including the kurucara contrast.
theorem subordinate_blocks (school : School) (u : Usage) (a : AStem) :
    aChoice true school u a = .tap ∧
    aChoice false school u { stem := "kurucara", tit := true } = .ngip ∧
    aChoice true school u { stem := "bahukurucara", tit := true } = .tap := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 4.1.15 | suffix_iff | In the isolated short-a suffix branch, ṅīp is exactly licensed by relevant ṭ or a named suffix.
theorem suffix_iff (s : String) (t : Bool) :
    fromSuffix s t = .ngip ↔ t = true ∨ s ∈ namedSuffixes := by
  cases t <;> simp [fromSuffix]

example : fromSuffix "ṭhak" false = .ngip ∧ fromSuffix "ṭhan" false = .tap ∧
    fromSuffix "kañ" false = .ngip ∧ fromSuffix "ka" false = .tap := by decide

-- coverage: 4.1.16 | yan_general | Ordinary yañ outside the two sampled special bases yields ṅīp exactly in the offspring use.
theorem yan_general (s : String) (sense : Sense)
    (h₁ : s ≠ "lohita") (h₂ : s ≠ "kata") :
    yanChoice .general s sense = .ngip ↔ sense = .offspring := by
  cases sense <;> simp [yanChoice, h₁, h₂]

-- coverage: 4.1.17 | eastern_yan | In the yañ branch Eastern ṣpha then ṅīṣ requires the offspring use, with aṇ as a negative control.
theorem eastern_yan (s : String) (sense : Sense) :
    (yanChoice .eastern s sense = .sphaNgis ↔ sense = .offspring) ∧
    aChoice false .eastern .ordinary
      { stem := "aupagava", suffixName := "aṇ", sense := .offspring } = .ngip := by
  cases sense <;> simp [yanChoice] <;> rfl

-- coverage: 4.1.18 | special_yan | Both schools select ṣpha then ṅīṣ for patronymic yañ from lohita and kata.
theorem special_yan (school : School) (s : String) (h : s = "lohita" ∨ s = "kata") :
    yanChoice school s .offspring = .sphaNgis := by
  rcases h with h | h <;> simp [yanChoice, h]

-- coverage: 4.1.19 | two_patronymics | Both named offspring stems override their usual suffix-based outcomes in either school.
theorem two_patronymics (school : School) (u : Usage) :
    aChoice false school u
      { stem := "kauravya", suffixName := "ṇya", sense := .offspring } = .sphaNgis ∧
    aChoice false school u
      { stem := "māṇḍūka", suffixName := "aṇ", sense := .offspring } = .sphaNgis ∧
    aChoice false school u { stem := "māṇḍūka", suffixName := "aṇ" } = .ngip := by
  exact ⟨rfl, rfl, rfl⟩

/-- In the full short-a calculation all school disagreements have
the same direction, and none can originate in a subordinate trigger,
a non-patronymic use of yañ, or one of the two special source names. -/
theorem school_disagreement (a : AStem) (sub : Bool) (u : Usage)
    (h : aChoice sub .eastern u a ≠ aChoice sub .general u a) :
    sub = false ∧ a.suffixName = "yañ" ∧ a.sense = .offspring ∧
    a.source ≠ "lohita" ∧ a.source ≠ "kata" ∧
    aChoice sub .general u a = .ngip ∧ aChoice sub .eastern u a = .sphaNgis := by
  cases sub with
  | true => simp [aChoice] at h
  | false =>
    by_cases hg : a.stem ∈ kevalaGroup
    · simp [aChoice, hg] at h
    by_cases hn : a.sense = .offspring ∧ (a.stem = "kauravya" ∨ a.stem = "māṇḍūka")
    · simp [aChoice, hg, hn] at h
    by_cases hy : a.suffixName = "yañ"
    · simp only [aChoice, Bool.false_eq_true, if_false, if_neg hg,
        if_neg hn, if_pos hy] at h ⊢
      by_cases ho : a.sense = .offspring
      · by_cases hl : a.source = "lohita"
        · simp [yanChoice, ho, hl] at h
        by_cases hk : a.source = "kata"
        · simp [yanChoice, ho, hk] at h
        simp [yanChoice, ho, hl, hk, hy]
      · simp [yanChoice, ho] at h
    · simp [aChoice, hg, hn, hy] at h

example :
    let g : AStem := { stem := "gārgya", suffixName := "yañ", source := "garga", sense := .offspring }
    aChoice false .general .ordinary g = .ngip ∧
    aChoice false .eastern .ordinary g = .sphaNgis ∧
    aChoice false .general .ordinary { g with stem := "lauhitya", source := "lohita" } = .sphaNgis ∧
    aChoice false .eastern .ordinary { stem := "dvaipya", suffixName := "yañ", source := "dvīpa" } =
      .tap := by decide

-- coverage: 4.1.20 | direct_age | For plain a-stems outside the special lists the initial age must be expressed directly.
theorem direct_age (stem : String) (sense : Sense) (hs : stem ∉ kevalaGroup)
    (hk : stem ≠ "kauravya") (hm : stem ≠ "māṇḍūka") :
    aChoice false .general .ordinary { stem := stem, sense := sense } = .ngip ↔
      sense = .earlyAge := by
  cases sense <;> simp [aChoice, hs, hk, hm] <;> decide

example : aChoice false .general .ordinary { stem := "kumāra", sense := .earlyAge } = .ngip ∧
    aChoice false .general .ordinary { stem := "uttānaśaya", sense := .inferredAge } =
      .tap := by decide

-- coverage: 4.1.30 | lexical_restriction | The nine listed a-stems take ṅīp only in names or Vedic usage, overriding ordinary suffix selection.
theorem lexical_restriction (a : AStem) (h : a.stem ∈ kevalaGroup)
    (school : School) (u : Usage) :
    aChoice false school u a = .ngip ↔ u = .name ∨ u = .vedic := by
  cases u <;> simp [aChoice, h]

example : aChoice false .general .ordinary { stem := "māmaka", suffixName := "aṇ" } = .tap ∧
    aChoice false .general .vedic { stem := "māmaka", suffixName := "aṇ" } = .ngip := by decide

/-!
## Dvigu exceptions

Only non-subordinate short-a dvigus are supplied. The collective branch
has no taddhita deletion. The other branch presupposes that luk has
already occurred. In that branch we contrast purchase with measurement
of a plot and measurement of something else. A length standard such as
kāṇḍa is outside the ordinary parimāṇa class in this reading. The field
test concerns the referent of the whole compound.

* https://ashtadhyayi.com/kashika/14 (4.1.21–24)
* https://akshara.ru/sutraani/4/1/23
* https://sanskritvidya.com/panini/4/1/24
-/

inductive DviguEnd where
  | parimana | bista | acita | kambalya | kanda | purusa | other
  deriving DecidableEq, Repr

inductive LukSense where
  | purchase | plotLength | otherLength
  deriving DecidableEq, Repr

inductive DviguUse where
  | collective
  | luk (sense : LukSense)
  deriving DecidableEq, Repr

/-- Here `parimana` is the remainder after the three named exceptions. -/
def isParimana : DviguEnd → Bool
  | .parimana | .bista | .acita | .kambalya => true
  | _ => false

def dvigu (e : DviguEnd) (use : DviguUse) : List Route :=
  match use with
  | .collective => [.ngip]
  | .luk sense =>
    match e with
    | .kanda => if sense = .plotLength then [.tap] else [.ngip]
    | .purusa => if sense = .purchase then [.tap] else [.tap, .ngip]
    | _ => if !isParimana e || [.bista, .acita, .kambalya].contains e then
             [.tap]
           else [.ngip]

-- coverage: 4.1.21 | collective_dvigu | A collective short-a dvigu retains ṅīp even for a final member subject to a luk exception.
theorem collective_dvigu (e : DviguEnd) :
    dvigu e .collective = [.ngip] ∧ Route.tap ∉ dvigu e .collective := by
  cases e <;> decide

-- coverage: 4.1.22 | luk_default | Outside kāṇḍa and puruṣa, luk blocks ṅīp on non-measures and on the three named measures.
theorem luk_default (e : DviguEnd) (s : LukSense)
    (hk : e ≠ .kanda) (hp : e ≠ .purusa) :
    Route.ngip ∉ dvigu e (.luk s) ↔
      isParimana e = false ∨ e = .bista ∨ e = .acita ∨ e = .kambalya := by
  cases e <;> cases s <;> first | contradiction | decide

-- coverage: 4.1.23 | kanda_field_only | Among the three luk uses, only a field measurement blocks ṅīp on a kāṇḍa compound.
theorem kanda_field_only (s : LukSense) :
    (Route.ngip ∉ dvigu .kanda (.luk s) ↔ s = .plotLength) ∧
    (Route.tap ∈ dvigu .kanda (.luk s) ↔ s = .plotLength) := by
  cases s <;> decide

-- coverage: 4.1.24 | optional_purusa_iff | Both ṭāp and ṅīp occur together exactly for puruṣa as a length measure with luk.
theorem optional_purusa_iff (e : DviguEnd) (u : DviguUse) :
    (Route.tap ∈ dvigu e u ∧ Route.ngip ∈ dvigu e u) ↔
      e = .purusa ∧ (u = .luk .plotLength ∨ u = .luk .otherLength) := by
  cases u with
  | collective => cases e <;> decide
  | luk s => cases e <;> cases s <;> decide

/-- Surface check for the two simple endings in the dvigu examples.
The input body has already lost its final short a. -/
def dviguForms (body : String) (e : DviguEnd) (u : DviguUse) : List String :=
  (dvigu e u).filterMap fun
    | .tap => some (body ++ "ā")
    | .ngip => some (body ++ "ī")
    | _ => none

theorem dviguForms_length (body : String) (e : DviguEnd) (u : DviguUse) :
    (dviguForms body e u).length = (dvigu e u).length := by
  cases u with
  | collective => cases e <;> rfl
  | luk s => cases e <;> cases s <;> rfl

example : dviguForms "dvikāṇḍ" .kanda (.luk .plotLength) = ["dvikāṇḍā"] ∧
    dviguForms "dvikāṇḍ" .kanda (.luk .otherLength) = ["dvikāṇḍī"] ∧
    dviguForms "dvipuruṣ" .purusa (.luk .otherLength) = ["dvipuruṣā", "dvipuruṣī"] ∧
    dviguForms "dvipuruṣ" .purusa (.luk .purchase) = ["dvipuruṣā"] ∧
    dviguForms "dvipuruṣ" .purusa .collective = ["dvipuruṣī"] := by decide

/-!
## Bahuvrīhi compounds

Here the entire feminine bahuvrīhi is the trigger. Its final member is
given before the special substitution for ūdhas (5.4.131). The list of
earlier members records the class of each, so the numeral or indeclinable
need not be adjacent to ūdhas. For hāyana, the age flag means biological
age rather than duration. We take only the numeral forward into 4.1.27.

For regular -an members we test whether deletion of the penultimate a is
possible before the suffix. The test assumes normalized, unaccented IAST
and the ordinary 6.4.134/137 contrast. It excludes lexical exceptions and
cases where a cluster would cross the given member boundary.
* https://jyotisha.vedicreader.com/v/s/4.1.25
* https://vedicreader.com/v/s/4.1.26
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.27.htm
* https://sanskritdictionary.com/panini/6-4-134
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.137.htm
-/

inductive Member where
  | numeral | indeclinable | other
  deriving DecidableEq, Repr

/-- A cluster ending in v or m immediately before -an prevents the loss. -/
def clusterBlocks (s : String) : Bool :=
  match s.toList.reverse with
  | 'n' :: 'a' :: x :: y :: _ =>
    (x == 'v' || x == 'm') && !("aāiīuūṛṝḷeo".toList.contains y)
  | _ => false

def anBahu (u : Usage) (last : String) : List Route :=
  let earlier := nBase true last
  if clusterBlocks last then earlier
  else if u = .ordinary then .ngip :: earlier
  else [.ngip]

/-- An empty list of results signals that the input is outside the
fragment. Only the final member and the *first* modifier are inspected. -/
def bahu (before : List Member) (last : String) (age : Bool) (u : Usage) : List Route :=
  match before with
  | [] => []
  | first :: _ =>
    if last = "ūdhas" then
      if first = .other then [.ngis] else [.ngip]
    else if first = .numeral ∧ (last = "dāman" ∨ (last = "hāyana" ∧ age = true)) then
      [.ngip]
    else if last = "hāyana" then [.tap]
    else if endsAn last then anBahu u last
    else []

-- coverage: 4.1.25 | udhas_ngis_iff | A bahuvrīhi ending in ūdhas takes ṅīṣ only outside the two 4.1.26 initial classes.
theorem udhas_ngis_iff (first : Member) (middle : List Member) (age : Bool) (u : Usage) :
    bahu (first :: middle) "ūdhas" age u = [.ngis] ↔ first = .other := by
  cases first <;> simp [bahu]

-- coverage: 4.1.26 | udhas_ngip_iff | A numeral or indeclinable in first position selects ṅīp even with arbitrary intervening members.
theorem udhas_ngip_iff (first : Member) (middle : List Member) (age : Bool) (u : Usage) :
    bahu (first :: middle) "ūdhas" age u = [.ngip] ↔
      first = .numeral ∨ first = .indeclinable := by
  cases first <;> simp [bahu]

example : bahu [.numeral, .other] "ūdhas" false .ordinary = [.ngip] ∧
    bahu [.other, .numeral] "ūdhas" false .ordinary = [.ngis] ∧
    bahu [] "ūdhas" false .ordinary = [] := by decide

-- coverage: 4.1.27 | numeral_extension | In ordinary use exclusive ṅīp extends to numeral-initial dāman and to age-denoting hāyana only.
theorem numeral_extension (first : Member) (middle : List Member) (age : Bool) :
    (bahu (first :: middle) "dāman" age .ordinary = [.ngip] ↔ first = .numeral) ∧
    (bahu (first :: middle) "hāyana" age .ordinary = [.ngip] ↔
      first = .numeral ∧ age = true) := by
  change (bahu [first] "dāman" age .ordinary = [.ngip] ↔ first = .numeral) ∧
    (bahu [first] "hāyana" age .ordinary = [.ngip] ↔ first = .numeral ∧ age = true)
  cases first <;> cases age <;> decide

example : bahu [.numeral] "hāyana" false .ordinary = [.tap] ∧
    bahu [.indeclinable] "dāman" false .ordinary = [.ngip, .dap, .bare] := by decide

/-- The ordinary -an branch is reached exactly as needed after the
special numeral + dāman case has been excluded. -/
theorem an_branch (first : Member) (middle : List Member) (s : String)
    (age : Bool) (u : Usage) (ha : endsAn s = true)
    (hd : ¬(first = .numeral ∧ s = "dāman")) :
    bahu (first :: middle) s age u = anBahu u s := by
  have hu : s ≠ "ūdhas" := by
    rintro rfl
    exact (by decide : endsAn "ūdhas" ≠ true) ha
  have hh : s ≠ "hāyana" := by
    rintro rfl
    exact (by decide : endsAn "hāyana" ≠ true) ha
  simp [bahu, hu, hh, ha, hd]

-- coverage: 4.1.28 | optional_on_loss | In ordinary regular -an bahuvrīhis the two earlier options survive and ṅīp is added exactly when the cluster test permits loss.
theorem optional_on_loss (s : String) (ha : endsAn s = true) :
    (Route.ngip ∈ anBahu .ordinary s ↔ clusterBlocks s = false) ∧
    Route.dap ∈ anBahu .ordinary s ∧ Route.bare ∈ anBahu .ordinary s := by
  cases h : clusterBlocks s <;> simp [anBahu, nBase, h, ha]

-- coverage: 4.1.29 | obligatory_on_loss | In the regular -an branch ṅīp alone is selected exactly for a loss-permitting stem in names or Vedic use.
theorem obligatory_on_loss (u : Usage) (s : String) (ha : endsAn s = true) :
    anBahu u s = [.ngip] ↔ clusterBlocks s = false ∧ (u = .name ∨ u = .vedic) := by
  cases u <;> cases h : clusterBlocks s <;> simp [anBahu, nBase, h, ha]

/-- Combining the priority test for dāman with the regular -an branch
characterizes coexistence of the two suffixes for arbitrary compounds. -/
theorem both_suffixes_iff (first : Member) (middle : List Member)
    (s : String) (age : Bool) (u : Usage) (ha : endsAn s = true) :
    (Route.dap ∈ bahu (first :: middle) s age u ∧
      Route.ngip ∈ bahu (first :: middle) s age u) ↔
      ¬(first = .numeral ∧ s = "dāman") ∧ clusterBlocks s = false ∧ u = .ordinary := by
  by_cases hd : first = .numeral ∧ s = "dāman"
  · rcases hd with ⟨rfl, rfl⟩
    simp [bahu]
  · rw [an_branch first middle s age u ha hd]
    cases u <;> cases h : clusterBlocks s <;> simp [hd, anBahu, h, nBase, ha]

example : bahu [.other] "rājan" false .ordinary = [.ngip, .dap, .bare] ∧
    bahu [.other] "rājan" false .name = [.ngip] ∧
    bahu [.numeral] "mūrdhan" false .vedic = [.ngip] ∧
    bahu [.indeclinable] "parvan" false .ordinary = [.dap, .bare] ∧
    bahu [.other] "yajvan" false .ordinary = [.dap, .bare] := by decide

end Panini.Batch.B064
