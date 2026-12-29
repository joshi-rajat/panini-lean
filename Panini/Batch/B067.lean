import Panini.Table

/-!
# Local derivations in 4.1.71–90

The readings, lexical samples and contrasts follow Jayāditya and Vāmana's
Kāśikāvṛtti on these rules, especially the discussions under 4.1.73–75,
4.1.78–82 and 4.1.87–91.

* https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/प्रथमः_पादः
* https://ashtadhyayi.com/kashika/14?scroll=kashika-41077
* https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

The inputs are analysed nominal stems, suffixes and dependency links. The
feminine operations presume a feminine referent and a principal base.
IAST strings are unaccented. The few spelling operations below apply to
the indicated regular endings only. No operation computes the intonation,
the original vṛddhi of a patronymic, or case inflection. An empty result
means that the local fragment makes no proposal.
-/

namespace Panini.Batch.B067

/-- Affixes remain distinct even when their segmental realizations agree.
For example, aN and aNj denote aṇ and añ. The two yaṅ endings are
nyyaNg for ñyaṅ and ShyaNg for ṣyaṅ. -/
inductive Affix where
  | uNg | ngIn | cAp | ti | ngISh
  | aN | aNj | iNj | nyyaNg | ShyaNg | yaNj | Nya | naNj | snaNj
  | Na | Thak | cha | rUpya | mayaT
  deriving DecidableEq, Repr

/-- Codes of actual citations use chapter, pāda and a three-digit number.
For example 41077 denotes 4.1.77. Only actual affix introductions enter
this filter. A substitution is not an independent introduction. -/
structure Introduction where
  rule : Nat
  suffix : Affix
  deriving DecidableEq, Repr

def secondary (steps : List Introduction) : List Affix :=
  (steps.filter fun i => decide (41076 < i.rule ∧ i.rule < 61001)).map (·.suffix)

-- coverage: 4.1.76 | secondary_iff | Explicitly introduced affixes after the heading through the end of chapter five in a derivation history
theorem secondary_iff {s : Affix} {xs : List Introduction} :
    s ∈ secondary xs ↔ ∃ i ∈ xs, (41076 < i.rule ∧ i.rule < 61001) ∧ i.suffix = s := by
  simp [secondary, and_assoc]

example : secondary [⟨41075, .cAp⟩, ⟨41077, .ti⟩, ⟨41086, .aNj⟩] = [.ti, .aNj] := by
  decide

/-! ## Feminine stem formation -/

structure Feminine where
  stem : String
  source : Introduction
  deriving DecidableEq, Repr

/-- Regular final-vowel spellings, with the licensing rule recorded. -/
def changeLast (w ending : String) (r : Nat) (s : Affix) : Feminine :=
  ⟨w.dropRight 1 ++ ending, ⟨r, s⟩⟩

def uStem (w : String) (vedic name : Bool) : Option Feminine :=
  if w ∈ ["kadru", "kamaṇḍalu"] then
    if vedic then some (changeLast w "ū" 41071 .uNg)
    else if name then some (changeLast w "ū" 41072 .uNg)
    else none
  else none

-- coverage: 4.1.71 | vedic_u | Feminine ūṅ for the two stated Vedic bases with no dependence on naming
theorem vedic_u (w : String) (name : Bool) :
    uStem w true name = some (changeLast w "ū" 41071 .uNg) ↔
      w = "kadru" ∨ w = "kamaṇḍalu" := by
  by_cases h : w ∈ ["kadru", "kamaṇḍalu"] <;> simp only [uStem, h, ↓reduceIte] <;>
    simp_all

-- coverage: 4.1.72 | name_u | In non-Vedic use of the same bases only a name licenses this ūṅ extension
theorem name_u (w : String) (name : Bool) :
    (uStem w false name).isSome = true ↔
      (w = "kadru" ∨ w = "kamaṇḍalu") ∧ name = true := by
  by_cases h : w ∈ ["kadru", "kamaṇḍalu"] <;> simp only [uStem, h, ↓reduceIte] <;>
    cases name <;> simp_all

example : uStem "kadru" false true = some ⟨"kadrū", ⟨41072, .uNg⟩⟩ ∧
    uStem "kamaṇḍalu" true false = some ⟨"kamaṇḍalū", ⟨41071, .uNg⟩⟩ ∧
    uStem "kadru" false false = none := by decide

/-- Sample of the regular a-final śārṅgaravādi stems. The jāti reading
is required here. A relationship to a male bearer does not suffice. -/
def classFeminine (w : String) (s : Affix) (jati : Bool) : Option Feminine :=
  if jati ∧ (s = .aNj ∨ w ∈ ["śārṅgarava", "kāpaṭava", "gautama"]) then
    some (changeLast w "ī" 41073 .ngIn)
  else none

-- coverage: 4.1.73 | class_feminine_iff | Ṅīn on regular a-final jāti uses of añ derivatives or three śārṅgaravādi stems
theorem class_feminine_iff (w : String) (s : Affix) (j : Bool) :
    classFeminine w s j = some (changeLast w "ī" 41073 .ngIn) ↔
      j = true ∧ (s = .aNj ∨ w = "śārṅgarava" ∨ w = "kāpaṭava" ∨ w = "gautama") := by
  by_cases h : j = true ∧ (s = .aNj ∨ w ∈ ["śārṅgarava", "kāpaṭava", "gautama"]) <;>
    simp only [classFeminine, h, ↓reduceIte] <;> simp_all

example : classFeminine "baida" .aNj true = some ⟨"baidī", ⟨41073, .ngIn⟩⟩ ∧
    classFeminine "baida" .aNj false = none := by decide

/-- The generic yaṅ here covers ñyaṅ and ṣyaṅ. For āvaṭya, the
eastern ṣpha prescription is outside this cāp selector. -/
def cap (w : String) (s : Affix) (eastern : Bool) : Option Feminine :=
  if s = .nyyaNg ∨ s = .ShyaNg then some (changeLast w "ā" 41074 .cAp)
  else if w = "āvaṭya" ∧ s = .yaNj ∧ eastern = false then
    some (changeLast w "ā" 41075 .cAp)
  else none

-- coverage: 4.1.74 | generic_yang | Either ñyaṅ or ṣyaṅ feeds the cāp operation on regular ya-final derivatives
theorem generic_yang (w : String) (e : Bool) :
    cap w .nyyaNg e = some (changeLast w "ā" 41074 .cAp) ∧
    cap w .ShyaNg e = some (changeLast w "ā" 41074 .cAp) := by
  simp [cap]

-- coverage: 4.1.75 | avatya_yanj | Additional cāp for the non-eastern āvaṭya stem among yañ derivatives
theorem avatya_yanj (w : String) (e : Bool) :
    cap w .yaNj e = some (changeLast w "ā" 41075 .cAp) ↔
      w = "āvaṭya" ∧ e = false := by
  simp [cap]

example : cap "āvaṭya" .yaNj true = none ∧
    cap "āvaṭya" .yaNj false = some ⟨"āvaṭyā", ⟨41075, .cAp⟩⟩ := by decide

/-- The final n is absent in the ti stem. -/
def young (w : String) : Option Feminine :=
  if w = "yuvan" then some (changeLast w "ti" 41077 .ti) else none

-- coverage: 4.1.77 | yuvan_ti | Compute yuvati from feminine yuvan and retain the taddhita designation of ti
theorem yuvan_ti (w : String) :
    (∃ f, young w = some f ∧ f.stem = "yuvati" ∧ secondary [f.source] = [.ti]) ↔
      w = "yuvan" := by
  by_cases h : w = "yuvan"
  · subst w
    exact iff_of_true ⟨⟨"yuvati", ⟨41077, .ti⟩⟩, rfl, rfl, rfl⟩ rfl
  · simp [young, h]

/-! ## Lineage derivatives and the input to cāp

Each nucleus is annotated with its vowel length and the count of
intervening consonants before the next vowel. A digraph for a single
aspirate contributes one consonant. The model assumes ordinary syllables
without exceptional metrical scansions. The Kāśikā requires at least
three vowels to use the penult test in this rule.
-/

structure Nucleus where
  long : Bool
  following : Nat
  deriving DecidableEq, Repr

def heavyPenult (v : List Nucleus) : Bool :=
  match v.reverse with
  | _ :: pen :: _ :: _ => pen.long || decide (2 ≤ pen.following)
  | _ => false

theorem heavy_penult_iff (v : List Nucleus) :
    heavyPenult v = true ↔ ∃ last pen a rest,
      v.reverse = last :: pen :: a :: rest ∧ (pen.long = true ∨ 2 ≤ pen.following) := by
  unfold heavyPenult
  generalize v.reverse = rev
  match rev with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ => simp [and_assoc]

inductive Relation where
  | gotra | immediate | unrelated
  deriving DecidableEq, Repr

structure Patronymic where
  base : String
  stem : String
  ending : Affix
  relation : Relation
  sage : Bool
  nuclei : List Nucleus
  deriving DecidableEq, Repr

def anOrIn (p : Patronymic) : Bool := p.ending == .aN || p.ending == .iNj

def standard (p : Patronymic) : Bool :=
  anOrIn p && p.relation == .gotra && !p.sage && heavyPenult p.nuclei

def clanPart (p : Patronymic) : Bool :=
  anOrIn p && p.relation == .gotra && decide (p.base ∈ ["puṇika", "bhuṇika", "mukhara"])

def variants (p : Patronymic) : Bool :=
  p.ending == .iNj && p.relation != .unrelated &&
    decide (p.stem ∈ ["daivayajñi", "śaucivṛkṣi", "sātyamugri", "kāṇṭheviddhi"])

/-- The four optional stems take precedence over a mandatory proposal.
Only the first two unqualified krauḍyādi examples are entered here. -/
def lineage (p : Patronymic) : List Affix :=
  if variants p then [.ShyaNg, .ngISh]
  else if standard p || clanPart p || decide (p.stem ∈ ["krauḍi", "lāḍi"]) then [.ShyaNg]
  else []

/-- For the regular a/i endings illustrated here, the final vowel is
replaced by ya before cāp. The alternative ṅīṣ acts directly. -/
def lineageStems (p : Patronymic) : List Feminine :=
  (lineage p).filterMap fun s =>
    match s with
    | .ShyaNg => cap (p.stem.dropRight 1 ++ "ya") s false
    | .ngISh => some (changeLast p.stem "ī" 41065 .ngISh)
    | _ => none

-- coverage: 4.1.78 | standard_lineage | Exact ordinary ṣyaṅ trigger on segmented non-ṛṣi gotra aṇ or iñ derivatives and its passage to cāp outside the optional set
theorem standard_lineage (p : Patronymic) :
    (standard p = true ↔
      (p.ending = .aN ∨ p.ending = .iNj) ∧ p.relation = .gotra ∧
      p.sage = false ∧ heavyPenult p.nuclei = true) ∧
    (standard p = true → variants p = false →
      lineageStems p = [changeLast (p.stem.dropRight 1 ++ "ya") "ā" 41074 .cAp]) := by
  constructor
  · simp [standard, anOrIn, and_assoc]
  · intro h hv
    simp [lineageStems, lineage, hv, h, cap]

def varahi : Patronymic :=
  ⟨"varāha", "vārāhi", .iNj, .gotra, false, [⟨true, 1⟩, ⟨true, 1⟩, ⟨false, 0⟩]⟩

example : lineageStems varahi = [⟨"vārāhyā", ⟨41074, .cAp⟩⟩] ∧
    lineage {varahi with sage := true} = [] ∧
    lineage {varahi with ending := .aNj} = [] ∧
    lineage {varahi with relation := .unrelated} = [] ∧
    heavyPenult [⟨true, 1⟩, ⟨false, 0⟩] = false := by decide

-- coverage: 4.1.79 | clan_extension | Three gotrāvayava bases license ṣyaṅ in gotra aṇ and iñ derivatives even without a heavy penult
theorem clan_extension (p : Patronymic) (h : p.base ∈ ["puṇika", "bhuṇika", "mukhara"])
    (he : p.ending = .aN ∨ p.ending = .iNj) (hg : p.relation = .gotra)
    (hv : variants p = false) : lineage p = [.ShyaNg] := by
  rcases he with he | he <;> simp [lineage, hv, clanPart, anOrIn, he, hg, h]

def pauniki : Patronymic :=
  ⟨"puṇika", "pauṇiki", .iNj, .gotra, false, [⟨true, 1⟩, ⟨false, 1⟩, ⟨false, 0⟩]⟩

example : standard pauniki = false ∧
    lineageStems pauniki = [⟨"pauṇikyā", ⟨41074, .cAp⟩⟩] ∧
    lineage {pauniki with relation := .immediate} = [] := by decide

-- coverage: 4.1.80 | kraudi_extension | Krauḍi and lāḍi generate the ṣyaṅ plus cāp path independently of penult and incoming suffix
theorem kraudi_extension (p : Patronymic) (h : p.stem = "krauḍi" ∨ p.stem = "lāḍi") :
    lineageStems p = [changeLast (p.stem.dropRight 1 ++ "ya") "ā" 41074 .cAp] := by
  rcases h with h | h <;> simp [lineageStems, lineage, variants, h, cap]

-- coverage: 4.1.81 | optional_lineage | The four listed iñ stems allow both ṣyaṅ plus cāp and ṅīṣ in gotra and immediate descent
theorem optional_lineage (p : Patronymic)
    (hs : p.stem ∈ ["daivayajñi", "śaucivṛkṣi", "sātyamugri", "kāṇṭheviddhi"])
    (he : p.ending = .iNj) (hr : p.relation = .gotra ∨ p.relation = .immediate) :
    lineageStems p = [changeLast (p.stem.dropRight 1 ++ "ya") "ā" 41074 .cAp,
      changeLast p.stem "ī" 41065 .ngISh] := by
  rcases hr with hr | hr <;> simp [lineageStems, lineage, variants, hs, he, hr, cap]

def daivayajni : Patronymic :=
  ⟨"devayajña", "daivayajñi", .iNj, .gotra, false, [⟨true, 1⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 0⟩]⟩

example : standard daivayajni = true ∧
    (lineageStems daivayajni).map (·.stem) = ["daivayajñyā", "daivayajñī"] ∧
    lineage {daivayajni with relation := .immediate} = [.ShyaNg, .ngISh] := by decide

/-! ## Initial taddhita proposals

These are candidates from 4.1.83–87 before more specific prescriptions
elsewhere, e.g. 4.1.95. A code r is the citation of the *sense* under
consideration. The cutoffs are 4.4.2 and, for the paired rule, 5.2.1.
The vati senses of 5.1.115–118 are set aside following the Kāśikā on 4.1.87.
Compare https://sanskritdocuments.org/~sanskrit/learning_tools/sarvanisutrani/4.1.87.htm
and https://ashtadhyayi.com/wordindex/वतिः .
-/

inductive Base where
  | simple (word : String)
  | compound (first last : String)
  deriving DecidableEq, Repr

def asvapatiFirst : List String :=
  ["aśva", "śata", "dhana", "gaṇa", "rāṣṭra", "kula", "gṛha", "dhānya", "paśu",
   "dharma", "sabhā", "prāṇa", "kṣetra"]

def utsaSample : List String := ["utsa", "udapāna", "vikara", "vinoda"]

def ditiGroup : List String := ["diti", "aditi", "āditya"]

/-- Segmentation distinguishes the final member pati from a substring.
The aśvapati list blocks the more general compound prescription. -/
def candidate : Base → Introduction
  | .simple w =>
    if w = "strī" then ⟨41087, .naNj⟩
    else if w = "puṃs" then ⟨41087, .snaNj⟩
    else if w ∈ utsaSample then ⟨41086, .aNj⟩
    else if w ∈ ditiGroup then ⟨41085, .Nya⟩
    else ⟨41083, .aN⟩
  | .compound first last =>
    if last = "pati" then
      if first ∈ asvapatiFirst then ⟨41084, .aN⟩ else ⟨41085, .Nya⟩
    else ⟨41083, .aN⟩

def beforeDiv (r : Nat) : Bool := decide (41083 < r ∧ r < 44002)

def beforeField (r : Nat) : Bool :=
  decide (41087 < r ∧ r < 52001 ∧ ¬ (51115 ≤ r ∧ r ≤ 51118))

def propose (r : Nat) (b : Base) : Option Introduction :=
  let i := candidate b
  let inScope := if i.rule = 41087 then beforeField r else beforeDiv r
  if inScope then some i else none

theorem apatya_in_scope (b : Base) : propose 41092 b = some (candidate b) := by
  simp [propose, beforeField, beforeDiv]

/-- Every path through the initial choice also passes the heading test. -/
theorem candidate_secondary (b : Base) :
    secondary [candidate b] = [(candidate b).suffix] := by
  cases b <;> simp only [candidate] <;> (repeat' split) <;> decide

/-! In tasya apatyam, the first role of the formulation is the genitive.
Surface order of dependents is immaterial. The dependency index models
which head a word is semantically connected to. We keep the phrasal
alternative without trying to generate the corresponding compound. -/

inductive CaseRole where
  | genitive | nominative | other
  deriving DecidableEq, Repr

structure Argument where
  base : Base
  role : CaseRole
  governor : Nat
  deriving DecidableEq, Repr

inductive Plan where
  | phrase
  | derivative (fromArg : Argument) (intro : Introduction)
  deriving DecidableEq, Repr

def descentPlans (head : Nat) (args : List Argument) : List Plan :=
  .phrase :: (args.filter fun a => decide (a.role = .genitive ∧ a.governor = head)).map
    (fun a => .derivative a (candidate a.base))

-- coverage: 4.1.82 | descent_plans_iff | In tasya apatyam keep the phrase and permit affixation only on genitives linked to that head regardless of word order
theorem descent_plans_iff (head : Nat) (args : List Argument) (arg : Argument)
    (s : Introduction) :
    .phrase ∈ descentPlans head args ∧
    (.derivative arg s ∈ descentPlans head args ↔ arg ∈ args ∧ arg.role = .genitive ∧
      arg.governor = head ∧ propose 41092 arg.base = some s) := by
  simp [descentPlans, apatya_in_scope, and_assoc]
  constructor
  · rintro ⟨a, hm, hr, hg, rfl, hs⟩
    exact ⟨hm, hr, hg, hs⟩
  · rintro ⟨hm, hr, hg, hs⟩
    exact ⟨arg, hm, hr, hg, rfl, hs⟩

example :
    let upagu : Argument := ⟨.simple "upagu", .genitive, 3⟩
    descentPlans 3 [{upagu with governor := 4}, {upagu with role := .nominative}, upagu] =
      [.phrase, .derivative upagu ⟨41083, .aN⟩] := by decide

-- coverage: 4.1.83 | default_scope | Default aṇ on simple stems outside the modeled exceptions only in the prāg dīvyataḥ interval
theorem default_scope (r : Nat) (w : String) (hw : w ≠ "strī") (hp : w ≠ "puṃs")
    (hu : w ∉ utsaSample) (hd : w ∉ ditiGroup) :
    propose r (.simple w) = some ⟨41083, .aN⟩ ↔ 41083 < r ∧ r < 44002 := by
  simp [propose, candidate, hw, hp, hu, hd, beforeDiv]

-- coverage: 4.1.84 | asvapati_priority | All thirteen listed first members of pati compounds preserve aṇ over ṇya within the shared scope
theorem asvapati_priority (r : Nat) (w : String) (hw : w ∈ asvapatiFirst) :
    propose r (.compound w "pati") = some ⟨41084, .aN⟩ ↔ 41083 < r ∧ r < 44002 := by
  simp [propose, candidate, hw, beforeDiv]

-- coverage: 4.1.85 | nya_sources | Ṇya on diti aditi āditya and compounds with final pati outside the aśvapati exception
theorem nya_sources (r : Nat) (hr : 41083 < r ∧ r < 44002) (w : String) :
    (w ∈ ditiGroup → propose r (.simple w) = some ⟨41085, .Nya⟩) ∧
    (w ∉ asvapatiFirst → propose r (.compound w "pati") = some ⟨41085, .Nya⟩) := by
  constructor
  · intro h
    have he : ∀ x ∈ ditiGroup, x ≠ "strī" ∧ x ≠ "puṃs" ∧ x ∉ utsaSample := by decide
    obtain ⟨hs, hp, hu⟩ := he w h
    simp [propose, candidate, hs, hp, hu, h, beforeDiv, hr]
  · intro h
    simp [propose, candidate, h, beforeDiv, hr]

example : propose 43120 (.compound "aśva" "pati") = some ⟨41084, .aN⟩ ∧
    propose 43120 (.compound "prajā" "pati") = some ⟨41085, .Nya⟩ ∧
    propose 44002 (.compound "prajā" "pati") = none ∧
    propose 43120 (.simple "pati") = some ⟨41083, .aN⟩ := by decide

-- coverage: 4.1.86 | utsa_override | Four unqualified utsādi entries override the aṇ default with añ in the same interval
theorem utsa_override (r : Nat) (w : String) (hu : w ∈ utsaSample) :
    propose r (.simple w) = some ⟨41086, .aNj⟩ ↔ 41083 < r ∧ r < 44002 := by
  have he : ∀ x ∈ utsaSample, x ≠ "strī" ∧ x ≠ "puṃs" := by decide
  obtain ⟨hs, hp⟩ := he w hu
  simp [propose, candidate, hs, hp, hu, beforeDiv]

-- coverage: 4.1.87 | paired_scope | Nañ and snañ paired with the two lexical stems through 5.1 excluding the vati senses
theorem paired_scope (r : Nat) :
    (propose r (.simple "strī") = some ⟨41087, .naNj⟩ ∧
     propose r (.simple "puṃs") = some ⟨41087, .snaNj⟩) ↔
      41087 < r ∧ r < 52001 ∧ ¬ (51115 ≤ r ∧ r ≤ 51118) := by
  simp [propose, candidate, beforeField]

example : propose 51005 (.simple "strī") = some ⟨41087, .naNj⟩ ∧
    propose 51005 (.simple "upagu") = none ∧
    propose 51115 (.simple "puṃs") = none ∧ propose 52001 (.simple "strī") = none := by
  decide

/-! ## Elision

The outermost suffix comes first in a stack. Rule 88 acts on the new
suffix that conditions compounding. Rules 89 and 90 affect the previous
one before selection of the new suffix. The stacks represent suffixes
available for the *next* selection, without deleting derivation history.
-/

/-- A numeral-first compound can be built for this very derivation or
already be a constituent of its input. A lexicalized compound by itself
does not trigger the special elision. -/
inductive CompoundInput where
  | forming (number : Nat) (noun : String)
  | established (number : Nat) (noun : String)
  | simple (noun : String)
  deriving DecidableEq, Repr

/-- Descendant uses are indexed by the sense heading 4.1.92. We restrict
the operation to regular instances, apart from the special distribution
of rūpya and mayaṭ discussed at the end of Kāśikā 4.1.88. The contrast
of the two Vedas (4.2.59) with two recitations (4.4.63) follows
https://www.ashtadhyayi.com/sutraani/sk1080 . -/
def attachNew (input : CompoundInput) (r : Nat) (s : Affix) (stack : List Affix) :
    List Affix :=
  match input with
  | .forming _ _ =>
    if beforeDiv r ∧ r ≠ 41092 ∧ s ≠ .rUpya ∧ s ≠ .mayaT then stack else s :: stack
  | _ => s :: stack

-- coverage: 4.1.88 | dvigu_luk_iff | Elide the new suffix of a forming numeral compound in non-descent prāg dīvyataḥ uses excluding rūpya and mayaṭ
theorem dvigu_luk_iff (x : CompoundInput) (r : Nat) (s : Affix) (stack : List Affix) :
    attachNew x r s stack = stack ↔
      (∃ n w, x = .forming n w) ∧ (41083 < r ∧ r < 44002) ∧
      r ≠ 41092 ∧ s ≠ .rUpya ∧ s ≠ .mayaT := by
  cases x <;> simp [attachNew, beforeDiv, and_assoc]

example :
    attachNew (.forming 2 "veda") 42059 .aN [] = [] ∧
    attachNew (.forming 2 "devadatta") 41092 .iNj [] = [.iNj] ∧
    attachNew (.established 5 "kapāla") 43120 .aN [] = [.aN] ∧
    attachNew (.forming 2 "pārāyaṇa") 44063 .Thak [] = [.Thak] ∧
    attachNew (.forming 5 "garga") 43074 .rUpya [] = [.rUpya] := by decide

/-- Younger-generation suffixes from three examples ad 4.1.90.
The optionally elided phak and phiñ of 4.1.91 are deliberately absent. -/
inductive Youth where
  | Na | Thak | Nya
  deriving DecidableEq, Repr

def Youth.suffix : Youth → Affix
  | .Na => .Na
  | .Thak => .Thak
  | .Nya => .Nya

inductive Prior where
  | gotra (suffix : Affix) (earlierLuk : Bool)
  | youth (suffix : Youth)
  | other (suffix : Affix) (earlierLuk : Bool)
  deriving DecidableEq, Repr

/-- The intended next affix has not yet been attached. Its initial
sound is supplied after marker removal and relevant substitutions.
For example the ī of īya is represented by i in the shared inventory. -/
def vowelContact (r : Nat) (initial : Sound) : Bool :=
  beforeDiv r && decide (initial ∈ decode .a 4)

def visible (r : Nat) (initial : Sound) (p : Prior) (stack : List Affix) : List Affix :=
  match p with
  | .gotra s loss => if loss && !vowelContact r initial then stack else s :: stack
  | .youth y => if vowelContact r initial then stack else y.suffix :: stack
  | .other s loss => if loss then stack else s :: stack

/-- Re-run the next choice on the base resulting from the lookahead. -/
def extend (r : Nat) (initial : Sound) (p : Prior) (stack : List Affix)
    (choose : List Affix → Affix) : List Affix :=
  let base := visible r initial p stack
  choose base :: base

theorem contact_iff (r : Nat) (x : Sound) :
    vowelContact r x = true ↔ (41083 < r ∧ r < 44002) ∧ x ∈ decode .a 4 := by
  simp [vowelContact, beforeDiv]

-- coverage: 4.1.89 | protect_gotra_iff | Restore an otherwise elided gotra suffix before selection exactly under vowel contact in the earlier scope
theorem protect_gotra_iff (r : Nat) (x : Sound) (s : Affix) (stack : List Affix)
    (choose : List Affix → Affix) :
    extend r x (.gotra s true) stack choose = choose (s :: stack) :: s :: stack ↔
      (41083 < r ∧ r < 44002) ∧ x ∈ decode .a 4 := by
  rw [← contact_iff]
  cases h : vowelContact r x <;> simp [extend, visible, h]

-- coverage: 4.1.90 | remove_youth_iff | For ṇa ṭhak and ṇya remove the younger-generation suffix before reselecting on the underlying stack under the same vowel condition
theorem remove_youth_iff (r : Nat) (x : Sound) (s : Youth) (stack : List Affix)
    (choose : List Affix → Affix) :
    extend r x (.youth s) stack choose = choose stack :: stack ↔
      (41083 < r ∧ r < 44002) ∧ x ∈ decode .a 4 := by
  rw [← contact_iff]
  cases h : vowelContact r x <;> simp [extend, visible, h]

/-- Only the two branches needed for the Kāśikā illustrations.
Exposing the iñ ending allows aṇ (4.2.112). The contrasting branch
represents the assumed vṛddha base with cha (4.2.114). -/
def pupil : List Affix → Affix
  | .iNj :: _ => .aN
  | _ => .cha

example :
    extend 42114 .i (.gotra .yaNj true) [] pupil = [.cha, .yaNj] ∧
    extend 43081 .r (.gotra .yaNj true) [] (fun _ => .rUpya) = [.rUpya] ∧
    visible 51005 .i (.gotra .yaNj true) [] = [] ∧
    visible 42114 .i (.other .yaNj true) [] = [] := by decide

example :
    pupil [.Na, .iNj] = .cha ∧
    extend 42114 .i (.youth .Na) [.iNj] pupil = [.aN, .iNj] ∧
    extend 43082 .m (.youth .Na) [.iNj] (fun _ => .mayaT) = [.mayaT, .Na, .iNj] ∧
    visible 51005 .i (.youth .Thak) [.iNj] = [.Thak, .iNj] := by decide

end Panini.Batch.B067
