import Std

/-!
# Aṣṭādhyāyī 6.4.60–79 at selected morphological boundaries

The sūtra sequence follows
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt .
Readings and contrasts follow the Kāśikā and Nyāsa on the respective rules
in https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.60.htm
through 6.4.79.htm, supplemented by links in each section.

Segments are SLP1 characters, e.g. A = ā, I = ī, U = ū, E = ai, O = au,
D = dh, T = th, S = ś, z = ṣ. Inputs are segmented Sanskrit forms at the
indicated stage. Analyses, effective markers and underlying senses are supplied.
Output lists of alternatives record local operations. Their order has no
grammatical force. No global claim about eventual sandhi, competition with
later rules, or the availability of every possible input combination is made.
-/

namespace Panini.Batch.B154

abbrev Segs := List Char

def vowel (c : Char) : Bool := "aAiIuUfFxeEoO".toList.contains c

def startsVowel : Segs → Bool
  | [] => false
  | c :: _ => vowel c

def startsCluster : Segs → Bool
  | c :: d :: _ => !vowel c && !vowel d
  | _ => false

/-!
### 6.4.60–62

In the niṣṭhā model the suffix is fixed at kta. The two non-ṇyat readings
are agent and locus. We expose the length at the stage before 8.2.46 and
leave the change of t to n and retroflexion outside the model.
The patient guard is formal, without asserting transitivity of kṣi.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.61.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.62.htm
-/

inductive Sense where
  | agent | locus | action | patient
  deriving DecidableEq

def nyatSense : Sense → Bool
  | .action | .patient => true
  | _ => false

inductive Tone where
  | neutral | reproach | distress
  deriving DecidableEq

def ksiKta (pre : Segs) (s : Sense) (t : Tone) : List Segs :=
  let grades := if nyatSense s then ['i']
                else if t = .neutral then ['I'] else ['i', 'I']
  grades.map fun g => pre ++ ['k', 'z', g, 't', 'a']

-- coverage: 6.4.60 | ksi_plain | In neutral kṣi plus kta the agent and locus get long ī, unlike the action reading, before niṣṭhā nasalization.
theorem ksi_plain (pre : Segs) :
    ksiKta pre .agent .neutral = [pre ++ "kzIta".toList] ∧
    ksiKta pre .locus .neutral = [pre ++ "kzIta".toList] ∧
    ksiKta pre .action .neutral = [pre ++ "kzita".toList] :=
  ⟨rfl, rfl, rfl⟩

-- coverage: 6.4.61 | ksi_expressive | Reproach and distress allow both lengths for agentive kta while bhāva still excludes long ī.
theorem ksi_expressive (pre : Segs) (t : Tone) (ht : t ≠ .neutral) :
    ksiKta pre .agent t = [pre ++ "kzita".toList, pre ++ "kzIta".toList] ∧
    ksiKta pre .action t = [pre ++ "kzita".toList] := by
  cases t with
  | neutral => exact (ht rfl).elim
  | reproach | distress => exact ⟨rfl, rfl⟩

/-- Triggering suffixes and the Kāśikā's counterexample tavya. -/
inductive Following where
  | sya | sic | siyut | tasi | tavya
  deriving DecidableEq

def cinBase (upadesa : Segs) : Bool :=
  match upadesa.getLast? with
  | none => false
  | some c => vowel c || ["han".toList, "grah".toList, "dfS".toList].contains upadesa

/-- Pair the treatment of the base as before ciṇ with actual iṭ on the
right. The unchanged branch leaves independent iṭ rules to a later pass.
The right-hand segments are supplied after marker removal. -/
def cinOptions (upadesa : Segs) (s : Sense) (f : Following) (right : Segs) :
    List (Bool × Segs) :=
  if nyatSense s && cinBase upadesa && decide (f ≠ .tavya) then
    [(false, right), (true, 'i' :: right)]
  else [(false, right)]

-- coverage: 6.4.62 | cin_with_it | For four specified suffixes and tavya as control, pair optional ciṇ treatment with iṭ on the suffix, testing the upadeśa and the sense.
theorem cin_with_it (root right : Segs) (s : Sense) (f : Following) :
    (true, 'i' :: right) ∈ cinOptions root s f right ↔
      (s = .action ∨ s = .patient) ∧ cinBase root = true ∧
        (f = .sya ∨ f = .sic ∨ f = .siyut ∨ f = .tasi) := by
  have hs : nyatSense s = true ↔ (s = .action ∨ s = .patient) := by
    cases s <;> decide
  have hf : f ≠ .tavya ↔ (f = .sya ∨ f = .sic ∨ f = .siyut ∨ f = .tasi) := by
    cases f <;> decide
  simp [cinOptions, hs, hf, and_assoc]
  split <;> simp_all

theorem cin_lexical_contrasts :
    cinBase "kf".toList = true ∧ cinBase "kar".toList = false ∧
    cinBase "han".toList = true ∧ cinBase "grah".toList = true ∧
    cinBase "dfS".toList = true ∧ cinBase "paW".toList = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- In the dā example of tāsi, the ciṇ branch also puts y after ā.
Here the supplied tā is the rest of the singular form. -/
theorem da_tasi :
    ((cinOptions "dA".toList .patient .tasi "tA".toList).map fun p =>
      "dA".toList ++ (if p.1 then 'y' :: p.2 else p.2)) =
      ["dAtA".toList, "dAyitA".toList] := rfl

/-!
### 6.4.63–64

An iṭ-augmented suffix can trigger loss of ā even without a k or ṅ marker.
yuṭ, in contrast, is inserted on the suffix side in the dīṅ environment.
The two rules use the same test of the current suffix onset.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.63.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.64.htm
-/

inductive Marker where
  | kit | ngit | plain
  deriving DecidableEq

structure Ending where
  body : Segs
  marker : Marker
  ardha : Bool
  withIt : Bool

def Ending.marked (s : Ending) : Bool := decide (s.marker ≠ .plain)

def Ending.vocalic (s : Ending) : Bool := s.ardha && startsVowel s.body

/-- The left context is dīṅ. Only the right member of the junction changes. -/
def afterDing (s : Ending) : Segs :=
  if s.vocalic && s.marked then 'y' :: s.body else s.body

-- coverage: 6.4.63 | ding_yut_iff | After dīṅ, the suffix grows by one segment exactly at an ārdhadhātuka vowel onset marked k or ṅ.
theorem ding_yut_iff (s : Ending) :
    (afterDing s).length = s.body.length + 1 ↔
      s.ardha = true ∧ startsVowel s.body = true ∧ (s.marker = .kit ∨ s.marker = .ngit) := by
  have hm : s.marker ≠ .plain ↔ (s.marker = .kit ∨ s.marker = .ngit) := by
    cases s.marker <;> decide
  unfold afterDing
  split <;> simp_all [Ending.vocalic, Ending.marked, and_assoc]

theorem didiye :
    "didI".toList ++ afterDing ⟨['e'], .kit, true, false⟩ = "didIye".toList ∧
    afterDing ⟨['y','a'], .kit, true, false⟩ = ['y','a'] ∧
    afterDing ⟨['a'], .plain, true, false⟩ = ['a'] := ⟨rfl, rfl, rfl⟩

/-- Input stem is `pre ++ ['A']`. Output is just the new left member. -/
def beforeVowel (pre : Segs) (s : Ending) : Segs :=
  if s.vocalic && (s.marked || s.withIt) then pre else pre ++ ['A']

-- coverage: 6.4.64 | drop_aa_iff | An ā-final stem loses ā exactly before a vowel-initial ārdhadhātuka with k or ṅ status or with iṭ.
theorem drop_aa_iff (pre : Segs) (s : Ending) :
    beforeVowel pre s = pre ↔
      s.ardha = true ∧ startsVowel s.body = true ∧ (s.marker ≠ .plain ∨ s.withIt = true) := by
  have hn : pre ++ ['A'] ≠ pre := by
    intro h
    have hl := congrArg List.length h
    simp at hl
  unfold beforeVowel
  split <;> simp_all [Ending.vocalic, Ending.marked, and_assoc]

theorem papi_tha :
    beforeVowel "pap".toList ⟨"iTa".toList, .plain, true, true⟩ ++ "iTa".toList =
      "papiTa".toList ∧
    beforeVowel ['y'] ⟨"anti".toList, .ngit, false, false⟩ = ['y','A'] :=
  ⟨rfl, rfl⟩

/-!
### 6.4.65–70

This lexicon includes representatives of ghu, the homonyms differentiated
by the Kāśikā on 6.4.66, and the glā, mlā, yā contrasts of 6.4.68.
We take meṅ (mayate) at its ā stage and distinguish it from mā 'measure'.
The assignment of meṅ to the mā group follows the inclusive reading in
the Nyāsa. The register of liṅ here is the ārdhadhātuka benedictive.
The output is before later guṇa of ī in the yat case and before tuk in
the short-i branch of meṅ with lyap.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.68.htm
* https://sanskritdictionary.com/panini/6-4-69
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.70.htm
-/

inductive RootA where
  | da | dha | measure | mayate | stha | ga | drink | leave | sa
  | guard | go | gla | mla | ya
  deriving DecidableEq

/-- Stem material up to, but excluding, final ā. -/
def RootA.onset : RootA → Segs
  | .da => ['d']
  | .dha => ['D']
  | .measure | .mayate => ['m']
  | .stha => ['s','T']
  | .ga => ['g']
  | .drink | .guard => ['p']
  | .leave | .go => ['h']
  | .sa => ['s']
  | .gla => ['g','l']
  | .mla => ['m','l']
  | .ya => ['y']

def RootA.inGroup : RootA → Bool
  | .da | .dha | .measure | .mayate | .stha | .ga | .drink | .leave | .sa => true
  | _ => false

inductive ContextA where
  | yat | yak | lingKit | lingPlain | lyap | trc | atus
  deriving DecidableEq

/-- Effective right-hand material at the boundary, including the yās
or sīy onset in the two liṅ cells. -/
def ContextA.ending : ContextA → Ending
  | .yat => ⟨['y','a'], .plain, true, false⟩
  | .yak | .lyap => ⟨['y','a'], .kit, true, false⟩
  | .lingKit => ⟨['y','A','s'], .kit, true, false⟩
  | .lingPlain => ⟨['s','I','y'], .plain, true, false⟩
  | .trc => ⟨['t','f'], .plain, true, false⟩
  | .atus => ⟨['a','t','u','s'], .kit, true, false⟩

/-- In a segmented input every nonvocalic onset in this inventory is a
consonant. The empty list has no onset. -/
def startsConsonant : Segs → Bool
  | [] => false
  | c :: _ => !vowel c

/-- Competing changes of ā. The lyap exception and its special short i
are resolved before the productive consonant-initial case. The remaining
vowel-initial case shares the loss algorithm with the perfect below. -/
def aBases (r : RootA) (e : ContextA) : List Segs :=
  let endg := e.ending
  let replaceA := fun c => r.onset ++ [c]
  if e = .yat then [replaceA 'I']
  else if e = .lyap then
    if r = .mayate then [replaceA 'A', replaceA 'i'] else [replaceA 'A']
  else if endg.ardha && endg.marked && startsConsonant endg.body then
    if e = .lingKit then
      if r.inGroup then [replaceA 'e']
      else if startsCluster r.onset then [replaceA 'A', replaceA 'e']
      else [replaceA 'A']
    else if r.inGroup then [replaceA 'I'] else [replaceA 'A']
  else [beforeVowel r.onset endg]

-- coverage: 6.4.65 | yat_before_guna | Before unmarked yat every selected ā-final stem takes intermediate ī, irrespective of membership in the 6.4.66 group.
theorem yat_before_guna (r : RootA) :
    aBases r .yat = [r.onset ++ ['I']] ∧ (ContextA.ending .yat).marked = false :=
  ⟨rfl, rfl⟩

-- coverage: 6.4.66 | yak_contrasts | Before yak, distinguish pā drink from guard and hā abandon from go while contrasting marked atus and unmarked tṛc.
theorem yak_contrasts :
    aBases .drink .yak = ["pI".toList] ∧ aBases .guard .yak = ["pA".toList] ∧
    aBases .leave .yak = ["hI".toList] ∧ aBases .go .yak = ["hA".toList] ∧
    aBases .da .yak = [['d','I']] ∧ aBases .da .atus = [['d']] ∧
    aBases .da .trc = [['d','A']] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem yak_group (r : RootA) :
    aBases r .yak = [r.onset ++ [if r.inGroup then 'I' else 'A']] := by
  cases r <;> rfl

-- coverage: 6.4.67 | ling_override | For the selected group the kit liṅ cell replaces the ordinary consonant-triggered ī with e, with no e in the unmarked cell.
theorem ling_override (r : RootA) (hg : r.inGroup = true) :
    aBases r .lingKit = [r.onset ++ ['e']] ∧
    aBases r .lingPlain = [r.onset ++ ['A']] ∧
    aBases r .yak = [r.onset ++ ['I']] := by
  cases r <;> first | exact ⟨rfl, rfl, rfl⟩ | contradiction

-- coverage: 6.4.68 | ling_variation_iff | In the chosen lexicon both ā and e before kit liṅ occur exactly for cluster-initial bases outside the group.
theorem ling_variation_iff (r : RootA) :
    aBases r .lingKit = [r.onset ++ ['A'], r.onset ++ ['e']] ↔
      r.inGroup = false ∧ startsCluster r.onset = true := by
  cases r <;> decide

theorem ling_cluster_controls :
    aBases .gla .lingKit = ["glA".toList, "gle".toList] ∧
    aBases .mla .lingKit = ["mlA".toList, "mle".toList] ∧
    aBases .stha .lingKit = ["sTe".toList] ∧
    aBases .ya .lingKit = ["yA".toList] ∧
    aBases .gla .lingPlain = ["glA".toList] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 6.4.69 | lyap_blocks_long_i | In all sample roots lyap excludes long ī even though its segmental onset and marker match yak.
theorem lyap_blocks_long_i (r : RootA) :
    ContextA.ending .lyap = ContextA.ending .yak ∧
    r.onset ++ ['I'] ∉ aBases r .lyap ∧ r.onset ++ ['A'] ∈ aBases r .lyap := by
  refine ⟨rfl, ?_⟩
  cases r <;> decide

-- coverage: 6.4.70 | mayate_short_i | Before lyap only mayate in this sample permits short i in addition to ā, excluding the homophonous mā of measurement.
theorem mayate_short_i (r : RootA) :
    r.onset ++ ['i'] ∈ aBases r .lyap ↔ r = .mayate := by
  cases r <;> decide

theorem mayate_pair :
    aBases .mayate .lyap = ["mA".toList, "mi".toList] ∧
    aBases .measure .lyap = ["mA".toList] := ⟨rfl, rfl⟩

/-!
### 6.4.71–75

The input is the unaugmented body, including the remaining verbal material,
without a preverb or the particle māṅ. Accent is represented by the position
of the inserted udātta segment, counted from zero. The output precedes
vowel coalescence. The māṅ relation and the lakāra are already determined.

For the Vedic register the algorithm reconstructs three specified occurrences
from the Kāśikā. It defaults elsewhere to the ordinary rule, with no claim to
exhaust Vedic variation. In particular, bahulam is not free variation on
every verb. In these exemplars we normalize the rest of the verb to its
isolated spelling and insert only the missing initial augment.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.73.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.74.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.75.htm
* https://sanskritvidya.com/panini/6/4/75
-/

inductive Register where
  | ordinary | vedic
  deriving DecidableEq

inductive Lakara where
  | lun | lan | lrn | lat | lit
  deriving DecidableEq

def Lakara.takesAugment : Lakara → Bool
  | .lun | .lan | .lrn => true
  | .lat | .lit => false

def augment (reg : Register) (mang : Bool) (l : Lakara)
    (head : Char) (tail : Segs) : Segs × Option Nat :=
  let body := head :: tail
  let vedicAorist := decide (reg = .vedic ∧ l = .lun)
  let omitted := vedicAorist && (body == "janizWAH".toList)
  let restored := vedicAorist && (body == "vApsuH".toList)
  let exceptionalLong := decide (reg = .vedic ∧ l = .lan) && (body == "yunak".toList)
  let insert := l.takesAugment && (if mang then restored else !omitted)
  if insert then
    let a := if vowel head || exceptionalLong then 'A' else 'a'
    (a :: body, some 0)
  else (body, none)

-- coverage: 6.4.71 | short_augment | Ordinary luṅ, laṅ and lṛṅ without māṅ receive initially accented a on every supplied consonant-initial body.
theorem short_augment (l : Lakara) (head : Char) (tail : Segs)
    (hl : l = .lun ∨ l = .lan ∨ l = .lrn) (hc : vowel head = false) :
    augment .ordinary false l head tail = ('a' :: head :: tail, some 0) := by
  rcases hl with rfl | rfl | rfl <;> simp [augment, Lakara.takesAugment, hc]

-- coverage: 6.4.72 | long_augment | Vowel-initial bodies take accented ā in place of a in the same three ordinary cells, before coalescence.
theorem long_augment (l : Lakara) (head : Char) (tail : Segs)
    (hl : l = .lun ∨ l = .lan ∨ l = .lrn) (hv : vowel head = true) :
    augment .ordinary false l head tail = ('A' :: head :: tail, some 0) := by
  rcases hl with rfl | rfl | rfl <;> simp [augment, Lakara.takesAugment, hv]

-- coverage: 6.4.73 | vedic_yunak | In the cited Vedic laṅ of yuj, long ā is admitted before consonantal y in contrast to the ordinary short augment.
theorem vedic_yunak :
    augment .vedic false .lan 'y' "unak".toList = ("Ayunak".toList, some 0) ∧
    augment .ordinary false .lan 'y' "unak".toList = ("ayunak".toList, some 0) :=
  ⟨rfl, rfl⟩

-- coverage: 6.4.74 | mang_blocks | With ordinary māṅ both augment lengths are blocked and the entire input survives with no new accent.
theorem mang_blocks (l : Lakara) (head : Char) (tail : Segs) :
    augment .ordinary true l head tail = (head :: tail, none) := by
  simp [augment]

-- coverage: 6.4.75 | vedic_aorists | Reconstruct the Kāśikā's unaugmented janiṣṭhāḥ without māṅ and augmented avāpsuḥ with māṅ, comparing ordinary treatment.
theorem vedic_aorists :
    augment .vedic false .lun 'j' "anizWAH".toList = ("janizWAH".toList, none) ∧
    augment .ordinary false .lun 'j' "anizWAH".toList = ("ajanizWAH".toList, some 0) ∧
    augment .vedic true .lun 'v' "ApsuH".toList = ("avApsuH".toList, some 0) ∧
    augment .ordinary true .lun 'v' "ApsuH".toList = ("vApsuH".toList, none) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The two control lakāras remain outside the whole augment system,
even when the same segments appear in a Vedic exceptional example. -/
theorem unaffected_tenses (reg : Register) (mang : Bool) (head : Char) (tail : Segs) :
    augment reg mang .lat head tail = (head :: tail, none) ∧
    augment reg mang .lit head tail = (head :: tail, none) := ⟨rfl, rfl⟩

/-- Erasing only the inserted segment according to the accent position
always recovers the exact input, including in the Vedic cells. -/
theorem augment_preserves_body (reg : Register) (mang : Bool) (l : Lakara)
    (head : Char) (tail : Segs) :
    let out := augment reg mang l head tail
    (if out.2.isSome then out.1.tail else out.1) = head :: tail := by
  simp only [augment]
  split <;> split <;> rfl

/-!
### 6.4.76 with 6.4.64

The original ire, even where replaced by re, supplies the vowel onset
tested in 6.4.64. This implements just the asiddhavat dependence described
by the Kāśikā and Nyāsa, with dadhā and cakr as the only perfect stems.
The new ire from iṭ + re in the discussion of seṭ roots is outside scope.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.76.htm
-/

inductive PerfectStem where
  | dadha | cakr
  deriving DecidableEq

def ire : Ending := ⟨"ire".toList, .kit, true, false⟩

def perfectIre (reg : Register) (pre : Segs) (stem : PerfectStem) : Segs :=
  let left := match stem with
    | .dadha => beforeVowel "daD".toList ire
    | .cakr => "cakr".toList
  let right := if reg = .vedic ∧ stem = .dadha then ire.body.tail else ire.body
  pre ++ (left ++ right)

-- coverage: 6.4.76 | dadhre_and_cakrire | In the Vedic dadhre example, ire becomes re while still triggering ā-loss, unlike the retention example cakrire.
theorem dadhre_and_cakrire (pre : Segs) :
    perfectIre .vedic pre .dadha = pre ++ "daDre".toList ∧
    perfectIre .ordinary pre .dadha = pre ++ "daDire".toList ∧
    perfectIre .vedic pre .cakr = pre ++ "cakrire".toList :=
  ⟨rfl, rfl, rfl⟩

/-- Feeding the new surface onset back into 6.4.64 would strand the ā. -/
theorem visible_re_would_fail :
    let surface := { ire with body := ire.body.tail }
    beforeVowel "daD".toList surface ++ surface.body = "daDAre".toList ∧
    beforeVowel "daD".toList surface ++ surface.body ≠ perfectIre .vedic [] .dadha :=
  by decide

/-!
### 6.4.77–79

Onset and final are exposed separately. The origin of the left member is
known, and the two nominal exceptions are found from actual segments.
An abhyāsa is tested against the following vowel, not necessarily an affix.
Only homogeneity of i/ī and u/ū is relevant here.

This stage calculates the local iyaṅ/uvaṅ replacement. It excludes later
overrides such as 6.4.80 for am and śas and subsequent yaṇ rules, as well
as competition from guṇa and vṛddhi. Unchanged junctions may still be
modified by other rules, e.g. savarṇa lengthening.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.78.htm
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.4.79/
* https://sanskritdictionary.com/panini/6-4-80
-/

inductive Origin where
  | root | shnu | reduplicant | nominal
  deriving DecidableEq

def iClass (c : Char) : Bool := c == 'i' || c == 'I'
def uClass (c : Char) : Bool := c == 'u' || c == 'U'

def homogeneousHigh (c d : Char) : Bool :=
  (iClass c && iClass d) || (uClass c && uClass d)

def authorized (o : Origin) (left : Segs) (c d : Char) : Bool :=
  match o with
  | .root => true
  | .shnu => c == 'u'
  | .reduplicant => !homogeneousHigh c d
  | .nominal =>
    (left == "Br".toList && c == 'U') || (left == "str".toList && c == 'I')

/-- Only the final segment can be changed. A long high vowel, too, yields
a short vowel followed by the corresponding glide. -/
def glide (o : Origin) (left : Segs) (c d : Char) (tail : Segs) : Segs :=
  let replacement :=
    if vowel d && authorized o left c d then
      if iClass c then ['i','y'] else if uClass c then ['u','v'] else [c]
    else [c]
  left ++ (replacement ++ (d :: tail))

-- coverage: 6.4.77 | root_glides | In vowel-onset environments, root-final short and long i and u become iy and uv at this stage, also u of śnu and ū of bhrū.
theorem root_glides (left tail : Segs) (d : Char) (hv : vowel d = true) :
    glide .root left 'i' d tail = left ++ ('i' :: 'y' :: d :: tail) ∧
    glide .root left 'I' d tail = left ++ ('i' :: 'y' :: d :: tail) ∧
    glide .root left 'u' d tail = left ++ ('u' :: 'v' :: d :: tail) ∧
    glide .root left 'U' d tail = left ++ ('u' :: 'v' :: d :: tail) ∧
    glide .shnu left 'u' d tail = left ++ ('u' :: 'v' :: d :: tail) ∧
    glide .nominal ['B','r'] 'U' d tail = ['B','r','u','v'] ++ (d :: tail) := by
  simp only [glide, hv]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem consonant_blocks_glide (o : Origin) (left tail : Segs) (c d : Char)
    (hc : vowel d = false) :
    glide o left c d tail = left ++ (c :: d :: tail) := by
  simp [glide, hc]

theorem glide_examples :
    glide .shnu "Apn".toList 'u' 'a' "nti".toList = "Apnuvanti".toList ∧
    glide .root "cikz".toList 'i' 'a' "tuH".toList = "cikziyatuH".toList ∧
    glide .nominal "Br".toList 'U' 'O' [] = "BruvO".toList ∧
    glide .nominal "vaD".toList 'U' 'E' [] = "vaDUE".toList ∧
    glide .root "cak".toList 'r' 'a' "tuH".toList = "cakratuH".toList :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 6.4.78 | reduplicant_vowels | A short i or u of the reduplicant gets its matching glide before a dissimilar vowel only, ignoring length for similarity.
theorem reduplicant_vowels (left tail : Segs) (d : Char) (hv : vowel d = true) :
    glide .reduplicant left 'i' d tail =
      left ++ (if iClass d then 'i' :: d :: tail else 'i' :: 'y' :: d :: tail) ∧
    glide .reduplicant left 'u' d tail =
      left ++ (if uClass d then 'u' :: d :: tail else 'u' :: 'v' :: d :: tail) := by
  have hi : homogeneousHigh 'i' d = iClass d := by
    change (true && iClass d || false && uClass d) = iClass d
    simp
  have hu : homogeneousHigh 'u' d = uClass d := by
    change (false && iClass d || true && uClass d) = uClass d
    simp
  simp only [glide, authorized, hv, hi, hu]
  cases iClass d <;> cases uClass d <;> exact ⟨rfl, rfl⟩

theorem abhyasa_contrasts :
    glide .reduplicant [] 'i' 'e' "za".toList = "iyeza".toList ∧
    glide .reduplicant [] 'u' 'o' "za".toList = "uvoza".toList ∧
    glide .reduplicant [] 'i' 'I' [] = ['i','I'] ∧
    glide .reduplicant [] 'u' 'u' [] = ['u','u'] :=
  ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 6.4.79 | stri_nominal | At the local replacement stage strī gives striy before a vowel, including the nominative dual and plural contrasts with a consonant onset.
theorem stri_nominal (d : Char) (tail : Segs) (hv : vowel d = true) :
    glide .nominal "str".toList 'I' d tail = "striy".toList ++ (d :: tail) ∧
    glide .nominal "str".toList 'I' 'O' [] = "striyO".toList ∧
    glide .nominal "str".toList 'I' 'a' ['H'] = "striyaH".toList ∧
    glide .nominal "str".toList 'I' 'B' "yAm".toList = "strIByAm".toList := by
  simp only [glide, hv]
  exact ⟨rfl, rfl, rfl, rfl⟩

end Panini.Batch.B154
