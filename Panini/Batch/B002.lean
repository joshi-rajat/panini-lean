import Panini.Table

/-!
# Boundary tests for 1.1.21–40

We test the designations through selected later operations. Each test starts
from an analysed input at the specified derivational stage. The projections
are local, so a blocked operation need not imply an impossible surface form.

Numbering follows rows 21–40 of the pinned sūtrapāṭha
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
The common source for examples and semantic restrictions is the Kāśikā
https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/प्रथमः_पादः
(identified by the sūtra text where the transcription misnumbers headings).
The sections give additional sources and local assumptions.
-/

namespace Panini.Batch.B002

/-!
## A singleton before a case suffix, and the multi-vowel guard on shortening

Nyāsa on 1.1.21 gives the sequence for ābhyām. We start after the loss of
id in idam, when a alone remains. We project 7.3.102 onto bhyām and sya.
For the suffixes throughout this section, IAST strings represent the
already selected sounds. We only inspect the stem-final a.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.102.htm
-/

inductive Sup where
  | bhyam | sya
  deriving DecidableEq, Repr

/-- The switch removes the singleton extension in the control calculation. -/
def beforeSup (extend : Bool) (stem : List Char) (su : Sup) : List Char :=
  if (extend || decide (1 < stem.length)) && stem.getLast? == some 'a' && su == .bhyam
  then stem.dropLast ++ ['ā'] else stem

-- coverage: 1.1.21 | singletonDifference | Exact change caused by extending final a lengthening to singletons before bhyām versus sya.
theorem singletonDifference (stem : List Char) (su : Sup) :
    beforeSup true stem su ≠ beforeSup false stem su ↔ stem = ['a'] ∧ su = .bhyam := by
  match stem with
  | [] => cases su <;> decide
  | [x] =>
      by_cases h : x = 'a'
      · subst x; cases su <;> decide
      · cases su <;> simp [beforeSup, h]
  | _ :: _ :: xs => simp [beforeSup]

def inflect (stem : String) (su : Sup) : String :=
  String.mk (beforeSup true stem.toList su) ++
    (match su with | .bhyam => "bhyām" | .sya => "sya")

theorem bhyamControls :
    inflect "a" .bhyam = "ābhyām" ∧ inflect "vṛkṣa" .bhyam = "vṛkṣābhyām" ∧
    inflect "agni" .bhyam = "agnibhyām" ∧ inflect "vṛkṣa" .sya = "vṛkṣasya" := by
  decide

/-!
1.1.22 and the gha branch of 6.3.43. We compute the obligatory shortening
trigger only. Other triggers and the following option in 6.3.44 are outside
this projection. The caller supplies the bhāṣitapuṃska condition and the
feminine affix. The preceding sounds omit that affix, which contributes one
vowel. Length is immaterial to counting vowels. Ḍatarac and ḍatamac of
5.3.92–93 serve only as controls for affix identity after marker loss.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.43.htm
-/

inductive Affix where
  | tarap | tamap | datara | datama
  deriving DecidableEq, Repr

def exposed : Affix → String
  | .tarap | .datara => "tara"
  | .tamap | .datama => "tama"

def gha (aff : Affix) : Bool := aff == .tarap || aff == .tamap

def shortens (body : List Sound) (ngi common : Bool) (aff : Affix) : Bool :=
  let vowels := body.filter fun x => x ∈ decode .a 4
  gha aff && ngi && common && decide (1 < vowels.length + 1)

-- coverage: 1.1.22 | shorteningCriterion | The gha branch of obligatory shortening needs a vowel in the body in addition to feminine ṅī.
theorem shorteningCriterion (body : List Sound) (ngi common : Bool) (aff : Affix) :
    shortens body ngi common aff = true ↔
      (aff = .tarap ∨ aff = .tamap) ∧ ngi = true ∧ common = true ∧
        ∃ x ∈ body, x ∈ decode .a 4 := by
  simp [shortens, gha, Nat.succ_lt_succ_iff, List.length_pos_iff_exists_mem, and_assoc]

theorem markerLoss :
    ¬ ∃ f : String → Bool, ∀ a, f (exposed a) = gha a := by
  rintro ⟨f, hf⟩
  have yes : f "tara" = true := hf .tarap
  have no : f "tara" = false := hf .datara
  exact Bool.noConfusion (yes.symm.trans no)

theorem shorteningControls :
    shortens [.k, .u, .m, .a, .r] true true .tarap = true ∧
    shortens [.k, .u, .m, .a, .r] true true .tamap = true ∧
    shortens [.d, .a, .t, .t] false true .tarap = false ∧
    shortens [.a, .m, .a, .l, .a, .k] true false .tarap = false ∧
    shortens [] true true .tarap = false := by decide

/-!
## When two different operations remove endings

1.1.23–25, 1.1.37–38. The Kāśikā on 1.1.23 supplies the four
kṛtvasuc examples. We restrict ordinary numerals to five, six, seven
and a hundred. This avoids the separate rules for one to four. The
repetition context is counting repeated actions of the same kind by
the same agent. We test availability of kṛtvasuc, allowing other options.
The ḍati of pati is a kṛt per Nyāsa. Original n and ṣ matter even if
another stage adds or loses a nasal. The head condition follows 7.1.22.

For 1.1.38 we follow the restricted enumeration in the vārttika discussed
by Bālamanoramā, sampling tral, vati of comparison and kṛtvasuc. These have
default singular alone. The control aṇ in aupagava has all three numbers.
This avoids inferring indeclinability from the absence of some numbers
alone. The svarādi list in the Kāśikā itself also covers these three
sampled suffixes. We keep both grounds and the nipāta example ca.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.17.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.25.htm
https://avg-sanskrit.org/sutras/7-1-22.html
https://avg-sanskrit.org/sutras/1-1-37.html
https://avg-sanskrit.org/sutras/1-1-38.html
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.82.htm
-/

/-- Simple keys are disambiguated entries outside the dedicated cases.
Only the listed keys have positive lexical tests in this sample. -/
inductive Base where
  | simple (key : String)
  | bahu (many : Bool)
  | gana (many : Bool)
  | vatup | datiTaddhita | datiKrt
  deriving DecidableEq, Repr

def original : Base → String
  | .simple k => k
  | .bahu _ => "bahu"
  | .gana _ => "gaṇa"
  | .vatup => "tāvat"
  | .datiTaddhita => "kati"
  | .datiKrt => "pati"

def ordinary : List String := ["pañcan", "ṣaṣ", "saptan", "śata"]

def samkhya : Base → Bool
  | .simple k => ordinary.contains k
  | .bahu many | .gana many => many
  | .vatup | .datiTaddhita => true
  | .datiKrt => false

def sat (b : Base) : Bool :=
  let last := (original b).toList.getLast?
  samkhya b && (last == some 'ṣ' || last == some 'n' || b == .datiTaddhita)

inductive Ending where
  | jas | sas | bhis | amGen | su
  deriving DecidableEq, Repr

/-- Only the loss by 7.1.22. A subordinate numeral in priyapañcan
does not cause the loss. -/
def numeralLuk (b : Base) (principal : Bool) (e : Ending) : Bool :=
  principal && sat b && (e == .jas || e == .sas)

-- coverage: 1.1.24 | originalEnding | Characterizes loss of jas or śas by the ordinary numeral's original ending and its status as head.
theorem originalEnding (k : String) (principal : Bool) (e : Ending) :
    numeralLuk (.simple k) principal e = true ↔
    principal = true ∧ k ∈ ordinary ∧
      ((∃ xs, k.toList = xs ++ ['ṣ']) ∨ (∃ xs, k.toList = xs ++ ['n'])) ∧
      (e = .jas ∨ e = .sas) := by
  simp [numeralLuk, sat, original, samkhya, List.getLast?_eq_some_iff, and_assoc]

-- coverage: 1.1.25 | homonymousDati | The taddhita of kati loses two plural endings while the kṛt of pati loses neither.
theorem homonymousDati (e : Ending) :
    (numeralLuk .datiTaddhita true e = true ↔ e = .jas ∨ e = .sas) ∧
      numeralLuk .datiKrt true e = false := by cases e <;> decide

theorem compoundLimit :
    numeralLuk (.simple "pañcan") true .jas = true ∧
    numeralLuk (.simple "pañcan") false .jas = false ∧
    numeralLuk (.simple "ṣaṣ") true .sas = true ∧
    numeralLuk (.simple "ṣaṣ") false .sas = false ∧
    numeralLuk (.simple "śata") true .jas = false := by decide

inductive Word where
  | base (b : Base)
  | vati | tral | an
  | krtvasuc (b : Base)
  deriving DecidableEq, Repr

def repeated (b : Base) (countAction : Bool) : Option Word :=
  if samkhya b && countAction then some (.krtvasuc b) else none

def svaradiOrNipata : Word → Bool
  | .base (.simple k) => ["svar", "prātar", "ca"].contains k
  | .vati | .tral | .krtvasuc _ => true
  | _ => false

/-- The enumerated taddhita test, separate from the svarādi route. -/
def enumerated : Word → Bool
  | .tral | .vati | .krtvasuc _ => true
  | _ => false

def avyaya (w : Word) : Bool := svaradiOrNipata w || enumerated w

-- coverage: 1.1.23 | repeatedAction | Exact domain of kṛtvasuc for the sampled numerals and senses in counting repeated actions.
theorem repeatedAction (b : Base) (act : Bool) :
    repeated b act = some (.krtvasuc b) ↔ act = true ∧
      ((∃ k ∈ ordinary, b = .simple k) ∨ b = .bahu true ∨ b = .gana true ∨
        b = .vatup ∨ b = .datiTaddhita) := by
  cases b <;> simp [repeated, samkhya, and_comm]

-- coverage: 1.1.37 | lexicalRemainder | Within the sample the svarādi and nipāta route adds exactly three keys beyond the enumerated taddhitas.
theorem lexicalRemainder (w : Word) :
    avyaya w = true ∧ enumerated w = false ↔
    ∃ k ∈ ["svar", "prātar", "ca"], w = .base (.simple k) := by
  cases w with
  | base b => cases b <;> simp [avyaya, svaradiOrNipata, enumerated]
  | _ => simp [avyaya, enumerated, svaradiOrNipata]

/-- Apply the two local elisions, 2.4.82 and 7.1.22. The switches allow
independent tests of the two grounds for avyaya. Only the default su is
probed on the derivative. This calculation does not supply case endings. -/
def elide (byList bySuffix : Bool) (w : Word) (e : Ending) : Bool :=
  (byList && svaradiOrNipata w) || (bySuffix && enumerated w) ||
    match w with
    | .base b => numeralLuk b true e
    | _ => false

private theorem noLexicalOverlap (b : Base) (h : samkhya b = true) :
    svaradiOrNipata (.base b) = false := by
  cases b with
  | simple k =>
      simp [samkhya, ordinary] at h
      rcases h with rfl | rfl | rfl | rfl <;> decide
  | _ => rfl

-- coverage: 1.1.38 | derivedContrast | In the vārttika sample kṛtvasuc independently licenses loss of default su while its numeral source has only the restricted plural elision.
theorem derivedContrast {b : Base} {w : Word} {act : Bool} (h : repeated b act = some w)
    (e : Ending) :
    elide false true w .su = true ∧ elide true false w .su = true ∧
    elide false false w .su = false ∧
    (elide true true (.base b) e = true ↔ sat b = true ∧ (e = .jas ∨ e = .sas)) := by
  unfold repeated at h
  split at h
  · rename_i hcount
    have hn := noLexicalOverlap b (Bool.and_eq_true_iff.mp hcount).1
    cases h
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp [elide, hn, enumerated, numeralLuk]
  · contradiction

/-- Neither the zero ending on kati nor the string vat in tāvat
licenses the adverbial analysis. The kṛtvasuc derivative has its own
outer suffix. We never apply the numeral rule through that suffix. -/
theorem differentGrounds :
    numeralLuk .datiTaddhita true .jas = true ∧
    numeralLuk .datiTaddhita true .bhis = false ∧
    avyaya (.base .datiTaddhita) = false ∧
    repeated .datiTaddhita true = some (.krtvasuc .datiTaddhita) ∧
    avyaya (.krtvasuc .datiTaddhita) = true ∧
    avyaya (.base .vatup) = false ∧ avyaya .vati = true ∧
    avyaya .tral = true ∧ avyaya .an = false := by decide

/-!
## Two observable consequences of sarvanāman, and the scope of a ban

The test inventory includes sama as 'all' versus the ordinary adjective
'level' (Kāśikā on 1.1.27). The first group samples prathama, dvitaya
derived with tayap, and nema. Sva is either a possessive modifier or itself
denotes kin or wealth. Thus the mere presence of a son or cattle in the
referent cannot settle 1.1.35. For antara we keep the contrast between a
cloth worn around the body and one thrown over it. There is no purī reading
or extension to -tīya.

We compute the choices of śī versus surviving jas and smai versus ya from
7.1.13–14 and 7.1.17 for masculine a-stems. For the two feminine directional
examples we separately project the endings given in 1.1.28. The diagnostic
for akac selects between akac and ka where one is licensed. Its base is an
already analysed non-avyaya. These are separate queries, with no assumption
that a single derivation takes all three endings.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.13.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.14.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.17.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.33.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.71.htm
-/

inductive Relation where
  | fixedByLimit | ordinary | properName
  deriving DecidableEq, Repr

inductive Reference where
  | sons | cattle
  deriving DecidableEq, Repr

inductive Antara where
  | external | aroundBody | thrownOver | intervening
  deriving DecidableEq, Repr

inductive Lexeme where
  | sama (all : Bool)
  | sarva | visva | katama | prathama | dvitaya | nema
  | purva (sense : Relation)
  | daksina (sense : Relation)
  | uttara (sense : Relation)
  | sva (what : Reference) (modifier : Bool)
  | antara (sense : Antara)
  deriving DecidableEq, Repr

inductive Query where
  | jas | dative | feminineDative | diminutive
  deriving DecidableEq, Repr

/-- The gaṇa test is independent of the operation being requested. -/
def listed : Lexeme → Bool
  | .sama all => all
  | .prathama | .dvitaya => false
  | .purva r | .daksina r | .uttara r => r == .fixedByLimit
  | .sva _ possessive => possessive
  | .antara s => s == .external || s == .aroundBody
  | _ => true

def jasOption : Lexeme → Bool
  | .prathama | .dvitaya | .nema => true
  | .purva r => listed (.purva r)
  | .daksina r => listed (.daksina r)
  | .uttara r => listed (.uttara r)
  | .sva ref poss => listed (.sva ref poss)
  | .antara s => listed (.antara s)
  | _ => false

inductive Choice where
  | regular | pronoun | both
  deriving DecidableEq, Repr

def initial (w : Lexeme) (q : Query) : Choice :=
  if q == .jas && jasOption w then .both
  else if listed w then .pronoun else .regular

/-!
Layers are recorded from the inside out. The attested history used here
is a dvandva of two non-directional bahuvrīhis, as in the Nyāsa on 1.1.29.
A previous ban survives the outer operation. We also test the single layers
from 1.1.28–32. The general theorems describe the algorithm on arbitrary
lists. Linguistic claims are confined to these constructions.

The repetition exemplified by dakṣiṇadakṣiṇasyai has bahuvrīhi-like
behaviour without an actual compound. Only the instrumental relation of
2.1.31, including its expanded paraphrase, is represented by instrumental.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.28.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.29.htm
https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/प्रथमः_पादः
-/

inductive Layer where
  | bahuvrihi | directionalCompound | repetition
  | instrumental (expanded : Bool)
  | dvandva
  deriving DecidableEq, Repr

def step (q : Query) (c : Choice) : Layer → Choice
  | .repetition => c
  | .bahuvrihi | .instrumental _ => .regular
  | .directionalCompound => if c == .regular then .regular else .both
  | .dvandva => if q == .jas && c != .regular then .both else .regular

def through (w : Lexeme) (q : Query) (layers : List Layer) : Choice :=
  layers.foldl (step q) (initial w q)

inductive Output where
  | jas | shiLong | ya | smai | ayai | asyai | ka | akac
  deriving DecidableEq, Repr

def marked : Query → Output
  | .jas => .shiLong
  | .dative => .smai
  | .feminineDative => .asyai
  | .diminutive => .akac

def unmarked : Query → Output
  | .jas => .jas
  | .dative => .ya
  | .feminineDative => .ayai
  | .diminutive => .ka

def outputs (w : Lexeme) (q : Query) (layers : List Layer) : List Output :=
  match through w q layers with
  | .regular => [unmarked q]
  | .pronoun => [marked q]
  | .both => [marked q, unmarked q]

-- coverage: 1.1.27 | samaContrast | Sama in the sense of all licenses smai and śī, while the sense level licenses neither.
theorem samaContrast (all : Bool) :
    outputs (.sama all) .dative [] = [if all then .smai else .ya] ∧
    outputs (.sama all) .jas [] = [if all then .shiLong else .jas] := by
  cases all <;> decide

-- coverage: 1.1.28 | directionalContrast | Optional feminine dative endings in actual directional bahuvrīhis versus obligatory pronominal treatment of repetition.
theorem directionalContrast :
    outputs (.purva .fixedByLimit) .feminineDative [.directionalCompound] = [.asyai, .ayai] ∧
    outputs (.daksina .fixedByLimit) .feminineDative [.repetition] = [.asyai] ∧
    outputs (.visva) .dative [.bahuvrihi] = [.ya] := by decide

private theorem stableBan (q : Query) (after : List Layer) :
    after.foldl (step q) .regular = .regular := by
  induction after with
  | nil => rfl
  | cons l ls ih =>
      have fixed : step q .regular l = .regular := by cases l <;> simp [step]
      rw [List.foldl_cons, fixed, ih]

-- coverage: 1.1.29 | earlierBahuvrihi | An ordinary bahuvrīhi ban survives subsequent layers in this model, including the historical dvandva case.
theorem earlierBahuvrihi (w : Lexeme) (q : Query) (before after : List Layer) :
    outputs w q (before ++ .bahuvrihi :: after) = [unmarked q] := by
  simp [outputs, through, List.foldl_append, step, stableBan]

-- coverage: 1.1.30 | masaPurva | Both māsapūrva and māsena pūrva give dative ya despite the free relative stem taking smai.
theorem masaPurva (expanded : Bool) :
    outputs (.purva .fixedByLimit) .dative [.instrumental expanded] = [.ya] ∧
    outputs (.purva .fixedByLimit) .dative [] = [.smai] := by
  cases expanded <;> decide

-- coverage: 1.1.31 | dvandvaProbe | Dvandva leaves ka as the only diminutive alternative even where jas is a separate pending task.
-- coverage: 1.1.32 | dvandvaProbe | At a dvandva only work on jas can recover śī, and only if the incoming analysis still permits pronominal treatment.
theorem dvandvaProbe (w : Lexeme) (inside : List Layer) :
    outputs w .diminutive (inside ++ [.dvandva]) = [.ka] ∧
    (outputs w .jas (inside ++ [.dvandva]) = [.shiLong, .jas] ↔
      through w .jas inside ≠ .regular) := by
  simp only [outputs, through, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases inside.foldl (step .jas) (initial w .jas) <;> simp [step, unmarked, marked]

/-- Katarakatama versus vastrāntaravasanāntara. A function of gaṇa
membership, last construction and purpose loses the earlier ban. -/
theorem historyCannotBeErased :
    ¬ ∃ f : Bool → Option Layer → Query → List Output,
      ∀ w q layers, f (listed w) layers.getLast? q = outputs w q layers := by
  rintro ⟨f, h⟩
  have flat : f true (some .dvandva) .jas = [.shiLong, .jas] :=
    h .katama .jas [.dvandva]
  have nested : f true (some .dvandva) .jas = [.jas] :=
    h (.antara .external) .jas [.bahuvrihi, .dvandva]
  have bad := flat.symm.trans nested
  contradiction

-- coverage: 1.1.33 | independentTasks | Prathama, dvitaya and nema agree at jas but their ka versus akac choice tracks the independent gaṇa entry.
theorem independentTasks (w : Lexeme) (h : w ∈ [.prathama, .dvitaya, .nema]) :
    outputs w .jas [] = [.shiLong, .jas] ∧
    outputs w .diminutive [] = [if w == .nema then .akac else .ka] := by
  simp at h
  rcases h with rfl | rfl | rfl <;> decide

-- coverage: 1.1.34 | relationalScope | Three relative stems allow both nominative plural choices and obligatory dative smai exactly in the ordered common use.
theorem relationalScope (r : Relation) (w : Lexeme)
    (h : w ∈ [.purva r, .daksina r, .uttara r]) :
    outputs w .jas [] = (if r = .fixedByLimit then [.shiLong, .jas] else [.jas]) ∧
    outputs w .dative [] = [if r = .fixedByLimit then .smai else .ya] := by
  simp at h
  rcases h with rfl | rfl | rfl <;> cases r <;> decide

-- coverage: 1.1.35 | possessiveScope | A possessive modifier of sons or cattle retains the jas option which is lost when sva itself denotes kin or wealth.
theorem possessiveScope (ref : Reference) :
    outputs (.sva ref true) .jas [] = [.shiLong, .jas] ∧
    outputs (.sva ref false) .jas [] = [.jas] ∧
    outputs (.sva ref true) .dative [] = [.smai] ∧
    outputs (.sva ref false) .dative [] = [.ya] := by
  cases ref <;> decide

-- coverage: 1.1.36 | garmentBoundary | Antara licensing of śī excludes the covering cast over the body and the intervening region.
theorem garmentBoundary (s : Antara) :
    .shiLong ∈ outputs (.antara s) .jas [] ↔
      s ≠ .thrownOver ∧ s ≠ .intervening := by
  cases s <;> decide

/-!
## Two designations and the barrier to the genitive

The Kāśikā on 1.1.39 excludes a later e as in cikīrṣave. The sound test
here uses the last sound of the kṛt itself after removal of markers. The
letter mapping ignores vowel length, immaterial for m and eC. The second
test uses the identities of 1.1.40. Vedic affixes presuppose licensed
contexts. No external sandhi or analysis from spelling is attempted.

We ask only whether the particular prohibition at 2.3.69 would block
the genitive of an otherwise eligible agent or object under 2.3.65.
We include the explicit exception for tosun and kasun, and the independent
prohibition for u in cikīrṣu. Tṛc as in apāṃ sraṣṭā is a control, distinct
from tṛn. Other restrictions or subsequent permissions, including special
uses of kta, are outside this test.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.39.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.65.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.69.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.9.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.16.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.17.htm
-/

inductive Krt where
  | kta | ktavatu | ktva | tosun | kasun
  | tumun | se | ase | tavai | u | trc
  deriving DecidableEq, Repr

def originalFinal : Krt → Sound
  | .kta | .ktva => .a
  | .ktavatu => .t
  | .tosun | .kasun => .s
  | .tumun => .m
  | .se | .ase => .e
  | .tavai => .ai
  | .u => .u
  | .trc => .«ṛ»

def mej (sound : Sound) : Bool := sound == .m || (decode .e 4).contains sound

def krtIndeclinable (k : Krt) : Bool :=
  mej (originalFinal k) || [Krt.ktva, .tosun, .kasun].contains k

def nistha (k : Krt) : Bool := k == .kta || k == .ktavatu

def genitiveBan (k : Krt) : Bool :=
  nistha k || k == .u || (krtIndeclinable k && k != .tosun && k != .kasun)

-- coverage: 1.1.26 | nisthaEffect | Among declinable kṛts excluding u, the niṣṭhā clause blocks the genitive exactly for kta and ktavatu.
theorem nisthaEffect (k : Krt) :
    genitiveBan k = true ∧ krtIndeclinable k = false ∧ k ≠ .u ↔
      k = .kta ∨ k = .ktavatu := by
  cases k <;> decide

-- coverage: 1.1.39 | krtSoundEffect | The sampled original m and eC finals trigger the avyaya prohibition and exhaust it apart from ktvā.
theorem krtSoundEffect (k : Krt) :
    krtIndeclinable k = true ∧ genitiveBan k = true ∧ k ≠ .ktva ↔
      originalFinal k ∈ [.m, .e, .o, .ai, .au] := by
  cases k <;> decide

/-- Comparing jīvase with cikīrṣave. A post-inflection final e
alone cannot identify the indeclinable. -/
theorem laterE :
    mej .e = true ∧ krtIndeclinable .ase = true ∧
    krtIndeclinable .u = false ∧
    ¬ ∃ f : Sound → Bool, f .e = krtIndeclinable .ase ∧ f .e = krtIndeclinable .u := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨_, hp, hn⟩
  exact Bool.noConfusion (hp.symm.trans hn)

-- coverage: 1.1.40 | vedicExceptions | Of the three named indeclinables only ktvā gives the genitive ban, with tosun and kasun exempt.
theorem vedicExceptions (k : Krt) :
    (krtIndeclinable k = true ∧ genitiveBan k = false ↔ k = .tosun ∨ k = .kasun) ∧
    (krtIndeclinable k = true ∧ genitiveBan k = true ∧ mej (originalFinal k) = false ↔
      k = .ktva) := by
  cases k <;> decide

/-- All four possible joint observations occur. Neither the designation
nor the presence of this ban is a sufficient test for the other. -/
theorem independentObservations (indecl banned : Bool) :
    ∃ k : Krt, krtIndeclinable k = indecl ∧ genitiveBan k = banned := by
  cases indecl <;> cases banned
  · exact ⟨.trc, by decide⟩
  · exact ⟨.kta, by decide⟩
  · exact ⟨.tosun, by decide⟩
  · exact ⟨.ktva, by decide⟩

end Panini.Batch.B002
