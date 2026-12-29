import Panini.Batch.B011
import Panini.Batch.B033
import Panini.Batch.B034
import Panini.Batch.B061
import Panini.Batch.B126
import Panini.Batch.B156
import Panini.Batch.B164
import Panini.Batch.B172
import Panini.Batch.B175
import Panini.Batch.B180
import Panini.Batch.B192
import Panini.Batch.B200
import Panini.Grammar.Perfect
import Panini.Grammar.Phonemes

/-!
# Where the liṭ ending goes

Third singular, non-mantra perfect, plus the third plural imperative
of vid 'know' and the six exceptional Vedic ām expressions of B034.
Keep the simple perfect distinct from each syntactic auxiliary choice,
and each of those distinct from the alternative *spellings* across
a pada boundary. No accent or further optional gemination is inferred.

The lexical input fixes the appropriate sense and pada. In particular
ās means 'sit', distinct from auxiliary as. For bhṛ, pac and the
causative, take a parasmaipada reading. The first member and auxiliary
are joined in continuous speech. SLP1 is used within stem operations,
IAST for the long ā of ām, auxiliary realization and the returned words.

Kāśikā on 3.1.32–42, especially the exclusion of guṇa before ām on vid
and the special copy required on the ām branch of 39.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.32.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.33.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.34.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.35.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.36.htm
https://brijs.github.io/ashtadhyayi-explorer/sutra/3.1.37/
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.38.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.39.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.40.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.41.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.42.htm

For bhī take bibhayām with short a before y, following the Laghu
Siddhāntakaumudī presentation here. The digitized Kāśikā page above
prints a long vowel in that example.
https://samskritsamhita.org/book/laghu-siddhanta-kaumudi/node/cd6171eb2d4e308132cd74155
-/

namespace Panini.Derivation.PerfectChoices

open Batch Grammar
open B011 (Auxiliary Pada)
open B033 (Stem root)

inductive Verb where
  | kas | ih | day | seat | us | vid | jagr | bhi | hri | bhr | hu | pac | causePac
  deriving DecidableEq, Repr

def Verb.key : Verb → String
  | .kas => "kAs" | .ih => "Ih" | .day => "day" | .seat => "As"
  | .us => "uz" | .vid => "vid" | .jagr => "jAgf"
  | .bhi => "BI" | .hri => "hrI" | .bhr => "Bf" | .hu => "hu"
  | .pac | .causePac => "pac"

def Verb.stem (v : Verb) : Stem :=
  if v = .causePac then B033.extended (.verb v.key) .Ric else root v.key

def Verb.pada : Verb → Pada
  | .kas | .ih | .day | .seat => .atmane
  | _ => .parasmai

def Verb.hasSimple (v : Verb) : Bool :=
  [Verb.us, .vid, .jagr, .bhi, .hri, .bhr, .hu, .pac].contains v

def Verb.copy : Verb → Option String
  | .bhi | .bhr => some "bi"
  | .hri => some "ji" | .hu => some "ju"
  | _ => none

/-- The tense stays on the simple verb or on the auxiliary, never
twice. Record the reduplicant separately from the main stem. -/
inductive Plan where
  | simple
  | periphrastic (copy : Option String) (aux : Auxiliary)
  deriving DecidableEq, Repr

def auxKey : Auxiliary → String
  | .kr => "kf" | .bhu => "BU" | .asRoot => "as"

def encode (x : Stem) (l : B033.Lakara) : Plan → B033.Form
  | .simple => B033.simple x l
  | .periphrastic c z => c.toList.map B033.Token.copy ++ B033.compound x (auxKey z) l

def parseAux (s : String) : Option Auxiliary :=
  match s with
  | "kf" => some .kr | "BU" => some .bhu | "as" => some .asRoot
  | _ => none

def parse (x : Stem) (l : B033.Lakara) : B033.Form → Option Plan
  | [.stem y, .tense t] => if x = y ∧ l = t then some .simple else none
  | [.stem (.add y .Am), .stem (.bare (.verb z)), .tense t] =>
    if x = y ∧ l = t then (parseAux z).map (.periphrastic none) else none
  | [.copy c, .stem (.add y .Am), .stem (.bare (.verb z)), .tense t] =>
    if x = y ∧ l = t then (parseAux z).map (.periphrastic (some c)) else none
  | _ => none

theorem parse_encode (x : Stem) (l : B033.Lakara) (p : Plan) :
    parse x l (encode x l p) = some p := by
  cases p with
  | simple => simp [encode, B033.simple, parse]
  | periphrastic c z =>
    cases c <;> cases z <;>
      simp [encode, B033.compound, B033.simple, root, parse, parseAux, auxKey]

def plans (x : Stem) (l : B033.Lakara) (mantra : Bool) :=
  (B033.constructions x l mantra).filterMap (parse x l)

def series (c : Option String) : List Plan :=
  [.periphrastic c .kr, .periphrastic c .bhu, .periphrastic c .asRoot]

private theorem encoded_series (x : Stem) (c : Option String) :
    (series c).map (encode x .liT) = B033.amSeries x c := by rfl

-- coverage: 3.1.35 | perfect_plans | Kās and the causative of pac require the ām series in the selected non-mantra perfect.
-- coverage: 3.1.36 | perfect_plans | Īh begins with a heavy ic and goes directly to the ām series.
-- coverage: 3.1.37 | perfect_plans | Day and ās require ām independently of the initial ic test.
-- coverage: 3.1.38 | perfect_plans | Uṣ, vid 'know' and jāgṛ each have the simple and all three periphrastic plans.
-- coverage: 3.1.39 | perfect_plans | The four roots take a special ślu-like copy token on the periphrastic branch, leaving the simple branch available.
-- coverage: 3.1.40 | perfect_plans | Exactly three auxiliaries follow ām, with or without an overt special copy.
theorem perfect_plans (v : Verb) (m : Bool) :
    plans v.stem .liT m =
      if m then [] else
        (if v.hasSimple then [.simple] else []) ++
        (if v = .pac then [] else series v.copy) := by
  cases m <;> cases v <;> decide

/-- All complete original token lists, including their single tense
position, are recovered in order. -/
theorem lossless (v : Verb) (m : Bool) :
    (plans v.stem .liT m).map (encode v.stem .liT) =
      B033.constructions v.stem .liT m := by
  rw [perfect_plans]
  cases m <;> cases v <;> rfl

/-- Feed an actual derived base to the three different continuations.
This is an intermediate structural dispatch. Leṭ alternatives are
candidates, without any attestation claim for this stem. -/
def sanadi (b : B033.Base) (s : B033.Meaning) :=
  B033.derive b s .ardhadhatuka

-- coverage: 3.1.32 | derived_dispatch | Every selected sanādi is a dhātu, including one on a nominal base, and requires ām in the modeled perfect.
-- coverage: 3.1.33 | derived_dispatch | On the very same derived stem the two lṛ settings select sya, luṭ selects tāsi, and liṭ selects neither.
-- coverage: 3.1.34 | derived_dispatch | Leṭ admits a structural sip candidate and a candidate without it. Neither can be a perfect plan.
theorem derived_dispatch (b : B033.Base) (s : B033.Meaning) (e : B033.Extension)
    (h : B033.select b s = some e) :
    let x := B033.extended b e
    x ∈ sanadi b s ∧ B033.isDhatu x = true ∧
    B033.future x .lfT = some (.add x .sya) ∧
    B033.future x .lfN = some (.add x .sya) ∧
    B033.future x .luT = some (.add x .tAsi) ∧
    B033.future x .liT = none ∧
    B033.sipCandidates x .leT = [.add x .sip, x] ∧
    B033.sipCandidates x .liT = [] ∧
    plans x .leT false = [] ∧ plans x .liT false = series none := by
  dsimp only
  refine ⟨(B033.selected_is_dhatu b s _ e h).1, rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [plans, B033.extended, (B033.derived_perfect _ _).2.1, ← encoded_series]
  simp [List.filterMap_map, Function.comp_def, parse_encode]

/-! ### Final m and the next pada

Only the initial phones present in this sample are accepted here. On
these phones the neighbouring material outside the immediate boundary
never affects B192.nasals. See the Kāśikā on
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
-/

def onset : List Char → Option (B192.Phone × Sound)
  | 'c' :: _ => some (.stop .palatal .tenuis, .c)
  | 'b' :: 'h' :: _ => some (.stop .labial .voicedAsp, .bh)
  | 'b' :: _ => some (.stop .labial .voiced, .b)
  | 'k' :: _ => some (.stop .velar .tenuis, .k)
  | 'a' :: _ => some (.vowel .a, .a)
  | 'ā' :: _ => some (.vowel .aa, .a)
  | _ => none

def nasalLetter : B200.Segment → Option String
  | .anusvara => some "ṃ" | .bare .m => some "m"
  | .bare .«ñ» => some "ñ" | .bare .«ṅ» => some "ṅ"
  | _ => none

def junction (aux : String) : List String :=
  (onset aux.data).toList.flatMap fun p =>
    (B192.nasals B192.ordinary [] .labial p.1 []).flatMap fun m =>
      match m with
      | .anusvara => (B200.parasavarna .anusvara p.2 true).filterMap nasalLetter
      | .nasal .labial => ["m"]
      | _ => []

def join (part aux : String) : List String :=
  match part.data.reverse with
  | 'm' :: 'ā' :: pre =>
    (junction aux).map fun m => String.mk pre.reverse ++ "ā" ++ m ++ aux
  | _ => []

theorem join_am (s a : String) : join (s ++ "ām") a =
    (junction a).map (fun m => s ++ "ā" ++ m ++ a) := by
  simp only [join, String.data_append, List.reverse_append]
  change (junction a).map (fun m => String.mk s.data.reverse.reverse ++ "ā" ++ m ++ a) = _
  rw [List.reverse_reverse]

-- coverage: 8.3.23 | contacts | Before the sampled stops final m passes through anusvāra. Before a and ā it stays m.
-- coverage: 8.4.59 | contacts | Optional homorganic nasal at a pada boundary before c, b or k.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | contacts | Apply parasavarṇa only to the actual anusvāra output and read the onset from the auxiliary.
theorem contacts (s : String) :
    join (s ++ "ām") "cakāra" = [s ++ "āṃcakāra", s ++ "āñcakāra"] ∧
    join (s ++ "ām") "babhūva" = [s ++ "āṃbabhūva", s ++ "āmbabhūva"] ∧
    join (s ++ "ām") "āsa" = [s ++ "āmāsa"] ∧
    join (s ++ "ām") "kurvantu" = [s ++ "āṃkurvantu", s ++ "āṅkurvantu"] ∧
    join (s ++ "ām") "akran" = [s ++ "āmakran"] := by
  simp only [join_am]
  change [s ++ "ā" ++ "ṃ" ++ "cakāra", s ++ "ā" ++ "ñ" ++ "cakāra"] = _ ∧
    [s ++ "ā" ++ "ṃ" ++ "babhūva", s ++ "ā" ++ "m" ++ "babhūva"] = _ ∧
    [s ++ "ā" ++ "m" ++ "āsa"] = _ ∧
    [s ++ "ā" ++ "ṃ" ++ "kurvantu", s ++ "ā" ++ "ṅ" ++ "kurvantu"] = _ ∧
    [s ++ "ā" ++ "m" ++ "akran"] = _
  simp only [String.append_assoc]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### Auxiliary voice and inflection

For kṛ the strong input before ṇal is cakar and the weak input before e
is cakṛ. For as supply the strong ās. Bhū uses the existing perfect
derivation end to end.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.63.htm
-/

def auxiliaryPada (d : Pada) (z : Auxiliary) : Pada :=
  if z = .kr then d else .parasmai

theorem pada_agreement (r : B011.Root) (f : B011.Frame) (z : Auxiliary) :
    B011.choose r f (.am z) = auxiliaryPada (B011.choose r f (.finite .lit)) z := by
  have h := B011.am_auxiliary_iff r f z
  cases h₀ : B011.choose r f (.am z) <;>
    cases h₁ : B011.choose r f (.finite .lit) <;>
    cases z <;> simp [auxiliaryPada, h₀, h₁] at *

/-- Restricted to the four inputs ṛ, u, e, o whose outputs are all short
representatives or consonants in B126. -/
def before (x : Sound) : List Char :=
  (B126.beforeVowel (.p x)).map fun p => B175.code p.radical

def third (chars : List Char) : List String :=
  (B164.nalForms .third chars).filterMap fun w => Phonemes.slpToIAST? (String.mk w)

def auxiliary (d : Pada) (z : Auxiliary) : List String :=
  match z, auxiliaryPada d z with
  | .kr, .atmane => ["cak" ++ String.mk (before .«ṛ») ++ (B061.middle .lit .praSg).text]
  | .kr, .parasmai => third "cakar".data
  | .bhu, _ => Perfect.forms .bhu .sg
  | .asRoot, _ => ["ās" ++ (B061.perfectActive .praSg).text]

def auxWord (d : Pada) : Auxiliary → String
  | .kr => if d = .atmane then "cakre" else "cakāra"
  | .bhu => "babhūva"
  | .asRoot => "āsa"

-- coverage: 1.3.63 | auxiliary_outputs | Only kṛ reflects the base pada. The three auxiliary outcomes follow the full chooser in B011 given the liṭ pada of the base.
-- connects: Panini.Batch.B011 | Panini.Batch.B061 | auxiliary_outputs | Resolve voice transfer to finite auxiliary forms, including middle cakre and active āsa.
-- connects: Panini.Batch.B011 | Panini.Grammar.Perfect | auxiliary_outputs | Bhū remains actively inflected in both pada settings.
theorem auxiliary_outputs (d : Pada) (z : Auxiliary) :
    auxiliary d z = [auxWord d z] ∧
    ∀ r f, B011.choose r f (.finite .lit) = d →
      B011.choose r f (.am z) = auxiliaryPada d z := by
  constructor
  · cases d <;> cases z <;> decide +kernel
  · intro r f hd
    rw [pada_agreement, hd]


/-! ### Stem choices

Inputs to the simple branch include the supplied reduced copy (uv
already in its prevocalic shape). For the strong perfect we compute
the resulting grade via guṇa, e/o expansion and penultimate-a
lengthening. This factors the output function on these stems, without
claiming this order of intermediate rules for final ik before ṇal.
The ām branch keeps short a before y and v. Only the derived stem
pac + ṇic is spelled here. Other stem structures fail closed.
-/

def core : Stem → Option String
  | .bare (.verb s) => some s
  | .add (.bare (.verb "pac")) (.sanadi .Ric) =>
    some (String.mk (B172.base "pac" .Ric false ++ ['i']))
  | _ => none

def expand (w : List Char) : List Char :=
  match w.reverse with
  | 'e' :: cs => cs.reverse ++ before .e
  | 'o' :: cs => cs.reverse ++ before .o
  | _ => w

def grade (s : String) (am : Bool) : List Char :=
  if am && s == "vid" then s.data
  else
    let aff : B175.Affix :=
      if am then { kind := .ardha, first := 'A', rest := ['m'] }
      else { kind := .ardha, first := 'a', tag := .nal }
    expand (B175.regular s.data .simple aff)

def firstMember (x : Stem) (c : Option String) : Option String := do
  let b ← core x
  let spelling ← Phonemes.slpToIAST? (c.getD "" ++ String.mk (grade b true))
  return spelling ++ "ām"

def reduplicant : Verb → Option String
  | .us => some "uv" | .vid => some "vi" | .jagr => some "ja"
  | .bhi => some "bi" | .hri => some "ji" | .hu => some "ju"
  | .bhr => some (B180.shluStage .ordinary (.lit false) .bhr).text
  | .pac => some "pa"
  | _ => none

def plain (v : Verb) : List String :=
  (reduplicant v).toList.flatMap fun r => third (r.data ++ grade v.key false)

/-- Spelling specifications for the two branches of the perfect. -/
def shortForm : Verb → List String
  | .us => ["uvoṣa"] | .vid => ["viveda"] | .jagr => ["jajāgāra"]
  | .bhi => ["bibhāya"] | .hri => ["jihrāya"] | .bhr => ["babhāra"]
  | .hu => ["juhāva"] | .pac => ["papāca"]
  | _ => []

def firstBase : Verb → String
  | .kas => "kās" | .ih => "īh" | .day => "day" | .seat => "ās"
  | .us => "oṣ" | .vid => "vid" | .jagr => "jāgar"
  | .bhi => "bibhay" | .hri => "jihray" | .bhr => "bibhar"
  | .hu => "juhav" | .causePac => "pācay"
  | .pac => "pac"

-- connects: Panini.Batch.B175 | Panini.Batch.B164 | strong_outputs | Grade the stem and then apply the third-person ṇal operation to the reduplicated result for every admitted simple reading.
theorem strong_outputs (v : Verb) :
    plain v = shortForm v ∧ (shortForm v ≠ [] ↔ v.hasSimple = true) := by
  cases v <;> decide +kernel

-- connects: Panini.Batch.B033 | Panini.Batch.B175 | first_outputs | Spell the selected first members by grade, including the special protection of vid before ām.
-- connects: Panini.Batch.B172 | Panini.Batch.B126 | first_outputs | In the ṇic reading of pac, penultimate lengthening feeds grade and prevocalic expansion.
theorem first_outputs (v : Verb) (h : v ≠ .pac) :
    firstMember v.stem v.copy = some (firstBase v ++ "ām") := by
  cases v <;> first | exact False.elim (h rfl) | decide +kernel

-- connects: Panini.Batch.B033 | Panini.Batch.B180 | two_copies | The actual bhṛ plan contains the special ślu copy. The simple plan instead uses the ordinary perfect copy.
theorem two_copies :
    let bi := (B180.shluStage .ordinary .shlu .bhr).text
    plans Verb.bhr.stem .liT false = .simple :: series (some bi) ∧
    firstMember Verb.bhr.stem (some bi) = some "bibharām" ∧
    reduplicant .bhr = some "ba" ∧ plain .bhr = ["babhāra"] := by
  decide +kernel

def perform (v : Verb) : Plan → List String
  | .simple => plain v
  | .periphrastic c z =>
    (firstMember v.stem c).toList.flatMap fun s => (auxiliary v.pada z).flatMap (join s)

def perfect (v : Verb) (mantra := false) : List String :=
  (plans v.stem .liT mantra).flatMap (perform v)

def group (b : String) (d : Pada) : List String :=
  let k := auxWord d .kr
  [b ++ "āṃ" ++ k, b ++ "āñ" ++ k, b ++ "āṃbabhūva", b ++ "āmbabhūva", b ++ "āmāsa"]


private theorem kr_spell (b : String) (d : Pada) :
    join (b ++ "ām") (auxWord d .kr) =
      [b ++ "āṃ" ++ auxWord d .kr, b ++ "āñ" ++ auxWord d .kr] := by
  have h : junction (auxWord d .kr) = ["ṃ", "ñ"] := by cases d <;> rfl
  rw [join_am, h]
  simp only [List.map_cons, List.map_nil]
  rw [String.append_assoc b "ā" "ṃ", String.append_assoc b "ā" "ñ"]
  rfl

private theorem auxiliary_eq (d : Pada) (z : Auxiliary) :
    auxiliary d z = [auxWord d z] := (auxiliary_outputs d z).1

-- connects: Panini.Batch.B033 | Panini.Batch.B011 | spell_series | The same ām license feeds three auxiliary choices, preserving exactly the appropriate voice of kṛ.
-- connects: Panini.Grammar.Perfect | Panini.Batch.B200 | spell_series | Bhū of the computed active paradigm contributes two surface forms in each series.
theorem spell_series (v : Verb) (h : v ≠ .pac) :
    (series v.copy).flatMap (perform v) = group (firstBase v) v.pada := by
  obtain ⟨_, hb, ha, _⟩ := contacts (firstBase v)
  simp only [series, List.flatMap_cons, List.flatMap_nil, perform,
      first_outputs v h, Option.toList_some, auxiliary_eq, List.append_nil, kr_spell]
  change _ ++ (join (firstBase v ++ "ām") "babhūva" ++
    join (firstBase v ++ "ām") "āsa") = _
  rw [hb, ha]
  rfl

-- connects: Panini.Batch.B033 | Panini.Batch.B164 | all_outputs | The complete non-mantra plan list spells out as the corresponding strong simple form when licensed and five spellings for each licensed ām series.
theorem all_outputs (v : Verb) :
    perfect v = shortForm v ++ (if v = .pac then [] else group (firstBase v) v.pada) := by
  simp only [perfect, perfect_plans, Bool.false_eq_true, if_false, List.flatMap_append]
  congr 1
  · cases hs : v.hasSimple
    · have h := (strong_outputs v).2
      simp [hs] at h
      simp [h]
    · simp [perform, (strong_outputs v).1]
  · split
    · rfl
    · exact spell_series _ (by assumption)

theorem mantra_boundary (v : Verb) : perfect v true = [] := by
  simp [perfect, perfect_plans]

/-- No collapse between plans. The two larger form counts include two
extra results solely from the consonant-initial auxiliaries. -/
theorem branch_counts (v : Verb) :
    let n := (plans v.stem .liT false).length
    (n, (perfect v).length) =
      (if v = .pac then (1, 1) else if v.hasSimple then (4, 6) else (3, 5)) ∧
    (perfect v).Nodup := by
  rw [perfect_plans, all_outputs]
  cases v <;> decide +kernel

-- coverage: 3.1.26 | change_reading | Causative pac selects ṇic and replaces the simple perfect option by all five continuous ām spellings in the active reading.
-- connects: Panini.Batch.B033 | Panini.Batch.B172 | change_reading | From causative selection to the lengthened first member and the five completed perfect forms.
theorem change_reading :
    sanadi (.verb Verb.pac.key) .cause = [Verb.causePac.stem] ∧
    perfect .pac = ["papāca"] ∧ perfect .causePac =
      ["pācayāṃcakāra", "pācayāñcakāra", "pācayāṃbabhūva", "pācayāmbabhūva", "pācayāmāsa"] := by
  rw [all_outputs, all_outputs]
  decide


/-! ### The two other ām environments

For the imperative feed the third plural active ending to the weak
kar + u alternation and then to yaṇ. The supplied ending class is
non-pit sārvadhātuka. Only the vid imperative is requested from B033.
The 3.1.42 branch retains the Vedic restriction and the exact ending
slot of each exceptional pair from B034.
-/

def pluralKr (e : B061.Ending) : List String :=
  match e.text.data with
  | 'a' :: t =>
    (B156.uForms "kar" ⟨'a', String.mk t, .ngit, true⟩).filterMap fun w =>
      match w.data.reverse with
      | 'u' :: xs => some (String.mk (xs.reverse ++ before .u) ++ e.text)
      | _ => none
  | _ => []

def orderPlan (x : Stem) (p : Plan) : List String :=
  (B061.forms .vidKnow .lot .parasmai .praPl).flatMap fun pair =>
    match p with
    | .simple => [pair.1 ++ pair.2.text]
    | .periphrastic none .kr =>
      (firstMember x none).toList.flatMap fun s => (pluralKr pair.2).flatMap (join s)
    | _ => []

def imperative (x : Stem) : List String :=
  (plans x .loT false).flatMap (orderPlan x)

-- coverage: 3.1.41 | imperative_exact | For vid 'know' third plural, imperative ām has only kṛ, alongside the simple option. Other inputs are outside this imperative fragment.
-- connects: Panini.Batch.B033 | Panini.Batch.B061 | imperative_exact | The two loṭ token lists place the plural ending on different words and return three spellings.
-- connects: Panini.Batch.B156 | Panini.Batch.B126 | imperative_exact | Weak kar + u takes the vowel-initial plural ending, with u converted to v in kurvantu.
theorem imperative_exact (x : Stem) :
    imperative x = if x = Verb.vid.stem then
      ["vidantu", "vidāṃkurvantu", "vidāṅkurvantu"] else [] := by
  change imperative x = if x = root "vid" then _ else _
  by_cases h : x = root "vid"
  · subst x
    decide +kernel
  · simp [imperative, plans, B033.constructions, h]

def exceptional (s : B034.Stem) (r : B034.Register) (l : B034.Lakara)
    (e : B034.Ending) : List String :=
  (B034.amPhrase s r l e).toList.flatMap fun pair => join pair.1 pair.2

theorem ordinary_excluded (s : B034.Stem) (l : B034.Lakara) (e : B034.Ending) :
    exceptional s .ordinary l e = [] := by
  rw [exceptional, B034.ordinaryHasNoAm]
  rfl

-- coverage: 3.1.42 | exceptional_outputs | All six Vedic ām expressions in B034 after contact, with exact register, mood and slot restrictions.
-- connects: Panini.Batch.B034 | Panini.Batch.B192 | exceptional_outputs | Only the consonant-initial auxiliary of the benedictive among these Vedic pairs triggers anusvāra.
-- connects: Panini.Batch.B034 | Panini.Batch.B200 | exceptional_outputs | Pāvayām before kriyāt gives both boundary variants. All five luṅ auxiliaries start with vowels.
theorem exceptional_outputs (r : B034.Register) (l : B034.Lakara) (e : B034.Ending) :
    exceptional .vid r l e =
      (if r = .vedic ∧ l = .lung ∧ e = .jhi then ["vidāmakran"] else []) ∧
    exceptional (.ni .pu) r l e =
      (if r = .vedic ∧ l = .ashirling ∧ e = .tip
       then ["pāvayāṃkriyāt", "pāvayāṅkriyāt"] else []) ∧
    [B034.Stem.ni .abhyutsad, .ni .prajan, .ci, .ni .ram].flatMap
      (fun s => exceptional s r l e) =
      (if r = .vedic ∧ l = .lung ∧ e = .tip
       then ["abhyutsādayāmakaḥ", "prajanayāmakaḥ", "cikayāmakaḥ", "ramayāmakaḥ"] else []) := by
  cases r <;> cases l <;> cases e <;> decide +kernel

/-- Compare the same lexical input in three constructions. Only liṭ
admits the entire auxiliary series. -/
inductive VidUse where
  | perfectSg | imperativePl | vedicAmAoristPl
  deriving DecidableEq, Repr

def vidForms : VidUse → List String
  | .perfectSg => perfect .vid
  | .imperativePl => imperative Verb.vid.stem
  | .vedicAmAoristPl => exceptional .vid .vedic .lung .jhi

def readVid (w : String) : List VidUse :=
  [VidUse.perfectSg, .imperativePl, .vedicAmAoristPl].filter fun t => (vidForms t).contains w

-- connects: Panini.Batch.B033 | Panini.Batch.B034 | vid_inventory | Readings of vid across liṭ, loṭ and the exceptional Vedic luṅ pair, with both possible nasals only before consonants.
theorem vid_inventory :
    vidForms .perfectSg =
      ["viveda", "vidāṃcakāra", "vidāñcakāra", "vidāṃbabhūva", "vidāmbabhūva", "vidāmāsa"] ∧
    vidForms .imperativePl = ["vidantu", "vidāṃkurvantu", "vidāṅkurvantu"] ∧
    vidForms .vedicAmAoristPl = ["vidāmakran"] := by
  simp only [vidForms, all_outputs, imperative_exact, (exceptional_outputs _ _ _).1]
  decide

-- connects: Panini.Batch.B033 | Panini.Batch.B034 | vid_recovery | Each accepted spelling uniquely identifies one of the three sampled vid contexts, with no false matches outside that union.
theorem vid_recovery (w : String) (t : VidUse) :
    (t ∈ readVid w ↔ w ∈ vidForms t) ∧ (w ∈ vidForms t → readVid w = [t]) := by
  constructor
  · cases t <;> simp [readVid]
  · rcases vid_inventory with ⟨hp, hi, hv⟩
    cases t <;> simp only [readVid, hp, hi, hv, List.mem_cons, List.not_mem_nil, or_false]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
    · rintro (rfl | rfl | rfl) <;> decide
    · rintro rfl
      decide

theorem vid_rejections :
    readVid "vedāñcakāra" = [] ∧ readVid "vidāṃakran" = [] ∧
    readVid "vidāñcakre" = [] ∧ readVid "vidāṅcakāra" = [] := by
  rcases vid_inventory with ⟨hp, hi, hv⟩
  simp only [readVid, hp, hi, hv]
  decide


/-! ### Inverting the perfect

The inverse need not guess where to divide the continuous spelling.
First identify the lexical reading, then its exact B033 construction.
Uniqueness here concerns only the listed readings, person and number.
-/

def verbs : List Verb :=
  [.kas, .ih, .day, .seat, .us, .vid, .jagr, .bhi, .hri, .bhr, .hu, .pac, .causePac]

def inventory := verbs.flatMap (fun v => perfect v)

set_option maxHeartbeats 1500000 in
theorem inventory_size : inventory.length = 68 ∧ inventory.Nodup := by
  simp only [inventory, verbs, List.flatMap_cons, List.flatMap_nil, all_outputs]
  decide +kernel

def readPerfect (word : String) : Option (Verb × Plan) := do
  let v ← verbs.find? (fun v => (perfect v).contains word)
  let p ← (plans v.stem .liT false).find? (fun p => (perform v p).contains word)
  return (v, p)

private theorem unique_find {α : Type} (f : α → List String) (xs : List α)
    (h : (xs.flatMap f).Nodup) {x : α} (hx : x ∈ xs) {w : String} (hw : w ∈ f x) :
    xs.find? (fun y => (f y).contains w) = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨_, tail, sep⟩ := List.pairwise_append.mp h
    rw [List.find?_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hw]
    · have outside : w ∉ f y := fun hy =>
        sep _ hy _ (List.mem_flatMap.mpr ⟨x, hx, hw⟩) rfl
      rw [show (f y).contains w = false by simp [outside]]
      exact ih tail hx

-- connects: Panini.Batch.B033 | Panini.Batch.B200 | readPerfect_exact | The continuous word uniquely recovers its licensed lexical reading and complete plan, even when parasavarṇa obscures the boundary.
theorem readPerfect_exact (w : String) (v : Verb) (p : Plan) :
    readPerfect w = some (v, p) ↔
    p ∈ plans v.stem .liT false ∧ w ∈ perform v p := by
  constructor
  · unfold readPerfect
    cases hv : verbs.find? (fun x => (perfect x).contains w) with
    | none => simp
    | some u =>
      change ((plans u.stem .liT false).find? (fun q => (perform u q).contains w)).bind
        (fun q => some (u, q)) = some (v, p) → _
      cases hp : (plans u.stem .liT false).find? (fun q => (perform u q).contains w) with
      | none => simp
      | some q =>
        simp
        rintro rfl rfl
        have hb := List.find?_some hp
        exact ⟨List.mem_of_find?_eq_some hp, List.contains_iff_mem.mp hb⟩
  · rintro ⟨hp, hw⟩
    have hv : v ∈ verbs := by cases v <;> decide
    have ha := unique_find (fun x => perfect x) verbs inventory_size.2 hv
      (show w ∈ perfect v from List.mem_flatMap.mpr ⟨p,hp,hw⟩)
    have hb := unique_find (perform v) (plans v.stem .liT false) (branch_counts v).2 hp hw
    rw [readPerfect, ha]
    change ((plans v.stem .liT false).find? (fun q => (perform v q).contains w)).bind
      (fun q => some (v, q)) = _
    rw [hb]
    rfl

/-- A round trip back to the original token stream, including the
position of the tense. The spelling test here does not by itself
guarantee that the token stream is licensed. -/
def readTokens (w : String) : Option (Verb × B033.Form) :=
  (readPerfect w).map fun vp => (vp.1, encode vp.1.stem .liT vp.2)

theorem readTokens_exact (w : String) (v : Verb) (f : B033.Form) :
    readTokens w = some (v, f) ↔
      f ∈ B033.constructions v.stem .liT false ∧
      w ∈ (parse v.stem .liT f).toList.flatMap (perform v) := by
  rw [readTokens, Option.map_eq_some', ← lossless]
  constructor
  · rintro ⟨⟨u, p⟩, hr, he⟩
    change (u, encode u.stem .liT p) = (v, f) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hp, hw⟩ := (readPerfect_exact _ _ _).mp hr
    exact ⟨List.mem_map.mpr ⟨p, hp, rfl⟩, by simpa [parse_encode] using hw⟩
  · rintro ⟨hf, hw⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    refine ⟨(v,p), (readPerfect_exact _ _ _).mpr ⟨hp, ?_⟩, rfl⟩
    simpa [parse_encode] using hw

end Panini.Derivation.PerfectChoices

