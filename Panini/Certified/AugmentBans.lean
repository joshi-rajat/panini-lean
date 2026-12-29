import Panini.RuleExact

/-!
# iṭ prohibitions and conditioned replacements at the affix boundary

Follow [Kāśikā VII.2](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/) on the numbered prescriptions. A query
about a prohibition is made at a live, unaugmented dhātu–suffix
boundary. It asks which treatment of that boundary this particular
rule prescribes. The output records both the iṭ decision and the
resulting string before ordinary later grades, junctions, marker
effects or inflection. In particular a local ban can be overridden
by another prescription. It does not imply that a positive grant
would otherwise have applied. Optionality gives both the complete
unaugmented and augmented alternatives. Stipulated words are
identified separately where the rule itself supplies more than
an iṭ decision.

The input supplies precomposed unaccented IAST, lexical identities
distinguishing homonyms, the actual grammatical affix with its
marker-free exponent, and independently established grammatical
properties. Root keys name the current lexical entry, including the
relevant sense. A ṇi derivative has a separate key from its source.
Preverbs occur in spoken order. The last member is the adjacent
governor. Supplements to individual rules are separate except where
included explicitly.
-/

namespace Panini.Certified.AugmentBans

inductive Base where
  | lex (id : String)
  | ni (base : String)
  | other (id : String)
  deriving DecidableEq

inductive Affix where
  | krt (id : String)
  | unadi (id : String)
  | lit (id : String)
  | san
  | other (id : String)
  deriving DecidableEq

inductive Accent where
  | high | low | falling | unspecified
  deriving DecidableEq

inductive Feature where
  | action | initialStage | impudence | bulky | strong | master
  | painful | causesPain | impenetrable | declaration | near | study
  | headHair | bodyHair | soma
  | mantha | mind | darkness | attached | indistinct | tone | mildInfusion | intense
  deriving DecidableEq

/-- Upadeśa after removal of it sounds, before ordinary changes
of the root vowel. The peak is the last lexical vowel. Its coda
contains consonants only. Under atideśa one uses the transferred
analysis, e.g. the ṇu analysis of ūrṇu where it applies. -/
inductive Vowel where
  | a | longA | i | longI | u | longU | rv | longR | lv | longL | e | ai | o | au
  deriving DecidableEq

inductive Sound where
  | v (nucleus : Vowel)
  | c (name : String)
  deriving DecidableEq

structure Citation where
  initial : List Sound
  peak : Vowel
  coda : List String
  accent : Accent := .unspecified

/-- Independently computed proposals at another boundary for 7.2.15.
The output strings are measured *before* regular changes of the host.
A preverb qualification, if present, is part of the condition on the
entry. Other lexical and sense qualifications are in the entry key. -/
structure Trace where
  source : Base
  governor : Option String
  host : String
  suffix : String
  proposals : List (List Char)

inductive Nominal where
  | mascNomPlural | mascAccSingular | other
  deriving DecidableEq

inductive Transmission where
  | pinned | kasika
  deriving DecidableEq

structure Input where
  root : Base
  host : String
  affix : Affix
  suffix : String
  preverbs : List String := []
  features : List Feature := []
  citation : Option Citation := none
  markers : List String := []
  kit : Bool := false
  vedic : Bool := false
  sut : Bool := false
  sarva : Bool := false
  traces : List Trace := []
  nominal : Nominal := .other
  negated : Bool := false
  preceding : String := ""
  transmission : Transmission := .pinned

structure Output where
  preverbs : List String
  augmented : Bool
  body : List Char
  deriving DecidableEq

structure Query where
  x : Input
  y : Output

def affixText (x : Input) (insert : Bool) :=
  if insert then 'i' :: x.suffix.toList else x.suffix.toList

def attach (x : Input) (base : String) (insert : Bool) : Output :=
  ⟨x.preverbs, insert, base.toList ++ affixText x insert⟩

def result (x : Input) (insert : Bool) : Output := attach x x.host insert

def run (f : Input → List Output) (q : Query) : Bool := (f q.x).contains q.y

def trial (x : Input) (insert := false) : Query := ⟨x, result x insert⟩

def Spell (q : Query) (it : Bool) (body : List Char) : Prop :=
  q.y.preverbs = q.x.preverbs ∧ q.y.augmented = it ∧ q.y.body = body

def Bare (q : Query) : Prop := Spell q false (q.x.host.toList ++ q.x.suffix.toList)

def Added (q : Query) : Prop := Spell q true (q.x.host.toList ++ 'i' :: q.x.suffix.toList)

def ban (x : Input) (condition : Bool) : List Output :=
  if condition then [result x false] else []

def either (x : Input) (condition : Bool) : List Output :=
  if condition then [false, true].map (result x) else []

theorem run_iff (f : Input → List Output) (q : Query) : run f q = true ↔ q.y ∈ f q.x := by
  simp [run]

theorem conditional (q : Query) (b : Bool) (ys : List Output) :
    q.y ∈ (if b then ys else []) ↔ b = true ∧ q.y ∈ ys := by
  cases b <;> simp

theorem spell_iff (q : Query) (b : Bool) (s : List Char) :
    q.y = ⟨q.x.preverbs, b, s⟩ ↔ Spell q b s := by
  rcases q with ⟨x, ⟨_, _, _⟩⟩
  simp [Spell]

theorem bare_iff (q : Query) : q.y = result q.x false ↔ Bare q := by
  simp [Bare, result, attach, affixText, spell_iff]

theorem added_iff (q : Query) : q.y = result q.x true ↔ Added q := by
  simp [Added, result, attach, affixText, spell_iff]

theorem ban_iff (q : Query) (b : Bool) : q.y ∈ ban q.x b ↔ b = true ∧ Bare q := by
  simp [ban, conditional, bare_iff]

theorem either_iff (q : Query) (b : Bool) :
    q.y ∈ either q.x b ↔ b = true ∧ (Bare q ∨ Added q) := by
  simp [either, conditional, bare_iff, added_iff]

/-! ## Affix, accent and root conditions

A character test suffices for a nonempty onset here. Both members
of an aspirated and unaspirated stop pair belong to the same class
in vaś and in val, so an initial bh and b, for example, agree. -/

def isKrt : Affix → Bool
  | .krt _ | .unadi _ => true
  | _ => false

def Krt (f : Affix) : Prop := ∃ k, f = .krt k ∨ f = .unadi k

theorem isKrt_iff (f : Affix) : isKrt f = true ↔ Krt f := by
  cases f <;> simp [isKrt, Krt]

def onset (chars s : String) : Bool := s.toList.head?.any (chars.toList.contains ·)

def Begins (chars s : String) : Prop :=
  ∃ h t, s.toList = h :: t ∧ h ∈ chars.toList

theorem onset_iff (chars s : String) : onset chars s = true ↔ Begins chars s := by
  cases h : s.data <;> simp [onset, Begins, h]

def vas (x : Input) : List Output := ban x (isKrt x.affix && onset "vrlñmṅṇnjbgḍd" x.suffix)

def Vas (q : Query) : Prop :=
  Krt q.x.affix ∧ Begins "vrlñmṅṇnjbgḍd" q.x.suffix ∧ Bare q

-- coverage: 7.2.8 | exactVas | Forbid iṭ at the onset of any vaś-initial kṛt, including uṇādi.
-- reading: 7.2.8 | exactVas | Kāśikā treats the v, r, m, n examples as illustrations of the entire pratyāhāra | Affix class and marker-free IAST exponent at the live boundary | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactVas : RuleExact "7.2.8" (run vas) Vas := by
  refine ⟨fun q => ?_, ⟨trial {root := .lex "yāc", host := "yāc", affix := .krt "naṅ", suffix := "na"}, by decide⟩,
    ⟨trial {root := .lex "rud", host := "rud", affix := .other "vas", suffix := "vas"},
      by decide⟩⟩
  simp [run_iff, vas, ban_iff, Vas, isKrt_iff, onset_iff, and_assoc]

def series (x : Input) : List Output :=
  let common := ["ti", "tu", "tra", "tha", "si", "su", "sara", "ka", "sa"]
  let applies := match x.affix with
    | .krt _ => common.contains x.suffix
    | .unadi _ => ("ta" :: common).contains x.suffix
    | _ => false
  ban x applies

def Series (q : Query) : Prop :=
  Krt q.x.affix ∧
    (q.x.suffix = "ti" ∨ q.x.suffix = "tu" ∨ q.x.suffix = "tra" ∨
      q.x.suffix = "tha" ∨ q.x.suffix = "si" ∨ q.x.suffix = "su" ∨
      q.x.suffix = "sara" ∨ q.x.suffix = "ka" ∨ q.x.suffix = "sa" ∨
      (q.x.suffix = "ta" ∧ ∃ k, q.x.affix = .unadi k)) ∧ Bare q

def kta (r s : String) : Input :=
  {root := .lex r, host := s, affix := .krt "kta", suffix := "ta", kit := true}

-- coverage: 7.2.9 | exactSeries | Prohibit iṭ for ten kṛt exponents with ta limited to the uṇādi series.
-- reading: 7.2.9 | exactSeries | Kāśikā includes both ktin and ktic in ti, excluding kta from ta. The grah supplement is separate | Technical affix class and full pre-augment exponent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactSeries : RuleExact "7.2.9" (run series) Series := by
  refine ⟨fun q => ?_, ⟨trial {root := .lex "has", host := "has", affix := .unadi "tan", suffix := "ta"},
      by decide⟩,
    ⟨trial (kta "has" "has"), by decide⟩⟩
  cases h : q.x.affix <;>
    simp [run_iff, series, ban_iff, Series, Krt, h, or_assoc, or_left_comm, or_comm]

def consonant : Sound → Bool
  | .c _ => true
  | .v _ => false

def oneVowel (c : Citation) : Bool := c.initial.all consonant

def Single (c : Citation) : Prop := ∀ v, Sound.v v ∉ c.initial

theorem single_iff (c : Citation) : oneVowel c = true ↔ Single c := by
  rw [oneVowel, List.all_eq_true]
  constructor
  · intro h v hv
    exact Bool.false_ne_true (h (.v v) hv)
  · intro h y hy
    cases y with
    | c _ => rfl
    | v peak => exact (h peak hy).elim

def low (x : Input) : List Output :=
  ban x (x.citation.any fun c => oneVowel c && c.accent == .low)

def Low (q : Query) : Prop :=
  (∃ c, q.x.citation = some c ∧ Single c ∧ c.accent = .low) ∧ Bare q

def maker : Input :=
  {root := .lex "kṛñ", host := "kṛ", affix := .krt "tṛc", suffix := "tṛ",
   citation := some ⟨[.c "k"], .rv, [], .low⟩}

-- coverage: 7.2.10 | exactLow | Forbid iṭ after a root with one vowel and anudātta in upadeśa.
-- reading: 7.2.10 | exactLow | Kāśikā, source-based prohibition prior to overrides, using lexical accent rather than present stem accent | Marker-free citation split at its last vowel, original accent and live affix boundary | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactLow : RuleExact "7.2.10" (run low) Low := by
  refine ⟨fun q => ?_, ⟨trial maker, by decide⟩,
    ⟨trial {maker with citation := some ⟨[.c "k"], .rv, [], .high⟩}, by decide⟩⟩
  cases h : q.x.citation <;> simp [run_iff, low, ban_iff, Low, h, single_iff]

def uk : Vowel → Bool
  | .u | .longU | .rv | .longR | .lv | .longL => true
  | _ => false

def Uk (v : Vowel) : Prop :=
  v = .u ∨ v = .longU ∨ v = .rv ∨ v = .longR ∨ v = .lv ∨ v = .longL

theorem uk_iff (v : Vowel) : uk v = true ↔ Uk v := by
  cases v <;> simp [uk, Uk]

def ukStem (x : Input) (single : Bool) : Bool :=
  x.citation.any fun c => c.coda.isEmpty && uk c.peak && (!single || oneVowel c)

def UkStem (x : Input) (single : Bool) : Prop :=
  ∃ c, x.citation = some c ∧ c.coda = [] ∧ Uk c.peak ∧ (single = true → Single c)

theorem ukStem_iff (x : Input) (single : Bool) :
    ukStem x single = true ↔ UkStem x single := by
  cases h : x.citation <;> cases single <;> simp [ukStem, UkStem, h, uk_iff, single_iff, and_assoc]

def kit (x : Input) : List Output := ban x (x.kit && (x.root == .lex "śriñ" || ukStem x true))

def Kit (q : Query) : Prop :=
  q.x.kit = true ∧ (q.x.root = .lex "śriñ" ∨ UkStem q.x true) ∧ Bare q

def flowing : Input :=
  {kta "lū" "lū" with citation := some ⟨[.c "l"], .longU, [], .high⟩}

-- coverage: 7.2.11 | exactKit | Before a kit suffix bar iṭ after śri or a single-vowel uk-final root.
-- reading: 7.2.11 | exactKit | Kāśikā retains ekāc and upadeśa and treats transferred ūrṇu as ṇu, without adding the alternative git reading | Source analysis after any atideśa and independently established kit status | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactKit : RuleExact "7.2.11" (run kit) Kit := by
  refine ⟨fun q => ?_, ⟨trial flowing, by decide⟩,
    ⟨trial {kta "jāgṛ" "jāgṛ" with citation := some ⟨[.c "j", .v .longA, .c "g"], .rv, [], .unspecified⟩},
      by decide⟩⟩
  simp [run_iff, kit, ban_iff, Kit, ukStem_iff, and_assoc]

def san (x : Input) : List Output :=
  ban x (x.affix == .san && ([.lex "grah", .lex "guhū"].contains x.root || ukStem x false))

def San (q : Query) : Prop :=
  q.x.affix = .san ∧ (q.x.root = .lex "grah" ∨ q.x.root = .lex "guhū" ∨ UkStem q.x false) ∧
    Bare q

-- coverage: 7.2.12 | exactSan | Bar iṭ on san after grah, guh and uk-final roots.
-- reading: 7.2.12 | exactSan | Kāśikā and Nyāsa carry uk, excluding śri and needing no prior kit assignment to san | Lexical analysis, citation ending and actual san | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.12.htm
theorem exactSan : RuleExact "7.2.12" (run san) San := by
  refine ⟨fun q => ?_, ⟨trial {root := .lex "guhū", host := "guh", affix := .san, suffix := "sa"},
      by decide⟩,
    ⟨trial {root := .lex "śriñ", host := "śri", affix := .san, suffix := "sa"}, by decide⟩⟩
  simp [run_iff, san, ban_iff, San, ukStem_iff, and_assoc, or_assoc]


/-- Liṭ here classifies the actual suffix. The contrast with the
ordinary iṭ of 7.2.35 is made only at its val-initial ārdhadhātuka
sites. Liṭ itself is ārdhadhātuka in the ordinary classification.
In Vedic analyses also, a separately supplied sārvadhātuka branch
is not an iṭ site under this niyama. -/
def perfectSite (x : Input) : Bool :=
  match x.affix with
  | .lit _ => !x.sarva && onset "vrlñmṅṇnjbgḍdkpcṭtśṣsh" x.suffix
  | _ => false

def PerfectSite (x : Input) : Prop :=
  (∃ k, x.affix = .lit k) ∧ x.sarva = false ∧ Begins "vrlñmṅṇnjbgḍdkpcṭtśṣsh" x.suffix

theorem perfectSite_iff (x : Input) : perfectSite x = true ↔ PerfectSite x := by
  cases h : x.affix <;> simp [perfectSite, PerfectSite, onset_iff, h]

def kradi (x : Input) : Bool :=
  (x.root == .lex "kṛñ" && !x.sut) ||
  [.lex "sṛ.move", .lex "bhṛ.carry", .lex "vṛñ", .lex "vṛṅ",
   .lex "stu", .lex "dru", .lex "sru", .lex "śru"].contains x.root

def Kradi (x : Input) : Prop :=
  (x.root = .lex "kṛñ" ∧ x.sut = false) ∨ x.root = .lex "sṛ.move" ∨
    x.root = .lex "bhṛ.carry" ∨ x.root = .lex "vṛñ" ∨ x.root = .lex "vṛṅ" ∨
    x.root = .lex "stu" ∨ x.root = .lex "dru" ∨ x.root = .lex "sru" ∨ x.root = .lex "śru"

theorem kradi_iff (x : Input) : kradi x = true ↔ Kradi x := by simp [kradi, Kradi]

def perfect (x : Input) : List Output :=
  if perfectSite x then [result x (!kradi x)] else []

def Perfect (q : Query) : Prop :=
  PerfectSite q.x ∧ ((Kradi q.x ∧ Bare q) ∨ (¬Kradi q.x ∧ Added q))

def lit (r h k s : String) : Input := {root := .lex r, host := h, affix := .lit k, suffix := s}

-- coverage: 7.2.13 | exactPerfect | Limit the perfect aniṭ treatment to the kṛ series and give iṭ elsewhere at val sites.
-- reading: 7.2.13 | exactPerfect | Kāśikā niyama including both vṛ entries and the suṭ qualification on kṛ, prior to thal overrides | Current lexical key, suṭ status, actual liṭ ending, classification and exponent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactPerfect : RuleExact "7.2.13" (run perfect) Perfect := by
  refine ⟨fun q => ?_, ⟨trial (lit "kṛñ" "cakṛ" "va" "va"), by decide⟩,
    ⟨trial {lit "kṛñ" "caskar" "va" "va" with preverbs := ["sam"], sut := true}, by decide⟩⟩
  cases h : kradi q.x <;>
    simp [run_iff, perfect, conditional, Perfect, perfectSite_iff, ← kradi_iff, h, bare_iff, added_iff]

example : run perfect (trial (lit "bhid" "bibhid" "va" "va") true) = true ∧
    run perfect (trial (lit "vṛṅ" "vavṛ" "vahe" "vahe")) = true := by decide

/-! ## Niṣṭhā. Distinguish the two suffixes from other kṛts, even
those with identical surface material. -/

def nistha (x : Input) : Bool := [.krt "kta", .krt "ktavatu"].contains x.affix

def Nistha (x : Input) : Prop := x.affix = .krt "kta" ∨ x.affix = .krt "ktavatu"

theorem nistha_iff (x : Input) : nistha x = true ↔ Nistha x := by simp [nistha, Nistha]

def bright (x : Input) : List Output :=
  ban x (nistha x && ([.lex "śvi", .lex "ḍīṅ.fly"].contains x.root || x.markers.contains "ī"))

def Bright (q : Query) : Prop :=
  Nistha q.x ∧ (q.x.root = .lex "śvi" ∨ q.x.root = .lex "ḍīṅ.fly" ∨ "ī" ∈ q.x.markers) ∧ Bare q

-- coverage: 7.2.14 | exactBright | Bar iṭ on niṣṭhā after śvi and īdit entries, also covering ḍīṅ by the commentary's inference.
-- reading: 7.2.14 | exactBright | Kāśikā and Nyāsa include the inference from ḍīṅ among odit roots, enabling the later n substitute | Upadeśa marks, resolved entry and exact participial suffix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.14.htm
theorem exactBright : RuleExact "7.2.14" (run bright) Bright := by
  refine ⟨fun q => ?_, ⟨trial {kta "dīp" "dīp" with markers := ["ī"]}, by decide⟩,
    ⟨trial {kta "dīp" "dīp" with affix := .krt "tumun", suffix := "tum", markers := ["ī"]},
      by decide⟩⟩
  simp [run_iff, bright, ban_iff, Bright, nistha_iff, and_assoc, or_assoc]

/-- A single independent context must actually exhibit both outputs.
No inference from mere variation of length, variation between different
contexts, or a homonym with a different sense is permitted. This
implements the restriction explained under 7.2.16. A further fixed
exception such as patita under 2.1.24 is separate. -/
def adjacent (x : Input) (p : String) := x.preverbs.getLast? == some p

def Adjacent (x : Input) (p : String) := ∃ ps, x.preverbs = ps ++ [p]

theorem adjacent_iff (x : Input) (p : String) : adjacent x p = true ↔ Adjacent x p := by
  simp [adjacent, Adjacent, List.getLast?_eq_some_iff]

def varies (x : Input) (t : Trace) : Bool :=
  t.source == x.root && t.governor.all (adjacent x) &&
    t.proposals.contains (t.host.toList ++ t.suffix.toList) &&
    t.proposals.contains (t.host.toList ++ 'i' :: t.suffix.toList)

def Varies (x : Input) (t : Trace) : Prop :=
  t.source = x.root ∧ (∀ p, t.governor = some p → Adjacent x p) ∧
    t.host.toList ++ t.suffix.toList ∈ t.proposals ∧
    t.host.toList ++ 'i' :: t.suffix.toList ∈ t.proposals

theorem varies_iff (x : Input) (t : Trace) : varies x t = true ↔ Varies x t := by
  cases h : t.governor <;> simp [varies, Varies, h, adjacent_iff, and_assoc]

def variableIt (x : Input) : List Output := ban x (nistha x && x.traces.any (varies x))

def VariableIt (q : Query) : Prop :=
  Nistha q.x ∧ (∃ t ∈ q.x.traces, Varies q.x t) ∧ Bare q

def optionalVid : Trace :=
  ⟨.lex "vid.acquire", none, "vivid", "vas", ["vividvas".toList, "vividivas".toList]⟩

-- coverage: 7.2.15 | exactVariableIt | Bar niṣṭhā iṭ for an entry with an independent, applicable optional-iṭ derivation.
-- reading: 7.2.15 | exactVariableIt | Kāśikā on 15 and 16, preserving lexical and sense qualifications and the corresponding governor | Complete independent boundary traces with both full outputs when available, analyzed source and suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactVariableIt : RuleExact "7.2.15" (run variableIt) VariableIt := by
  refine ⟨fun q => ?_, ⟨trial {kta "vid.acquire" "vid" with traces := [optionalVid]}, by decide⟩,
    ⟨trial {kta "vid.know" "vid" with traces := [optionalVid]}, by decide⟩⟩
  simp [run_iff, variableIt, ban_iff, VariableIt, nistha_iff, varies_iff, and_assoc]

example : run variableIt (trial {kta "vid.acquire" "vid" with
    traces := [{optionalVid with proposals := ["vividvas".toList]},
      {optionalVid with proposals := ["vividivas".toList]}]}) = false :=
  by decide

def adit (x : Input) : List Output :=
  ban x (nistha x && (x.markers.contains "ā" ||
    (x.root == .lex "śvas.breathe" && adjacent x "ā") || x.root == .lex "vam.expel"))

def Adit (q : Query) : Prop :=
  Nistha q.x ∧ ("ā" ∈ q.x.markers ∨
    (q.x.root = .lex "śvas.breathe" ∧ Adjacent q.x "ā") ∨ q.x.root = .lex "vam.expel") ∧ Bare q

-- coverage: 7.2.16 | exactAdit | Prohibit niṣṭhā iṭ on ādit and for the additional ā-śvas and vam cases.
-- reading: 7.2.16 | exactAdit | Kāśikā on ca with Nyāsa lexical entries, before the bhāva and ādikarman option | Root marks, preverb chain and actual suffix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.16.htm
theorem exactAdit : RuleExact "7.2.16" (run adit) Adit := by
  refine ⟨fun q => ?_, ⟨trial {kta "śvas.breathe" "śvas" with preverbs := ["ā"]}, by decide⟩,
    ⟨trial (kta "śvas.breathe" "śvas"), by decide⟩⟩
  simp [run_iff, adit, ban_iff, Adit, nistha_iff, adjacent_iff, and_assoc, or_assoc]

def onsetAction (x : Input) : List Output :=
  either x (nistha x && x.markers.contains "ā" &&
    [.action, .initialStage].any x.features.contains)

def OnsetAction (q : Query) : Prop :=
  Nistha q.x ∧ "ā" ∈ q.x.markers ∧
    (.action ∈ q.x.features ∨ .initialStage ∈ q.x.features) ∧ (Bare q ∨ Added q)

def mid : Input := {kta "mid" "mid" with markers := ["ñi", "ā"]}

-- coverage: 7.2.17 | exactOnsetAction | Give both iṭ decisions on ādit niṣṭhā expressing action or the commencement of action.
-- reading: 7.2.17 | exactOnsetAction | Kāśikā's principal reading before separate Śaunāga extensions to other roots | Upadeśa marks, actual participial suffix and action or initial-stage analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactOnsetAction : RuleExact "7.2.17" (run onsetAction) OnsetAction := by
  refine ⟨fun q => ?_, ⟨trial {mid with features := [.action]} true, by decide⟩,
    ⟨trial mid true, by decide⟩⟩
  simp [run_iff, onsetAction, either_iff, OnsetAction, nistha_iff, and_assoc]

example : run onsetAction (trial {mid with features := [.initialStage], preverbs := ["pra"]})
    = true := by decide


/-! ## Stipulated kta forms and sense restrictions

In 18 a feature describes what the whole derivative denotes, not
an instrument associated with its production. Mantha is the traditional
referent, including figurative extension by similarity as in Kāśikā.
The mild infusion is the particular kaṣāya described there as requiring
little preparation. For viribdha we take rebhṛ in sound with vi, as
distinct from the alternative sūtra root ribh. The following 28 will
give ā-svan its own choice even in the mind sense.
-/

def fixed (x : Input) (w : String) (it : Bool := false) : Output := ⟨x.preverbs, it, w.toList⟩

def Fixed (q : Query) (w : String) (it : Bool := false) := Spell q it w.toList

theorem fixed_iff (q : Query) (w : String) (it : Bool) :
    q.y = fixed q.x w it ↔ Fixed q w it := by
  simp [fixed, Fixed, spell_iff]

def testForm (x : Input) (w : String) (it : Bool := false) : Query := ⟨x, fixed x w it⟩

def conventions : List (Base × Feature × String) :=
  [(.lex "kṣubh.move", .mantha, "kṣubdha"), (.lex "svan.sound", .mind, "svānta"),
   (.lex "dhvan.sound", .darkness, "dhvānta"), (.lex "lag.attach", .attached, "lagna"),
   (.lex "mlecch", .indistinct, "mliṣṭa"), (.lex "rebhṛ.sound", .tone, "ribdha"),
   (.lex "phaṇ", .mildInfusion, "phāṇṭa"), (.lex "bāhṛ.strive", .intense, "bāḍha")]

def names (x : Input) : List Output :=
  if x.affix == .krt "kta" then
    (conventions.filter fun (k, f, _) => x.root == k && x.features.contains f &&
      (k != .lex "rebhṛ.sound" || adjacent x "vi")).map fun e => fixed x e.2.2
  else []

def Names (q : Query) : Prop :=
  q.x.affix = .krt "kta" ∧
    ((q.x.root = .lex "kṣubh.move" ∧ .mantha ∈ q.x.features ∧ Fixed q "kṣubdha") ∨
     (q.x.root = .lex "svan.sound" ∧ .mind ∈ q.x.features ∧ Fixed q "svānta") ∨
     (q.x.root = .lex "dhvan.sound" ∧ .darkness ∈ q.x.features ∧ Fixed q "dhvānta") ∨
     (q.x.root = .lex "lag.attach" ∧ .attached ∈ q.x.features ∧ Fixed q "lagna") ∨
     (q.x.root = .lex "mlecch" ∧ .indistinct ∈ q.x.features ∧ Fixed q "mliṣṭa") ∨
     (q.x.root = .lex "rebhṛ.sound" ∧ .tone ∈ q.x.features ∧ Adjacent q.x "vi" ∧ Fixed q "ribdha") ∨
     (q.x.root = .lex "phaṇ" ∧ .mildInfusion ∈ q.x.features ∧ Fixed q "phāṇṭa") ∨
     (q.x.root = .lex "bāhṛ.strive" ∧ .intense ∈ q.x.features ∧ Fixed q "bāḍha"))

def voice : Input := {kta "rebhṛ.sound" "rebh" with features := [.tone], preverbs := ["vi"]}

-- coverage: 7.2.18 | exactNames | Produce the eight aniṭ kta stems from kṣubdha through bāḍha with the respective meanings.
-- reading: 7.2.18 | exactNames | Kāśikā and Bālamanoramā, using rebhṛ with vi for the specified tone and the kaṣāya interpretation of effortless preparation | Root entry, kta, preceding preverbs and conventional denotation of the whole | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.18.htm
theorem exactNames : RuleExact "7.2.18" (run names) Names := by
  refine ⟨fun q => ?_, ⟨testForm voice "ribdha", by decide⟩,
    ⟨testForm {voice with preverbs := []} "ribdha", by decide⟩⟩
  have rev (w : String) : fixed q.x w = q.y ↔ Fixed q w := by
    rw [eq_comm, fixed_iff]
  have absorb (p r : Prop) : (p ∨ r ∧ p) ↔ p :=
    ⟨fun h => h.elim id And.right, Or.inl⟩
  simp [run_iff, names, conditional, List.mem_map, List.mem_filter, conventions,
    Names, or_and_right, exists_or, rev, adjacent_iff, and_assoc, absorb]

def bold (x : Input) : List Output :=
  if nistha x && [.lex "dhṛṣā", .lex "śasu.hurt"].contains x.root then
    [result x (!x.features.contains .impudence)]
  else []

def Bold (q : Query) : Prop :=
  Nistha q.x ∧ (q.x.root = .lex "dhṛṣā" ∨ q.x.root = .lex "śasu.hurt") ∧
    ((.impudence ∈ q.x.features ∧ Bare q) ∨ (.impudence ∉ q.x.features ∧ Added q))

-- coverage: 7.2.19 | exactBold | Limit aniṭ niṣṭhā on dhṛṣ and śas to the sense of impudence, requiring iṭ otherwise.
-- reading: 7.2.19 | exactBold | Kāśikā niyama with Nyāsa's dhṛṣā and śasu entries, overriding the earlier general bans | Lexical identity, derivative sense and current niṣṭhā exponent | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.19.htm
theorem exactBold : RuleExact "7.2.19" (run bold) Bold := by
  refine ⟨fun q => ?_, ⟨trial {kta "śasu.hurt" "śas" with preverbs := ["vi"], features := [.impudence]},
      by decide⟩, ⟨trial (kta "dhṛṣā" "dhṛṣ"), by decide⟩⟩
  by_cases h : .impudence ∈ q.x.features <;>
    simp [run_iff, bold, conditional, Bold, nistha_iff, h, bare_iff, added_iff, and_assoc]

/-- The two possible sources in each pair are supplied if recognized
by the lexicon. Both remove the h and any preceding nasal, replacing
the initial t of ta by ḍh directly here. No provisional h survives
to a later application of the Tripādī. -/
def hardStem (x : Input) (b : Bool) (start : String) : List Output :=
  if x.affix == .krt "kta" && b then [fixed x (start ++ "ḍha")] else []

def drdha (x : Input) : List Output := hardStem x
  ([.lex "dṛṃh", .lex "dṛh"].contains x.root && [.bulky, .strong].any x.features.contains) "dṛ"

def Drdha (q : Query) : Prop :=
  q.x.affix = .krt "kta" ∧ (q.x.root = .lex "dṛṃh" ∨ q.x.root = .lex "dṛh") ∧
    (.bulky ∈ q.x.features ∨ .strong ∈ q.x.features) ∧ Fixed q "dṛḍha"

-- coverage: 7.2.20 | exactDrdha | Supply aniṭ dṛḍha for bulk or strength with the stipulated nasal and h deletions and ḍh.
-- reading: 7.2.20 | exactDrdha | Kāśikā permits the nonnasal entry if lexically distinct, deleting only h in that analysis | Resolved nasal or nonnasal dhātu, kta and intended property | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactDrdha : RuleExact "7.2.20" (run drdha) Drdha := by
  refine ⟨fun q => ?_, ⟨testForm {kta "dṛṃh" "dṛṃh" with features := [.strong]} "dṛḍha",
      by decide⟩, ⟨testForm (kta "dṛṃh" "dṛṃh") "dṛḍha", by decide⟩⟩
  simp [run_iff, drdha, hardStem, conditional, Drdha, fixed_iff, and_assoc]

def lord (x : Input) : List Output := hardStem x
  ([.lex "vṛṃh", .lex "vṛh"].contains x.root && adjacent x "pari" &&
    x.features.contains .master) "vṛ"

def Lord (q : Query) : Prop :=
  q.x.affix = .krt "kta" ∧ (q.x.root = .lex "vṛṃh" ∨ q.x.root = .lex "vṛh") ∧
    Adjacent q.x "pari" ∧ .master ∈ q.x.features ∧ Fixed q "vṛḍha"

def householder : Input :=
  {kta "vṛṃh" "vṛṃh" with preverbs := ["pari"], features := [.master]}

-- coverage: 7.2.21 | exactLord | Give pari with aniṭ vṛḍha for a master, retaining the two possible root analyses.
-- reading: 7.2.21 | exactLord | Kāśikā, pari before vṛṃh or separate vṛh with the same immediate operation as on dṛṃh | Lexical identity, preverbs, kta and denotation as master | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactLord : RuleExact "7.2.21" (run lord) Lord := by
  refine ⟨fun q => ?_, ⟨testForm householder "vṛḍha", by decide⟩,
    ⟨testForm {householder with features := []} "vṛḍha", by decide⟩⟩
  simp [run_iff, lord, hardStem, conditional, Lord, adjacent_iff, fixed_iff, and_assoc]

def hard (x : Input) : List Output :=
  ban x (nistha x && x.root == .lex "kaṣ" &&
    [.painful, .causesPain, .impenetrable].any x.features.contains)

def Hard (q : Query) : Prop :=
  Nistha q.x ∧ q.x.root = .lex "kaṣ" ∧ (.painful ∈ q.x.features ∨
    .causesPain ∈ q.x.features ∨ .impenetrable ∈ q.x.features) ∧ Bare q

-- coverage: 7.2.22 | exactHard | Prohibit niṣṭhā iṭ on kaṣ for pain, its cause, or an impenetrable mass.
-- reading: 7.2.22 | exactHard | Kāśikā includes the cause of hardship under kṛcchra and dense forests or mountains under gahana | Dhātu, current sense and niṣṭhā ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactHard : RuleExact "7.2.22" (run hard) Hard := by
  refine ⟨fun q => ?_, ⟨trial {kta "kaṣ" "kaṣ" with features := [.causesPain]}, by decide⟩,
    ⟨trial (kta "kaṣ" "kaṣ"), by decide⟩⟩
  simp [run_iff, hard, ban_iff, Hard, nistha_iff, and_assoc]


def ghus (x : Input) : Bool :=
  [.lex "ghuṣ.bhū", .lex "ghuṣ.cur"].contains x.root

def Ghus (x : Input) := x.root = .lex "ghuṣ.bhū" ∨ x.root = .lex "ghuṣ.cur"

theorem ghus_iff (x : Input) : ghus x = true ↔ Ghus x := by simp [ghus, Ghus]

def nonDeclaration (x : Input) : List Output :=
  ban x (nistha x && ghus x && !x.features.contains .declaration)

def NonDeclaration (q : Query) : Prop :=
  Nistha q.x ∧ Ghus q.x ∧ .declaration ∉ q.x.features ∧ Bare q

def proclaim : Input := kta "ghuṣ.cur" "ghuṣ"

-- coverage: 7.2.23 | exactNonDeclaration | Prohibit iṭ in niṣṭhā directly after either ghuṣ entry outside verbal declaration.
-- reading: 7.2.23 | exactNonDeclaration | Kāśikā and Nyāsa include the curādi branch without intervening ṇi. Viśabdana is articulating one's intent | Actual base, sense and suffix, before the sam override | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.23.htm
theorem exactNonDeclaration : RuleExact "7.2.23" (run nonDeclaration) NonDeclaration := by
  refine ⟨fun q => ?_, ⟨trial (kta "ghuṣ.bhū" "ghuṣ"), by decide⟩,
    ⟨trial {proclaim with features := [.declaration]}, by decide⟩⟩
  simp [run_iff, nonDeclaration, ban_iff, NonDeclaration, nistha_iff, ghus_iff, and_assoc]

def ard (x : Input) : List Output :=
  ban x (nistha x && x.root == .lex "ard.goAsk" && ["sam", "ni", "vi"].any (adjacent x))

def Ard (q : Query) : Prop :=
  Nistha q.x ∧ q.x.root = .lex "ard.goAsk" ∧
    (Adjacent q.x "sam" ∨ Adjacent q.x "ni" ∨ Adjacent q.x "vi") ∧ Bare q

def afflict := kta "ard.goAsk" "ard"

-- coverage: 7.2.24 | exactArd | Prohibit iṭ on niṣṭhā after ard immediately preceded by sam, ni or vi.
-- reading: 7.2.24 | exactArd | Kāśikā and Nyāsa identify ard in motion or asking, without the proximity condition of 25 | Root identity, ordered preverb chain and suffix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.24.htm
theorem exactArd : RuleExact "7.2.24" (run ard) Ard := by
  refine ⟨fun q => ?_, ⟨trial {afflict with preverbs := ["sam"]}, by decide⟩,
    ⟨trial {afflict with preverbs := ["sam", "abhi"]}, by decide⟩⟩
  simp [run_iff, ard, ban_iff, Ard, nistha_iff, adjacent_iff, and_assoc]

def abhi (x : Input) : List Output :=
  ban x (nistha x && x.root == .lex "ard.goAsk" && adjacent x "abhi" &&
    x.features.contains .near)

def Abhi (q : Query) : Prop :=
  Nistha q.x ∧ q.x.root = .lex "ard.goAsk" ∧ Adjacent q.x "abhi" ∧
    .near ∈ q.x.features ∧ Bare q

-- coverage: 7.2.25 | exactAbhi | Extend aniṭ niṣṭhā on ard to governing abhi in the sense of nearness.
-- reading: 7.2.25 | exactAbhi | Kāśikā includes proximity in space or time and excludes mere affliction | Root, adjacent governor, meaning and suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactAbhi : RuleExact "7.2.25" (run abhi) Abhi := by
  refine ⟨fun q => ?_, ⟨trial {afflict with preverbs := ["abhi"], features := [.near]}, by decide⟩,
    ⟨trial {afflict with preverbs := ["abhi"]}, by decide⟩⟩
  simp [run_iff, abhi, ban_iff, Abhi, nistha_iff, adjacent_iff, and_assoc]

/-- The study feature denotes the object of study, as Nyāsa explains
adhyayana here. This is a kta denoting material studied. The output
restores the underlying vṛt with complete luk of ṇi, hence no retained
ṇi conditioning guṇa. -/
def studied (x : Input) : List Output :=
  if x.affix == .krt "kta" && x.root == .ni "vṛt" && x.features.contains .study then
    [fixed x ("vṛt" ++ "ta")]
  else []

def Studied (q : Query) : Prop :=
  q.x.affix = .krt "kta" ∧ q.x.root = .ni "vṛt" ∧ .study ∈ q.x.features ∧ Fixed q "vṛtta"

def reading : Input :=
  {kta "vṛt" "varti" with root := .ni "vṛt", features := [.study]}

-- coverage: 7.2.26 | exactStudied | Give aniṭ vṛtta with ṇi removed for what has been studied.
-- reading: 7.2.26 | exactStudied | Kāśikā first interpretation with Nyāsa's object reading of adhyayana, excluding the variant also allowing vartita | Ṇi derivation, material studied as referent and kta | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.26.htm
theorem exactStudied : RuleExact "7.2.26" (run studied) Studied := by
  refine ⟨fun q => ?_, ⟨testForm reading "vṛtta", by decide⟩,
    ⟨testForm reading "vartita" true, by decide⟩⟩
  simp [run_iff, studied, conditional, Studied, fixed_iff, and_assoc]

/-- For the fixed kta alternatives in 27 compare Bālamanoramā
on [the seven stems](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.27.htm). The keys identify the underlying
entry in its ṇi formation. Pūri is the filling root in either
class, jñap covers the entries identified by Nyāsa. The aniṭ
stem includes the stipulated short vowel of dasta, spaṣṭa and
channa. The regular alternative is shown after iṭ and the normal
ṇi loss. -/
def pairs : List (Base × String × String) :=
  [(.ni "damu.calm", "dānta", "damita"), (.ni "śamu.calm", "śānta", "śamita"),
   (.ni "pūrī.fill", "pūrṇa", "pūrita"), (.ni "dasu.dwindle", "dasta", "dāsita"),
   (.ni "spaś.touch", "spaṣṭa", "spāśita"), (.ni "chad.cover", "channa", "chādita"),
   (.ni "jñap", "jñapta", "jñapita")]

def tame (x : Input) : List Output :=
  if x.affix == .krt "kta" then
    (pairs.filter (fun z => z.1 == x.root)).flatMap
      fun z => [fixed x z.2.1, fixed x z.2.2 true]
  else []

def Pair (q : Query) (r a b : String) : Prop :=
  q.x.root = .ni r ∧ (Fixed q a ∨ Fixed q b true)

def Tame (q : Query) : Prop :=
  q.x.affix = .krt "kta" ∧
    (Pair q "damu.calm" "dānta" "damita" ∨ Pair q "śamu.calm" "śānta" "śamita" ∨
     Pair q "pūrī.fill" "pūrṇa" "pūrita" ∨ Pair q "dasu.dwindle" "dasta" "dāsita" ∨
     Pair q "spaś.touch" "spaṣṭa" "spāśita" ∨ Pair q "chad.cover" "channa" "chādita" ∨
     Pair q "jñap" "jñapta" "jñapita")

def quiet : Input := {kta "śamu.calm" "śami" with root := .ni "śamu.calm"}

-- coverage: 7.2.27 | exactTame | Produce both kta stems for each of seven ṇi families, including the exceptional aniṭ replacements.
-- reading: 7.2.27 | exactTame | Kāśikā forms and Bālamanoramā on kta, with optional ṇi luk and the three short-vowel stipulations | Analyzed ṇi source and kta, comparing the complete participial stems | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.27.htm
theorem exactTame : RuleExact "7.2.27" (run tame) Tame := by
  refine ⟨fun q => ?_, ⟨testForm quiet "śānta", by decide⟩,
    ⟨testForm quiet "śānta" true, by decide⟩⟩
  simp [run_iff, tame, conditional, pairs, Tame, Pair, List.mem_flatMap, List.mem_filter,
    or_and_right, exists_or, fixed_iff, eq_comm (b := q.x.root), and_assoc]

def rush (x : Input) : List Output :=
  let plain := [Base.lex "ruṣ", .lex "am", .lex "tvar"]
  either x (nistha x && (plain.contains x.root || (ghus x && adjacent x "sam") ||
    (x.root == .lex "svan.sound" && adjacent x "ā")))

def Rush (q : Query) : Prop :=
  Nistha q.x ∧ (q.x.root = .lex "ruṣ" ∨ q.x.root = .lex "am" ∨ q.x.root = .lex "tvar" ∨
    (Ghus q.x ∧ Adjacent q.x "sam") ∨ (q.x.root = .lex "svan.sound" ∧ Adjacent q.x "ā")) ∧
    (Bare q ∨ Added q)

-- coverage: 7.2.28 | exactRush | Allow bare and iṭ niṣṭhā on ruṣ, am, tvar, sam-ghuṣ and ā-svan.
-- reading: 7.2.28 | exactRush | Kāśikā gives the option even where 18 or 23 would prohibit iṭ, independent of the declaration and mind readings | Lexeme, ordered preverbs and technical suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactRush : RuleExact "7.2.28" (run rush) Rush := by
  refine ⟨fun q => ?_, ⟨trial {proclaim with preverbs := ["sam"], features := [.declaration]} true,
      by decide⟩, ⟨trial proclaim true, by decide⟩⟩
  simp [run_iff, rush, either_iff, Rush, nistha_iff, ghus_iff, adjacent_iff, and_assoc, or_assoc]

example : let x := {kta "svan.sound" "svan" with preverbs := ["ā"], features := [.mind]}
    run names (testForm x "svānta") = true ∧ run rush (trial x true) = true ∧
    run rush (trial x) = true := by decide

def hairs (x : Input) : List Output :=
  either x (nistha x && [.lex "hṛṣu.alīka", .lex "hṛṣ.tuṣṭi"].contains x.root &&
    [.headHair, .bodyHair].any x.features.contains)

def Hairs (q : Query) : Prop :=
  Nistha q.x ∧ (q.x.root = .lex "hṛṣu.alīka" ∨ q.x.root = .lex "hṛṣ.tuṣṭi") ∧
    (.headHair ∈ q.x.features ∨ .bodyHair ∈ q.x.features) ∧ (Bare q ∨ Added q)

-- coverage: 7.2.29 | exactHairs | Permit both iṭ decisions on the two hṛṣ roots for hair of the head or body.
-- reading: 7.2.29 | exactHairs | Kāśikā ubhayatravibhāṣā for a hair-related use, covering direct predication and bhāva, before the separate astonishment supplement | Resolved entry, hair relationship of the event and niṣṭhā suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactHairs : RuleExact "7.2.29" (run hairs) Hairs := by
  refine ⟨fun q => ?_, ⟨trial {kta "hṛṣ.tuṣṭi" "hṛṣ" with features := [.headHair]}, by decide⟩,
    ⟨trial (kta "hṛṣ.tuṣṭi" "hṛṣ"), by decide⟩⟩
  simp [run_iff, hairs, either_iff, Hairs, nistha_iff, and_assoc]


/-- A joint root and augment replacement preserves the entire
supplied suffix. The alternative under 30 keeps cāy with iṭ. -/
def substitute (x : Input) (test : Bool) (base : String) (it : Bool) : List Output :=
  if test then [attach x base it] else []

def Substituted (q : Query) (s : String) (it : Bool) : Prop :=
  Spell q it (s.toList ++ (if it then ['i'] else []) ++ q.x.suffix.toList)

theorem substitute_iff (q : Query) (b : Bool) (s : String) (it : Bool) :
    q.y ∈ substitute q.x b s it ↔ b = true ∧ Substituted q s it := by
  cases it <;> simp [substitute, conditional, attach, affixText, Substituted, spell_iff]

def honor (x : Input) : List Output :=
  if nistha x && x.root == .lex "cāyṛ" && adjacent x "apa" then
    [attach x "ci" false, result x true]
  else []

def Honor (q : Query) : Prop :=
  Nistha q.x ∧ q.x.root = .lex "cāyṛ" ∧ Adjacent q.x "apa" ∧
    (Substituted q "ci" false ∨ Added q)

def homage : Input := {kta "cāyṛ" "cāy" with preverbs := ["apa"]}

-- coverage: 7.2.30 | exactHonor | Offer ci without iṭ or unchanged cāy with iṭ after apa before niṣṭhā.
-- reading: 7.2.30 | exactHonor | Kāśikā on the cāyṛ analysis, with mandatory change before ktin left to the separate supplement | Resolved root, current host, adjacent preverb and participial suffix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.30.htm
theorem exactHonor : RuleExact "7.2.30" (run honor) Honor := by
  refine ⟨fun q => ?_, ⟨testForm homage "cita", by decide⟩,
    ⟨testForm homage "cita" true, by decide⟩⟩
  simp [run_iff, honor, conditional, Honor, nistha_iff, adjacent_iff, added_iff,
    attach, affixText, spell_iff, Substituted, and_assoc]

example : run honor (testForm homage "cāyita" true) = true ∧
    run honor (testForm homage "cāyta") = false := by decide

/-! ## Vedic alternatives and exceptions -/

def crooked (x : Input) : Bool := nistha x && x.vedic && x.root == .lex "hvṛ.crooked"

def Crooked (x : Input) := Nistha x ∧ x.vedic = true ∧ x.root = .lex "hvṛ.crooked"

theorem crooked_iff (x : Input) : crooked x = true ↔ Crooked x := by
  simp [crooked, Crooked, nistha_iff, and_assoc]

def hru (x : Input) : List Output := substitute x (crooked x) "hru" false

def Hru (q : Query) : Prop := Crooked q.x ∧ Substituted q "hru" false

def bend : Input := {kta "hvṛ.crooked" "hvṛ" with vedic := true}

-- coverage: 7.2.31 | exactHru | In Vedic niṣṭhā replace hvṛ by hru with no iṭ.
-- reading: 7.2.31 | exactHru | Kāśikā and Nyāsa on hvṛ kauṭilye, before the two specified Vedic exceptions | Lexeme, Vedic register and live niṣṭhā suffix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.31.htm
theorem exactHru : RuleExact "7.2.31" (run hru) Hru := by
  refine ⟨fun q => ?_, ⟨testForm bend "hruta", by decide⟩,
    ⟨testForm {bend with vedic := false} "hruta", by decide⟩⟩
  simp [run_iff, hru, substitute_iff, Hru, crooked_iff]

/-- Only the fixed nominative plural aparihvṛtāḥ. The negative
member is independent of the preverb pari. Return the full inflected
word including both, with hru suppressed. -/
def plural (x : Input) : List String :=
  if x.root == .lex "hvṛ.crooked" && x.vedic && x.negated && x.preverbs == ["pari"] &&
     x.affix == .krt "kta" && x.nominal == .mascNomPlural then
    ["a" ++ "pari" ++ "hvṛ" ++ "tāḥ"]
  else []

def Plural (q : Input × String) : Prop :=
  q.1.vedic = true ∧ q.1.root = .lex "hvṛ.crooked" ∧ q.1.affix = .krt "kta" ∧
    q.1.nominal = .mascNomPlural ∧ q.1.negated = true ∧ q.1.preverbs = ["pari"] ∧
    q.2 = "aparihvṛtāḥ"

def phrase (f : Input → List String) (q : Input × String) : Bool := (f q.1).contains q.2

theorem phrase_iff (f : Input → List String) (q : Input × String) :
    phrase f q = true ↔ q.2 ∈ f q.1 := by simp [phrase]

theorem string_conditional (s : String) (b : Bool) (ys : List String) :
    s ∈ (if b then ys else []) ↔ b = true ∧ s ∈ ys := by
  cases b <;> simp

def exceptions : Input :=
  {bend with preverbs := ["pari"], negated := true, nominal := .mascNomPlural}

-- coverage: 7.2.32 | exactPlural | Retain hvṛ in Vedic aparihvṛtāḥ specifically in the stated plural form.
-- reading: 7.2.32 | exactPlural | Kāśikā and Nyāsa, the quoted nominative plural excludes the ordinary hru substitution | Negative member, pari, hvṛ, kta, nominal features and Vedic register | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.32.htm
theorem exactPlural : RuleExact "7.2.32" (phrase plural) Plural := by
  refine ⟨fun q => ?_, ⟨(exceptions, "aparihvṛtāḥ"), by decide⟩,
    ⟨({exceptions with nominal := .other}, "aparihvṛtāḥ"), by decide⟩⟩
  simp [phrase_iff, plural, Plural, string_conditional, and_assoc, and_comm, and_left_comm]

def soma (x : Input) : List Output :=
  substitute x (crooked x && x.features.contains .soma) "hvar" true

def Soma (q : Query) : Prop :=
  Crooked q.x ∧ .soma ∈ q.x.features ∧ Substituted q "hvar" true

-- coverage: 7.2.33 | exactSoma | For Soma give Vedic niṣṭhā on hvar with iṭ and guṇa instead of hru.
-- reading: 7.2.33 | exactSoma | Kāśikā and Nyāsa include the prefixed case, suppressing the substitution of 31 | Hvṛ entry, Soma denotation, suffix and register | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.33.htm
theorem exactSoma : RuleExact "7.2.33" (run soma) Soma := by
  refine ⟨fun q => ?_, ⟨testForm {bend with features := [.soma]} "hvarita" true, by decide⟩,
    ⟨testForm bend "hvarita" true, by decide⟩⟩
  simp [run_iff, soma, substitute_iff, Soma, crooked_iff, and_assoc]

example : run soma (testForm {bend with preverbs := ["vi"], features := [.soma]} "hvarita" true) =
    true := by decide


/-! ## The two fixed perfect passages

The catalog and its padaccheda give jagṛmbha in 64. The Puṣpā Kāśikā
and Nyāsa give jagṛbhma, with -ma under 3.4.82. The
[parallel commentaries](https://sanskritvidya.com/panini/7/2/64)
also show the two sequences. Keep the pinned written form by default.
The transmission selects an orthographic reading of this one citation,
not two free choices for a single analysis. The ordinary vavaritha
branch expresses the explicit limiting force of citing vavartha.
Here the output is the perfect word, including the required ā for
ā-tan in the separate preverb field. -/

def vedicPerfect (x : Input) : List Output :=
  let grab := if x.transmission == .pinned then "jagṛmbha" else "jagṛbhma"
  let rows := [(Base.lex "bhū", Affix.lit "thal", true, "babhūtha"),
    (.lex "tan.extend", .lit "thal", adjacent x "ā", "tatantha"),
    (.lex "grah", .lit "ma", true, grab),
    (.lex "vṛñ", .lit "thal", true, "vavartha")]
  if x.vedic then
    (rows.filter (fun z => x.root == z.1 && x.affix == z.2.1 && z.2.2.1)).map
      fun z => fixed x z.2.2.2
  else if x.root == .lex "vṛñ" && x.affix == .lit "thal" then [fixed x "vavaritha" true]
  else []

def VedicPerfect (q : Query) : Prop :=
  (q.x.vedic = true ∧
    ((q.x.root = .lex "bhū" ∧ q.x.affix = .lit "thal" ∧ Fixed q "babhūtha") ∨
     (q.x.root = .lex "tan.extend" ∧ q.x.affix = .lit "thal" ∧ Adjacent q.x "ā" ∧
       Fixed q "tatantha") ∨
     (q.x.root = .lex "grah" ∧ q.x.affix = .lit "ma" ∧
       ((q.x.transmission = .pinned ∧ Fixed q "jagṛmbha") ∨
        (q.x.transmission = .kasika ∧ Fixed q "jagṛbhma"))) ∨
     (q.x.root = .lex "vṛñ" ∧ q.x.affix = .lit "thal" ∧ Fixed q "vavartha"))) ∨
  (q.x.vedic = false ∧ q.x.root = .lex "vṛñ" ∧ q.x.affix = .lit "thal" ∧
    Fixed q "vavaritha" true)

def takeHand : Input := {lit "grah" "jagṛh" "ma" "ma" with vedic := true}

-- coverage: 7.2.64 | exactVedicPerfect | Supply the four Vedic aniṭ perfect forms and enforce the ordinary iṭ of vṛñ with thal.
-- reading: 7.2.64 | exactVedicPerfect | Kāśikā with Nyāsa on the endings and ā-tan, distinguishing pinned jagṛmbha from the commentary reading jagṛbhma | Lexical root, preverbs, actual perfect ending, register and textual transmission | https://sanskritvidya.com/panini/7/2/64
theorem exactVedicPerfect : RuleExact "7.2.64" (run vedicPerfect) VedicPerfect := by
  refine ⟨fun q => ?_, ⟨testForm takeHand "jagṛmbha", by decide⟩,
    ⟨testForm takeHand "jagṛbhma", by decide⟩⟩
  have rev (w : String) : fixed q.x w = q.y ↔ Fixed q w := by rw [eq_comm, fixed_iff]
  cases h : q.x.vedic <;> cases k : q.x.transmission <;>
    simp [run_iff, vedicPerfect, VedicPerfect, h, k, conditional, List.mem_map,
      List.mem_filter, or_and_right, exists_or, rev, fixed_iff, adjacent_iff, and_assoc]

example : run vedicPerfect (testForm {takeHand with transmission := .kasika} "jagṛbhma") = true ∧
    run vedicPerfect (testForm (lit "vṛñ" "vavar" "thal" "tha") "vavaritha" true) = true ∧
    run vedicPerfect (testForm (lit "vṛñ" "vavar" "thal" "tha") "vavartha") = false :=
  by decide

/-- At 69 the preceding word is given before external sandhi.
The result includes the preceding word with anusvāra. The reduplicant
survives, the vowel is a, and iṭ precedes the inflected kvasu. -/
def gain (x : Input) : List String :=
  if x.vedic && x.preceding == "sanim" && x.preverbs.isEmpty &&
     [.lex "sanoti", .lex "sanati"].contains x.root && x.affix == .krt "kvasu" &&
     x.nominal == .mascAccSingular then
    ["saniṃ " ++ "sa" ++ "san" ++ "i" ++ "vāṃsam"]
  else []

def Gain (q : Input × String) : Prop :=
  q.1.vedic = true ∧ q.1.preceding = "sanim" ∧ q.1.preverbs = [] ∧
    (q.1.root = .lex "sanoti" ∨ q.1.root = .lex "sanati") ∧ q.1.affix = .krt "kvasu" ∧
    q.1.nominal = .mascAccSingular ∧ q.2 = "saniṃ sasanivāṃsam"

def reward : Input :=
  {root := .lex "sanoti", host := "sasan", affix := .krt "kvasu", suffix := "vas",
   nominal := .mascAccSingular, preceding := "sanim", vedic := true}

-- coverage: 7.2.69 | exactGain | Realize Vedic saniṃ sasanivāṃsam with iṭ, retained reduplication and no e replacement.
-- reading: 7.2.69 | exactGain | Kāśikā and Nyāsa, exact accusative sequence on either sanoti or sanati, confined to the Vedic passage | Preceding word before external sandhi, root, preverb chain, perfect participial suffix, inflection and register | https://sanskritvidya.com/panini/7/2/69
theorem exactGain : RuleExact "7.2.69" (phrase gain) Gain := by
  refine ⟨fun q => ?_, ⟨(reward, "saniṃ sasanivāṃsam"), by decide⟩,
    ⟨({reward with vedic := false}, "saniṃ sasanivāṃsam"), by decide⟩⟩
  simp [phrase_iff, gain, Gain, string_conditional, and_assoc]

example : phrase gain ({reward with preceding := "ajim"}, "saniṃ sasanivāṃsam") = false ∧
    phrase gain (reward, "saniṃ senivāṃsam") = false := by decide


/-! ## Prior grade rules, 7.2.1–7

This is a separate operation on the aṅga before sic. The last vowel
and its following consonants now belong to the *current aṅga*, not
necessarily the lexical citation. There is no iṭ insertion here.
The supplied iṭ flag records that the sic right next to this aṅga
is already augmented. The output is the whole affected aṅga.

We distinguish the specific grants for a beside final l or r and
for vad and vraj. Kāśikā under 2 and 3 explicitly mentions their
priority over the general option under 7. For the liquid results
of strengthening see also [1.1.51](https://sanskritvidya.com/panini/1/1/51).
-/

inductive Ending where
  | para | middle | other
  deriving DecidableEq

structure Site where
  root : Base
  before : List Sound
  peak : Vowel
  coda : List String
  following : String := "sic"
  ending : Ending := .para
  withIt : Bool := false
  nit : Bool := false
  marks : List String := []

inductive Force where
  | ordinary | specific | prohibit
  deriving DecidableEq

structure Proposal where
  force : Force
  stem : List Sound
  deriving DecidableEq

structure Request where
  x : Site
  y : Proposal

def grade : Vowel → List Sound
  | .i | .longI | .e | .ai => [.v .ai]
  | .u | .longU | .o | .au => [.v .au]
  | .a | .longA => [.v .longA]
  | .rv | .longR => [.v .longA, .c "r"]
  | .lv | .longL => [.v .longA, .c "l"]

def Vrd (v : Vowel) (ss : List Sound) : Prop :=
  ((v = .a ∨ v = .longA) ∧ ss = [.v .longA]) ∨
  ((v = .i ∨ v = .longI ∨ v = .e ∨ v = .ai) ∧ ss = [.v .ai]) ∨
  ((v = .u ∨ v = .longU ∨ v = .o ∨ v = .au) ∧ ss = [.v .au]) ∨
  ((v = .rv ∨ v = .longR) ∧ ss = [.v .longA, .c "r"]) ∨
  ((v = .lv ∨ v = .longL) ∧ ss = [.v .longA, .c "l"])

theorem grade_iff (v : Vowel) (ss : List Sound) : ss = grade v ↔ Vrd v ss := by
  cases v <;> simp [Vrd, grade]

def form (x : Site) (f : Force) : Proposal :=
  let nucleus := if f == .prohibit then [Sound.v x.peak] else grade x.peak
  ⟨f, x.before ++ nucleus ++ x.coda.map Sound.c⟩

def outputs (x : Site) (b : Bool) (fs : List Force) : List Proposal :=
  if b then fs.map (form x) else []

def check (g : Site → List Proposal) (q : Request) : Bool := (g q.x).contains q.y

def Strengthened (q : Request) (f : Force) : Prop :=
  q.y.force = f ∧ ∃ ss, Vrd q.x.peak ss ∧ q.y.stem = q.x.before ++ ss ++ q.x.coda.map Sound.c

def Preserved (q : Request) : Prop :=
  q.y.force = .prohibit ∧ q.y.stem = q.x.before ++ .v q.x.peak :: q.x.coda.map Sound.c

def OptionGrade (q : Request) : Prop := Preserved q ∨ Strengthened q .ordinary

theorem check_iff (g : Site → List Proposal) (q : Request) : check g q = true ↔ q.y ∈ g q.x := by
  simp [check]

theorem formed (q : Request) (f : Force) (h : f ≠ .prohibit) :
    q.y = form q.x f ↔ Strengthened q f := by
  rcases q with ⟨x, ⟨u, ys⟩⟩
  simp [form, Strengthened, ← grade_iff, h]

theorem untouched (q : Request) : q.y = form q.x .prohibit ↔ Preserved q := by
  rcases q with ⟨x, ⟨u, ys⟩⟩
  simp [form, Preserved]

theorem ordinary_iff (q : Request) (b : Bool) :
    q.y ∈ outputs q.x b [.ordinary] ↔ b = true ∧ Strengthened q .ordinary := by
  cases b <;> simp [outputs, formed q .ordinary (by decide)]

theorem specific_iff (q : Request) (b : Bool) :
    q.y ∈ outputs q.x b [.specific] ↔ b = true ∧ Strengthened q .specific := by
  cases b <;> simp [outputs, formed q .specific (by decide)]

theorem prohibit_iff (q : Request) (b : Bool) :
    q.y ∈ outputs q.x b [.prohibit] ↔ b = true ∧ Preserved q := by
  cases b <;> simp [outputs, untouched]

theorem option_iff (q : Request) (b : Bool) :
    q.y ∈ outputs q.x b [.prohibit, .ordinary] ↔ b = true ∧ OptionGrade q := by
  cases b <;> simp [outputs, untouched, formed q .ordinary (by decide), OptionGrade]

def active (x : Site) : Bool := x.following == "sic" && x.ending == .para

def Active (x : Site) : Prop := x.following = "sic" ∧ x.ending = .para

theorem active_iff (x : Site) : active x = true ↔ Active x := by simp [active, Active]

def augmented (x : Site) : Bool := active x && x.withIt

def Augmented (x : Site) : Prop := Active x ∧ x.withIt = true

theorem augmented_iff (x : Site) : augmented x = true ↔ Augmented x := by
  simp [augmented, Augmented, active_iff]

def ik (v : Vowel) : Bool := uk v || v == .i || v == .longI

def Ik (v : Vowel) : Prop := Uk v ∨ v = .i ∨ v = .longI

theorem ik_iff (v : Vowel) : ik v = true ↔ Ik v := by simp [ik, Ik, uk_iff, or_assoc]

def finalIk (x : Site) := outputs x (active x && x.coda.isEmpty && ik x.peak) [.ordinary]

def FinalIk (q : Request) : Prop :=
  Active q.x ∧ q.x.coda = [] ∧ Ik q.x.peak ∧ Strengthened q .ordinary

def make : Site := {root := .lex "kṛñ", before := [.c "k"], peak := .rv, coda := []}

-- coverage: 7.2.1 | exactFinalIk | Strengthen final ik of the aṅga before sic followed by parasmaipada.
-- reading: 7.2.1 | exactFinalIk | Kāśikā initial grant before competing guṇa or kit and ṅit restrictions | Current segmented aṅga, immediately following formation and pada of the ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactFinalIk : RuleExact "7.2.1" (check finalIk) FinalIk := by
  refine ⟨fun q => ?_,
    ⟨⟨make, .ordinary, [.c "k", .v .longA, .c "r"]⟩, by decide⟩,
    ⟨⟨make, .ordinary, [.c "k", .v .longA]⟩, by decide⟩⟩
  simp [check_iff, finalIk, ordinary_iff, FinalIk, active_iff, ik_iff, and_assoc]

def liquid (x : Site) := outputs x (active x && x.peak == .a &&
  [["r"], ["l"]].contains x.coda) [.specific]

def Liquid (q : Request) : Prop :=
  Active q.x ∧ q.x.peak = .a ∧ (q.x.coda = ["l"] ∨ q.x.coda = ["r"]) ∧ Strengthened q .specific

def flow : Site :=
  {root := .lex "kṣar", before := [.c "k", .c "ṣ"], peak := .a, coda := ["r"], withIt := true}

-- coverage: 7.2.2 | exactLiquid | Require ā in place of a immediately before final l or r in parasmaipada sic.
-- reading: 7.2.2 | exactLiquid | Kāśikā takes anta as adjacency, excluding intervening consonants and overriding the general option | Current vowel and full coda, following suffix and pada | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactLiquid : RuleExact "7.2.2" (check liquid) Liquid := by
  refine ⟨fun q => ?_, ⟨⟨flow, .specific, [.c "k", .c "ṣ", .v .longA, .c "r"]⟩, by decide⟩,
    ⟨⟨{flow with coda := ["r","r"]}, form {flow with coda := ["r","r"]} .specific⟩, by decide⟩⟩
  simp [check_iff, liquid, specific_iff, Liquid, active_iff, and_assoc, or_comm]

def selected (x : Site) : Bool := [.lex "vad", .lex "vraj"].contains x.root

def Selected (x : Site) := x.root = .lex "vad" ∨ x.root = .lex "vraj"

theorem selected_iff (x : Site) : selected x = true ↔ Selected x := by simp [selected, Selected]

def beforeCluster (x : Site) :=
  if selected x then outputs x (active x && !x.coda.isEmpty) [.specific]
  else outputs x (active x && !x.coda.isEmpty) [.ordinary]

def BeforeCluster (q : Request) : Prop :=
  Active q.x ∧ q.x.coda ≠ [] ∧
    ((Selected q.x ∧ Strengthened q .specific) ∨ (¬Selected q.x ∧ Strengthened q .ordinary))

def speak : Site := {root := .lex "vad", before := [.c "v"], peak := .a, coda := ["d"], withIt := true}

-- coverage: 7.2.3 | exactBeforeCluster | Strengthen the last vowel before any nonempty final consonant group, specially marking vad and vraj.
-- reading: 7.2.3 | exactBeforeCluster | Kāśikā, the specific mention resists optionality and hal includes clusters before parasmaipada sic | Whole spelling, resolved lexical identity, suffix and pada | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactBeforeCluster : RuleExact "7.2.3" (check beforeCluster) BeforeCluster := by
  refine ⟨fun q => ?_, ⟨⟨speak, .specific, [.c "v", .v .longA, .c "d"]⟩, by decide⟩,
    ⟨⟨speak, form speak .ordinary⟩, by decide⟩⟩
  cases h : selected q.x <;>
    simp [check_iff, beforeCluster, BeforeCluster, ← selected_iff, h, ordinary_iff,
      specific_iff, active_iff, and_assoc]

def blockCoda (x : Site) := outputs x (augmented x && !x.coda.isEmpty) [.prohibit]

def BlockCoda (q : Request) : Prop := Augmented q.x ∧ q.x.coda ≠ [] ∧ Preserved q

-- coverage: 7.2.4 | exactBlockCoda | Suppress the ordinary consonant-final strengthening before augmented parasmaipada sic.
-- reading: 7.2.4 | exactBlockCoda | Kāśikā restricts the prohibition to halanta, before the specific exceptions and later option | Segmented aṅga, pada, actual sic and its iṭ status | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactBlockCoda : RuleExact "7.2.4" (check blockCoda) BlockCoda := by
  refine ⟨fun q => ?_, ⟨⟨flow, form flow .prohibit⟩, by decide⟩,
    ⟨⟨{make with withIt := true}, form make .prohibit⟩, by decide⟩⟩
  simp [check_iff, blockCoda, prohibit_iff, BlockCoda, augmented_iff, and_assoc]


def niFinal : Base → Bool
  | .ni _ => true
  | _ => false

theorem niFinal_iff (r : Base) : niFinal r = true ↔ ∃ k, r = .ni k := by
  cases r <;> simp [niFinal]

def endTest (cs : List String) := cs.getLast?.any (fun c => ["h", "m", "y"].contains c)

def restrict (x : Site) :=
  let ending := endTest x.coda
  let lexical := [.lex "kṣaṇ.hurt", .lex "śvas.breathe", .lex "jāgṛ", .lex "śvi"].contains x.root
  outputs x (augmented x && (ending || lexical || niFinal x.root || x.marks.contains "e"))
    [.prohibit]

def Restricted (q : Request) : Prop :=
  Augmented q.x ∧
    ((∃ cs, q.x.coda = cs ++ ["h"]) ∨ (∃ cs, q.x.coda = cs ++ ["m"]) ∨
     (∃ cs, q.x.coda = cs ++ ["y"]) ∨ q.x.root = .lex "kṣaṇ.hurt" ∨
     q.x.root = .lex "śvas.breathe" ∨ q.x.root = .lex "jāgṛ" ∨ q.x.root = .lex "śvi" ∨
     (∃ k, q.x.root = .ni k) ∨ "e" ∈ q.x.marks) ∧ Preserved q

theorem end_iff (cs : List String) :
    endTest cs = true ↔
      (∃ p, cs = p ++ ["h"]) ∨ (∃ p, cs = p ++ ["m"]) ∨ (∃ p, cs = p ++ ["y"]) := by
  simp only [endTest, ← List.getLast?_eq_some_iff]
  cases cs.getLast? <;> simp

def grow : Site :=
  {root := .lex "śvi", before := [.c "ś", .c "v"], peak := .i, coda := [], withIt := true}

-- coverage: 7.2.5 | exactRestricted | Bar vṛddhi for final h, m or y, kṣaṇ, śvas, jāgṛ, ṇyanta, śvi and edit before iṭ-sic.
-- reading: 7.2.5 | exactRestricted | Kāśikā, parasmaipada required, reaching both the consonant-final option and vowel-final strengthening | Current spelling, lexical analysis and markers, actual sic with iṭ and ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactRestricted : RuleExact "7.2.5" (check restrict) Restricted := by
  refine ⟨fun q => ?_, ⟨⟨grow, form grow .prohibit⟩, by decide⟩,
    ⟨⟨{grow with ending := .middle}, form grow .prohibit⟩, by decide⟩⟩
  simp [check_iff, restrict, prohibit_iff, Restricted, end_iff, niFinal_iff,
    augmented_iff, and_assoc, or_assoc]

/-- nit here denotes technical ṅit. The alternative branch of 1.2.3
where sic has that designation is outside this option. -/
def cover (x : Site) :=
  outputs x (augmented x && x.root == .lex "ūrṇu" && !x.nit) [.prohibit, .ordinary]

def Cover (q : Request) : Prop :=
  Augmented q.x ∧ q.x.root = .lex "ūrṇu" ∧ q.x.nit = false ∧ OptionGrade q

def wrap : Site :=
  {root := .lex "ūrṇu", before := [.v .longU, .c "r", .c "ṇ"], peak := .u, coda := [], withIt := true}

-- coverage: 7.2.6 | exactCover | Give both vṛddhi and its suppression for ūrṇu before iṭ-sic on the non-ṅit branch.
-- reading: 7.2.6 | exactCover | Kāśikā excludes the ṅit branch of 1.2.3 and retains parasmaipada | Lexical entry, segmented aṅga, actual sic, iṭ, ṅit and pada | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactCover : RuleExact "7.2.6" (check cover) Cover := by
  refine ⟨fun q => ?_, ⟨⟨wrap, .ordinary, [.v .longU, .c "r", .c "ṇ", .v .au]⟩, by decide⟩,
    ⟨⟨{wrap with nit := true}, form wrap .ordinary⟩, by decide⟩⟩
  simp [check_iff, cover, option_iff, Cover, augmented_iff, and_assoc]

/-- The test takes the final vowel before the intervening consonants.
A short a there is laghu exactly when the nonempty coda is a singleton.
An earlier a separated by a vowel does not qualify. -/
def light (x : Site) :=
  outputs x (augmented x && x.before.head?.any consonant && x.peak == .a &&
    x.coda.length == 1) [.prohibit, .ordinary]

def Light (q : Request) : Prop :=
  Augmented q.x ∧ (∃ c ss, q.x.before = .c c :: ss) ∧ q.x.peak = .a ∧
    (∃ c, q.x.coda = [c]) ∧ OptionGrade q

theorem initial_iff (ss : List Sound) :
    ss.head?.any consonant = true ↔ ∃ c rest, ss = .c c :: rest := by
  match ss with
  | [] | .v _ :: _ | .c _ :: _ => simp [consonant]

def noise : Site :=
  {root := .lex "kaṇ", before := [.c "k"], peak := .a, coda := ["ṇ"], withIt := true}

-- coverage: 7.2.7 | exactLight | Permit ā or preserved light a of a consonant-initial aṅga before a single consonant and iṭ-sic.
-- reading: 7.2.7 | exactLight | Kāśikā general option with parasmaipada, before the specific overrides of 2, 3 and 5 | Complete current spelling with its last vowel, following suffix, iṭ and pada | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactLight : RuleExact "7.2.7" (check light) Light := by
  refine ⟨fun q => ?_, ⟨⟨noise, .ordinary, [.c "k", .v .longA, .c "ṇ"]⟩, by decide⟩,
    ⟨⟨{noise with coda := ["k", "ṣ"]}, form {noise with coda := ["k", "ṣ"]} .ordinary⟩,
      by decide⟩⟩
  simp [check_iff, light, option_iff, Light, augmented_iff, initial_iff,
    List.length_eq_one_iff, and_assoc]

/-- Resolve the overlapping proposals specifically at sites of 7.
Only the specifically marked part of 3 can preempt the option. -/
def resolveLight (x : Site) : List Proposal :=
  if (light x).isEmpty then []
  else if !(restrict x).isEmpty then restrict x
  else if !(liquid x).isEmpty then liquid x
  else if selected x then beforeCluster x
  else light x

example :
    resolveLight noise = [form noise .prohibit, form noise .ordinary] ∧
    resolveLight speak = [form speak .specific] ∧
    resolveLight flow = [form flow .specific] ∧
    (let x : Site := {noise with root := .lex "vam.expel", before := [.c "v"], coda := ["m"]}
     resolveLight x = [form x .prohibit]) ∧
    resolveLight {noise with before := []} = [] := by decide

end Panini.Certified.AugmentBans

