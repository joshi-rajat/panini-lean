import Std

/-!
# Aṣṭādhyāyī 3.3.4–23 • future clauses, purposive complements and ghañ

Text and numbering follow the pinned sūtrapāṭha
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

The interpretation and test cases follow the Kāśikāvṛtti, ad 3.3.4–23
https://ashtadhyayi.com/kashika/12
https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/तृतीयः_पादः

These selectors take already analyzed senses, lexical identities and syntactic
relations as input. Lists contain local alternatives in display order. Rejection
only excludes a route in this fragment. The model omits competing rules outside
the stated comparisons, Vedic extensions, and most surface realization.
-/

namespace Panini.Batch.B049

/-!
## Finite future readings

One tick is half a muhūrta. The nonempty list represents the possible delays
expressed by one clause, counted from now. Zero denotes the present. For
3.3.15, the last tick within today is a parameter. The mixed case reflects
the Kāśikā's *adya śvo vā*. No calendrical conversion, lamentation usage or
inference from the speaker's actual date is attempted.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.15.htm

The cues are exclusive here. A conditional cue describes the antecedent,
and the speech act belongs to its consequent. The incentive case records
the object sought and the object from which a promised reward follows by
their referent numbers. Question stems are normalized before inflection.
-/

structure Forecast where
  first : Nat
  others : List Nat := []
  deriving Repr

def delays (t : Forecast) : List Nat := t.first :: t.others

def beyond (t : Forecast) (limit : Nat) : Bool :=
  (delays t).all (fun d => decide (limit < d))

theorem beyond_iff (t : Forecast) (limit : Nat) :
    beyond t limit = true ↔ ∀ d ∈ delays t, limit < d := by
  simp [beyond, List.all_eq_true]

inductive Lakara where
  | lat | lrt | lut | ling
  deriving DecidableEq, Repr

inductive Act where
  | instruction | assertion
  deriving DecidableEq, Repr

inductive Cue where
  | plain
  | word (lemma : String) (particle : Bool)
  | question (stem : String) (seeking : Bool)
  | incentive (wanted : Option Nat) (basis : Nat)
  | antecedent (consequent : Act)
  deriving Repr

def regular (t : Forecast) (lastToday : Nat) : Lakara :=
  if beyond t lastToday then .lut else .lrt

/-- The ordinary future is retained in the optional cases. A single time
reading has one regular alternative. Different time readings of the same
question can thus display either lṛṭ or luṭ alongside laṭ. -/
def finite (t : Forecast) (lastToday : Nat) (cue : Cue) : List Lakara :=
  let base := regular t lastToday
  if beyond t 0 then
    match cue with
    | .plain => [base]
    | .word w p =>
        if p ∧ w ∈ ["yāvat", "purā"] then [.lat]
        else if w ∈ ["kadā", "karhi"] then [.lat, base]
        else [base]
    | .question s seeking =>
        if seeking ∧ s ∈ ["kim", "katara", "katama"] then [.lat, base]
        else [base]
    | .incentive wanted basis =>
        if wanted = some basis then [.lat, base] else [base]
    | .antecedent .assertion => [base]
    | .antecedent .instruction =>
        if beyond t 2 then [.ling, .lat, base] else [.lat, base]
  else []

theorem excludes_now (t : Forecast) (lastToday : Nat) (cue : Cue)
    (now : 0 ∈ delays t) : finite t lastToday cue = [] := by
  have h : beyond t 0 ≠ true := fun he => Nat.lt_irrefl _ ((beyond_iff t 0).mp he 0 now)
  simp [finite, h]

theorem regular_ne_lat (t : Forecast) (lastToday : Nat) :
    regular t lastToday ≠ .lat := by
  unfold regular
  split <;> decide

-- coverage: 3.3.4 | particle_split | Future yāvat and purā force laṭ as particles only, with homonyms retaining the regular future.
theorem particle_split (t : Forecast) (l : Nat) (h : beyond t 0 = true)
    (w : String) (hw : w ∈ ["yāvat", "purā"]) :
    finite t l (.word w true) = [.lat] ∧
    finite t l (.word w false) = [regular t l] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> simp [finite, h]

-- coverage: 3.3.5 | temporal_adverbs | Kadā and karhi add laṭ to whichever ordinary future the forecast selects.
theorem temporal_adverbs (t : Forecast) (l : Nat) (h : beyond t 0 = true)
    (w : String) (hw : w ∈ ["kadā", "karhi"]) :
    finite t l (.word w true) = [.lat, regular t l] ∧ regular t l ≠ .lat := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> simp [finite, h, regular_ne_lat]

-- coverage: 3.3.6 | question_iff | In future interrogatives laṭ requires both desire to obtain and a kim, katara or katama stem.
theorem question_iff (t : Forecast) (l : Nat) (s : String) (wants : Bool)
    (h : beyond t 0 = true) :
    .lat ∈ finite t l (.question s wants) ↔
      wants = true ∧ (s = "kim" ∨ s = "katara" ∨ s = "katama") := by
  have hn := (regular_ne_lat t l).symm
  simp [finite, h]
  split <;> simp_all

-- coverage: 3.3.7 | reward_iff | A promised benefit based on the very item sought allows laṭ without an interrogative.
theorem reward_iff (t : Forecast) (l : Nat) (wanted : Option Nat) (basis : Nat)
    (h : beyond t 0 = true) :
    .lat ∈ finite t l (.incentive wanted basis) ↔ wanted = some basis := by
  have hn := (regular_ne_lat t l).symm
  by_cases same : wanted = some basis <;> simp [finite, h, same, hn]

-- coverage: 3.3.8 | instruction_condition | A future antecedent retains its regular tense and allows laṭ exactly for an instructional consequent among the two acts.
theorem instruction_condition (t : Forecast) (l : Nat) (a : Act)
    (h : beyond t 0 = true) :
    regular t l ∈ finite t l (.antecedent a) ∧
    (.lat ∈ finite t l (.antecedent a) ↔ a = .instruction) := by
  have hn := (regular_ne_lat t l).symm
  cases a <;> cases ht : beyond t 2 <;> simp [finite, h, ht, hn]

-- coverage: 3.3.9 | optative_threshold | An instructional condition adds liṅ precisely when every possible delay exceeds one muhūrta.
theorem optative_threshold (t : Forecast) (l : Nat) (a : Act)
    (h : beyond t 0 = true) :
    .ling ∈ finite t l (.antecedent a) ↔
       a = .instruction ∧ ∀ d ∈ delays t, 2 < d := by
  have hn : Lakara.ling ≠ regular t l := by
    unfold regular
    split <;> decide
  rw [← beyond_iff]
  cases a <;> cases ht : beyond t 2 <;> simp [finite, h, ht, hn]

-- coverage: 3.3.15 | later_day_iff | Plain future luṭ requires exclusion of every same-day alternative, including a mixed today-or-tomorrow forecast.
theorem later_day_iff (t : Forecast) (l : Nat) :
    .lut ∈ finite t l .plain ↔ ∀ d ∈ delays t, l < d := by
  by_cases h : beyond t l = true
  · have hf : beyond t 0 = true :=
      (beyond_iff t 0).mpr fun d hd => Nat.lt_of_le_of_lt (Nat.zero_le l)
        ((beyond_iff t l).mp h d hd)
    rw [← beyond_iff]
    simp [finite, regular, hf, h]
  · rw [← beyond_iff]
    cases hf : beyond t 0 <;> simp [finite, regular, hf, h]

example : finite ⟨2, []⟩ 8 (.antecedent .instruction) = [.lat, .lrt] ∧
    finite ⟨3, []⟩ 8 (.antecedent .instruction) = [.ling, .lat, .lrt] ∧
    finite ⟨3, [2]⟩ 8 (.antecedent .instruction) = [.lat, .lrt] := by decide

example : finite ⟨4, []⟩ 3 (.word "kadā" true) = [.lat, .lut] ∧
    finite ⟨4, [3]⟩ 3 (.word "kadā" true) = [.lat, .lrt] ∧
    finite ⟨1, []⟩ 3 (.question "kim" false) = [.lrt] ∧
    finite ⟨1, []⟩ 3 (.question "katham" true) = [.lrt] := by decide

/-!
## Sat substitution at 3.3.14

Following the Kāśikā and the Mahābhāṣya on 3.3.14, use obligatory
substitution for agreement with a non-nominative. The other modeled
case is ordinary optional use, excluding address and other special cases.
The pada is supplied, as in the corresponding laṭ substitutions.
https://ashtadhyayi.com/bhashya/38?scroll=bhashya-33014
-/

inductive Pada where
  | parasmai | atmane
  deriving DecidableEq, Repr

inductive Sat where
  | satr | sanac
  deriving DecidableEq, Repr

inductive Position where
  | ordinary | obliqueAgreement
  deriving DecidableEq, Repr

inductive Output where
  | finite (k : Lakara)
  | participle (s : Sat)
  deriving DecidableEq, Repr

def satFor : Pada → Sat
  | .parasmai => .satr
  | .atmane => .sanac

def substitute (p : Pada) (position : Position) : Lakara → List Output
  | .lrt =>
    match position with
    | .ordinary => [.finite .lrt, .participle (satFor p)]
    | .obliqueAgreement => [.participle (satFor p)]
  | k => [.finite k]

theorem sat_mem (p : Pada) (pos : Position) (k : Lakara) (s : Sat) :
    .participle s ∈ substitute p pos k ↔ k = .lrt ∧ s = satFor p := by
  cases k <;> cases pos <;> simp [substitute]

-- coverage: 3.3.14 | sat_substitution | Only lṛṭ supplies the pada-matched sat participle, with finite lṛṭ retained only in ordinary position.
theorem sat_substitution (ks : List Lakara) (p : Pada) (pos : Position) (s : Sat) :
    (.participle s ∈ ks.flatMap (substitute p pos) ↔ .lrt ∈ ks ∧ s = satFor p) ∧
    (.finite .lrt ∈ ks.flatMap (substitute p pos) ↔ .lrt ∈ ks ∧ pos = .ordinary) := by
  have retain (k : Lakara) : .finite .lrt ∈ substitute p pos k ↔
      k = .lrt ∧ pos = .ordinary := by
    cases k <;> cases pos <;> simp [substitute]
  simp [List.mem_flatMap, sat_mem, retain, ← and_assoc]

example :
    (finite ⟨3, []⟩ 5 (.antecedent .instruction)).flatMap
      (substitute .parasmai .obliqueAgreement) =
      [.finite .ling, .finite .lat, .participle .satr] ∧
    (finite ⟨7, []⟩ 5 .plain).flatMap (substitute .atmane .ordinary) =
      [.finite .lut] := by decide

/-!
## The ghañ section, 3.3.16–23

This is a comparison with two background competitors, ac and ap
(3.3.56–57). It is restricted to the listed roots and excludes independent
exceptions, especially 3.3.24–55 and 3.3.58 onward. Thus a weak result only
reports the competitor in this comparison. For instance pra + dru requires
a further rule. Base combinations presuppose a valid lexical analysis.

We follow the restriction of agentive spṛś to affliction noted in the
vārttika on 3.3.16 and take the enduring sense alone for 3.3.17. In
3.3.19 we model the conventional-name use, omitting the additional,
lexically limited non-name uses of ca. Here 3.3.20 includes both counted
and unit-measured amounts and only competes with ac and ap.
The root in the measurement example is kṝ 'scatter' (vikṣepe),
with long ṝ. The short ṛ of sṛ is outside the default ap rule.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.57.htm

Kāśikā and Nyāsa on 3.3.19–20
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.19.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.20.htm
Agent readings and the spṛś proviso in Puṣpā Dīkṣita's exposition
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/dhAtu-prakriyA/articles/dIxita-puShpA/3_kRdanta-prakaraNa/137_tRtIyAdhyAye_tRtIya_pAda/
Kāśikā and Vasu on prefixed ru, yu, dru, du
https://ashtadhyayi.github.io/suutra/3.3/3.3.23/?transliteration_target=tirhuta_maithili
https://www.ashtadhyayi.com/vasu_english/12?scroll=vasu_english-33022
-/

inductive Root where
  | pad | ruj | vish | sprsh | sr
  | pac | tyaj | asThrow | ci | krrScatter
  | iStudy | iGo | ru | yu | dru | du
  deriving DecidableEq, Repr

inductive Preverb where
  | sam | upa | adhi | ni | pra
  deriving DecidableEq, Repr

structure Base where
  root : Root
  preverb : Option Preverb := none
  deriving DecidableEq, Repr

inductive Role where
  | agent | object | instrument | recipient | source | locus
  deriving DecidableEq, Repr

inductive Quality where
  | ordinary | enduring | affliction
  deriving DecidableEq, Repr

inductive Meaning where
  | action
  | participant (role : Role) (conventional : Bool) (quality : Quality)
  deriving DecidableEq, Repr

inductive Amount where
  | count (number : Nat)
  | unit (name : String)
  deriving Repr

inductive Nominal where
  | ghan | ac | ap
  deriving DecidableEq, Repr

inductive Ending where
  | consonant | shortI | shortR | longR | u
  deriving DecidableEq, Repr

def ending : Root → Ending
  | .iStudy | .iGo | .ci => .shortI
  | .sr => .shortR
  | .krrScatter => .longR
  | .ru | .yu | .dru | .du => .u
  | _ => .consonant

def background (r : Root) : Nominal :=
  match ending r with
  | .consonant | .shortR => .ghan
  | .shortI => .ac
  | .u | .longR => .ap

def agentLicense (r : Root) (q : Quality) : Bool :=
  match r with
  | .pad | .ruj | .vish => true
  | .sprsh => decide (q = .affliction)
  | .sr => decide (q = .enduring)
  | _ => false

/-- Shared by bhāva and the modeled non-agent designations. The
measure override is independent of the root and preverb restrictions. -/
def actionSuffix (b : Base) (amount : Option Amount) : Nominal :=
  if amount.isSome then .ghan
  else
    match b.root with
    | .iStudy => .ghan
    | .ru => if b.preverb.isSome then .ghan else background b.root
    | .yu | .dru | .du =>
        if b.preverb = some .sam then .ghan else background b.root
    | _ => background b.root

def nominal (b : Base) (m : Meaning) (amount : Option Amount) : Option Nominal :=
  match m with
  | .action => some (actionSuffix b amount)
  | .participant .agent _ q =>
      if agentLicense b.root q then some .ghan else none
  | .participant _ true _ => some (actionSuffix b amount)
  | .participant _ false _ => none

-- coverage: 3.3.16 | agent_roots | In the non-enduring agent cases only pad, ruj, viś and afflictive spṛś get ghañ in this fragment.
theorem agent_roots (b : Base) (q : Quality) (n : Bool) (h : q ≠ .enduring) :
    nominal b (.participant .agent n q) none = some .ghan ↔
      b.root = .pad ∨ b.root = .ruj ∨ b.root = .vish ∨
      (b.root = .sprsh ∧ q = .affliction) := by
  cases hr : b.root <;> simp [nominal, hr, agentLicense, h]

-- coverage: 3.3.17 | enduring_sr | Agentive sṛ gets ghañ in the enduring sense alone. Action-denoting sṛ gets ghañ independently in the limited background comparison.
theorem enduring_sr (p : Option Preverb) (q : Quality) (n : Bool) :
    (nominal ⟨.sr, p⟩ (.participant .agent n q) none = some .ghan ↔
      q = .enduring) ∧
    nominal ⟨.sr, p⟩ .action none = some .ghan := by
  simp [nominal, agentLicense, actionSuffix, background, ending]

-- coverage: 3.3.18 | consonant_action | Action nouns from the represented consonant-final roots select ghañ without any naming or measurement requirement.
theorem consonant_action (b : Base) (h : ending b.root = .consonant) :
    nominal b .action none = some .ghan := by
  cases hr : b.root <;> simp [hr, ending] at h <;>
    simp [nominal, actionSuffix, hr, background, ending]

-- coverage: 3.3.19 | nonagent_names | Conventional non-agent designations inherit the action suffix, with ghañ on the modeled consonant finals.
theorem nonagent_names (b : Base) (r : Role) (n : Bool) (q : Quality)
    (hr : r ≠ .agent) (hb : ending b.root = .consonant) :
    nominal b (.participant r n q) none = some .ghan ↔ n = true := by
  have ha := consonant_action b hb
  cases r <;> cases n <;> simp_all [nominal]

/-- Prāsa as an object name. Changing either semantic condition blocks
this route, even though the root and its preverb remain identical. -/
example : let b : Base := ⟨.asThrow, some .pra⟩
    nominal b (.participant .object true .ordinary) none = some .ghan ∧
    nominal b (.participant .agent true .ordinary) none = none ∧
    nominal b (.participant .object false .ordinary) none = none := by decide

-- coverage: 3.3.20 | measured_override | Count and unit readings override the ac and ap competitors for all represented action and named non-agent bases.
theorem measured_override (b : Base) (a : Amount) (r : Role) (hr : r ≠ .agent) :
    nominal b .action (some a) = some .ghan ∧
    nominal b (.participant r true .ordinary) (some a) = some .ghan := by
  cases r <;> simp_all [nominal, actionSuffix]

example :
    nominal ⟨.ci, some .ni⟩ .action none = some .ac ∧
    nominal ⟨.ci, some .ni⟩ .action (some (.count 1)) = some .ghan ∧
    nominal ⟨.krrScatter, none⟩ .action none = some .ap ∧
    nominal ⟨.krrScatter, none⟩ .action (some (.count 2)) = some .ghan := by decide

-- coverage: 3.3.21 | study_root | Study-root iṅ overrides its short-i competitor for action and named non-agent uses, unlike ordinary iṇ.
theorem study_root (p : Option Preverb) (r : Role) (hr : r ≠ .agent) :
    background .iStudy = .ac ∧
    nominal ⟨.iStudy, p⟩ .action none = some .ghan ∧
    nominal ⟨.iStudy, p⟩ (.participant r true .ordinary) none = some .ghan ∧
    nominal ⟨.iGo, p⟩ .action none = some .ac := by
  cases r <;> simp_all [nominal, actionSuffix, background, ending]

-- coverage: 3.3.22 | ru_preverb | Without measurement, any represented preverb gives ru ghañ for action nouns while bare ru has ap.
theorem ru_preverb (p : Option Preverb) :
    (nominal ⟨.ru, p⟩ .action none = some .ghan ↔ ∃ u, p = some u) ∧
    (nominal ⟨.ru, p⟩ .action none = some .ap ↔ p = none) := by
  cases p <;> simp [nominal, actionSuffix, background, ending]

-- coverage: 3.3.23 | sam_group | For yu, dru and du, sam overrides ap in action and object-name uses, in contrast with the bare roots.
theorem sam_group (r : Root) (h : r ∈ [Root.yu, .dru, .du]) :
    nominal ⟨r, some .sam⟩ .action none = some .ghan ∧
    nominal ⟨r, some .sam⟩ (.participant .object true .ordinary) none = some .ghan ∧
    nominal ⟨r, none⟩ .action none = some .ap := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

/-- A small stem realization for the short-u group. The shared surface
step uses āv before a for ghañ and av before a for ap. We write saṃ-
before each consonant. Accent, later alternations and inflection are omitted. -/
def preverbText : Option Preverb → String
  | none => ""
  | some .sam => "saṃ"
  | some .upa => "upa"
  | some .adhi => "adhi"
  | some .ni => "ni"
  | some .pra => "pra"

def uStem (b : Base) (m : Meaning) : Option String := do
  let onset ← match b.root with
    | .ru => some "r"
    | .yu => some "y"
    | .dru => some "dr"
    | .du => some "d"
    | _ => none
  let suffix ← nominal b m none
  let grade ← match suffix with
    | .ghan => some "āv"
    | .ap => some "av"
    | .ac => none
  return preverbText b.preverb ++ onset ++ grade ++ "a"

theorem short_u_examples :
    uStem ⟨.ru, none⟩ .action = some "rava" ∧
    uStem ⟨.ru, some .upa⟩ .action = some "uparāva" ∧
    uStem ⟨.yu, some .pra⟩ .action = some "prayava" ∧
    uStem ⟨.yu, some .sam⟩ (.participant .object true .ordinary) = some "saṃyāva" ∧
    uStem ⟨.dru, some .sam⟩ .action = some "saṃdrāva" ∧
    uStem ⟨.du, some .sam⟩ .action = some "saṃdāva" ∧
    uStem ⟨.yu, some .sam⟩ (.participant .agent true .ordinary) = none := by decide

/-!
## A future action as the purpose of another, 3.3.10–13

The governor has a purpose referent, if any. Its being an activity is a
separate condition. This distinguishes going in order to eat from a thing
used for begging, and intended ends from accidental results. The role of a
nominal upapada belongs to the goal verb. We follow the Kāśikā on 3.3.12
in having aṇ displace ṇvul on the agent branch. For 3.3.11 the only
bhāvavacana branch is the action noun family computed above, with its own
base restrictions. No object case, dative realization or coreference of
agents is computed.

Kāśikā and Nyāsa on intention and on the re-use of action affixes
https://ashtadhyayi.com/sutraani/3/3/10
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.11.htm
https://ashtadhyayi.com/kashika/12?scroll=kashika-33012
-/

inductive Governor where
  | activity (aim : Option Nat)
  | thing (aim : Option Nat)
  deriving DecidableEq, Repr

structure Link where
  governor : Governor
  goal : Nat
  upapada : Option Role
  base : Base
  deriving Repr

inductive AgentSuffix where
  | nvul | an
  deriving DecidableEq, Repr

inductive Reading where
  | finite (k : Lakara)
  | tumun
  | agent (a : AgentSuffix)
  | bhava (a : Nominal)
  deriving DecidableEq, Repr

def purposeAgent (u : Option Role) : AgentSuffix :=
  if u = some .object then .an else .nvul

def clause (t : Forecast) (l : Nat) (c : Link) : List Reading :=
  (finite t l .plain).map Reading.finite ++
    if beyond t 0 ∧ c.governor = .activity (some c.goal) then
      [.tumun, .agent (purposeAgent c.upapada), .bhava (actionSuffix c.base none)]
    else []

-- coverage: 3.3.10 | purpose_pair | Tumun and agentive ṇvul occur together exactly for a future intentional goal governed by an activity without an object upapada.
theorem purpose_pair (t : Forecast) (l : Nat) (c : Link) :
    (.tumun ∈ clause t l c ∧ .agent .nvul ∈ clause t l c) ↔
      (∀ d ∈ delays t, 0 < d) ∧ c.governor = .activity (some c.goal) ∧
      c.upapada ≠ some .object := by
  rw [← beyond_iff]
  by_cases hf : beyond t 0 = true <;>
    by_cases hg : c.governor = .activity (some c.goal) <;>
    by_cases ho : c.upapada = some .object <;>
    simp [clause, purposeAgent, hf, hg, ho]

-- coverage: 3.3.11 | inherited_bhava | A future purposive action noun inherits exactly the suffix of the same unmeasured bhāva base in the local comparison.
theorem inherited_bhava (t : Forecast) (l : Nat) (c : Link) (a : Nominal) :
    .bhava a ∈ clause t l c ↔
      (∀ d ∈ delays t, 0 < d) ∧ c.governor = .activity (some c.goal) ∧
      nominal c.base .action none = some a := by
  rw [← beyond_iff]
  by_cases hf : beyond t 0 = true <;>
    by_cases hg : c.governor = .activity (some c.goal) <;>
    simp [clause, nominal, hf, hg, eq_comm]

-- coverage: 3.3.12 | object_override | On the agent branch aṇ displaces ṇvul only in the joint presence of an object upapada and the intended future action.
theorem object_override (t : Forecast) (l : Nat) (c : Link) :
    (.agent .an ∈ clause t l c ∧ .agent .nvul ∉ clause t l c) ↔
      (∀ d ∈ delays t, 0 < d) ∧ c.governor = .activity (some c.goal) ∧
      c.upapada = some .object := by
  rw [← beyond_iff]
  by_cases hf : beyond t 0 = true <;>
    by_cases hg : c.governor = .activity (some c.goal) <;>
    by_cases ho : c.upapada = some .object <;>
    simp [clause, purposeAgent, hf, hg, ho]

theorem finite_preserved (t : Forecast) (l : Nat) (c : Link) (k : Lakara) :
    .finite k ∈ clause t l c ↔ k ∈ finite t l .plain := by
  by_cases h : beyond t 0 ∧ c.governor = .activity (some c.goal) <;>
    simp [clause, h]

-- coverage: 3.3.13 | simple_future | In purpose and residual clauses alike, lṛṭ survives precisely for a future forecast with a same-day possibility.
theorem simple_future (t : Forecast) (l : Nat) (c : Link) :
    .finite .lrt ∈ clause t l c ↔
      (∀ d ∈ delays t, 0 < d) ∧ ∃ d ∈ delays t, d ≤ l := by
  have h : (∃ d ∈ delays t, d ≤ l) ↔ ¬ beyond t l = true := by
    simp [beyond_iff]
  rw [finite_preserved, ← beyond_iff, h]
  cases hf : beyond t 0 <;> cases hl : beyond t l <;>
    simp [finite, regular, hf, hl]

/-- The same nominal goal as an intended action, an unintended outcome,
and a purpose of a thing. Changing the object role changes the agent
suffix alone. -/
example :
    let c : Link := ⟨.activity (some 8), 8, none, ⟨.pac, none⟩⟩
    let t : Forecast := ⟨1, []⟩
    clause t 5 c = [.finite .lrt, .tumun, .agent .nvul, .bhava .ghan] ∧
    clause t 5 {c with goal := 9} = [.finite .lrt] ∧
    clause t 5 {c with governor := .thing (some 8)} = [.finite .lrt] ∧
    clause t 5 {c with upapada := some .object} =
      [.finite .lrt, .tumun, .agent .an, .bhava .ghan] ∧
    clause ⟨0, []⟩ 5 c = [] := by decide

end Panini.Batch.B049
