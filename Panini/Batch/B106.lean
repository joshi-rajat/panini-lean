import Std

/-!
# Selected taddhita environments of Aṣṭādhyāyī 5.2.80–99

Sūtras and numbering from the project's pinned ashtadhyayi-com/data
(1ad4bfdf66bf73763e4be689d37382e46288bfe4, sutraani/data.txt).
Readings and examples below follow the Kāśikāvṛtti on the corresponding
sūtras at https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/
(open 5.2.80.htm through 5.2.99.htm; some *other* commentaries on those
pages have offset numbering). Individual notes specify narrower readings.

The functions take analyzed contexts. Person numbers identify participants,
case labels refer to the supporting analysis, and lists of strings give
separate compound members in IAST. Results are local affix choices or
unaccented stems. An empty result only withholds this particular derivation.
No parsing, full gaṇa inventory, accent, general phonology or subsequent
inflection is claimed.
-/

namespace Panini.Batch.B106

inductive Vibhakti where
  | nom | acc | instr | gen | loc | other
  deriving DecidableEq, Repr

inductive Affix where
  | kan | «añ» | ini | «ṭhan» | matup | lac | ilac
  deriving DecidableEq, Repr

/-- Only used for the examples with final short a. -/
def replaceA (s ending : String) : String := s.dropRight 1 ++ ending

/-! ## 5.2.80–83. Environments for kan and a special food name. -/

/-- Kāśikā 5.2.80 reads ud-gataṃ mano yasya. The list records
(owner, thing gone out) pairs. The stipulated stem is taken as a unit. -/
def eager (particle : String) (departures : List (Nat × String)) (person : Nat) :
    Option String :=
  if particle = "ud" ∧ (person, "manas") ∈ departures then some "utka" else none

-- coverage: 5.2.80 | eager_iff | Stipulated utka requires ud and the relevant person's manas as theme of departure.
theorem eager_iff (p : String) (ds : List (Nat × String)) (x : Nat) :
    eager p ds x = some "utka" ↔ p = "ud" ∧ (x, "manas") ∈ ds := by
  simp [eager]

example : eager "ud" [(2, "manas"), (1, "putra")] 1 = none := by decide

/-- Kāśikā 5.2.81 and the Nyāsa distinguish day, cause, and effect.
The nominative in uṣṇaṃ kāryam asya is the Nyāsa's reading.
Only the six illustrative fever names are modeled. -/
def feverBases : Vibhakti → List String
  | .loc => ["dvitīya", "caturtha"]
  | .instr => ["viṣapuṣpa", "kāśapuṣpa"]
  | .nom => ["uṣṇa", "śīta"]
  | _ => []

def feverAffix (base : String) (c : Vibhakti) (referent : String) (naming : Bool) :
    Option Affix :=
  if naming ∧ referent = "jvara" ∧ base ∈ feverBases c then some .kan else none

-- coverage: 5.2.81 | fever_cases | For six fever designations kan requires the case appropriate to time, cause or effect.
theorem fever_cases (b r : String) (c : Vibhakti) (n : Bool) :
    feverAffix b c r n = some .kan ↔
    n = true ∧ r = "jvara" ∧
      ((c = .loc ∧ b ∈ ["dvitīya", "caturtha"]) ∨
       (c = .instr ∧ b ∈ ["viṣapuṣpa", "kāśapuṣpa"]) ∨
       (c = .nom ∧ b ∈ ["uṣṇa", "śīta"])) := by
  cases c <;> simp [feverAffix, feverBases] <;>
    exact fun _ _ => Decidable.or_iff_not_imp_left.symm

example : feverAffix "śīta" .instr "jvara" true = none ∧
    feverAffix "dvitīya" .loc "jvara" false = none ∧
    feverAffix "dvitīya" .loc "jvara" true = some .kan := by decide

/-- Kāśikā 5.2.82–83. The list counts equal food portions at a full moon.
A strict majority is our sufficient concrete model for prāya (abundance).
Only two cake names and kulmāṣa are included. The vaṭaka supplement is outside
this vocabulary. -/
structure Feast where
  portions : List String
  source : Vibhakti
  target : Vibhakti
  naming : Bool

def foodAffix (b : String) (f : Feast) : Option Affix :=
  if f.naming ∧ f.source = .nom ∧ f.target = .loc ∧
      f.portions.length < 2 * f.portions.count b then
    if b = "kulmāṣa" then some .«añ»
    else if b ∈ ["guḍāpūpa", "tilāpūpa"] then some .kan else none
  else none

-- coverage: 5.2.82 | cake_majority | In locative naming from a nominative cake base kan requires a strict majority of the modeled portions.
theorem cake_majority (b : String) (f : Feast) (hb : b ∈ ["guḍāpūpa", "tilāpūpa"]) :
    foodAffix b f = some .kan ↔ f.naming = true ∧ f.source = .nom ∧ f.target = .loc ∧
      f.portions.length < 2 * f.portions.count b := by
  have ne : b ≠ "kulmāṣa" := by
    rintro rfl
    exact (by decide : "kulmāṣa" ∉ ["guḍāpūpa", "tilāpūpa"]) hb
  simp [foodAffix, ne, hb]

-- coverage: 5.2.83 | kulmasa_exception | Kulmāṣa takes añ under the same food and naming conditions and never kan in this model.
theorem kulmasa_exception (f : Feast) :
    (foodAffix "kulmāṣa" f = some .«añ» ↔
      f.naming = true ∧ f.source = .nom ∧ f.target = .loc ∧
      f.portions.length < 2 * f.portions.count "kulmāṣa") ∧
    foodAffix "kulmāṣa" f ≠ some .kan := by
  simp [foodAffix]

example :
    foodAffix "tilāpūpa" ⟨["tilāpūpa", "kulmāṣa"], .nom, .loc, true⟩ = none ∧
    foodAffix "kulmāṣa" ⟨["tilāpūpa", "kulmāṣa", "kulmāṣa"], .nom, .loc, true⟩ =
      some .«añ» := by decide

/-! ## 5.2.84–88. Student names and the agent reading of anena. -/

inductive Act where
  | study | eat | make | travel | drink | sacrifice | complete | read | hear
  deriving DecidableEq, Repr

/-- Selected kta stems are lexical input. No kṛt derivation is assumed here. -/
def Act.past : Act → String
  | .study => "adhīta"
  | .eat => "bhukta"
  | .make => "kṛta"
  | .travel => "gata"
  | .drink => "pīta"
  | .sacrifice => "iṣṭa"
  | .complete => "pūrta"
  | .read => "paṭhita"
  | .hear => "śruta"

structure Event where
  actor : Nat
  act : Act
  object : String
  day : Nat

/-- The Kāśikā and Laghu-Siddhānta-Kaumudī on 5.2.84 allow chāndasa
alongside the stipulated śrotriya. Both are returned as stems. -/
def student (e : Event) (objCase : Vibhakti) (who : Nat) : List String :=
  if who = e.actor ∧ e.act = .study ∧ e.object = "chandas" ∧ objCase = .acc then
    ["śrotriya", "chāndasa"]
  else []

-- coverage: 5.2.84 | student_options | Both named alternatives require the student as actor and accusative chandas as study object.
theorem student_options (e : Event) (c : Vibhakti) (x : Nat) (s : String) :
    s ∈ student e c x ↔
      (x = e.actor ∧ e.act = .study ∧ e.object = "chandas" ∧ c = .acc) ∧
      (s = "śrotriya" ∨ s = "chāndasa") := by
  unfold student
  split <;> simp_all

/-- A sample of five entries from the Kāśikā's list on 5.2.88. -/
def ishtadi : List String := ["iṣṭa", "pūrta", "paṭhita", "śruta", "adhīta"]

/-- Events offered for agent derivation have already happened.
The Kāśikā's same-time qualification on 5.2.85 uses today versus tomorrow.
For 'before' we restrict to strictly earlier days. The 5.2.87 compounds
are limited to kṛta and bhukta as first member. -/
def agentAffixes (e : Event) (who today : Nat) (c : Vibhakti)
    (members : List String) : List Affix :=
  if who = e.actor ∧ c = .instr then
    match members with
    | [w] =>
      if w = "śrāddha" then
        if e.act = .eat ∧ e.object = w ∧ e.day = today then [.ini, .«ṭhan»] else []
      else if w = "pūrva" then
        if e.day < today then [.ini] else []
      else if w = e.act.past ∧ w ∈ ishtadi then [.ini] else []
    | [w, z] =>
      if w = e.act.past ∧ w ∈ ["kṛta", "bhukta"] ∧ z = "pūrva" ∧
          e.day < today then [.ini] else []
    | _ => []
  else []

-- coverage: 5.2.85 | shraddha_pair | Both ini and ṭhan for the same-day eater of the śrāddha meal under the instrumental agent reading.
theorem shraddha_pair (e : Event) (x t : Nat) (c : Vibhakti) :
    agentAffixes e x t c ["śrāddha"] = [.ini, .«ṭhan»] ↔
      (x = e.actor ∧ c = .instr) ∧
      e.act = .eat ∧ e.object = "śrāddha" ∧ e.day = t := by
  by_cases h : x = e.actor ∧ c = .instr <;> simp [agentAffixes, h]

-- coverage: 5.2.86 | bare_purva | Bare pūrva licenses ini for the instrumental agent of any modeled earlier-day act.
theorem bare_purva (e : Event) (x t : Nat) (c : Vibhakti) :
    agentAffixes e x t c ["pūrva"] = [.ini] ↔
      (x = e.actor ∧ c = .instr) ∧ e.day < t := by
  have ne : "pūrva" ≠ "śrāddha" := by decide
  by_cases h : x = e.actor ∧ c = .instr <;> simp [agentAffixes, ne, h]

-- coverage: 5.2.87 | compound_purva | The two-member extension matches an earlier act's kṛta or bhukta followed by pūrva.
theorem compound_purva (e : Event) (x t : Nat) (c : Vibhakti) (u v : String) :
    agentAffixes e x t c [u, v] = [.ini] ↔
      (x = e.actor ∧ c = .instr) ∧
      u = e.act.past ∧ u ∈ ["kṛta", "bhukta"] ∧ v = "pūrva" ∧ e.day < t := by
  by_cases h : x = e.actor ∧ c = .instr <;> simp [agentAffixes, h]

-- coverage: 5.2.88 | ishtadi_agent | Five iṣṭādi stems select ini only for the corresponding act and its instrumental agent, without pūrva.
theorem ishtadi_agent (e : Event) (x t : Nat) (c : Vibhakti) (w : String)
    (hw : w ∈ ishtadi) :
    agentAffixes e x t c [w] = [.ini] ↔
      (x = e.actor ∧ c = .instr) ∧ w = e.act.past := by
  have hn : w ≠ "śrāddha" := by
    rintro rfl
    exact (by decide : "śrāddha" ∉ ishtadi) hw
  have hp : w ≠ "pūrva" := by
    rintro rfl
    exact (by decide : "pūrva" ∉ ishtadi) hw
  by_cases h : x = e.actor ∧ c = .instr <;> simp [agentAffixes, hn, hp, hw, h]

/-- A change of day blocks the meal label but can license both pūrva forms. -/
theorem meal_over_time (x d : Nat) :
    let e : Event := ⟨x, .eat, "śrāddha", d⟩
    agentAffixes e x d .instr ["śrāddha"] = [.ini, .«ṭhan»] ∧
    agentAffixes e x (d + 1) .instr ["śrāddha"] = [] ∧
    agentAffixes e x (d + 1) .instr ["pūrva"] = [.ini] ∧
    agentAffixes e x (d + 1) .instr ["bhukta", "pūrva"] = [.ini] ∧
    agentAffixes e x (d + 1) .instr ["kṛta", "pūrva"] = [] := by
  have ne : "kṛta" ≠ "bhukta" := by decide
  have np : "pūrva" ≠ "śrāddha" := by decide
  simp [agentAffixes, Act.past, ne, np]

/-! ## 5.2.89–93. Three -in stems or stem families, then two -iya analyses. -/

inductive Register where
  | vedic | common
  deriving DecidableEq, Repr

/-- Following the Nyāsa on 5.2.89, substitute pantha or para in the
pari- construction before ini. Each pair records an identified opponent
and the person opposed. Only this Vedic license is queried. -/
def opponent (reg : Register) (oppositions : List (Nat × Nat)) (who against : Nat) :
    List String :=
  if reg = .vedic ∧ (who, against) ∈ oppositions then
    ["pantha", "para"].map (fun s => replaceA ("pari" ++ s) "in")
  else []

-- coverage: 5.2.89 | opponent_forms | The Vedic opponent relation yields both pantha and para substitutions with ini.
theorem opponent_forms (reg : Register) (os : List (Nat × Nat)) (x y : Nat) :
    opponent reg os x y = ["paripanthin", "pariparin"] ↔
    reg = .vedic ∧ (x, y) ∈ os := by
  unfold opponent
  split
  · exact iff_of_true (by decide) (by assumption)
  · simp_all

example : opponent .common [(2, 3)] 2 3 = [] ∧
    opponent .vedic [(2, 3)] 3 2 = [] := by decide

/-- A local ṭi deletion for anupadam and sākṣāt. In these two forms only,
the final vowel and following consonant occupy the last two characters.
Compare Nyāsa and Bālamanoramā on 5.2.90–91. -/
def indeclinableIni (s : String) : String := s.dropRight 2 ++ "in"

/-- The search facts record a searcher and a sought animal. To instantiate
the footprint interpretation in 5.2.90 the tracks must be that animal's. -/
def tracker (reg : Register) (searches : List (Nat × Nat)) (who animal tracksOf : Nat) :
    Option String :=
  match reg with
  | .vedic | .common =>
    if (who, animal) ∈ searches ∧ tracksOf = animal then
      some (indeclinableIni "anupadam")
    else none

-- coverage: 5.2.90 | tracker_iff | Anupadin is licensed for an animal's seeker following its tracks in either register.
theorem tracker_iff (r : Register) (ss : List (Nat × Nat)) (x y z : Nat) :
    tracker r ss x y z = some "anupadin" ↔ (x, y) ∈ ss ∧ z = y := by
  have form : indeclinableIni "anupadam" = "anupadin" := by decide
  cases r <;> simp [tracker, form]

structure Transfer where
  giver : Nat
  recipient : Nat
  directObservers : List Nat

/-- Kāśikā 5.2.91 reads the designation narrowly. Both active parties
are excluded even if they saw what happened. -/
def witness (t : Transfer) (naming : Bool) (x : Nat) : Option String :=
  if naming ∧ x ∈ t.directObservers ∧ x ≠ t.giver ∧ x ≠ t.recipient then
    some (indeclinableIni "sākṣāt")
  else none

-- coverage: 5.2.91 | witness_iff | From sākṣāt a conventional sākṣin must directly observe and be neither party to the transfer.
theorem witness_iff (t : Transfer) (n : Bool) (x : Nat) :
    witness t n x = some "sākṣin" ↔
    n = true ∧ x ∈ t.directObservers ∧ x ≠ t.giver ∧ x ≠ t.recipient := by
  have form : indeclinableIni "sākṣāt" = "sākṣin" := by decide
  simp [witness, form]

theorem no_party_witness (t : Transfer) (n : Bool) :
    witness t n t.giver = none ∧ witness t n t.recipient = none := by
  simp [witness]

example : witness ⟨1, 2, [1, 2, 3]⟩ true 3 = some "sākṣin" ∧
    witness ⟨1, 2, [1, 2, 3]⟩ true 4 = none := by decide

/-- One of the Kāśikā's alternative glosses on 5.2.92, the viṣa
illustration in which treatment concerns a different body. Body numbers
refer to participants in this traditional gloss only. This implements
the compound analysis with para deletion and ghac represented by iya. -/
def kshetriya (first last : String) (c : Vibhakti) (original treated : Nat) :
    Option String :=
  if first = "para" ∧ last = "kṣetra" ∧ c = .loc ∧ original ≠ treated then
    some (replaceA last "iya")
  else none

-- coverage: 5.2.92 | other_body | In the viṣa gloss, locative para-kṣetra with distinct bodies loses para and yields kṣetriya.
theorem other_body (a b : String) (c : Vibhakti) (x y : Nat) :
    kshetriya a b c x y = some "kṣetriya" ↔
    a = "para" ∧ b = "kṣetra" ∧ c = .loc ∧ x ≠ y := by
  have form : replaceA "kṣetra" "iya" = "kṣetriya" := by decide
  by_cases hb : b = "kṣetra" <;> simp [kshetriya, hb, form]

/-- The five explicit alternatives on 5.2.93 are independent. Restrict
to the lexicalized organ reading with indra as the supporting nominal.
The Kāśikā also admits other explanations, outside this finite test. -/
def glossFits (g : Vibhakti × String) : Bool :=
  decide ((g.1 = .gen ∧ g.2 = "liṅga") ∨
    (g.1 = .instr ∧ g.2 ∈ ["dṛṣṭa", "sṛṣṭa", "juṣṭa", "datta"]))

def organ (gs : List (Vibhakti × String)) : Option String :=
  if gs.any glossFits then some (replaceA "indra" "iya") else none

-- coverage: 5.2.93 | organ_alternatives | One matching genitive sign or instrumental participial gloss suffices for indriya among the five explicit analyses.
theorem organ_alternatives (gs : List (Vibhakti × String)) :
    organ gs = some "indriya" ↔
      ∃ g ∈ gs, (g.1 = .gen ∧ g.2 = "liṅga") ∨
        (g.1 = .instr ∧ g.2 ∈ ["dṛṣṭa", "sṛṣṭa", "juṣṭa", "datta"]) := by
  have form : replaceA "indra" "iya" = "indriya" := by decide
  simp [organ, form, List.any_eq_true, glossFits, Classical.or_iff_not_imp_left]

example : organ [(.instr, "liṅga"), (.gen, "sṛṣṭa")] = none ∧
    organ [(.instr, "liṅga"), (.instr, "datta")] = some "indriya" := by decide

/-! ## 5.2.94–99. A local classifier for possessive affixes.

Kāśikā on [5.2.94](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.94.htm)
and [5.2.95](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.95.htm).
The support is a nominative nominal in a positive existential assertion
with genitive possessor or locative locus. The intended reading is supplied,
abstracting from the pragmatics of vivakṣā. The count is a finite witness
of presence, including portions or instances for mass nouns and qualities.
-/

structure Support where
  baseCase : Vibhakti
  relatedCase : Vibhakti
  count : Nat
  intended : Bool

def Support.valid (f : Support) : Bool :=
  decide (f.baseCase = .nom ∧ (f.relatedCase = .gen ∨ f.relatedCase = .loc) ∧
    0 < f.count ∧ f.intended = true)

inductive Use where
  | ordinary | sensory | bodyPart
  deriving DecidableEq, Repr

/-- 5.2.98 distinguishes two lexicalized readings from literal possession. -/
inductive Reading where
  | literal (kind : Use)
  | affection | strength
  deriving DecidableEq, Repr

/-- Six named rasādi entries under the Kāśikā's sensory-quality interpretation
of 5.2.95. Other interpretations and the ekāc extension are omitted. -/
def rasadi : List String := ["rasa", "rūpa", "gandha", "sparśa", "śabda", "sneha"]

/-- Unmodified examples from the Kāśikā's sidhmādi list on 5.2.97.
Entries with special vowel replacements or evaluative conditions are omitted. -/
def sidhmadi : List String :=
  ["sidhma", "gaḍu", "maṇi", "nābhi", "jīva", "niṣpāva",
   "pāṃsu", "saktu", "hanu", "māṃsa", "paraśu"]

/-- The last argument is an external proposal of the pair ini, ṭhan.
It tests exclusion in 5.2.95 and 5.2.97, leaving the licensing of a proposal
by later rules to the caller. For 5.2.96 we adopt the Kāśikā's narrower
bodily-part reading. The suffix order carries no preference. -/
def literalOptions (b : String) (u : Use) (proposedPair : Bool) : List Affix :=
  .matup ::
    (if u = .sensory ∧ b ∈ rasadi then []
     else if b = "phena" then [.lac, .ilac]
     else if (u = .bodyPart ∧ b.toList.getLast? = some 'ā') ∨ b ∈ sidhmadi then [.lac]
     else if proposedPair then [.ini, .«ṭhan»]
     else [])

def possessives (f : Support) (base : String) (sense : Reading)
    (proposedPair : Bool) : List Affix :=
  if f.valid then
    match sense with
    | .literal u => literalOptions base u proposedPair
    | .affection => if base = "vatsa" then [.lac] else []
    | .strength => if base = "aṃsa" then [.lac] else []
  else []

-- coverage: 5.2.94 | matup_iff | Literal matup requires intended existence of a nominative item with genitive possessor or locative locus.
theorem matup_iff (f : Support) (b : String) (u : Use) (p : Bool) :
    .matup ∈ possessives f b (.literal u) p ↔
      f.baseCase = .nom ∧ (f.relatedCase = .gen ∨ f.relatedCase = .loc) ∧
        0 < f.count ∧ f.intended = true := by
  unfold possessives
  split <;> simp_all [Support.valid, literalOptions, Classical.or_iff_not_imp_left]

/-- No special case circumvents the inherited existential requirement. -/
theorem no_possession_of_absent (f : Support) (b : String) (s : Reading) (p : Bool)
    (h : f.count = 0) : possessives f b s p = [] := by
  simp [possessives, Support.valid, h]

-- coverage: 5.2.95 | sensory_filter | The six modeled sensory rasādi readings suppress even proposed ini and ṭhan, leaving matup.
theorem sensory_filter (f : Support) (b : String) (p : Bool)
    (hf : f.valid = true) (hb : b ∈ rasadi) :
    possessives f b (.literal .sensory) p = [.matup] := by
  simp [possessives, literalOptions, hf, hb]

/-- Kāśikā distinguishes sensory rasa and the emotional reading in rasika. -/
example :
    let f : Support := ⟨.nom, .gen, 1, true⟩
    .«ṭhan» ∉ possessives f "rasa" (.literal .sensory) true ∧
    .«ṭhan» ∈ possessives f "rasa" (.literal .ordinary) true := by decide

-- coverage: 5.2.96 | body_lac | Outside the lexical extensions a long ā and bodily-part sense together license lac in addition to matup.
theorem body_lac (f : Support) (b : String) (u : Use)
    (hf : f.valid = true) (hs : b ∉ sidhmadi) (hp : b ≠ "phena") :
    (.lac ∈ possessives f b (.literal u) false ↔
      u = .bodyPart ∧ b.toList.getLast? = some 'ā') ∧
    .matup ∈ possessives f b (.literal u) false := by
  cases u <;> simp [possessives, literalOptions, hf, hp, hs] <;>
    split <;> simp_all

/-- Contrast the bodily tuft, a lamp's flame, a short-a limb, and a desire. -/
example :
    let f : Support := ⟨.nom, .gen, 1, true⟩
    possessives f "cūḍā" (.literal .bodyPart) false = [.matup, .lac] ∧
    possessives f "śikhā" (.literal .ordinary) false = [.matup] ∧
    possessives f "hasta" (.literal .bodyPart) false = [.matup] ∧
    possessives f "cikīrṣā" (.literal .ordinary) false = [.matup] := by decide

-- coverage: 5.2.97 | sidhma_pair | Eleven ordinary sidhmādi bases license exactly matup and lac even when ini and ṭhan are proposed.
theorem sidhma_pair (f : Support) (b : String) (p : Bool)
    (hf : f.valid = true) (hb : b ∈ sidhmadi) :
    possessives f b (.literal .ordinary) p = [.matup, .lac] := by
  have ne : b ≠ "phena" := by
    rintro rfl
    exact (by decide : "phena" ∉ sidhmadi) hb
  simp [possessives, literalOptions, hf, hb, ne]

-- coverage: 5.2.98 | fixed_readings | The vatsa and aṃsa special readings pair respectively with affection and strength and license only lac.
theorem fixed_readings (f : Support) (b : String) (p : Bool) (hf : f.valid = true) :
    (possessives f b .affection p = [.lac] ↔ b = "vatsa") ∧
    (possessives f b .strength p = [.lac] ↔ b = "aṃsa") ∧
    .matup ∉ possessives f b .affection p ∧
    .matup ∉ possessives f b .strength p := by
  simp [possessives, hf]

example :
    let f : Support := ⟨.nom, .gen, 1, true⟩
    possessives f "aṃsa" (.literal .ordinary) false = [.matup] ∧
    possessives f "aṃsa" .strength false = [.lac] ∧
    possessives f "aṃsa" .affection false = [] ∧
    possessives f "vatsa" .strength false = [] := by decide

-- coverage: 5.2.99 | foam_options | Phena admits ilac alongside inherited lac and matup in the literal possessive frame.
theorem foam_options (f : Support) (p : Bool) (hf : f.valid = true) :
    possessives f "phena" (.literal .ordinary) p = [.matup, .lac, .ilac] := by
  simp [possessives, literalOptions, hf]

/-- Converse within the literal vocabulary of this classifier. -/
theorem ilac_unique (f : Support) (b : String) (p : Bool) :
    .ilac ∈ possessives f b (.literal .ordinary) p ↔ f.valid = true ∧ b = "phena" := by
  by_cases hf : f.valid = true
  · by_cases hb : b = "phena"
    · simp [possessives, literalOptions, hf, hb]
    · simp [possessives, literalOptions, hf, hb]
      split <;> cases p <;> simp
  · simp [possessives, hf]

end Panini.Batch.B106
