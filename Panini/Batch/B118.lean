import Std

/-!
# Aṣṭādhyāyī 5.4.61–80

The first operation realizes a ḍāc formation in a fixed verbal environment.
The second takes an already analysed, two-member compound and returns the
compound structure after a decision about its final suffix. These are separate
operations. In particular ḍāc in 5.4.61 and ḍac in 5.4.73 are distinct.

Reading and examples follow the Kāśikā on 5.4.58–80 at
https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः
and the rule-specific commentaries cited below. Inputs use lexical keys in
IAST, not inflected or sandhi spellings. Semantic interpretation and the
independent availability of the source construction are supplied by the
caller. No accent, general compound formation or subsequent inflection.
-/

namespace Panini.Batch.B118

-- coverage: 5.4.61 | piercing | Both arrow terms with kṛ produce their respective ḍāc forms exactly in the severe injury reading.
-- coverage: 5.4.62 | extraction | Niṣkula with kṛ requires removal of the interior.
-- coverage: 5.4.63 | pleasing | Sukha and priya with kṛ require acting in accordance with someone's wishes.
-- coverage: 5.4.64 | displeasing | Duḥkha with kṛ requires going against someone's wishes.
-- coverage: 5.4.65 | spitCooking | Śūla with kṛ requires cooking.
-- coverage: 5.4.66 | truthWithoutOath | Satya with kṛ excludes the oath reading.
-- coverage: 5.4.67 | tonsure | Madra with kṛ requires shaving, omitting the bhadra extension.
-- coverage: 5.4.68 | internalFinal | For every modeled output the outer class survives and any new suffix is its last constituent.
-- coverage: 5.4.69 | praiseBlocks | Praising su or ati suppresses a regular candidate in this passage, with pathin controls.
-- coverage: 5.4.70 | contemptBlocks | Kim suppresses a regular candidate only in disparagement.
-- coverage: 5.4.71 | negativeTatpurusa | Nañ blocks regular non-pathin candidates in tatpuruṣas, with a bahuvrīhi contrast.
-- coverage: 5.4.72 | negativePathin | Both suffix choices are computed for nañ plus pathin in a tatpuruṣa.
-- coverage: 5.4.73 | countedTen | Four first members with daśan, both excluded quantifiers tested with upa.
-- coverage: 5.4.74 | plainA | Regular a on ṛc, pur, ap, dhur, pathin with axle and restricted ṛc readings.
-- coverage: 5.4.75 | chantOrHair | The three regular first members for sāman and loman select ac.
-- coverage: 5.4.76 | eyeReading | Regular ac on akṣi depends on whether a living creature's eye is meant.
-- coverage: 5.4.77 | lexicalCompounds | Lexically fixed ac distinguished by compound class, including strī-puṃs and three āyus pairs.
-- coverage: 5.4.78 | brilliance | Regular ac on varcas for brahman and hastin, excluding later additions.
-- coverage: 5.4.79 | darkness | Regular ac on tamas for ava, sam or andha.
-- coverage: 5.4.80 | benediction | Śvas plus vasīyas or śreyas in the blessing reading in regular selection.

/-!
## Ḍāc in association with kṛ

The common kṛ restriction comes from 5.4.58. The surface operation is
restricted to the listed short-a stems with 3sg present karoti. For the two
spellings of the feather terms we use the single-t normalization in the
Kāśikā at https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.61.htm
The event is the contextual reading, so ordinary pleasure or pain alone
does not imply accommodating or frustrating another's wishes. The negative
condition on satya presupposes an appropriate use of that word.
-/

inductive Base where
  | sapatra | nispatra | niskula | sukha | priya | duhkha | sula | satya | madra
  deriving DecidableEq, Repr

inductive Verb where
  | kr | bhu | asRoot | other
  deriving DecidableEq, Repr

inductive Event where
  | severeInjury | emptyInterior | accommodate | oppose | cook | oath | shave | ordinary
  deriving DecidableEq, Repr

def spelling : Base → String
  | .sapatra => "sapatra"
  | .nispatra => "niṣpatra"
  | .niskula => "niṣkula"
  | .sukha => "sukha"
  | .priya => "priya"
  | .duhkha => "duḥkha"
  | .sula => "śūla"
  | .satya => "satya"
  | .madra => "madra"

def eventFits (b : Base) (e : Event) : Bool :=
  match b with
  | .sapatra | .nispatra => decide (e = .severeInjury)
  | .niskula => decide (e = .emptyInterior)
  | .sukha | .priya => decide (e = .accommodate)
  | .duhkha => decide (e = .oppose)
  | .sula => decide (e = .cook)
  | .satya => decide (e ≠ .oath)
  | .madra => decide (e = .shave)

def inPresent (b : Base) : String := (spelling b).dropRight 1 ++ "ākaroti"

def longDac? (b : Base) (v : Verb) (e : Event) : Option String :=
  if v = .kr ∧ eventFits b e then some (inPresent b) else none

theorem present_iff (b : Base) (v : Verb) (e : Event) (out : String) :
    longDac? b v e = some out ↔
      v = .kr ∧ eventFits b e = true ∧ inPresent b = out := by
  unfold longDac?
  split <;> simp_all

theorem onlyWithKr (b : Base) (v : Verb) (e : Event) (h : v ≠ .kr) :
    longDac? b v e = none := by
  simp [longDac?, h]

theorem piercing (v : Verb) (e : Event) :
    (longDac? .sapatra v e = some "sapatrākaroti" ↔ v = .kr ∧ e = .severeInjury) ∧
    (longDac? .nispatra v e = some "niṣpatrākaroti" ↔ v = .kr ∧ e = .severeInjury) := by
  simp [present_iff, eventFits, show inPresent .sapatra = "sapatrākaroti" by decide,
    show inPresent .nispatra = "niṣpatrākaroti" by decide]

theorem extraction (v : Verb) (e : Event) :
    longDac? .niskula v e = some "niṣkulākaroti" ↔ v = .kr ∧ e = .emptyInterior := by
  simp [present_iff, eventFits, show inPresent .niskula = "niṣkulākaroti" by decide]

theorem pleasing (v : Verb) (e : Event) :
    (longDac? .sukha v e = some "sukhākaroti" ↔ v = .kr ∧ e = .accommodate) ∧
    (longDac? .priya v e = some "priyākaroti" ↔ v = .kr ∧ e = .accommodate) := by
  simp [present_iff, eventFits, show inPresent .sukha = "sukhākaroti" by decide,
    show inPresent .priya = "priyākaroti" by decide]

theorem displeasing (v : Verb) (e : Event) :
    longDac? .duhkha v e = some "duḥkhākaroti" ↔ v = .kr ∧ e = .oppose := by
  simp [present_iff, eventFits, show inPresent .duhkha = "duḥkhākaroti" by decide]

theorem spitCooking (v : Verb) (e : Event) :
    longDac? .sula v e = some "śūlākaroti" ↔ v = .kr ∧ e = .cook := by
  simp [present_iff, eventFits, show inPresent .sula = "śūlākaroti" by decide]

theorem truthWithoutOath (v : Verb) (e : Event) :
    longDac? .satya v e = some "satyākaroti" ↔ v = .kr ∧ e ≠ .oath := by
  simp [present_iff, eventFits, show inPresent .satya = "satyākaroti" by decide]

theorem tonsure (v : Verb) (e : Event) :
    longDac? .madra v e = some "madrākaroti" ↔ v = .kr ∧ e = .shave := by
  simp [present_iff, eventFits, show inPresent .madra = "madrākaroti" by decide]

example : longDac? .sukha .kr .ordinary = none ∧
    longDac? .duhkha .kr .accommodate = none ∧
    longDac? .satya .kr .oath = none ∧
    longDac? .madra .bhu .shave = none := by decide

/-!
## Samāsānta

The outer class records a few subtypes of tatpuruṣa to distinguish the
lexical cases of 5.4.77. The reading of the whole and the speaker's use of
the first member are independent. In particular, a use of kim need not be
disparaging. The key nañ represents the negative morpheme before realization.
-/

inductive Relation where
  | basic | genitive | locative | karmadharaya | collectiveDvigu
  deriving DecidableEq, Repr

inductive Kind where
  | tatpurusa (rel : Relation) | bahuvrihi | dvandva | avyayibhava
  deriving DecidableEq, Repr

inductive Reading where
  | ordinary | countedObjects | axleRelated | pupil | schoolName | bodilyEye
  | entirety | repeated | proximity | blessing
  deriving DecidableEq, Repr

inductive Intent where
  | neutral | praise | contempt
  deriving DecidableEq, Repr

structure Compound where
  first : String
  last : String
  kind : Kind
  reading : Reading := .ordinary
  intent : Intent := .neutral
  deriving DecidableEq, Repr

inductive Suffix where
  | dac | a | ac
  deriving DecidableEq, Repr

/-!
The regular candidates of 5.4.73–76 and 78–80 precede application of the
prohibitions. For 5.4.73 we take the near-ten, twenty and thirty families of
2.2.25. Neither bahu nor gaṇa is in this positive list. We omit compounds
of two numerals and the supplementary tatpuruṣa cases.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.25.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.73.htm

For 5.4.74 the axle test modifies only dhur. The two restricted ṛc
constructions follow the Kāśikā's additional qualification.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.74.htm
An object one can see through is not thereby an anatomical eye (5.4.76).
Śvas in 5.4.80 has the benedictive use specified by the commentary.
-/

def regular? (c : Compound) : Option Suffix :=
  match c.last with
  | "daśan" | "viṃśati" | "triṃśat" =>
    if c.kind = .bahuvrihi ∧ c.reading = .countedObjects ∧
        c.first ∈ ["upa", "āsanna", "adūra", "adhika"] then some .dac else none
  | "ṛc" =>
    if c.first = "nañ" then
      if c.reading = .pupil then some .a else none
    else if c.first = "bahu" then
      if c.reading = .schoolName then some .a else none
    else some .a
  | "pur" | "ap" | "pathin" => some .a
  | "dhur" => if c.reading = .axleRelated then none else some .a
  | "sāman" | "loman" =>
    if c.first ∈ ["prati", "anu", "ava"] then some .ac else none
  | "akṣi" => if c.reading = .bodilyEye then none else some .ac
  | "varcas" => if c.first ∈ ["brahman", "hastin"] then some .ac else none
  | "tamas" => if c.first ∈ ["ava", "sam", "andha"] then some .ac else none
  | "vasīyas" | "śreyas" =>
    if c.first = "śvas" ∧ c.reading = .blessing then some .ac else none
  | _ => none

/-!
The 5.4.77 nipātanas are separate lexical entries. The matching unit is
the ordered pair in a given compound construction. This records the
ac decision, without trying to derive the irregular internal alterations.
The basic tatpuruṣa nis-śreyas presupposes the 'certain good' reading.
The supplementary tri-catur and upa-catur entries are omitted.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.77.htm
-/

def fixedAc (c : Compound) : Bool :=
  match c.last with
  | "catur" => decide (c.kind = .bahuvrihi ∧ c.first ∈ ["nañ", "vi", "su"])
  | "puṃs" => decide (c.kind = .dvandva ∧ c.first = "strī")
  | "anaḍuh" => decide (c.kind = .dvandva ∧ c.first = "dhenu")
  | "sāman" | "yajus" => decide (c.kind = .dvandva ∧ c.first = "ṛc")
  | "manas" => decide (c.kind = .dvandva ∧ c.first = "vāc")
  | "bhrū" => decide (c.kind = .dvandva ∧ c.first = "akṣi")
  | "go" => decide (c.kind = .dvandva ∧ c.first = "dāra")
  | "aṣṭhīvat" => decide (c.kind = .dvandva ∧ c.first ∈ ["ūru", "pāda"])
  | "divā" =>
    decide (c.kind = .dvandva ∧ (c.first ∈ ["naktam", "rātri"] ∨
      (c.first = "ahan" ∧ c.reading = .repeated)))
  | "rajas" =>
    decide (c.kind = .avyayibhava ∧ c.first = "sa" ∧ c.reading = .entirety)
  | "śreyas" => decide (c.kind = .tatpurusa .basic ∧ c.first = "nis")
  | "āyus" =>
    decide ((c.kind = .tatpurusa .genitive ∧ c.first = "puruṣa") ∨
      (c.kind = .tatpurusa .collectiveDvigu ∧ c.first ∈ ["dvi", "tri"]))
  | "ukṣan" =>
    decide (c.kind = .tatpurusa .karmadharaya ∧ c.first ∈ ["jāta", "mahat", "vṛddha"])
  | "śvan" =>
    decide ((c.kind = .avyayibhava ∧ c.first = "upa" ∧ c.reading = .proximity) ∨
      (c.kind = .tatpurusa .locative ∧ c.first = "goṣṭha"))
  | _ => false

/-!
5.4.69–72 screen regular candidates. We adopt the Kāśikā's restriction of
praise to su and ati in this section, before the later bahuvrīhi rules.
The listed formations of 5.4.77 (notably sucatura) are lexical stipulations.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.69.htm

An empty list means no candidate here. A list containing none represents a
licensed absence of the suffix, as in the optional prohibition on nañ-pathin.
-/

def isTatpurusa : Kind → Bool
  | .tatpurusa _ => true
  | _ => false

def screen (c : Compound) (s : Suffix) : List (Option Suffix) :=
  if c.first ∈ ["su", "ati"] ∧ c.intent = .praise then [none]
  else if c.first = "kim" ∧ c.intent = .contempt then [none]
  else if c.first = "nañ" ∧ isTatpurusa c.kind then
    if c.last = "pathin" then [none, some s] else [none]
  else [some s]

def choices (c : Compound) : List (Option Suffix) :=
  if fixedAc c then [some .ac]
  else match regular? c with
    | none => []
    | some s => screen c s

inductive Part where
  | member (key : String) | affix (s : Suffix)
  deriving DecidableEq, Repr

structure Built where
  kind : Kind
  parts : List Part
  deriving DecidableEq, Repr

def attach (c : Compound) (s : Option Suffix) : Built :=
  ⟨c.kind, [.member c.first, .member c.last] ++ s.toList.map Part.affix⟩

def forms (c : Compound) : List Built := (choices c).map (attach c)

theorem internalFinal (c : Compound) (b : Built) (h : b ∈ forms c) :
    b.kind = c.kind ∧
    ((none ∈ choices c ∧ b.parts = [.member c.first, .member c.last]) ∨
      ∃ s, some s ∈ choices c ∧
        b.parts = [.member c.first, .member c.last, .affix s]) := by
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h
  cases o with
  | none => exact ⟨rfl, Or.inl ⟨ho, rfl⟩⟩
  | some s => exact ⟨rfl, Or.inr ⟨s, ho, rfl⟩⟩

/-- Joint characterization of the three categorical prohibitions once a
regular suffix has been proposed. Optional inhibition is excluded. -/
theorem prohibited_iff (c : Compound) (s : Suffix)
    (hc : regular? c = some s) (hf : fixedAc c = false) :
    choices c = [none] ↔
      (c.first ∈ ["su", "ati"] ∧ c.intent = .praise) ∨
      (c.first = "kim" ∧ c.intent = .contempt) ∨
      ((c.first = "nañ" ∧ isTatpurusa c.kind = true) ∧ c.last ≠ "pathin") := by
  simp only [choices, hf, hc, Bool.false_eq_true, ↓reduceIte, screen]
  split
  · rename_i hp
    exact iff_of_true rfl (.inl hp)
  · rename_i hp
    rw [or_iff_right hp]
    split
    · rename_i hk
      exact iff_of_true rfl (.inl hk)
    · rename_i hk
      rw [or_iff_right hk]
      split
      · rename_i hn
        rw [and_iff_right hn]
        split
        · rename_i ht
          simp [ht]
        · rename_i ht
          exact iff_of_true rfl ht
      · rename_i hn
        simp only [hn, false_and]
        simp

/-- An inverse check across all the lexical and regular forms of this model. -/
theorem twoForms_iff (c : Compound) :
    (forms c).length = 2 ↔
      c.first = "nañ" ∧ c.last = "pathin" ∧ isTatpurusa c.kind = true := by
  simp only [forms, List.length_map]
  constructor
  · intro h
    unfold choices at h
    split at h
    · simp at h
    split at h
    · simp at h
    unfold screen at h
    split at h
    · simp at h
    split at h
    · simp at h
    split at h
    · rename_i hn
      split at h
      · rename_i ht
        exact ⟨hn.1, ht, hn.2⟩
      · simp at h
    · simp at h
  · rcases c with ⟨p, q, k, r, i⟩
    change p = "nañ" ∧ q = "pathin" ∧ isTatpurusa k = true → _
    rintro ⟨rfl, rfl, hk⟩
    cases k <;> first | rfl | contradiction

theorem praiseBlocks (k : Kind) (i : Intent) :
    choices ⟨"su", "pathin", k, .ordinary, i⟩ =
        (if i = .praise then [none] else [some .a]) ∧
    choices ⟨"ati", "pathin", k, .ordinary, i⟩ =
        (if i = .praise then [none] else [some .a]) ∧
    choices ⟨"parama", "pathin", k, .ordinary, .praise⟩ = [some .a] := by
  cases i <;> exact ⟨rfl, rfl, rfl⟩

theorem contemptBlocks (k : Kind) (i : Intent) :
    choices ⟨"kim", "pathin", k, .ordinary, i⟩ =
      (if i = .contempt then [none] else [some .a]) := by
  cases i <;> rfl

theorem negativeTatpurusa (rel : Relation) (i : Intent) :
    choices ⟨"nañ", "dhur", .tatpurusa rel, .ordinary, i⟩ = [none] ∧
    choices ⟨"nañ", "dhur", .bahuvrihi, .ordinary, i⟩ = [some .a] ∧
    choices ⟨"nañ", "ṛc", .bahuvrihi, .pupil, i⟩ = [some .a] := by
  exact ⟨rfl, rfl, rfl⟩

theorem negativePathin (rel : Relation) (r : Reading) (i : Intent) :
    forms ⟨"nañ", "pathin", .tatpurusa rel, r, i⟩ =
      [⟨.tatpurusa rel, [.member "nañ", .member "pathin"]⟩,
       ⟨.tatpurusa rel, [.member "nañ", .member "pathin", .affix .a]⟩] ∧
    choices ⟨"nañ", "pathin", .bahuvrihi, r, i⟩ = [some .a] := by
  exact ⟨rfl, rfl⟩

theorem countedTen (p : String) (k : Kind) (r : Reading) :
    regular? ⟨p, "daśan", k, r, .neutral⟩ = some .dac ↔
      k = .bahuvrihi ∧ r = .countedObjects ∧ p ∈ ["upa", "āsanna", "adūra", "adhika"] := by
  simp [regular?, Decidable.or_iff_not_imp_left]

example : choices ⟨"upa", "daśan", .bahuvrihi, .countedObjects, .neutral⟩ = [some .dac] ∧
    choices ⟨"upa", "viṃśati", .bahuvrihi, .countedObjects, .neutral⟩ = [some .dac] ∧
    choices ⟨"upa", "triṃśat", .bahuvrihi, .countedObjects, .neutral⟩ = [some .dac] ∧
    choices ⟨"upa", "bahu", .bahuvrihi, .countedObjects, .neutral⟩ = [] ∧
    choices ⟨"upa", "gaṇa", .bahuvrihi, .countedObjects, .neutral⟩ = [] ∧
    choices ⟨"adhika", "viṃśati", .bahuvrihi, .ordinary, .neutral⟩ = [] := by decide

theorem plainA (p : String) (k : Kind) (r : Reading) :
    regular? ⟨p, "pur", k, r, .neutral⟩ = some .a ∧
    regular? ⟨p, "ap", k, r, .neutral⟩ = some .a ∧
    regular? ⟨p, "pathin", k, r, .neutral⟩ = some .a ∧
    (regular? ⟨p, "dhur", k, r, .neutral⟩ = some .a ↔ r ≠ .axleRelated) ∧
    regular? ⟨"ardha", "ṛc", k, r, .neutral⟩ = some .a ∧
    (regular? ⟨"nañ", "ṛc", k, r, .neutral⟩ = some .a ↔ r = .pupil) ∧
    (regular? ⟨"bahu", "ṛc", k, r, .neutral⟩ = some .a ↔ r = .schoolName) := by
  simp [regular?]

theorem chantOrHair (p : String) (k : Kind) :
    (regular? ⟨p, "sāman", k, .ordinary, .neutral⟩ = some .ac ↔
      p = "prati" ∨ p = "anu" ∨ p = "ava") ∧
    (regular? ⟨p, "loman", k, .ordinary, .neutral⟩ = some .ac ↔
      p = "prati" ∨ p = "anu" ∨ p = "ava") := by
  simp [regular?, Decidable.or_iff_not_imp_left]

theorem eyeReading (p : String) (k : Kind) (r : Reading) :
    regular? ⟨p, "akṣi", k, r, .neutral⟩ = some .ac ↔ r ≠ .bodilyEye := by
  simp [regular?]

theorem lexicalCompounds (k : Kind) :
    (choices ⟨"strī", "puṃs", k, .ordinary, .neutral⟩ = [some .ac] ↔ k = .dvandva) ∧
    (choices ⟨"puruṣa", "āyus", k, .ordinary, .neutral⟩ = [some .ac] ↔
      k = .tatpurusa .genitive) ∧
    (choices ⟨"dvi", "āyus", k, .ordinary, .neutral⟩ = [some .ac] ↔
      k = .tatpurusa .collectiveDvigu) ∧
    (choices ⟨"tri", "āyus", k, .ordinary, .neutral⟩ = [some .ac] ↔
      k = .tatpurusa .collectiveDvigu) := by
  simp [choices, fixedAc, regular?]

example : choices ⟨"su", "catur", .bahuvrihi, .ordinary, .praise⟩ = [some .ac] ∧
    choices ⟨"ṛc", "sāman", .dvandva, .ordinary, .neutral⟩ = [some .ac] ∧
    choices ⟨"ṛc", "sāman", .bahuvrihi, .ordinary, .neutral⟩ = [] ∧
    choices ⟨"jāta", "ukṣan", .tatpurusa .karmadharaya, .ordinary, .neutral⟩ = [some .ac] ∧
    choices ⟨"jāta", "ukṣan", .bahuvrihi, .ordinary, .neutral⟩ = [] := by decide

theorem brilliance (p : String) (k : Kind) :
    regular? ⟨p, "varcas", k, .ordinary, .neutral⟩ = some .ac ↔
      p = "brahman" ∨ p = "hastin" := by
  simp [regular?, Decidable.or_iff_not_imp_left]

theorem darkness (p : String) (k : Kind) :
    regular? ⟨p, "tamas", k, .ordinary, .neutral⟩ = some .ac ↔
      p = "ava" ∨ p = "sam" ∨ p = "andha" := by
  simp [regular?, Decidable.or_iff_not_imp_left]

theorem benediction (p : String) (k : Kind) (r : Reading) :
    (regular? ⟨p, "vasīyas", k, r, .neutral⟩ = some .ac ↔ p = "śvas" ∧ r = .blessing) ∧
    (regular? ⟨p, "śreyas", k, r, .neutral⟩ = some .ac ↔ p = "śvas" ∧ r = .blessing) := by
  simp [regular?]

example : choices ⟨"śvas", "śreyas", .tatpurusa .basic, .ordinary, .neutral⟩ = [] ∧
    choices ⟨"śvas", "śreyas", .tatpurusa .basic, .blessing, .neutral⟩ = [some .ac] ∧
    choices ⟨"nis", "śreyas", .tatpurusa .basic, .ordinary, .neutral⟩ = [some .ac] := by decide

end Panini.Batch.B118
