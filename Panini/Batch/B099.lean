import Std

/-!
# Journeys, periods and sacrificial fees, Aṣṭādhyāyī 5.1.76–95

This finite lexicon models taddhita selection from an already parsed phrase.
The input records the case of the supporting word, the sense and, where
relevant, the register and the structure of a time expression. A numeral
is the value of the first member of an independently licensed dvigu.
We do not parse compounds or infer age, sentience or habituality from text.
An empty list means that this fragment gives no derivation. Lists enumerate
possibilities without ranking them. We take the choice to use a derivative
as given and stop before inflection. Only the six-month contrast below
includes a small spelling calculation.

Text and interpretation
* https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
* Kāśikāvṛtti on 5.1.75–95, especially the three forms at 83 and 88,
  the restriction on the grain at 90, the two readings at 94 and
  the extension to sacrifice names outside the time domain at 95.
  https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/प्रथमः_पादः
* https://sanskritvidya.com/panini/5/1/84
  We use the Prakriyāsarvasva's five senses outside age at 84.
  For samā at 85 we include completion as in the alternative the Kāśikā
  records, matching its five senses at 86. At 89 the restriction to
  bhūta follows the Nyāsa and Padamañjarī reading discussed at
  https://sanskritvidya.com/panini/5/1/89
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.90.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.1.94.htm

At 76 we take nityam as a genuine restriction following the Kāśikā.
We include 75 only as a control. Supplementary vārttika formations,
accent and the rest of the phonology are outside the model.
-/

namespace Panini.Batch.B099

inductive Vibhakti where
  | nom | acc | instr | gen | other
  deriving DecidableEq, Repr

/-- In order, ष्कन्, ण, ठञ्, यत्, खञ्, यप्, ण्यत्, ठन्, ख, कन्, छ. -/
inductive Affix where
  | skan | na | thanj | yat | khanj | yap | nyat | than | kha | kan | cha
  deriving DecidableEq, Repr

/-- Preserve the source of luk even if different sources give the same
visible outcome. For 90 retain just the numeral after loss of rātra. -/
inductive Plan where
  | overt (a : Affix)
  | luk (a : Affix)
  | replace (stem : String) (a : Affix)
  | numeralOnly (n : Nat) (a : Affix)
  deriving DecidableEq, Repr

inductive First where
  | id | ida | sam | pari
  deriving DecidableEq, Repr

inductive Head where
  | masa | ardhamasa | sama | ratri | ahan | varsa | vatsara (first : First)
  deriving DecidableEq, Repr

inductive Period where
  | simple (h : Head)
  | dvigu (n : Nat) (h : Head)
  deriving DecidableEq, Repr

inductive Sacrifice where
  | agnistoma | rajasuya | ekaha | dvadasaha
  deriving DecidableEq, Repr

/-- The interpretation of ekāha as a ritual is distinct from an expression
of its duration. The road lexemes also serve as non-temporal controls. -/
inductive Base where
  | pathin | uttarapatha | time (p : Period) | rite (y : Sacrifice)
  deriving DecidableEq, Repr

inductive Register where
  | ordinary | vedic
  deriving DecidableEq, Repr

/-- Adhīṣṭa, bhṛta, bhūta, bhāvī. Age and sentience are different tests. -/
inductive Span where
  | commissioned | hired | elapsed (age sentient : Bool) | future
  deriving DecidableEq, Repr

inductive Frame where
  | accomplished | during (s : Span)
  deriving DecidableEq, Repr

def Frame.governs : Frame → Vibhakti
  | .accomplished => .instr
  | .during _ => .acc

def Frame.age : Frame → Bool
  | .during (.elapsed a _) => a
  | _ => false

def Frame.sentientBhuta : Frame → Bool
  | .during (.elapsed _ s) => s
  | _ => false

/-- Four predicates in 93 and the two possible referents in 94. -/
inductive Task where
  | conquerable | obtainable | toBeDone | easy
  deriving DecidableEq, Repr

inductive Study where
  | student | vow
  deriving DecidableEq, Repr

/-- One conventional grain variety versus the Kāśikā's mudga control.
There is no inference from speed of maturation to species. -/
inductive Grain where
  | namedVariety | mudga
  deriving DecidableEq, Repr

inductive Temporal where
  | core (reg : Register) (f : Frame)
  | ripens (g : Grain)
  | task (action : Task)
  | brahmacarya (target : Study)
  deriving DecidableEq, Repr

def Temporal.governs : Temporal → Vibhakti
  | .core _ f => f.governs
  | .ripens _ | .task _ => .instr
  | .brahmacarya .student => .acc
  | .brahmacarya .vow => .nom

inductive Sense where
  | goes (habitual : Bool) | brought | temporal (s : Temporal) | fee
  deriving DecidableEq, Repr

/-! ## Candidate selection and elision -/

/-- Nonempty choices, before elision. The default ṭhañ comes from 5.1.18. -/
structure Choices where
  first : Affix
  others : List Affix
  deriving DecidableEq, Repr

def regular : Choices := ⟨.thanj, []⟩
def optionalKha : Choices := ⟨.kha, [.thanj]⟩

/-- Only 91–92 depend on register here. We consider simple prefixed
vatsara stems there and ordinary numerical compounds at 86–89. -/
def choices (reg : Register) (f : Frame) : Period → Choices
  | .simple .masa => if f.age then ⟨.yat, [.khanj]⟩ else regular
  | .dvigu n .masa =>
      if f.age then ⟨.yap, if n = 6 then [.nyat, .thanj] else []⟩
      else if n = 6 then ⟨.than, [.nyat]⟩ else regular
  | .simple .sama => ⟨.kha, []⟩
  | .dvigu _ .sama | .dvigu _ .ratri | .dvigu _ .ahan
  | .dvigu _ (.vatsara .sam) | .dvigu _ .varsa => optionalKha
  | .simple (.vatsara p) =>
      if reg = .vedic then
        ⟨.cha, if p = .sam ∨ p = .pari then [.kha] else []⟩
      else regular
  | _ => regular

inductive Visibility where
  | keep | either | omit
  deriving DecidableEq, Repr

def visibility (f : Frame) : Period → Visibility
  | .dvigu _ .varsa => if f.sentientBhuta then .omit else .either
  | _ => .keep

def realize (v : Visibility) (xs : Choices) : List Plan :=
  let sources := xs.first :: xs.others
  match v with
  | .keep => sources.map Plan.overt
  | .either => sources.map Plan.overt ++ sources.map Plan.luk
  | .omit => sources.map Plan.luk

theorem realize_nonempty (v : Visibility) (xs : Choices) :
    realize v xs ≠ [] := by
  cases v <;> simp [realize]

def timePlans (p : Period) : Temporal → List Plan
  | .core reg f => realize (visibility f p) (choices reg f p)
  | .ripens g =>
    match p, g with
    | .dvigu n .ratri, .namedVariety => if n = 60 then [.numeralOnly n .kan] else []
    | _, _ => []
  | .task _ | .brahmacarya _ => [.overt .thanj]

/-- A tagged sense chooses the construction. The lexical and case guards
are tested independently. In particular 95 admits a non-temporal rite. -/
def derive (b : Base) (k : Vibhakti) : Sense → List Plan
  | .goes habitual =>
    match b, k with
    | .pathin, .acc =>
      if habitual then [.replace "pantha" .na] else [.overt .skan]
    | .uttarapatha, .instr => [.overt .thanj]
    | _, _ => []
  | .brought =>
    match b, k with
    | .uttarapatha, .instr => [.overt .thanj]
    | _, _ => []
  | .temporal s =>
    match b with
    | .time p => if k = s.governs then timePlans p s else []
    | _ => []
  | .fee =>
    match b, k with
    | .rite _, .gen => [.overt .thanj]
    | _, _ => []

/-! ## Construction boundaries -/

-- coverage: 5.1.76 | habitual_path_iff | Only habitual accusative pathin replaces the stem with pantha and selects ṇa in this travel sample.
theorem habitual_path_iff (b : Base) (k : Vibhakti) (habitual : Bool) :
    derive b k (.goes habitual) = [.replace "pantha" .na] ↔
      b = .pathin ∧ k = .acc ∧ habitual = true := by
  cases b <;> cases k <;> cases habitual <;> simp [derive]

example : derive .pathin .acc (.goes false) = [.overt .skan] := rfl

-- coverage: 5.1.77 | northern_road_iff | The instrumental northern road admits ṭhañ for both transport and travel.
theorem northern_road_iff (b : Base) (k : Vibhakti) (habitual : Bool) :
    (derive b k .brought = [.overt .thanj] ∧
      derive b k (.goes habitual) = [.overt .thanj]) ↔
    b = .uttarapatha ∧ k = .instr := by
  cases b <;> cases k <;> simp [derive]

-- coverage: 5.1.78 | temporal_domain | Successful temporal derivations require a time expression in the governed case, excluding the independent fee construction.
theorem temporal_domain {b : Base} {k : Vibhakti} {s : Temporal}
    (h : derive b k (.temporal s) ≠ []) :
    (∃ p, b = .time p) ∧ k = s.governs := by
  cases b with
  | time p =>
    refine ⟨⟨p, rfl⟩, ?_⟩
    by_cases hk : k = s.governs
    · exact hk
    · exact False.elim (h (by simp [derive, hk]))
  | _ => exact False.elim (h rfl)

/-- Eliding an affix does not destroy the existence of a derivation. -/
theorem core_case (p : Period) (k : Vibhakti) (reg : Register) (f : Frame) :
    derive (.time p) k (.temporal (.core reg f)) ≠ [] ↔ k = f.governs := by
  constructor
  · exact fun h => (temporal_domain h).2
  · intro hk
    simp [derive, Temporal.governs, hk, timePlans, realize_nonempty]

-- coverage: 5.1.79 | completion_case | Across the time sample completion requires the instrumental, with ṭhañ on simple māsa.
theorem completion_case (p : Period) (k : Vibhakti) (reg : Register) :
    (derive (.time p) k (.temporal (.core reg .accomplished)) ≠ [] ↔ k = .instr) ∧
      derive (.time (.simple .masa)) .instr (.temporal (.core reg .accomplished)) =
        [.overt .thanj] :=
  ⟨core_case p k reg .accomplished, rfl⟩

-- coverage: 5.1.80 | duration_case | The four span readings require an accusative and give ṭhañ on simple māsa outside age.
theorem duration_case (p : Period) (k : Vibhakti) (reg : Register) (s : Span) :
    (derive (.time p) k (.temporal (.core reg (.during s))) ≠ [] ↔ k = .acc) ∧
    ((Frame.during s).age = false →
      derive (.time (.simple .masa)) .acc (.temporal (.core reg (.during s))) =
        [.overt .thanj]) := by
  refine ⟨core_case p k reg (.during s), ?_⟩
  intro hs
  simp [derive, Temporal.governs, Frame.governs, timePlans, visibility, choices,
    hs, regular, realize]

/-! ## Outcomes under the appropriate case -/

def forms (p : Period) (f : Frame) (reg : Register := .ordinary) : List Plan :=
  derive (.time p) f.governs (.temporal (.core reg f))

theorem forms_eq (p : Period) (f : Frame) (reg : Register) :
    forms p f reg = realize (visibility f p) (choices reg f p) := by
  simp [forms, derive, Temporal.governs, timePlans]

def ageOf (sentient : Bool) := Frame.during (.elapsed true sentient)
def illness := Frame.during (.elapsed false false)

-- coverage: 5.1.81 | month_age_iff | For simple māsa the pair yat and khañ occurs precisely in the age reading.
theorem month_age_iff (f : Frame) :
    forms (.simple .masa) f = [.overt .yat, .overt .khanj] ↔ f.age = true := by
  cases h : f.age <;> simp [forms_eq, choices, visibility, h, realize, regular]

-- coverage: 5.1.82 | compound_age | In māsa-final numerical ages yap survives at every count and is alone outside six.
theorem compound_age (n : Nat) (s : Bool) :
    .overt .yap ∈ forms (.dvigu n .masa) (ageOf s) ∧
    (forms (.dvigu n .masa) (ageOf s) = [.overt .yap] ↔ n ≠ 6) := by
  by_cases h : n = 6 <;> simp [forms_eq, visibility, choices, ageOf, Frame.age, h, realize]

-- coverage: 5.1.83 | six_age | The six-month dvigu alone restores ṭhañ alongside yap and ṇyat in an age expression.
theorem six_age (n : Nat) (s : Bool) :
    forms (.dvigu n .masa) (ageOf s) = [.overt .yap, .overt .nyat, .overt .thanj] ↔
      n = 6 := by
  by_cases h : n = 6 <;> simp [forms_eq, visibility, choices, ageOf, Frame.age, h, realize]

-- coverage: 5.1.84 | six_nonage | The six-month non-age outputs ṭhan and ṇyat share only ṇyat with the age alternatives.
theorem six_nonage (f : Frame) (h : f.age = false) (a : Affix) :
    forms (.dvigu 6 .masa) f = [.overt .than, .overt .nyat] ∧
    ((.overt a ∈ forms (.dvigu 6 .masa) f ∧
      .overt a ∈ forms (.dvigu 6 .masa) (ageOf true)) ↔ a = .nyat) := by
  have hn : forms (.dvigu 6 .masa) f = [.overt .than, .overt .nyat] := by
    simp [forms_eq, visibility, choices, h, realize]
  refine ⟨hn, ?_⟩
  rw [hn, (six_age 6 true).mpr rfl]
  cases a <;> decide

/-- Limited spelling calculation for ṣaṇmāsa. The strengthening affixes
and the two endings act independently. See Kāśikā 5.1.83–84. -/
def sixStem : Plan → Option String
  | .overt a =>
    let start := if a = .nyat ∨ a = .thanj then "ṣāṇmās" else "ṣaṇmās"
    match a with
    | .nyat | .yap => some (start ++ "ya")
    | .thanj | .than => some (start ++ "ika")
    | _ => none
  | _ => none

example : (forms (.dvigu 6 .masa) (ageOf true)).filterMap sixStem =
    ["ṣaṇmāsya", "ṣāṇmāsya", "ṣāṇmāsika"] := by decide

example : (forms (.dvigu 6 .masa) illness).filterMap sixStem =
    ["ṣaṇmāsika", "ṣāṇmāsya"] := by decide

-- coverage: 5.1.85 | simple_sama | For the four accusative senses kha displaces the regular ṭhañ on simple samā.
theorem simple_sama (s : Span) :
    forms (.simple .sama) (.during s) = [.overt .kha] ∧
    .overt .thanj ∉ forms (.simple .sama) (.during s) := by
  simp [forms_eq, visibility, choices, realize]

-- coverage: 5.1.86 | dvigu_sama | Adding a numeral to samā restores the ṭhañ alternative in the five selected senses.
theorem dvigu_sama (n : Nat) (f : Frame) :
    forms (.dvigu n .sama) f = forms (.simple .sama) f ++ [.overt .thanj] := by
  simp [forms_eq, visibility, choices, optionalKha, realize]

-- coverage: 5.1.87 | other_dvigu | Rātri, ahan and saṃvatsara gain optional kha under a numeral in ordinary speech.
theorem other_dvigu (n : Nat) (f : Frame) (h : Head)
    (hh : h = .ratri ∨ h = .ahan ∨ h = .vatsara .sam) :
    forms (.simple h) f = [.overt .thanj] ∧
    forms (.dvigu n h) f = .overt .kha :: forms (.simple h) f := by
  rcases hh with rfl | rfl | rfl <;>
    simp [forms_eq, visibility, choices, optionalKha, regular, realize]

/-- Forget the source of luk when counting distinct visible affixes. -/
def exposed : Plan → Option Affix
  | .luk _ => none
  | .overt a | .replace _ a | .numeralOnly _ a => some a

def distinctEndings (ps : List Plan) := (ps.map exposed).eraseDups

/-- Recover both the shape of the input and the possible underlying
suffix from an elision trace, even before testing sentience. -/
theorem luk_source_iff (p : Period) (f : Frame) (a : Affix) :
    .luk a ∈ forms p f ↔ (∃ n, p = .dvigu n .varsa) ∧ (a = .kha ∨ a = .thanj) := by
  have keep (xs : Choices) : .luk a ∉ realize .keep xs := by
    simp [realize]
  rw [forms_eq]
  cases p with
  | simple h => simp [visibility, keep]
  | dvigu n h =>
    cases h <;> simp [visibility, keep]
    cases hs : f.sentientBhuta <;> simp [choices, optionalKha, realize]

-- coverage: 5.1.88 | optional_elision | In a varṣa-final dvigu outside compulsory loss both sources may undergo luk, giving three distinct endings.
theorem optional_elision (n : Nat) (f : Frame) (hs : f.sentientBhuta = false) :
    forms (.dvigu n .varsa) f =
      [.overt .kha, .overt .thanj, .luk .kha, .luk .thanj] ∧
    distinctEndings (forms (.dvigu n .varsa) f) = [some .kha, some .thanj, none] := by
  have he : forms (.dvigu n .varsa) f =
      [.overt .kha, .overt .thanj, .luk .kha, .luk .thanj] := by
    simp [forms_eq, visibility, hs, choices, optionalKha, realize]
  rw [he]
  decide

-- coverage: 5.1.89 | forced_elision_iff | For elapsed varṣa compounds the referent's sentience forces the sole visible outcome to be zero.
theorem forced_elision_iff (n : Nat) (age sentient : Bool) :
    distinctEndings (forms (.dvigu n .varsa) (.during (.elapsed age sentient))) = [none]
      ↔ sentient = true := by
  cases sentient <;>
    simp [forms_eq, visibility, Frame.sentientBhuta, choices, optionalKha, realize] <;> decide

example : .overt .kha ∈ forms (.dvigu 2 .varsa) illness := by decide
example : .overt .kha ∉ forms (.dvigu 2 .varsa) (ageOf true) := by decide

-- coverage: 5.1.90 | grain_iff | Exactly sixty instrumental nights and the conventional grain license kan with loss of the night member.
theorem grain_iff (p : Period) (k : Vibhakti) (g : Grain) :
    derive (.time p) k (.temporal (.ripens g)) = [.numeralOnly 60 .kan] ↔
      k = .instr ∧ p = .dvigu 60 .ratri ∧ g = .namedVariety := by
  cases p with
  | simple h => simp [derive, Temporal.governs, timePlans]
  | dvigu n h =>
    cases h <;> cases g <;> simp [derive, Temporal.governs, timePlans]
    all_goals by_cases hn : n = 60 <;> simp [hn]

example : derive (.time (.dvigu 60 .ratri)) .instr (.temporal (.ripens .namedVariety)) =
    [.numeralOnly 60 .kan] := rfl
example : derive (.time (.dvigu 60 .ratri)) .instr (.temporal (.ripens .mudga)) = [] := rfl

-- coverage: 5.1.91 | vedic_cha_iff | On the four simple vatsara-final stems cha replaces ṭhañ only in Vedic usage.
theorem vedic_cha_iff (p : First) (reg : Register) (f : Frame) :
    (.overt .cha ∈ forms (.simple (.vatsara p)) f reg ↔ reg = .vedic) ∧
    (.overt .thanj ∈ forms (.simple (.vatsara p)) f reg ↔ reg = .ordinary) := by
  cases reg <;> cases p <;> simp [forms_eq, visibility, choices, regular, realize]

-- coverage: 5.1.92 | vedic_kha_iff | Kha joins cha exactly for the sam and pari prefixes in the Vedic sample.
theorem vedic_kha_iff (p : First) (reg : Register) (f : Frame) :
    forms (.simple (.vatsara p)) f reg = [.overt .cha, .overt .kha] ↔
    reg = .vedic ∧ (p = .sam ∨ p = .pari) := by
  cases reg <;> cases p <;> simp [forms_eq, visibility, choices, regular, realize]

-- coverage: 5.1.93 | task_iff | The four task predicates select ṭhañ exactly with an instrumental time base.
theorem task_iff (b : Base) (k : Vibhakti) (t : Task) :
    derive b k (.temporal (.task t)) = [.overt .thanj] ↔
      (∃ p, b = .time p) ∧ k = .instr := by
  cases b <;> simp [derive, Temporal.governs, timePlans]

-- coverage: 5.1.94 | study_cases | An accusative period describes the student and a nominative period describes the vow with ṭhañ.
theorem study_cases (p : Period) (k : Vibhakti) :
    (derive (.time p) k (.temporal (.brahmacarya .student)) = [.overt .thanj] ↔
      k = .acc) ∧
    (derive (.time p) k (.temporal (.brahmacarya .vow)) = [.overt .thanj] ↔
      k = .nom) := by
  simp [derive, Temporal.governs, timePlans]

-- coverage: 5.1.95 | fee_iff | Genitive sacrifice names including non-temporal agniṣṭoma license ṭhañ in the fee reading.
theorem fee_iff (b : Base) (k : Vibhakti) :
    derive b k .fee = [.overt .thanj] ↔
      (∃ y, b = .rite y) ∧ k = .gen := by
  cases b <;> cases k <;> simp [derive]

example : derive (.rite .agnistoma) .gen .fee = [.overt .thanj] ∧
    derive (.time (.simple .ahan)) .gen .fee = [] := by decide

end Panini.Batch.B099
