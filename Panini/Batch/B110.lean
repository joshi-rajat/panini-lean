import Std

/-!
# A 5.3.20–39 · Temporal, modal and directional adverbs

Numbering and readings follow ashtadhyayi-com/data revision
1ad4bfdf66bf73763e4be689d37382e46288bfe4, rows 2181–2200.

The Kāśikāvṛtti and Nyāsa on 5.3.20–39 supply the inherited conditions,
the alternatives and the examples used below. Compare S. C. Vasu's
translation and the Siddhāntakaumudī on the directional forms.
* https://ashtadhyayi.com/kashika/20
* https://ashtadhyayi.com/nyaas/20
* https://ashtadhyayi.com/vasu_english/20
* https://ashtadhyayi.com/kaumudi/40

Inputs are analysed stems and meanings. Lists collect available derivatives
within the indicated projection. They omit the analytic paraphrase, accent,
external sandhi, compounds and inflection. The IAST renderers compose
stipulated local allomorphs in citation form. No general phonological
derivation, corpus attestation or completeness of these lexica is asserted.
-/

namespace Panini.Batch.B110

inductive Register where
  | ordinary | vedic
  deriving DecidableEq, Repr

inductive SourceCase where
  | nom | abl | loc | other
  deriving DecidableEq, Repr

/-! ## 5.3.20–21

Project to the dā, rhil and dānīm series for four pronouns. Dvi is a
negative control from the excluded group of 5.3.2. The ordinary choices
come from 5.3.15–19. Adhunā of 5.3.17 lies outside these three series.
See also https://ashtadhyayi.com/sutraani/5/3/21 . -/

inductive Pronoun where
  | idam | tad | kim | yad | dvi
  deriving DecidableEq, Repr

inductive TimeSuffix where
  | daa | rhil | daaniim
  deriving DecidableEq, Repr

inductive DayRelation where
  | today | outsideToday
  deriving DecidableEq, Repr

def temporal (r : Register) (c : SourceCase) (day : DayRelation)
    (p : Pronoun) : List TimeSuffix :=
  if c = .loc then
    match p with
    | .idam => [.rhil, .daaniim] ++ (if r = .vedic then [.daa] else [])
    | .tad => [.daa, .daaniim] ++
        (if r = .vedic ∨ day = .outsideToday then [.rhil] else [])
    | .kim | .yad => [.daa] ++ (if day = .outsideToday then [.rhil] else [])
    | .dvi => []
  else []

private def pronounBase : Pronoun → String
  | .idam => "i"
  | .tad => "ta"
  | .kim => "ka"
  | .yad => "ya"
  | .dvi => "dvi"

def timeWords (r : Register) (c : SourceCase) (d : DayRelation)
    (p : Pronoun) : List String :=
  (temporal r c d p).map fun
    | .rhil => (if p = .idam then "eta" else pronounBase p) ++ "rhi"
    | .daa => pronounBase p ++ "dā"
    | .daaniim => pronounBase p ++ "dānīm"

-- coverage: 5.3.20 | vedicPair | Vedic idam and tad add the paired endings while retaining the ordinary locative choices
theorem vedicPair (r : Register) :
    (timeWords r .loc .today .idam = ["etarhi", "idānīm", "idā"] ↔ r = .vedic) ∧
    (timeWords r .loc .today .tad = ["tadā", "tadānīm", "tarhi"] ↔ r = .vedic) ∧
    "idānīm" ∈ timeWords r .loc .today .idam ∧
    "tadānīm" ∈ timeWords r .loc .today .tad := by
  cases r <;> decide

-- coverage: 5.3.21 | nonTodayRhil | Exact rhil availability on four pronouns and dvi including the two overlapping earlier licenses
theorem nonTodayRhil (r : Register) (c : SourceCase) (d : DayRelation) (p : Pronoun) :
    .rhil ∈ temporal r c d p ↔ c = .loc ∧ p ≠ .dvi ∧
      (p = .idam ∨ (p = .tad ∧ r = .vedic) ∨ d = .outsideToday) := by
  cases p <;> cases d <;> cases r <;> simp [temporal]

theorem optionalNonToday (r : Register) :
    timeWords r .loc .outsideToday .kim = ["kadā", "karhi"] ∧
    timeWords r .loc .outsideToday .yad = ["yadā", "yarhi"] ∧
    timeWords r .loc .outsideToday .tad = ["tadā", "tadānīm", "tarhi"] := by
  cases r <;> decide

/-! ## 5.3.22

This nipātana has different readings in a day and a year context.
The commentary analyses the last eight items as a shared edyus series.
Here each a-stem is stored without the final a before that ending.
See https://ashtadhyayi.com/sutraani/5/3/22 . -/

inductive CalendarStem where
  | samaana | puurva | puurvatara | idam | para | anya | anyatara
  | itara | apara | adhara | ubhaya | uttara
  deriving DecidableEq, Repr

inductive Period where
  | day | year
  deriving DecidableEq, Repr

def edyusBase : CalendarStem → Option String
  | .puurva => some "pūrv"
  | .anya => some "any"
  | .anyatara => some "anyatar"
  | .itara => some "itar"
  | .apara => some "apar"
  | .adhara => some "adhar"
  | .ubhaya => some "ubhay"
  | .uttara => some "uttar"
  | _ => none

def calendar (c : SourceCase) (t : Period) (p : CalendarStem) : Option String :=
  if c = .loc then
    match t, p with
    | .year, .puurva => some "parut"
    | .year, .puurvatara => some "parāri"
    | .year, .idam => some "aiṣamaḥ"
    | .year, _ => none
    | .day, .samaana => some "sadyaḥ"
    | .day, .para => some "paredyavi"
    | .day, .idam => some "adya"
    | .day, s => (edyusBase s).map (· ++ "edyuḥ")
  else none

-- coverage: 5.3.22 | calendarOverlap | Exactly two stems have both a day and a year form in this locative inventory and the forms differ
theorem calendarOverlap (c : SourceCase) (p : CalendarStem) :
    ((calendar c .day p).isSome = true ∧ (calendar c .year p).isSome = true ∧
      calendar c .day p ≠ calendar c .year p) ↔
    c = .loc ∧ (p = .puurva ∨ p = .idam) := by
  cases c <;> cases p <;> decide

theorem calendarReadings :
    calendar .loc .day .puurva = some "pūrvedyuḥ" ∧
    calendar .loc .year .puurva = some "parut" ∧
    calendar .loc .day .idam = some "adya" ∧
    calendar .loc .year .idam = some "aiṣamaḥ" ∧
    calendar .loc .day .ubhaya = some "ubhayedyuḥ" ∧
    calendar .loc .year .ubhaya = none := by decide

theorem edyusInDay (p : CalendarStem) (base : String)
    (h : edyusBase p = some base) :
    calendar .loc .day p = some (base ++ "edyuḥ") := by
  cases p <;> simp [edyusBase] at h <;> subst base <;> rfl

/-- Read the fourteen outputs by first selecting the time unit. -/
theorem calendarVocabulary :
    let inputs : List CalendarStem :=
      [.samaana, .puurva, .puurvatara, .idam, .para, .anya, .anyatara,
       .itara, .apara, .adhara, .ubhaya, .uttara]
    inputs.filterMap (calendar .loc .day) =
      ["sadyaḥ", "pūrvedyuḥ", "adya", "paredyavi", "anyedyuḥ", "anyataredyuḥ",
       "itaredyuḥ", "aparedyuḥ", "adharedyuḥ", "ubhayedyuḥ", "uttaredyuḥ"] ∧
    inputs.filterMap (calendar .loc .year) = ["parut", "parāri", "aiṣamaḥ"] := by
  decide

/-! ## 5.3.23–26

The temporal locative condition ceases here. We take the instrumental
paraphrases of manner and cause in the Kāśikā as input. The Vedic thā
contribution is recorded separately from the ordinary choices.
See https://avg-sanskrit.org/sutras/5-3-26.html . -/

inductive Reading where
  | manner | cause | other
  deriving DecidableEq, Repr

inductive ModalSuffix where
  | thaal | thamu | thaa
  deriving DecidableEq, Repr

def modal (r : Register) (p : Pronoun) (s : Reading) : List ModalSuffix :=
  let core : List ModalSuffix :=
    if s = .manner then
      match p with
      | .tad | .yad => [.thaal]
      | .idam | .kim => [.thamu]
      | .dvi => []
    else []
  core ++ (if r = .vedic ∧ p = .kim ∧ s ≠ .other then [.thaa] else [])

def modalWords (r : Register) (p : Pronoun) (s : Reading) : List String :=
  (modal r p s).map fun
    | .thaal | .thaa => pronounBase p ++ "thā"
    | .thamu => (if p = .idam then "it" else pronounBase p) ++ "tham"

-- coverage: 5.3.23 | generalManner | Thāl gives tathā and yathā and is displaced by both exceptions on this pronoun set
theorem generalManner (r : Register) (p : Pronoun) (s : Reading) :
    (.thaal ∈ modal r p s ↔ s = .manner ∧ (p = .tad ∨ p = .yad)) ∧
    modalWords r .tad .manner = ["tathā"] ∧ modalWords r .yad .manner = ["yathā"] := by
  cases r <;> cases p <;> cases s <;> decide

-- coverage: 5.3.24 | proximalManner | Idam takes thamu with the it allomorph in manner readings and has no cause extension
theorem proximalManner (r : Register) (s : Reading) :
    modalWords r .idam s = (if s = .manner then ["ittham"] else []) := by
  cases r <;> cases s <;> decide

-- coverage: 5.3.25 | interrogativeManner | Kim shares thamu only for manner and yields katham in ordinary usage
theorem interrogativeManner (s : Reading) :
    (.thamu ∈ modal .ordinary .kim s ↔ s = .manner) ∧
    modalWords .ordinary .kim s = (if s = .manner then ["katham"] else []) := by
  cases s <;> decide

-- coverage: 5.3.26 | vedicCauseAndManner | Vedic kathā is available for cause and manner only on kim even though idam also takes thamu
theorem vedicCauseAndManner (r : Register) (p : Pronoun) (s : Reading) :
    "kathā" ∈ modalWords r p s ↔ r = .vedic ∧ p = .kim ∧
      (s = .cause ∨ s = .manner) := by
  cases r <;> cases p <;> cases s <;> decide

/-! ## 5.3.27–39

The common case gate is nominative, ablative or locative. Aindrī, a
derivative capable of denoting a direction, tests the requirement of a
primary direction word in Vasu on 5.3.27. The time reading is sampled
only for pūrva, apara and uttara. In particular dakṣiṇa lacks this reading.
For 5.3.35 we take the interpretation carrying the three stems of 5.3.34
forward. The alternative extending enap to further direction words is
outside this model. We use two explicit distance values throughout.

The āti and atasuc alternatives are retained where illustrated in the
commentaries. The non-ablative condition stops just before 5.3.39. The
astāti outputs use the allomorphs from 5.3.40–41 as background, including
both avara variants. The añc examples take already prepared pause forms.
See https://ashtadhyayi.com/sutraani/5/3/35 and
https://ashtadhyayi.com/bhashya/54 on the scope of apañcamyāḥ.
-/

inductive Sense where
  | direction | place | time | other
  deriving DecidableEq, Repr

inductive Distance where
  | near | far
  deriving DecidableEq, Repr

inductive Axis where
  | uttara | adhara | dakshina
  deriving DecidableEq, Repr

inductive Facing where
  | praanc | pratyanc
  deriving DecidableEq, Repr

inductive DirectionStem where
  | puurva | para | avara | apara | uurdhva | axis (a : Axis)
  | anc (f : Facing) | aindrii
  deriving DecidableEq, Repr

inductive Ending where
  | astaati | atasuc | luk | ril | rishtaatil | aati | shortA | longA
  | enap | aac | aahi | asi
  deriving DecidableEq, Repr

/-- Surface pieces carry the original suffix identity even at zero. -/
structure Piece where
  base : String
  suffix : Ending
  deriving DecidableEq, Repr

def Piece.word (p : Piece) : String :=
  p.base ++ match p.suffix with
    | .astaati => "astāt"
    | .atasuc => "ataḥ"
    | .luk => ""
    | .ril => "ri"
    | .rishtaatil => "riṣṭāt"
    | .aati => "āt"
    | .shortA => "a"
    | .longA | .aac => "ā"
    | .enap => if p.base = "dakṣiṇ" then "ena" else "eṇa"
    | .aahi => "āhi"
    | .asi => "aḥ"

def Axis.base : Axis → String
  | .uttara => "uttar"
  | .adhara => "adhar"
  | .dakshina => "dakṣiṇ"

def Facing.base : Facing → String
  | .praanc => "prāk"
  | .pratyanc => "pratyak"

private def inSense (b : DirectionStem) (s : Sense) : Bool :=
  match b, s with
  | .aindrii, _ | _, .other => false
  | _, .direction | _, .place => true
  | .puurva, .time | .apara, .time | .axis .uttara, .time => true
  | _, .time => false

/-- The shared 5.3.35–38 filter. The āc of dakṣiṇa persists in both
distance readings. On uttara both additional long-vowel forms require far. -/
def distanceEndings (a : Axis) (c : SourceCase) (d : Distance) : List Ending :=
  if c = .nom ∨ c = .loc then
    (if d = .near then [.enap] else []) ++
    (if a = .dakshina ∨ (a = .uttara ∧ d = .far) then [.aac] else []) ++
    (if a ≠ .adhara ∧ d = .far then [.aahi] else [])
  else []

private def axial (a : Axis) (c : SourceCase) (d : Distance) : List Piece :=
  let first := if a = .adhara then
                 [Piece.mk "adh" .astaati, Piece.mk "adh" .asi]
               else [Piece.mk a.base .atasuc]
  first ++ [⟨a.base, .aati⟩] ++
    (distanceEndings a c d).map (fun e => ⟨a.base, e⟩)

def directionals (b : DirectionStem) (c : SourceCase) (s : Sense)
    (d : Distance) (r : Register) : List Piece :=
  if c ≠ .other ∧ inSense b s = true then
    match b with
    | .puurva => [⟨"pur", .astaati⟩, ⟨"pur", .asi⟩]
    | .para => [⟨"par", .astaati⟩, ⟨"par", .atasuc⟩]
    | .avara => [⟨"avar", .astaati⟩, ⟨"av", .astaati⟩,
        ⟨"avar", .atasuc⟩, ⟨"av", .asi⟩]
    | .anc f => [⟨f.base, .luk⟩]
    | .uurdhva => [⟨"upa", .ril⟩, ⟨"upa", .rishtaatil⟩]
    | .apara => [⟨"paśc", .aati⟩] ++
        (if r = .vedic then [⟨"paśc", .shortA⟩, ⟨"paśc", .longA⟩] else [])
    | .axis a => axial a c d
    | .aindrii => []
  else []

def dirWords (b : DirectionStem) (c : SourceCase) (s : Sense)
    (d : Distance) (r : Register) : List String :=
  (directionals b c s d r).map Piece.word

def endings (b : DirectionStem) (c : SourceCase) (s : Sense)
    (d : Distance) (r : Register) : List Ending :=
  (directionals b c s d r).map Piece.suffix

-- coverage: 5.3.27 | astatiRange | All nine case and sense pairings license purastāt on pūrva while derivative aindrī is excluded
theorem astatiRange (c : SourceCase) (s : Sense) (d : Distance) (r : Register) :
    ("purastāt" ∈ dirWords .puurva c s d r ↔
      (c = .nom ∨ c = .abl ∨ c = .loc) ∧
      (s = .direction ∨ s = .place ∨ s = .time)) ∧
    dirWords .aindrii c s d r = [] := by
  cases c <;> cases s <;> simp [dirWords, directionals, inSense, Piece.word]

theorem caseAndSenseBlock (b : DirectionStem) (c : SourceCase) (s : Sense)
    (d : Distance) (r : Register) :
    directionals b .other s d r = [] ∧
    directionals b c .other d r = [] ∧
    directionals (.axis .dakshina) c .time d r = [] := by
  cases b <;> simp [directionals, inSense]

-- coverage: 5.3.28 | atasucDisplaces | On the three axis words in the direction reading only north and south replace astāti by atasuc
theorem atasucDisplaces (a : Axis) (c : SourceCase) (d : Distance) (r : Register) :
    (.atasuc ∈ endings (.axis a) c .direction d r ↔
      c ≠ .other ∧ (a = .uttara ∨ a = .dakshina)) ∧
    (.astaati ∈ endings (.axis a) c .direction d r ↔ c ≠ .other ∧ a = .adhara) := by
  cases a <;> cases c <;> cases d <;> simp [endings, directionals, inSense, axial, distanceEndings]

-- coverage: 5.3.29 | alternativesForParaAvara | Both astāti and atasuc survive on para and avara in all three source cases
theorem alternativesForParaAvara (c : SourceCase) (d : Distance) (r : Register) :
    ("parastāt" ∈ dirWords .para c .direction d r ∧
     "parataḥ" ∈ dirWords .para c .direction d r ∧
     "avarastāt" ∈ dirWords .avara c .direction d r ∧
     "avarataḥ" ∈ dirWords .avara c .direction d r) ↔ c ≠ .other := by
  cases c <;> simp [dirWords, directionals, inSense, Piece.word]

-- coverage: 5.3.30 | elidedAstati | Two añc stems retain their prepared pause form with zero directional suffix in the three cases
theorem elidedAstati (f : Facing) (c : SourceCase) (d : Distance) (r : Register)
    (hc : c ≠ .other) :
    endings (.anc f) c .direction d r = [.luk] ∧
    dirWords (.anc f) c .direction d r = [f.base] := by
  simp [endings, dirWords, directionals, hc, inSense, Piece.word]

-- coverage: 5.3.31 | upperDoublet | Both special upa forms replace the ordinary astāti output for ūrdhva in the place reading
theorem upperDoublet (c : SourceCase) (d : Distance) (r : Register) :
    dirWords .uurdhva c .place d r =
      (if c = .other then [] else ["upari", "upariṣṭāt"]) := by
  cases c <;> rfl

-- coverage: 5.3.32 | posteriorForm | The special paścāt remains available on simple apara across the three cases and both registers
theorem posteriorForm (c : SourceCase) (d : Distance) (r : Register) :
    "paścāt" ∈ dirWords .apara c .direction d r ↔ c ≠ .other := by
  cases c <;> cases r <;> simp [dirWords, directionals, inSense, Piece.word]

-- coverage: 5.3.33 | vedicPosterior | The Vedic time reading adds short and long variants without removing paścāt
theorem vedicPosterior (c : SourceCase) (d : Distance) (hc : c ≠ .other) :
    dirWords .apara c .time d .ordinary = ["paścāt"] ∧
    dirWords .apara c .time d .vedic =
      dirWords .apara c .time d .ordinary ++ ["paśca", "paścā"] := by
  cases c <;> first | contradiction | exact ⟨rfl, rfl⟩

/-- Isolate the shared distance-sensitive part of the directional alternatives,
so the scope proofs also hold after appending it to the earlier licenses. -/
theorem axisProjection (a : Axis) (c : SourceCase) (d : Distance) (r : Register) :
    endings (.axis a) c .place d r =
      (if c = .other then [] else
        (if a = .adhara then [.astaati, .asi] else [.atasuc]) ++
        [.aati] ++ distanceEndings a c d) := by
  cases c <;> cases a <;> cases d <;> rfl

-- coverage: 5.3.34 | atiRetained | Āti stays available for all three stems in the place reading across both distances and all three cases
theorem atiRetained (a : Axis) (c : SourceCase) (d : Distance) (r : Register) :
    .aati ∈ endings (.axis a) c .place d r ↔ c ≠ .other := by
  rw [axisProjection]
  cases c <;> cases a <;> simp

-- coverage: 5.3.35 | enapScope | Enap is an additional near option on the three stems only for the nominative or locative
theorem enapScope (a : Axis) (c : SourceCase) (d : Distance) (r : Register) :
    (.enap ∈ endings (.axis a) c .place d r ∧
     .aati ∈ endings (.axis a) c .place d r) ↔
      d = .near ∧ (c = .nom ∨ c = .loc) := by
  rw [axisProjection]
  cases a <;> cases c <;> cases d <;> decide

-- coverage: 5.3.36 | southernAc | The non-ablative restriction extends to southern āc across both distance readings
theorem southernAc (c : SourceCase) (d : Distance) (r : Register) :
    .aac ∈ endings (.axis .dakshina) c .place d r ↔ c = .nom ∨ c = .loc := by
  rw [axisProjection]
  cases c <;> cases d <;> decide

-- coverage: 5.3.37 | southernAhi | Only a far non-ablative permits āhi alongside southern āc among the three source cases
theorem southernAhi (c : SourceCase) (d : Distance) (r : Register) :
    (.aahi ∈ endings (.axis .dakshina) c .place d r ↔
      d = .far ∧ (c = .nom ∨ c = .loc)) ∧
    (.aahi ∈ endings (.axis .dakshina) c .place d r →
      .aac ∈ endings (.axis .dakshina) c .place d r) := by
  rw [axisProjection]
  cases c <;> cases d <;> decide

-- coverage: 5.3.38 | northernPair | On uttara both āc and āhi require distance and exclude the ablative
theorem northernPair (c : SourceCase) (d : Distance) (r : Register) :
    (.aac ∈ endings (.axis .uttara) c .place d r ↔
      d = .far ∧ (c = .nom ∨ c = .loc)) ∧
    (.aahi ∈ endings (.axis .uttara) c .place d r ↔
      .aac ∈ endings (.axis .uttara) c .place d r) := by
  rw [axisProjection]
  cases c <;> cases d <;> decide

-- coverage: 5.3.39 | asiRestoresAblative | Asi pairs pur adh av with their three stems and includes the ablative despite the preceding prohibition
theorem asiRestoresAblative (c : SourceCase) (d : Distance) (r : Register) :
    ("puraḥ" ∈ dirWords .puurva c .place d r ∧
     "adhaḥ" ∈ dirWords (.axis .adhara) c .place d r ∧
     "avaḥ" ∈ dirWords .avara c .place d r) ↔
    c = .loc ∨ c = .abl ∨ c = .nom := by
  cases c <;> simp [dirWords, directionals, inSense, axial, Piece.word]

theorem nearFarExamples :
    dirWords (.axis .uttara) .loc .place .near .ordinary =
      ["uttarataḥ", "uttarāt", "uttareṇa"] ∧
    dirWords (.axis .uttara) .loc .place .far .ordinary =
      ["uttarataḥ", "uttarāt", "uttarā", "uttarāhi"] ∧
    dirWords (.axis .dakshina) .loc .place .near .ordinary =
      ["dakṣiṇataḥ", "dakṣiṇāt", "dakṣiṇena", "dakṣiṇā"] ∧
    dirWords (.axis .dakshina) .loc .place .far .ordinary =
      ["dakṣiṇataḥ", "dakṣiṇāt", "dakṣiṇā", "dakṣiṇāhi"] ∧
    dirWords (.axis .adhara) .abl .place .near .ordinary =
      ["adhastāt", "adhaḥ", "adharāt"] := by decide

/-! ## Interaction across the whole directional fragment

The difference between the nominative or locative outputs and the ablative
outputs can be read off the suffix identities, independently of their
spelling. In particular the Vedic long a of 5.3.33 is distinct from āc.
-/

def sharedWithAblative (p : Piece) : Bool :=
  match p.suffix with
  | .enap | .aac | .aahi => false
  | _ => true

theorem nomLocAgree (b : DirectionStem) (s : Sense) (d : Distance) (r : Register) :
    directionals b .nom s d r = directionals b .loc s d r := by
  cases b <;> simp [directionals, axial, distanceEndings]

theorem recoverAblative (b : DirectionStem) (s : Sense) (d : Distance) (r : Register) :
    (directionals b .loc s d r).filter sharedWithAblative =
      directionals b .abl s d r := by
  by_cases h : inSense b s = true
  · cases b with
    | axis a =>
      cases a <;> cases d <;>
        simp [directionals, h, axial, distanceEndings, sharedWithAblative]
    | apara => cases r <;> simp [directionals, h, sharedWithAblative]
    | _ => simp [directionals, h, sharedWithAblative]
  · simp [directionals, h]

end Panini.Batch.B110
