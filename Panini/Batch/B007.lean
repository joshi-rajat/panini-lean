import Std

/-!
# Aṣṭādhyāyī 1.2.46–65 · nominal stems, agreement, number and ekaśeṣa

The readings, contrasts and Sanskrit examples below follow the Kāśikāvṛtti
on these sūtras, also 1.1.48, 1.1.52 and 1.2.28 for shortening.
https://sa.wikisource.org/wiki/काशिकावृत्तिः/प्रथमोध्यायः

Sūtra text and numbering follow entries 121–140 in the pinned data.
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

This is a collection of local operations on already analysed expressions.
It does not infer Sanskrit segmentations, affix licences, lexical senses,
or the intended type of coordination from the sounds. Outputs are stems
or grammatical features, before case endings, accent and external sandhi.
-/

namespace Panini.Batch.B007

inductive Gender where
  | masculine | feminine | neuter
  deriving DecidableEq, Repr

inductive Number where
  | singular | dual | plural
  deriving DecidableEq, Repr

/-- The distinction between luk and lup matters independently of the
absence of an audible suffix. The caller supplies the elision analysis. -/
inductive Loss where
  | none | otherLuk | taddhitaLuk | taddhitaLup
  deriving DecidableEq, Repr

/-! ## 1.2.46–50

The simple stems are supplied by the lexicon. This small grammar permits
kṛt on a root, taddhita on a stem, and compounds of stems. Inflection
and juxtaposition are separate constructors so a phrase or inflected
word cannot inherit the designation of its internal stems.
-/

inductive Formation where
  | simple | root
  | krt (d : Formation)
  | taddhita (d : Formation)
  | compound (a b : Formation)
  | inflected (d : Formation)
  | phrase (a b : Formation)
  deriving Repr

def isStem : Formation → Bool
  | .simple => true
  | .krt .root => true
  | .taddhita d => isStem d
  | .compound a b => isStem a && isStem b
  | _ => false

/-- The selected oral vowel finals. The two-character strings ai and au
represent single segments, so shortening always replaces one segment. -/
inductive Vowel where
  | a | i | u | longA | longI | longU | e | ai | o | au
  deriving DecidableEq, Repr

def Vowel.text : Vowel → String
  | .a => "a" | .i => "i" | .u => "u"
  | .longA => "ā" | .longI => "ī" | .longU => "ū"
  | .e => "e" | .ai => "ai" | .o => "o" | .au => "au"

def Vowel.short : Vowel → Vowel
  | .a | .longA => .a
  | .i | .longI | .e | .ai => .i
  | .u | .longU | .o | .au => .u

theorem shortening_idempotent (v : Vowel) : v.short.short = v.short := by
  cases v <;> rfl

/-- A bare long ī need not be a feminine affix. For the affixed examples
we restrict to a-stems, storing the material before thematic a, so that
removing the affix exposes a. The final go is identified lexically.
Exclude the īyas-bahuvrīhi exception and the extended sūcī reading of
1.2.50. Initial changes are already included in the input strings. -/
inductive FinalMember where
  | bare (body : String) (v : Vowel)
  | go
  | femA (body : String)
  | femI (body : String)
  deriving Repr

def FinalMember.body : FinalMember → String
  | .bare b _ | .femA b | .femI b => b
  | .go => "g"

def FinalMember.vowel : FinalMember → Vowel
  | .bare _ v => v
  | .go => .o
  | .femA _ => .longA
  | .femI _ => .longI

/-- Local priority: the specific i of goṇī precedes affix loss, which
precedes the ordinary shortening of a subordinate final. -/
def resolveFinal (d : Formation) (g : Gender) (sub : Bool) (loss : Loss)
    (m : FinalMember) : Vowel :=
  if !isStem d then m.vowel
  else
    match sub, m, loss with
    | true, .femI b, .taddhitaLuk => if b = "goṇ" then .i else .a
    | true, .femA _, .taddhitaLuk => .a
    | true, .femI _, _ | true, .femA _, _ | true, .go, _ => m.vowel.short
    | _, _, _ => if g = .neuter then m.vowel.short else m.vowel

def realize (d : Formation) (g : Gender) (sub : Bool) (loss : Loss)
    (initial : String) (m : FinalMember) : String :=
  initial ++ m.body ++ (resolveFinal d g sub loss m).text

-- coverage: 1.2.46 | derivedStemClosure | Stem designation composes over a root with krt, stem with taddhita and binary compound. An inflection or phrase blocks it.
theorem derivedStemClosure (a b : Formation) (ha : isStem a = true)
    (hb : isStem b = true) :
    isStem (.krt .root) = true ∧
    isStem (.taddhita a) = true ∧ isStem (.compound a b) = true ∧
    isStem (.compound (.taddhita a) (.compound b (.krt .root))) = true ∧
    isStem (.inflected a) = false ∧ isStem (.phrase a b) = false := by
  simp [isStem, ha, hb]

-- coverage: 1.2.47 | neuterFinal | Ordinary vowel finals of admitted neuter stems shorten, preserving all preceding material.
theorem neuterFinal (d : Formation) (hd : isStem d = true) (p b : String)
    (v : Vowel) (s : Bool) (e : Loss) :
    realize d .neuter s e p (.bare b v) = p ++ b ++ v.short.text := by
  cases s <;> simp [realize, resolveFinal, hd, FinalMember.body, FinalMember.vowel]

theorem neuterBoundaries :
    realize (.compound .simple .simple) .neuter true .none "ati" (.bare "r" .ai) = "atiri" ∧
    realize (.compound .simple .simple) .neuter true .none "ati" (.bare "n" .au) = "atinu" ∧
    realize (.inflected .simple) .neuter false .none "" (.bare "kāṇḍ" .e) = "kāṇḍe" ∧
    realize .simple .masculine false .none "" (.bare "grāmaṇ" .longI) = "grāmaṇī" := by
  decide

-- coverage: 1.2.48 | subordinateFinal | For subordinate go and thematic feminine endings in compounds, shortening is independent of outer gender. Bare long i is distinct.
theorem subordinateFinal (a b : Formation) (ha : isStem a = true)
    (hb : isStem b = true) (g : Gender) (p t : String) :
    realize (.compound a b) g true .none p .go = p ++ "g" ++ "u" ∧
    realize (.compound a b) g true .none p (.femI t) = p ++ t ++ "i" ∧
    realize (.compound a b) g true .none p (.femA t) = p ++ t ++ "a" ∧
    realize (.compound a b) .masculine true .none p (.bare t .longI) = p ++ t ++ "ī" := by
  simp [realize, resolveFinal, isStem, ha, hb, FinalMember.body, FinalMember.vowel,
    Vowel.short, Vowel.text]

theorem goAndFeminineBoundaries :
    realize (.compound .simple .simple) .masculine true .none "citra" .go = "citragu" ∧
    realize (.compound .simple .simple) .feminine false .none "rāja" (.femI "kumār") =
      "rājakumārī" := by decide

-- coverage: 1.2.49 | feminineLossExactly | In the selected ordinary feminine i class, thematic a is restored exactly under subordination and taddhita-luk.
theorem feminineLossExactly (d : Formation) (hd : isStem d = true)
    (g : Gender) (s : Bool) (e : Loss) (b : String) (h : b ≠ "goṇ") :
    resolveFinal d g s e (.femI b) = .a ↔ s = true ∧ e = .taddhitaLuk := by
  cases s <;> cases e <;> cases g <;>
    simp [resolveFinal, hd, h, FinalMember.vowel, Vowel.short]

-- coverage: 1.2.50 | goniOverridesLoss | In a taddhita-luk purchase expression ending in subordinate goni, i replaces the final instead of restoring a.
theorem goniOverridesLoss (d : Formation) (hd : isStem d = true)
    (g : Gender) (p : String) :
    realize d g true .taddhitaLuk p (.femI "goṇ") = p ++ "goṇ" ++ "i" ∧
    realize d g true .taddhitaLuk p (.femI "śaṣkul") = p ++ "śaṣkul" ++ "a" := by
  simp [realize, resolveFinal, hd, FinalMember.body, Vowel.text]

theorem purchaseContrast :
    let d := Formation.taddhita (.compound .simple .simple)
    realize d .masculine true .taddhitaLuk "pañca" (.femI "goṇ") = "pañcagoṇi" ∧
    realize d .masculine true .taddhitaLuk "pañca" (.femI "śaṣkul") = "pañcaśaṣkula" := by
  decide

/-! ## 1.2.51–52

In the ordinary place-name case both features pass together. Kāśikā ad
1.2.51 also distinguishes the harītakī group (gender only) and khalatika
group (number only). We take group membership as lexical. Qualifier paths
below concern the ordinary place names only. A class noun introduces its
own controller for adjectives attached to it. Human lup is excluded.
-/

structure Features where
  gender : Gender
  number : Number
  deriving DecidableEq, Repr

inductive LupGroup where
  | regular | haritaki | khalatika
  deriving DecidableEq, Repr

def agree (loss : Loss) (base ordinary : Features)
    (group : LupGroup := .regular) : Features :=
  if loss = .taddhitaLup then
    match group with
    | .regular => base
    | .haritaki => ⟨base.gender, ordinary.number⟩
    | .khalatika => ⟨ordinary.gender, base.number⟩
  else ordinary

inductive Modifier where
  | quality
  | classNoun (own : Features)
  deriving Repr

def follow : Features → List Modifier → Features
  | f, [] => f
  | f, .quality :: more => follow f more
  | _, .classNoun own :: more => follow own more

-- coverage: 1.2.51 | transferExactlyLup | In the regular group with distinct ordinary and base features, gender and number together transfer exactly on lup, excluding luk.
theorem transferExactlyLup (e : Loss) (base ordinary : Features)
    (different : base ≠ ordinary) :
    agree e base ordinary = base ↔ e = .taddhitaLup := by
  cases e <;> simp [agree, Ne.symm different]

theorem selectiveTransfer (base ordinary : Features) :
    let fruit := agree .taddhitaLup base ordinary .haritaki
    let forest := agree .taddhitaLup base ordinary .khalatika
    fruit.gender = base.gender ∧ fruit.number = ordinary.number ∧
    forest.gender = ordinary.gender ∧ forest.number = base.number ∧
    agree .taddhitaLuk base ordinary .haritaki = ordinary ∧
    agree .taddhitaLuk base ordinary .khalatika = ordinary := by
  simp [agree]

theorem fruitAndForest :
    let objects : Features := ⟨.neuter, .plural⟩
    agree .taddhitaLup ⟨.feminine, .singular⟩ objects .haritaki =
      ⟨.feminine, .plural⟩ ∧
    agree .taddhitaLup ⟨.masculine, .singular⟩ objects .khalatika =
      ⟨.neuter, .singular⟩ := by decide

theorem directQualities (f : Features) (n : Nat) (path : List Modifier) :
    follow f (List.replicate n .quality ++ path) = follow f path := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, follow] using ih

-- coverage: 1.2.52 | classNounBarrier | Direct adjective chains inherit both features. An intervening class noun blocks transfer throughout its adjective chain.
theorem classNounBarrier (base ordinary own : Features) (n m : Nat) :
    let head := agree .taddhitaLup base ordinary
    follow head (List.replicate (n + 1) .quality) = base ∧
    follow head (List.replicate n .quality ++ .classNoun own ::
      List.replicate m .quality) = own := by
  have qualities (f : Features) (k : Nat) :
      follow f (List.replicate k .quality) = f := by
    simpa [follow] using directQualities f k []
  simp [agree, directQualities, follow, qualities]

def men : Features := ⟨.masculine, .plural⟩
def district : Features := ⟨.masculine, .singular⟩

theorem pancalaAgreement :
    let head := agree .taddhitaLup men district
    follow head [.quality] = men ∧
    follow head [.classNoun district, .quality] = district ∧
    agree .taddhitaLuk men district = district := by decide

/-! ## 1.2.53–55

These are metalinguistic arguments. We compare the preceding account with
direct lexical storage of a name. In the masculine a-stem fragment, the
recorded nominative form identifies number independently of the residents.
Gender and the form are lexical observations. A derivation conditional on
residence is the rival hypothesis, not a prerequisite for using the name.
The attestation without the original connection is from Kāśikā ad 1.2.55.
-/

def masculineNom (body : String) (n : Number) : String :=
  body ++ match n with
    | .singular => "aḥ"
    | .dual => "au"
    | .plural => "āḥ"

def readMasculineNom (body form : String) : Option Number :=
  [Number.singular, .dual, .plural].find? (fun n => masculineNom body n == form)

theorem pancalaNumberUnique (n : Number) :
    (masculineNom "pañcāl" n = "pañcālāḥ" ↔ n = .plural) ∧
    readMasculineNom "pañcāl" (masculineNom "pañcāl" n) = some n := by
  cases n <;> decide

structure PlaceReading where
  /-- No derivational suffix at all, or a suffix subject to elision. -/
  suffix : Option Loss
  features : Features
  deriving DecidableEq, Repr

inductive Account where
  | conventional | byResidence
  deriving DecidableEq, Repr

def readPancala (account : Account) (related : Bool) : Option PlaceReading :=
  match account with
  | .conventional =>
    (readMasculineNom "pañcāl" "pañcālāḥ").map fun n => ⟨none, ⟨.masculine, n⟩⟩
  | .byResidence =>
    if related then some ⟨some .taddhitaLup, agree .taddhitaLup men district⟩
    else none

def observedAgreement (a : Account) (related : Bool) (path : List Modifier) :=
  (readPancala a related).map fun r => follow r.features path

-- coverage: 1.2.53 | sameObservedAgreement | Reading the recorded masculine name gives the same agreement on every qualifier path as transfer from the residents.
theorem sameObservedAgreement (path : List Modifier) :
    readMasculineNom "pañcāl" "pañcālāḥ" = some .plural ∧
    observedAgreement .conventional true path =
      observedAgreement .byResidence true path := by
  constructor
  · decide
  · rfl

-- coverage: 1.2.54 | noSuffixRequired | The conventional name analysis recovers the masculine plural without a taddhita or a lup operation, independently of residence.
theorem noSuffixRequired (related : Bool) :
    readPancala .conventional related = some ⟨none, men⟩ ∧
    ∀ r, readPancala .byResidence related = some r → r.suffix ≠ none := by
  constructor
  · rfl
  · cases related <;> simp [readPancala]

-- coverage: 1.2.55 | persistentName | In the two-account comparison, attestation both with and without residence rules out a purely relational derivation.
theorem persistentName (a : Account) :
    (∀ related : Bool, ∃ r, readPancala a related = some r) ↔
      a = .conventional := by
  constructor
  · intro h
    cases a with
    | conventional => rfl
    | byResidence => simpa [readPancala] using h false
  · rintro rfl related
    exact ⟨_, (noSuffixRequired related).1⟩

/-! ## 1.2.56–57

Restricted checks of the commentary's ordinary-usage arguments. These
are finite semantic comparisons, not claims that the examples uniquely
determine a general theory of meaning.

For rājapuruṣa and aupagava, model a command to bring someone. The
contrasts are with the source alone, anyone fitting the unqualified
head, or bringing both. Two persons are available for each head, of
whom just one bears the relevant relation. The candidate interpretations
are evaluated on that scene before comparison to the observed response.
-/

inductive Person where
  | king | upagu | servant | otherMan | descendant | otherChild
  deriving DecidableEq, Repr

inductive Command where
  | rajapurusa | aupagava
  deriving DecidableEq, Repr

inductive Interpretation where
  | source | unrestrictedHead | restrictedHead | both
  deriving DecidableEq, Repr

def sourceOf : Command → Person
  | .rajapurusa => .king
  | .aupagava => .upagu

def candidates : Command → List Person
  | .rajapurusa => [.servant, .otherMan]
  | .aupagava => [.descendant, .otherChild]

def relatedTo : Person → Option Person
  | .servant => some .king
  | .descendant => some .upagu
  | _ => none

def response (c : Command) (mode : Interpretation) : List Person :=
  let relevant := (candidates c).filter (fun p => relatedTo p == some (sourceOf c))
  match mode with
  | .source => [sourceOf c]
  | .unrestrictedHead => candidates c
  | .restrictedHead => relevant
  | .both => sourceOf c :: relevant

-- coverage: 1.2.56 | ordinaryCommands | In the two illustrative scenes, the ordinary responses distinguish restricted head reference from three rival readings for each construction.
theorem ordinaryCommands (m : Interpretation) :
    (response .rajapurusa m = [.servant] ↔ m = .restrictedHead) ∧
    (response .aupagava m = [.descendant] ↔ m = .restrictedHead) := by
  cases m <;> decide

/-- The time part of 1.2.57 only. Compare a conventional waking interval
with a full civil day. We leave times outside a chosen window unresolved.
No historical clock hours are assumed. The dates are consecutive ordinals. -/
inductive DayWindow where
  | full
  | waking (rise rest : Fin 24)

inductive TimeWord where
  | hyas | adya | svas
  deriving DecidableEq, Repr

def timeWord (now event : Nat) (hour : Fin 24) (w : DayWindow) : Option TimeWord :=
  let covered := match w with
    | .full => true
    | .waking rise rest => decide (rise ≤ hour ∧ hour < rest)
  if covered then
    if event = now then some .adya
    else if event + 1 = now then some .hyas
    else if event = now + 1 then some .svas
    else none
  else none

-- coverage: 1.2.57 | ordinaryDayWords | Temporal part only. Yesterday, today and tomorrow on shared waking hours are independent of the two proposed day boundaries.
theorem ordinaryDayWords (d : Nat) (rise h rest : Fin 24)
    (inside : rise ≤ h ∧ h < rest) :
    (∀ e, timeWord (d+1) e h (.waking rise rest) = timeWord (d+1) e h .full) ∧
    timeWord (d+1) d h .full = some .hyas ∧
    timeWord (d+1) (d+1) h .full = some .adya ∧
    timeWord (d+1) (d+2) h .full = some .svas := by
  simp [timeWord, inside]

theorem windowsCanDiffer :
    timeWord 1 1 0 (.waking 6 22) ≠ timeWord 1 1 0 .full := by decide

/-! ## 1.2.58–63

The argument `usual` is the number expected before this group of rules.
This distinction matters for collective singulars in 1.2.63. Lists are
sets of alternatives in a fixed order, with the ordinary choice first
when it is permitted. A single kind as such differs from an individual
or a representation of a kind. We take the Kāśikā's qualifications on
an explicit numeral and on modified asmad, excluding the reported extension
to honorific yuṣmad. For asterisms we check astronomical use separately
from the spelling and recognize the stated synonyms of Tiṣya.
-/

inductive Star where
  | phalguni | prosthapada | punarvasu | visakha | tisya | pusya | siddhya | other
  deriving DecidableEq, Repr

inductive Use where
  | ordinary
  | kind (explicitNumeral : Bool)
  | asmad (modified : Bool)
  | namedPair (name : Star) (astral : Bool)
  | combined (first second : Star) (astral dvandva : Bool)
  deriving Repr

def starAlternative (vedic : Bool) : Star → Option Number
  | .phalguni | .prosthapada => some .plural
  | .punarvasu | .visakha => if vedic then some .singular else none
  | _ => none

def tisyaName : Star → Bool
  | .tisya | .pusya | .siddhya => true
  | _ => false

def numbers (vedic : Bool) (u : Use) (usual : Number) : List Number :=
  match u with
  | .ordinary => [usual]
  | .kind counted =>
    if counted = false ∧ usual = .singular then [.singular, .plural] else [usual]
  | .asmad modified =>
    if modified = false ∧ usual ≠ .plural then [usual, .plural] else [usual]
  | .namedPair word sky =>
    if sky = true ∧ usual = .dual then usual :: (starAlternative vedic word).toList
    else [usual]
  | .combined a b sky compound =>
    if sky = true ∧ compound = true ∧ tisyaName a = true ∧
        b = .punarvasu ∧ usual = .plural then [.dual]
    else [usual]

/-- One number is chosen for a head and all its agreeing adjectives.
This rules out mixtures such as singular head with plural qualifier. -/
def agreementChoices (vedic : Bool) (u : Use) (usual : Number)
    (adjectives : Nat) : List (List Number) :=
  (numbers vedic u usual).map (fun n => List.replicate (adjectives + 1) n)

-- coverage: 1.2.58 | kindAgreement | A single kind without an explicit numeral offers singular or plural for the whole agreeing phrase. Other counts and numerals block the extra option.
theorem kindAgreement (vedic counted : Bool) (usual : Number) (k : Nat) :
    (numbers vedic (.kind counted) usual ≠ [usual] ↔
      counted = false ∧ usual = .singular) ∧
    agreementChoices vedic (.kind false) .singular k =
      [List.replicate (k + 1) .singular, List.replicate (k + 1) .plural] := by
  cases counted <;> cases usual <;> simp [agreementChoices, numbers]

-- coverage: 1.2.59 | asmadPlural | Unmodified asmad permits a plural alternative for one and two. Modification blocks it, and ordinary plural is unique.
theorem asmadPlural (vedic modified : Bool) (usual : Number) :
    (numbers vedic (.asmad modified) usual = [usual, .plural] ↔
      modified = false ∧ (usual = .singular ∨ usual = .dual)) ∧
    numbers vedic (.asmad true) usual = [usual] ∧
    numbers vedic (.asmad modified) .plural = [.plural] := by
  cases modified <;> cases usual <;> simp [numbers]

-- coverage: 1.2.60 | pairedStarPlural | Exactly Phalguni and Prosthapada in astronomical dual use allow the extra plural, independently of register.
theorem pairedStarPlural (vedic sky : Bool) (word : Star) (usual : Number) :
    numbers vedic (.namedPair word sky) usual = [.dual, .plural] ↔
    sky = true ∧ usual = .dual ∧ (word = .phalguni ∨ word = .prosthapada) := by
  cases usual <;> cases sky <;> simp [numbers]
  cases word <;> cases vedic <;> decide

-- coverage: 1.2.61 | punarvasuOptions | Astronomical dual Punarvasu has an additional singular only in the Vedic register, preserving the dual.
theorem punarvasuOptions (vedic sky : Bool) (usual : Number) :
    numbers vedic (.namedPair .punarvasu sky) usual =
      if vedic = true ∧ sky = true ∧ usual = .dual then [.dual, .singular]
      else [usual] := by
  cases vedic <;> cases sky <;> cases usual <;> decide

-- coverage: 1.2.62 | visakhaExtension | Visakha inherits the same three conditions as Punarvasu. No other named pair in the model has the dual-singular alternation.
theorem visakhaExtension (vedic sky : Bool) (usual : Number) (word : Star) :
    numbers vedic (.namedPair .visakha sky) usual =
      numbers vedic (.namedPair .punarvasu sky) usual ∧
    (numbers vedic (.namedPair word sky) usual = [.dual, .singular] ↔
      vedic = true ∧ sky = true ∧ usual = .dual ∧
        (word = .punarvasu ∨ word = .visakha)) := by
  constructor
  · rfl
  · cases usual <;> cases sky <;> simp [numbers]
    cases word <;> cases vedic <;> decide

-- coverage: 1.2.63 | mandatoryDual | The astronomical Tisya and Punarvasu dvandva replaces a pending plural with dual alone. The collective singular and nonastral or non-dvandva uses are preserved.
theorem mandatoryDual (vedic sky dv : Bool) (a b : Star) (usual : Number) :
    (numbers vedic (.combined a b sky dv) usual ≠ [usual] ↔
      sky = true ∧ dv = true ∧ (a = .tisya ∨ a = .pusya ∨ a = .siddhya) ∧
        b = .punarvasu ∧ usual = .plural) ∧
    numbers vedic (.combined .tisya .punarvasu true true) .plural = [.dual] ∧
    numbers vedic (.combined a b sky dv) .singular = [.singular] := by
  have names : tisyaName a = true ↔ a = .tisya ∨ a = .pusya ∨ a = .siddhya := by
    cases a <;> decide
  refine ⟨?_, rfl, ?_⟩
  · cases usual <;> simp [numbers, names]
  · simp [numbers]

/-- An invariant of the entire number dispatcher. There are no empty or
duplicate lists. Every optional choice keeps the ordinary number and adds
a distinct singular or plural. Only plural can be replaced outright. -/
theorem numberChoiceShape (vedic : Bool) (u : Use) (usual : Number) :
    numbers vedic u usual = [usual] ∨
    (∃ alt, numbers vedic u usual = [usual, alt] ∧ alt ≠ usual ∧ alt ≠ .dual) ∨
    (usual = .plural ∧ numbers vedic u usual = [.dual]) := by
  cases u with
  | ordinary => exact Or.inl rfl
  | kind counted => cases counted <;> cases usual <;> simp [numbers]
  | asmad modified => cases modified <;> cases usual <;> simp [numbers]
  | namedPair word sky =>
    cases usual <;> cases sky <;> simp [numbers]
    cases word <;> cases vedic <;> simp [starAlternative]
  | combined a b sky dv =>
    simp only [numbers]
    split
    · rename_i h
      exact Or.inr (Or.inr ⟨h.2.2.2.2, rfl⟩)
    · exact Or.inl rfl

theorem numberBoundaries :
    numbers false .ordinary .singular = [.singular] ∧
    numbers true (.namedPair .phalguni false) .dual = [.dual] ∧
    numbers true (.namedPair .punarvasu false) .dual = [.dual] ∧
    numbers false (.namedPair .visakha true) .dual = [.dual] ∧
    numbers false (.combined .pusya .punarvasu true true) .plural = [.dual] ∧
    numbers true (.combined .siddhya .punarvasu true false) .plural = [.plural] ∧
    numbers false (.combined .tisya .punarvasu false true) .plural = [.plural] ∧
    numbers true (.combined .visakha .other true true) .plural = [.plural] := by
  decide

/-! ## 1.2.64–65

Inputs are individual occurrences in a proposed joint expression.
Slot identity refers to one intended inflectional position, so even
identically sounding case endings in different constructions need not
be shared. Sense identifiers can differ. We retain one actual occurrence
and record the meanings of every input occurrence. The cardinal number
used here precedes any independent override.
-/

inductive CaseRole where
  | nominative | accusative | instrumental | dative | ablative | genitive | locative
  deriving DecidableEq, Repr

structure Slot where
  position : Nat
  role : CaseRole
  deriving DecidableEq, Repr

structure Occurrence where
  stem : String
  slot : Slot
  sense : Nat
  deriving DecidableEq, Repr

structure Residue where
  kept : Occurrence
  senses : List Nat
  deriving DecidableEq, Repr

def Residue.number (r : Residue) : Number :=
  match r.senses with
  | [_, _] => .dual
  | _ :: _ :: _ :: _ => .plural
  | _ => .singular

def retain (kept a b : Occurrence) (more : List Occurrence) : Residue :=
  ⟨kept, (a :: b :: more).map Occurrence.sense⟩

def equalForms (a b : Occurrence) (more : List Occurrence) : Option Residue :=
  if (b :: more).all (fun x => decide (x.stem = a.stem ∧ x.slot = a.slot)) then
    some (retain a a b more)
  else none

-- coverage: 1.2.64 | oneSurvivorExactly | Any joint group of at least two has one surviving first stem exactly when every form and intended case slot matches. Senses need not coincide.
theorem oneSurvivorExactly (a b : Occurrence) (more : List Occurrence) :
    equalForms a b more = some (retain a a b more) ↔
      ∀ x ∈ b :: more, x.stem = a.stem ∧ x.slot = a.slot := by
  unfold equalForms
  simp only [List.all_eq_true, decide_eq_true_eq]
  split <;> simp_all

theorem allMeaningsRetained (a b : Occurrence) (more : List Occurrence)
    (r : Residue) (h : equalForms a b more = some r) :
    r.kept = a ∧ r.senses = (a :: b :: more).map Occurrence.sense ∧
    r.number = (if more.isEmpty then .dual else .plural) := by
  unfold equalForms at h
  split at h
  · cases h
    cases more <;> simp [Residue.number, retain]
  · contradiction

def tree (sense : Nat) : Occurrence := ⟨"vṛkṣa", ⟨0, .nominative⟩, sense⟩

theorem coordinationContrasts :
    (equalForms (tree 1) (tree 2) []).map Residue.number = some .dual ∧
    (equalForms (tree 1) (tree 2) [tree 3]).map Residue.number = some .plural ∧
    equalForms (tree 1) (tree 2) [{ tree 3 with stem := "plakṣa" }] = none ∧
    equalForms (tree 1) { tree 2 with slot := ⟨1, .nominative⟩ } [] = none ∧
    equalForms ⟨"brāhmaṇa", ⟨0, .instrumental⟩, 1⟩
      ⟨"brāhmaṇa", ⟨0, .dative⟩, 2⟩ [] = none := by decide

/-- A masculine patronymic fragment. These are technical gotra and yuvan
categories, not chronological ages. The additional distinction is an
opaque feature independent of family and patronymic grade. The readings
of it and of the name are supplied, not inferred from a spelling. -/
inductive Family where
  | garga | vatsa
  deriving DecidableEq, Repr

inductive Grade where
  | founder | gotra | yuvan
  deriving DecidableEq, Repr

def patronymic : Family → Grade → String
  | .garga, .founder => "garga"
  | .garga, .gotra => "gārgya"
  | .garga, .yuvan => "gārgyāyaṇa"
  | .vatsa, .founder => "vatsa"
  | .vatsa, .gotra => "vātsya"
  | .vatsa, .yuvan => "vātsyāyana"

structure Relative where
  family : Family
  grade : Grade
  additional : Nat
  slot : Slot
  sense : Nat
  deriving DecidableEq, Repr

def Relative.word (r : Relative) : Occurrence :=
  ⟨patronymic r.family r.grade, r.slot, r.sense⟩

/-- This checks just the extension to unlike patronymics. The same-form
operation on ordinary inputs is separate. -/
def familyPair (a b : Relative) : Option Residue :=
  if a.slot = b.slot ∧ a.family = b.family ∧ a.additional = b.additional then
    match a.grade, b.grade with
    | .gotra, .yuvan => some (retain a.word a.word b.word [])
    | .yuvan, .gotra => some (retain b.word a.word b.word [])
    | _, _ => none
  else none

-- coverage: 1.2.65 | elderInEitherOrder | For two masculine patronymic families, a gotra and yuvan differing only in grade retain the gotra stem in either order, with dual meaning.
theorem elderInEitherOrder (f : Family) (extra : Nat) (s : Slot) (i j : Nat) :
    let a : Relative := ⟨f, .gotra, extra, s, i⟩
    let b : Relative := ⟨f, .yuvan, extra, s, j⟩
    familyPair a b = some ⟨a.word, [i, j]⟩ ∧
    familyPair b a = some ⟨a.word, [j, i]⟩ ∧
    (familyPair b a).map Residue.number = some .dual ∧
    equalForms a.word b.word [] = none := by
  cases f <;>
    simp [familyPair, retain, Relative.word, patronymic, Residue.number, equalForms]

theorem additionalDifferenceBlocks (a b : Relative)
    (h : a.family ≠ b.family ∨ a.additional ≠ b.additional ∨ a.slot ≠ b.slot) :
    familyPair a b = none := by
  unfold familyPair
  split
  · rename_i compatible
    rcases h with hf | hx | hs
    · exact (hf compatible.2.1).elim
    · exact (hx compatible.2.2).elim
    · exact (hs compatible.1).elim
  · rfl

theorem patronymicContrasts :
    let s : Slot := ⟨0, .nominative⟩
    let y : Relative := ⟨.garga, .yuvan, 0, s, 1⟩
    let g : Relative := ⟨.garga, .gotra, 0, s, 2⟩
    (familyPair y g).map (fun r => r.kept.stem) = some "gārgya" ∧
    familyPair y { g with grade := .founder } = none ∧
    familyPair y { g with family := .vatsa } = none ∧
    familyPair y { g with additional := 1 } = none := by decide

end Panini.Batch.B007
