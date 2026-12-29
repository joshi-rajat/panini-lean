import Std

/-!
# 4.3.148–167 • selected vikāra and avayava derivations

References are to the Kāśikāvṛtti ad 4.3.148–167,
https://sa.wikisource.org/wiki/काशिकावृत्तिः/चतुर्थोध्यायः
and the Nyāsa and Bālamanoramā collected at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.152.htm
and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.158.htm .
For the purchase analogy see also the Kāśikā on 5.1.20, 21, 27 and 37.

Each operation handles a local decision after the base and intended sense have
been identified. The domains are deliberately small. Gaṇas are sampled, and
the Vedic rule is tested in isolation from later lexical overrides. The ordinary
product examples exclude other special contexts such as 4.3.145. Lists record
alternatives. The supplied stem grades below are lexical data. Accent, the
general phonology of taddhitas, and inflection are outside this model.
-/

namespace Panini.Batch.B087

inductive Affix where
  | «aṇ» | «añ» | «mayaṭ» | «vuñ» | «ḍhañ» | yat | vaya | «ṭhak» | «ṭhan»
  deriving DecidableEq, Repr

/-- Exponents for the prepared stems of the examples in this module. -/
def Affix.body : Affix → String
  | .«aṇ» | .«añ» => "a"
  | .«mayaṭ» => "maya"
  | .«vuñ» => "aka"
  | .«ḍhañ» => "eya"
  | .yat => "ya"
  | .vaya => "vaya"
  | .«ṭhak» | .«ṭhan» => "ika"

inductive Grain where
  | «vrīhi» | tila | yava
  deriving DecidableEq, Repr

/-- Ordinary speech. A cake here specifically means a puroḍāśa.
For the named products this gives only the first taddhita step, before
any further suffix such as kan for yāvaka. -/
def grainSuffix (g : Grain) (cake named : Bool) : Affix :=
  if (if g = .«vrīhi» then cake else !named) then .«mayaṭ» else .«aṇ»

def grainStem (g : Grain) (cake named : Bool) : String :=
  let a := grainSuffix g cake named
  let grades := match g with
    | .«vrīhi» => ("vrīhi", "vraih")
    | .tila => ("tila", "tail")
    | .yava => ("yava", "yāv")
  (if a = .«mayaṭ» then grades.1 else grades.2) ++ a.body

-- coverage: 4.3.148 | riceCake | Ordinary vrīhi products distinguish the sacrificial cake from the other product.
theorem riceCake (named : Bool) :
    grainStem .«vrīhi» true named = "vrīhimaya" ∧
    grainStem .«vrīhi» false named = "vraiha" := by
  cases named <;> decide

-- coverage: 4.3.149 | grainNaming | Non-name condition for tila and yava at the first derivational step.
theorem grainNaming (g : Grain) (h : g ≠ .«vrīhi») (cake named : Bool) :
    (grainSuffix g cake named = .«mayaṭ» ↔ named = false) ∧
    (grainSuffix g cake named = .«aṇ» ↔ named = true) := by
  cases g <;> cases named <;> simp_all [grainSuffix]

example : grainStem .tila false false = "tilamaya" ∧
    grainStem .tila false true = "taila" ∧
    grainStem .yava false false = "yavamaya" := by decide

/-- Each SLP1 character stands for one phoneme. In particular 'E' and 'O'
are single vowels, and 'u' and 'U' have different lengths. -/
def vowelCount (w : List Char) : Nat :=
  (w.filter fun c => "aAiIuUfFxXeEoO".toList.contains c).length

/-- `none` means no mayaṭ from 4.3.150. Other rules can still apply. -/
def vedicChoice (chandas : Bool) (w : List Char) : Option Affix :=
  if chandas = true ∧ vowelCount w = 2 ∧ 'u' ∉ w ∧
      w ≠ "varDra".toList ∧ w ≠ "bilva".toList then some .«mayaṭ» else none

theorem vedicDvyac (chandas : Bool) (w : List Char) :
    vedicChoice chandas w = some .«mayaṭ» ↔
      chandas = true ∧ vowelCount w = 2 ∧ 'u' ∉ w ∧
        w ≠ "varDra".toList ∧ w ≠ "bilva".toList := by
  unfold vedicChoice
  split <;> rename_i h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

theorem countAppend (l r : List Char) :
    vowelCount (l ++ r) = vowelCount l + vowelCount r := by
  simp [vowelCount, List.filter_append]

-- coverage: 4.3.150 | extraVowelBlocks | Appending any vowel-bearing sequence disqualifies a Vedic two-vowel stem previously eligible for mayaṭ.
theorem extraVowelBlocks (w extra : List Char)
    (ok : vedicChoice true w = some .«mayaṭ») (hv : 0 < vowelCount extra) :
    vedicChoice true (w ++ extra) = none := by
  have hw := ((vedicDvyac true w).mp ok).2.1
  have hn : vowelCount (w ++ extra) ≠ 2 := by
    rw [countAppend, hw]
    omega
  simp [vedicChoice, hn]

-- coverage: 4.3.151 | shortUAnywhere | Short u blocks the Vedic rule at any position, including a nonfinal one.
theorem shortUAnywhere (l r : List Char) :
    vedicChoice true (l ++ 'u' :: r) = none := by
  simp [vedicChoice]

theorem vedicBoundaries :
    vedicChoice true "varDra".toList = none ∧
    vedicChoice true "bilva".toList = none ∧
    vedicChoice true "muYja".toList = none ∧
    vedicChoice true "DUma".toList = some .«mayaṭ» ∧
    vedicChoice true "parRa".toList = some .«mayaṭ» ∧
    vedicChoice false "parRa".toList = none ∧
    vedicChoice true "kamala".toList = none := by decide

inductive Target where
  | bow | measure | ordinary | part
  deriving DecidableEq, Repr

inductive Gold where
  | «jātarūpa» | «hāṭaka» | «tapanīya»
  deriving DecidableEq, Repr

inductive Material where
  | «tāla» | «śyāmāka» | «indrāyudha» | gold (g : Gold)
  deriving DecidableEq, Repr

/-- Prior choice in the sample from the Nyāsa on 4.3.152–153. -/
def Material.prior : Material → Affix
  | .«indrāyudha» | .gold .«tapanīya» => .«añ»
  | _ => .«mayaṭ»

def materialSuffix (m : Material) (t : Target) : Affix :=
  let useAn : Bool := match m with
    | .«tāla» => t == .bow
    | .gold _ => t == .measure
    | _ => true
  if useAn then .«aṇ» else m.prior

-- coverage: 4.3.152 | talaRestriction | Tāla requires a bow for aṇ while two other tālādi stems override their prior suffix unconditionally.
theorem talaRestriction (t : Target) :
    (materialSuffix .«tāla» t = .«aṇ» ↔ t = .bow) ∧
    (materialSuffix .«tāla» t = .«mayaṭ» ↔ t ≠ .bow) ∧
    materialSuffix .«śyāmāka» t = .«aṇ» ∧ materialSuffix .«indrāyudha» t = .«aṇ» := by
  cases t <;> decide

-- coverage: 4.3.153 | goldMeasure | Three gold terms take aṇ for a measure and preserve distinct defaults elsewhere.
theorem goldMeasure (g : Gold) (t : Target) :
    (materialSuffix (.gold g) t = .«aṇ» ↔ t = .measure) ∧
    (t ≠ .measure → materialSuffix (.gold g) t = (Material.gold g).prior) := by
  cases g <;> cases t <;> decide

inductive Animal where
  | kapota | «mayūra» | tittiri | «uṣṭra» | «eṇa» | «eṇī» | go
  deriving DecidableEq, Repr

inductive Metal where
  | rajata | «sīsa» | loha
  deriving DecidableEq, Repr

inductive Base where
  | animal (a : Animal) | metal (m : Metal) | «umā» | «ūrṇā» | payas | dru
  deriving DecidableEq, Repr

/-- Start with the broad class choice. The last four inputs use the
fallbacks relevant to this sample. In particular dru has final u. -/
def broad : Base → Affix
  | .animal _ | .metal _ => .«añ»
  | .«ūrṇā» | .dru => .«añ»
  | .«umā» | .payas => .«aṇ»

/-- The animal and metal classes are processed before the narrower rules.
The two fibres keep their separate fallback when vuñ is declined. -/
def choices (b : Base) (t : Target) : List Affix :=
  match b with
  | .animal .«uṣṭra» => [.«vuñ»]
  | .«umā» | .«ūrṇā» => [.«vuñ», broad b]
  | .animal .«eṇī» => [.«ḍhañ»]
  | .animal .go | .payas => [.yat]
  | .dru => if t = .measure then [.vaya] else [.yat]
  | _ => [broad b]

-- coverage: 4.3.154 | animalMetal | Animal and rajatādi samples take añ except the three modeled animal overrides.
theorem animalMetal (a : Animal) (m : Metal) (t : Target) :
    choices (.metal m) t = [.«añ»] ∧
    (choices (.animal a) t = [.«añ»] ↔
      a ≠ .«uṣṭra» ∧ a ≠ .«eṇī» ∧ a ≠ .go) := by
  cases a <;> simp [choices, broad]

/-- Track derivational provenance independently of the visible exponent.
The same 'a' can realize either aṇ or añ. -/
inductive Sense where
  | «vikāra» | avayava | unrelated
  deriving DecidableEq, Repr

def Affix.«ñit» : Affix → Bool
  | .«añ» | .«vuñ» | .«ḍhañ» => true
  | _ => false

/-- In the absence of the 4.3.155 exception we consider only the case
where mayaṭ would otherwise have been selected. -/
def nextSuffix (previous : Sense) (a : Affix) : Affix :=
  if previous ≠ .unrelated ∧ a.«ñit» then .«añ» else .«mayaṭ»

def iterateSuffix : Nat → Affix → Affix
  | 0, a => a
  | n+1, a => nextSuffix .«vikāra» (iterateSuffix n a)

-- coverage: 4.3.155 | repeatedDerivation | A prior ñit product or part gives añ on all subsequent product steps in this suffix sample.
theorem repeatedDerivation (s : Sense) (a : Affix) (hs : s ≠ .unrelated)
    (ha : a.«ñit» = true) (n : Nat) :
    iterateSuffix n (nextSuffix s a) = .«añ» := by
  induction n with
  | zero => simp [iterateSuffix, nextSuffix, hs, ha]
  | succ _ ih => rw [iterateSuffix, ih]; rfl

theorem provenanceMatters :
    Affix.«aṇ».body = Affix.«añ».body ∧
    nextSuffix .«vikāra» .«aṇ» = .«mayaṭ» ∧
    nextSuffix .«vikāra» .«añ» = .«añ» ∧
    nextSuffix .unrelated .«añ» = .«mayaṭ» ∧
    (choices (.animal .«uṣṭra») .part).map (nextSuffix .avayava) = [.«añ»] := by
  decide

inductive Price where
  | «niṣka» | «śata» | sahasra
  deriving DecidableEq, Repr

/-- Simple, uncompounded purchase examples. Śata here satisfies aśate.
The prepared stems are from the examples on 4.3.156. -/
def purchase : Price → List Affix
  | .«niṣka» => [.«ṭhak»]
  | .«śata» => [.«ṭhan», .yat]
  | .sahasra => [.«aṇ»]

def byAnalogy (s : Sense) (p : Price) : List Affix :=
  if s = .«vikāra» then purchase p else []

def pricedStems (s : Sense) (p : Price) : List String :=
  let stem := match p with
    | .«niṣka» => "naiṣk"
    | .«śata» => "śat"
    | .sahasra => "sāhasr"
  (byAnalogy s p).map fun a => stem ++ a.body

-- coverage: 4.3.156 | priceTransfer | Purchase analogy transfers both śata options and the niṣka and sahasra choices to vikāra alone.
theorem priceTransfer (p : Price) :
    pricedStems .«vikāra» p =
      (match p with
       | .«niṣka» => ["naiṣkika"]
       | .«śata» => ["śatika", "śatya"]
       | .sahasra => ["sāhasra"]) ∧
    pricedStems .avayava p = [] := by
  cases p <;> decide

-- coverage: 4.3.157 | camelOverride | In the shared sample uṣṭra alone obligatorily replaces animal añ with vuñ.
theorem camelOverride (b : Base) (t : Target) :
    choices b t = [.«vuñ»] ↔ b = .animal .«uṣṭra» := by
  cases b with
  | animal a => cases a <;> simp [choices, broad]
  | dru => cases t <;> decide
  | _ => simp [choices, broad]

-- coverage: 4.3.158 | optionalVun | Umā and ūrṇā retain aṇ and añ respectively, giving different possible subsequent derivations.
theorem optionalVun (t : Target) :
    choices .«umā» t = [.«vuñ», .«aṇ»] ∧ choices .«ūrṇā» t = [.«vuñ», .«añ»] ∧
    (choices .«umā» t).map (nextSuffix .«vikāra») = [.«añ», .«mayaṭ»] ∧
    (choices .«ūrṇā» t).map (nextSuffix .«vikāra») = [.«añ», .«añ»] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 4.3.159 | doeOverride | Only eṇī in the animal sample takes ḍhañ, with eṇa retaining añ.
theorem doeOverride (a : Animal) (t : Target) :
    (choices (.animal a) t = [.«ḍhañ»] ↔ a = .«eṇī») ∧
    choices (.animal .«eṇa») t = [.«añ»] := by
  cases a <;> simp [choices, broad]

/-- Stem grades for the examples on 4.3.154 and 4.3.157–162. -/
def grade (b : Base) (a : Affix) : String :=
  match b with
  | .animal .kapota => "kāpot"
  | .animal .«mayūra» => "māyūr"
  | .animal .tittiri => "taittir"
  | .animal .«uṣṭra» => "auṣṭr"
  | .animal .«eṇa» | .animal .«eṇī» => "aiṇ"
  | .animal .go => "gav"
  | .metal .rajata => "rājat"
  | .metal .«sīsa» => "sais"
  | .metal .loha => "lauh"
  | .«umā» => "aum"
  | .«ūrṇā» => "aurṇ"
  | .payas => "payas"
  | .dru => if a = .yat then "drav" else "dru"

def stems (b : Base) (t : Target) : List String :=
  (choices b t).map fun a => grade b a ++ a.body

theorem lexicalExamples (t : Target) :
    stems (.animal .kapota) t = ["kāpota"] ∧
    stems (.metal .loha) t = ["lauha"] ∧
    stems (.animal .«uṣṭra») t = ["auṣṭraka"] ∧
    stems .«umā» t = ["aumaka", "auma"] ∧
    stems .«ūrṇā» t = ["aurṇaka", "aurṇa"] ∧
    stems (.animal .«eṇa») t = ["aiṇa"] ∧
    stems (.animal .«eṇī») t = ["aiṇeya"] := by
  cases t <;> decide

-- coverage: 4.3.160 | cowAndMilk | Go and payas give yat forms even for the target that changes the suffix of dru.
theorem cowAndMilk (t : Target) :
    stems (.animal .go) t = ["gavya"] ∧
    stems .payas t = ["payasya"] ∧
    choices (.animal .go) t ≠ [broad (.animal .go)] := by
  cases t <;> decide

-- coverage: 4.3.161 | woodYat | Dru gives dravya outside the measure exception.
theorem woodYat (t : Target) :
    stems .dru t = ["dravya"] ↔ t ≠ .measure := by
  cases t <;> decide

-- coverage: 4.3.162 | woodMeasure | A measure product alone yields druvaya and excludes yat for dru.
theorem woodMeasure (t : Target) :
    (stems .dru t = ["druvaya"] ↔ t = .measure) ∧
    (t = .measure → .yat ∉ choices .dru t) := by
  cases t <;> decide

/-! Fruit names. The Kāśikā and Nyāsa on 4.3.163–167 distinguish luk
from lup through agreement (1.2.51). For harītakī and its sampled companions
only the gender is inherited, and number follows the fruit referent.
The jambū lup example is illustrated in the singular. No flower, root,
or grain extensions of the fruit rules are included.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.167.htm
-/

inductive Tree where
  | «āmalakī» | «badarī» | «plakṣa» | nyagrodha | «aśvattha» | «jambū»
  | «harītakī» | «kośātakī» | «nakharajanī»
  deriving DecidableEq, Repr

inductive Operation where
  | keep (a : Affix) | luk | lup
  deriving DecidableEq, Repr

def fruitOps (tree : Tree) (fruit : Bool) (prior : Affix) : List Operation :=
  if !fruit then [.keep prior] else
    match tree with
    | .«plakṣa» | .nyagrodha | .«aśvattha» => [.keep .«aṇ»]
    | .«jambū» => [.keep .«aṇ», .luk, .lup]
    | .«harītakī» | .«kośātakī» | .«nakharajanī» => [.lup]
    | _ => [.luk]

inductive Gender where
  | feminine | neuter
  deriving DecidableEq, Repr

inductive Number where
  | sg | du | pl
  deriving DecidableEq, Repr

structure Reading where
  affix : Option Affix
  gender : Gender
  number : Number
  deriving DecidableEq, Repr

/-- All lup-bearing bases in this sample are feminine. -/
def readFruit (tree : Tree) (source target : Number) : Operation → Reading
  | .keep a => ⟨some a, .neuter, target⟩
  | .luk => ⟨none, .neuter, target⟩
  | .lup => ⟨none, .feminine, if tree = .«jambū» then source else target⟩

def readings (tree : Tree) (prior : Affix) (source target : Number) : List Reading :=
  (fruitOps tree true prior).map (readFruit tree source target)

/-- Even the two elisions in the jambū case remain distinguishable once
gender and number are taken into account. -/
theorem distinctReadings (tree : Tree) (a : Affix) (src dst : Number) :
    (readings tree a src dst).Nodup ∧
    (readings tree a src dst).length = (if tree = .«jambū» then 3 else 1) := by
  cases tree <;> simp [readings, fruitOps, readFruit]

-- coverage: 4.3.163 | ordinaryFruit | Āmalakī and badarī lose the incoming affix for fruit only and show neuter target agreement.
theorem ordinaryFruit (a : Affix) (src dst : Number) :
    readings .«āmalakī» a src dst = [⟨none, .neuter, dst⟩] ∧
    readings .«badarī» a src dst = [⟨none, .neuter, dst⟩] ∧
    fruitOps .«āmalakī» false a = [.keep a] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 4.3.164 | plaksaOverride | Exactly the three sampled plakṣādi trees obligatorily retain overt aṇ for fruit.
theorem plaksaOverride (tree : Tree) (a : Affix) :
    fruitOps tree true a = [.keep .«aṇ»] ↔
      tree = .«plakṣa» ∨ tree = .nyagrodha ∨ tree = .«aśvattha» := by
  cases tree <;> simp [fruitOps]

-- coverage: 4.3.165 | jambuAlternation | Jambū fruit allows overt aṇ alongside luk of the ordinary añ and never overt añ.
theorem jambuAlternation (tree : Tree) :
    (.keep .«aṇ» ∈ fruitOps tree true .«añ» ∧ .luk ∈ fruitOps tree true .«añ» ↔
      tree = .«jambū») ∧ .keep .«añ» ∉ fruitOps tree true .«añ» := by
  cases tree <;> decide

-- coverage: 4.3.166 | jambuReadings | Singular jambū fruit has overt aṇ and two distinct gender readings with no visible affix.
theorem jambuReadings :
    readings .«jambū» .«añ» .sg .sg =
      [⟨some .«aṇ», .neuter, .sg⟩, ⟨none, .neuter, .sg⟩, ⟨none, .feminine, .sg⟩] ∧
    (readings .«jambū» .«añ» .sg .sg).Nodup := by decide

-- coverage: 4.3.167 | haritakiNumber | Three harītakyādi fruit names have only lup, feminine gender and the fruit referent's number.
theorem haritakiNumber (tree : Tree) (a : Affix) (src dst : Number)
    (h : tree = .«harītakī» ∨ tree = .«kośātakī» ∨ tree = .«nakharajanī») :
    readings tree a src dst = [⟨none, .feminine, dst⟩] ∧
    fruitOps tree false a = [.keep a] := by
  rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

end Panini.Batch.B087
