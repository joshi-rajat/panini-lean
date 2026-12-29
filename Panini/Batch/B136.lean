import Std

/-!
# Lexical accent in compounds, 6.2.38–57

Sources are the pinned Aṣṭādhyāyī text and Jayāditya and Vāmana's Kāśikā
on 6.2.38–57, including its examples and objections
(https://sa.wikisource.org/wiki/काशिका/षष्ठोऽध्यायः/द्वितीयः_पादः).
Compare Ś. C. Vasu on 6.2.38, 46, 50, 51 and 54–57 at
https://brijs.github.io/ashtadhyayi-explorer/sutra/6.2.51/ and adjacent pages.
For the kṛt inventory see the Nyāsa on 6.2.50 at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.2.50.htm.
For the v of kvin see the Nyāsa on 6.2.52 at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.2.52.htm.

These are local operations on already analysed inputs. Case is the underlying
case of the first member. Compound formation, lexicon, senses and morphological
analyses are supplied independently of the accent decision. Positions are
zero-based vowel numbers before sandhi. The output encodes primary accents,
excluding predictable dependent tones. It precedes such changes as the glide
and svarita in ny-añc. There is no general resolution of competing rules.

Each outer list contains alternative outputs, each inner list the simultaneous
marks of one output. An empty outer list means the fragment makes no decision.
For an optional exception we include the ordinary final udātta of 6.1.223
as the other branch, assuming no further special rule intervenes.
-/
namespace Panini.Batch.B136

/-- IAST on individual morphemes, with ai and au treated as one vowel each. -/
def countVowels : List Char → Nat
  | [] => 0
  | 'a' :: 'i' :: xs | 'a' :: 'u' :: xs => 1 + countVowels xs
  | c :: xs => (if "aāiīuūṛṝḷeo".toList.contains c then 1 else 0) + countVowels xs

def width (s : String) := countVowels s.toList

inductive Pitch where
  | udatta | svarita
  deriving DecidableEq, Repr

structure Mark where
  idx : Nat
  pitch : Pitch
  deriving DecidableEq, Repr

def high (n : Nat) : Mark := ⟨n, .udatta⟩

structure Member where
  stem : String
  accent : Mark
  deriving Repr

def initial (s : String) : Member := ⟨s, high 0⟩
def ultimate (s : String) : Member := ⟨s, high (width s - 1)⟩

abbrev Readings := List (List Mark)

def keep (x : Member) (allowed : Bool) : Readings :=
  if allowed then [[x.accent]] else []

/-- A rule can preserve an arbitrary lexical pitch, including a svarita.
It cannot assign a different pitch or move the accent within the member. -/
theorem kept_iff (x : Member) (ok : Bool) (ms : List Mark) :
    ms ∈ keep x ok ↔ ok = true ∧ ms = [x.accent] := by
  cases ok <;> simp [keep]

/-! ## Closed lexical environments, 6.2.38–42

The praise construction is the particular karmadhāraya of 2.1.61.
We sample genitive and appositional readings. For 6.2.42 the open
dāsībhārādi class is restricted to named examples in the commentary. -/

inductive Compound where
  | praise | apposition | genitive | fixedComparison
  deriving DecidableEq, Repr

def mahatHeads : List String :=
  ["vrīhi", "aparāhṇa", "gṛṣṭi", "iṣvāsa", "jābāla", "bhāra",
   "bhārata", "hailihila", "raurava", "pravṛddha"]

def lexical (x : Member) (y : String) (kind : Compound) (isName := false) : Readings :=
  keep x <| match x.stem with
  | "mahat" => kind == .praise && (mahatHeads.contains y || y == "vaiśvadeva")
  | "kṣullaka" => kind == .apposition && y == "vaiśvadeva"
  | "uṣṭra" => (kind == .apposition || kind == .genitive) && (y == "sādi" || y == "vāmi")
  | "go" => kind == .genitive && (y == "sāda" || y == "sādi" || y == "sārathi")
  | "kuru" => kind == .genitive && y == "gārhapata"
  | "rikta" => kind == .apposition && y == "guru"
  | "asūta" => kind == .apposition && y == "jaratī"
  | "aślīla" => kind == .apposition && y == "dṛḍharūpā"
  | "pāre" => kind == .fixedComparison && y == "vaḍavā"
  | "taitila" => kind == .genitive && y == "kadrū"
  | "paṇya" => kind == .apposition && y == "kambala" && isName
  | "dāsī" => kind == .genitive && y == "bhāra"
  | "deva" => kind == .genitive && ["hūti", "jūti", "sūti", "nīti"].contains y
  | "vasu" => kind == .genitive && y == "nīti"
  | _ => false

-- coverage: 6.2.38 | mahatContrast | Praise compounds with the ten listed heads retain mahát, with the genitive excluded.
theorem mahatContrast (y : String) (hy : y ∈ mahatHeads) :
    lexical (ultimate "mahat") y .praise = [[high 1]] ∧
    lexical (ultimate "mahat") y .genitive = [] := by
  have h : mahatHeads.contains y = true := by simpa using hy
  change keep (ultimate "mahat") (mahatHeads.contains y || y == "vaiśvadeva") =
      [[high 1]] ∧ _
  rw [h]
  exact ⟨rfl, rfl⟩

-- coverage: 6.2.39 | vaisvadevaPair | Both qualifying first members retain distinct lexical positions before vaiśvadeva.
theorem vaisvadevaPair :
    lexical (ultimate "mahat") "vaiśvadeva" .praise = [[high 1]] ∧
    lexical (ultimate "kṣullaka") "vaiśvadeva" .apposition = [[high 2]] ∧
    lexical (ultimate "kṣullaka") "vrīhi" .apposition = [] := by decide

-- coverage: 6.2.40 | ustraSelection | Úṣṭra before sādi and vāmi in genitive or appositional readings, excluding sāda.
theorem ustraSelection (k : Compound) (hk : k = .apposition ∨ k = .genitive) :
    lexical (initial "uṣṭra") "sādi" k = [[high 0]] ∧
    lexical (initial "uṣṭra") "vāmi" k = [[high 0]] ∧
    lexical (initial "uṣṭra") "sāda" k = [] := by
  rcases hk with rfl | rfl <;> decide

-- coverage: 6.2.41 | goSelection | Genitive go retains its udātta with sāda, sādi and sārathi, excluding vāmi.
theorem goSelection :
    lexical (ultimate "go") "sāda" .genitive = [[high 0]] ∧
    lexical (ultimate "go") "sādi" .genitive = [[high 0]] ∧
    lexical (ultimate "go") "sārathi" .genitive = [[high 0]] ∧
    lexical (ultimate "go") "vāmi" .genitive = [] := by decide

-- coverage: 6.2.42 | namedCompounds | Seven specified pairs, selected dāsībhārādi examples and the name restriction on paṇyakambala.
theorem namedCompounds (m : Mark) :
    lexical ⟨"rikta", m⟩ "guru" .apposition = [[m]] ∧
    lexical ⟨"asūta", m⟩ "jaratī" .apposition = [[m]] ∧
    lexical ⟨"pāre", m⟩ "vaḍavā" .fixedComparison = [[m]] ∧
    lexical ⟨"taitila", m⟩ "kadrū" .genitive = [[m]] ∧
    lexical (initial "aślīla") "dṛḍharūpā" .apposition = [[high 0]] ∧
    lexical (ultimate "kuru") "gārhapata" .genitive = [[high 1]] ∧
    lexical (initial "paṇya") "kambala" .apposition true = [[high 0]] ∧
    lexical (initial "paṇya") "kambala" .apposition false = [] ∧
    lexical (ultimate "dāsī") "bhāra" .genitive = [[high 1]] ∧
    lexical (initial "vasu") "nīti" .genitive = [[high 0]] := by
  exact ⟨rfl, rfl, rfl, rfl, by decide⟩

/-! ## Case and participial environments, 6.2.43–48

The material is intended to become the product denoted by the first member.
A gift, fodder or other useful object alone does not give this relation.
The accusative test incorporates the commentary's anupasarge restriction.
For apposition we use only the śreṇyādi examples with kṛta (2.1.59). -/

inductive Bond where
  | dative | accusative | instrumental | genitive | apposition
  deriving DecidableEq, Repr

inductive Sense where
  | materialFor | separation | other
  deriving DecidableEq, Repr

inductive Origin where
  | ordinary | kta | ktavatu
  deriving DecidableEq, Repr

inductive Denotes where
  | object | agent | action
  deriving DecidableEq, Repr

inductive Head where
  | nominal (stem : String)
  | kta (stem : String) (use : Denotes) (preverbs : List String)
  | ktavatu (stem : String)
  deriving Repr

def isNistha : Origin → Bool
  | .kta | .ktavatu => true
  | .ordinary => false

def byRelation (x : Member) (lx : Origin) (b : Bond) (y : Head) (s : Sense) : Readings :=
  keep x <| match y with
  | .nominal stem => b == .dative && (s == .materialFor || stem == "artha")
  | .ktavatu _ => false
  | .kta stem use preverbs =>
    match b with
    | .dative => true
    | .apposition => !isNistha lx && stem == "kṛta" &&
        ["śreṇi", "ūka", "pūga", "nidhana"].contains x.stem
    | .accusative => s != .separation && preverbs.isEmpty
    | .instrumental => use == .object
    | .genitive => false

-- coverage: 6.2.43 | purposeMaterial | Dative before wood or gold intended to become the first member, excluding mere benefit.
theorem purposeMaterial :
    byRelation (initial "yūpa") .ordinary .dative (.nominal "dāru") .materialFor =
      [[high 0]] ∧
    byRelation (ultimate "kuṇḍala") .ordinary .dative (.nominal "hiraṇya") .materialFor =
      [[high 2]] ∧
    byRelation (initial "aśva") .ordinary .dative (.nominal "ghāsa") .other = [] ∧
    byRelation (initial "yūpa") .ordinary .genitive (.nominal "dāru") .materialFor = [] := by
  decide

-- coverage: 6.2.44 | dativeArtha | Before artha retained accent depends on the dative even without the material relation.
theorem dativeArtha (x : Member) (b : Bond) (ms : List Mark) :
    ms ∈ byRelation x .ordinary b (.nominal "artha") .other ↔
      b = .dative ∧ ms = [x.accent] := by
  simp [byRelation, kept_iff]

-- coverage: 6.2.45 | dativeKta | Any lexical pitch is retained in the dative kta branch, distinct from ktavatu.
theorem dativeKta (x : Member) (q : Origin) (s : Sense) (w : String)
    (d : Denotes) (ps : List String) :
    byRelation x q .dative (.kta w d ps) s = [[x.accent]] ∧
    byRelation x q .dative (.ktavatu w) s = [] := ⟨rfl, rfl⟩

example : byRelation ⟨"manuṣya", ⟨2, .svarita⟩⟩ .ordinary .dative
    (.kta "hita" .object []) .other = [[⟨2, .svarita⟩]] := rfl

-- coverage: 6.2.46 | sreniKrita | Four śreṇyādi stems with kṛta in apposition, excluding both niṣṭhā endings on the left.
theorem sreniKrita (x : Member) (o : Origin)
    (hx : x.stem ∈ ["śreṇi", "ūka", "pūga", "nidhana"]) :
    byRelation x o .apposition (.kta "kṛta" .object []) .other = [[x.accent]] ↔
      o ≠ .kta ∧ o ≠ .ktavatu := by
  have h : ["śreṇi", "ūka", "pūga", "nidhana"].contains x.stem = true := by
    simpa using hx
  change keep x (!isNistha o && true && ["śreṇi", "ūka", "pūga", "nidhana"].contains x.stem)
      = [[x.accent]] ↔ _
  rw [h]
  cases o <;> simp [isNistha, keep]

/-- Kāśikā on 6.2.38 explains why pravṛddha needs explicit mention
even though it is formed with kta. The limited 6.2.46 route fails. -/
theorem pravrddhaSpecial :
    lexical (ultimate "mahat") "pravṛddha" .praise = [[high 1]] ∧
    byRelation (ultimate "mahat") .ordinary .apposition
      (.kta "pravṛddha" .agent ["pra"]) .other = [] := by decide

-- coverage: 6.2.47 | accusativeKta | Non-separative accusative before kta, with preverb exclusion from the Kāśikā.
theorem accusativeKta (x : Member) (s : Sense) (w : String) (d : Denotes)
    (ps : List String) (ms : List Mark) :
    ms ∈ byRelation x .ordinary .accusative (.kta w d ps) s ↔
    s ≠ .separation ∧ ps = [] ∧ ms = [x.accent] := by
  simp [byRelation, kept_iff, and_assoc]

example : byRelation (initial "grāma") .ordinary .accusative
    (.kta "gata" .agent []) .other = [[high 0]] := rfl

example : byRelation (initial "sukha") .ordinary .accusative
    (.kta "prāpta" .object ["pra"]) .other = [] := rfl

-- coverage: 6.2.48 | instrumentalKta | The instrumental before kta keeps the first member's pitch exactly in the object reading.
theorem instrumentalKta (x : Member) (w : String) (d : Denotes)
    (ps : List String) (ms : List Mark) :
    ms ∈ byRelation x .ordinary .instrumental (.kta w d ps) .other ↔
    d = .object ∧ ms = [x.accent] := by
  simp [byRelation, kept_iff]

/-- The two lexical analyses of ahi mentioned by the Kāśikā pass through
unchanged. The participle of motion in ratha-yāta has agent denotation. -/
example :
    byRelation (initial "ahi") .ordinary .instrumental (.kta "hata" .object []) .other =
      [[high 0]] ∧
    byRelation (ultimate "ahi") .ordinary .instrumental (.kta "hata" .object []) .other =
      [[high 1]] ∧
    byRelation (initial "ratha") .ordinary .instrumental (.kta "yāta" .agent []) .other =
      [] := by decide

/-! ## Immediate gati, 6.2.49–53

Inputs are uninterrupted chains of gatis in spoken order, without a
kāraka outside the chain. Thus dūrād-āgata is outside the model. A gati's
vowel offset is computed from the actual chain, including unaccented
outer members. For 6.2.50 we expose the taught affix's surviving material
and marker separately, before any iṭ augmentation. -/

inductive Gati where
  | pra | para | pari | abhi | anu | prati | ni | adhi | sam | ud | aa
  deriving DecidableEq, Repr

def Gati.stem : Gati → String
  | .pra => "pra"
  | .para => "parā"
  | .pari => "pari"
  | .abhi => "abhi"
  | .anu => "anu"
  | .prati => "prati"
  | .ni => "ni"
  | .adhi => "adhi"
  | .sam => "sam"
  | .ud => "ud"
  | .aa => "ā"

def Gati.localIndex (g : Gati) : Nat :=
  if g == .abhi then width g.stem - 1 else 0

theorem localIndex_bound (g : Gati) : g.localIndex < width g.stem := by
  cases g <;> decide

/-- Only i and u occur as ik finals in this preverb inventory. -/
def Gati.endsIk (g : Gati) : Bool :=
  match g.stem.toList.getLast? with
  | some c => "iīuūṛṝḷ".toList.contains c
  | none => false

inductive Krt where
  | trn | tumun | ktin | tun | trc | sakan
  deriving DecidableEq, Repr

def Krt.core : Krt → String
  | .trn | .trc => "tṛ"
  | .tumun => "tum"
  | .ktin => "ti"
  | .tun => "tu"
  | .sakan => "āka"

def Krt.finalMarker : Krt → Char
  | .trc => 'c'
  | _ => 'n'

def Krt.qualifies (k : Krt) : Bool :=
  k.core.toList.head? == some 't' && k.finalMarker == 'n' && k.core != "tu"

inductive Derivative where
  | kta (use : Denotes)
  | otherKrt (k : Krt)
  | tavai (body : String)
  | kvin (root : String)
  | other
  deriving Repr

def atGati (n : Nat) (g : Gati) (y : Derivative) : Readings :=
  let here := high (n + g.localIndex)
  match y with
  | .kta d => if d == .object then [[here]] else []
  | .otherKrt k => if k.qualifies then [[here]] else []
  | .tavai body => [[here, high (n + width g.stem + width body + 1)]]
  | .kvin r =>
    if r == "añc" && (!g.endsIk || g == .ni || g == .adhi) then [[here]] else []
  | .other => []

def spanOf (xs : List Gati) : Nat := (xs.map (fun g => width g.stem)).sum

def fromGatis (xs : List Gati) (y : Derivative) : Readings :=
  match xs.reverse with
  | [] => []
  | g :: prev => atGati (spanOf prev.reverse) g y

/-- The sole candidate is the last prefix. Earlier prefixes contribute
only their total length to the computation. -/
theorem lastGati (xs : List Gati) (g : Gati) (y : Derivative) :
    fromGatis (xs ++ [g]) y = atGati (spanOf xs) g y := by
  simp [fromGatis]

-- coverage: 6.2.49 | gatiKta | Any uninterrupted prefix chain retains only the last gati before object-denoting kta.
theorem gatiKta (xs : List Gati) (g : Gati) (d : Denotes) (i : Nat) :
    [high i] ∈ fromGatis (xs ++ [g]) (.kta d) ↔
      d = .object ∧ i = spanOf xs + g.localIndex := by
  rw [lastGati]
  cases d <;> simp [atGati, high]

/-- Anuvṛtti of karmaṇi from 6.2.48 into 6.2.49. The two constructions
agree on availability even though the accent sites can be different. -/
theorem sameKtaRestriction (x : Member) (w : String) (d : Denotes)
    (ps : List String) (xs : List Gati) (g : Gati) :
    (byRelation x .ordinary .instrumental (.kta w d ps) .other).isEmpty =
    (fromGatis (xs ++ [g]) (.kta d)).isEmpty := by
  rw [lastGati]
  cases d <;> rfl

example : fromGatis [.abhi, .ud] (.kta .object) = [[high 2]] ∧
    fromGatis [.sam, .ud] (.kta .object) = [[high 1]] ∧
    fromGatis [.pra] (.kta .agent) = [] ∧
    fromGatis [] (.kta .object) = [] := by decide

-- coverage: 6.2.50 | krtSelection | Six affixes tested for taught t-initial material, n-marker and exclusion of tu before augmentation.
theorem krtSelection (xs : List Gati) (g : Gati) (k : Krt) (ms : List Mark) :
    ms ∈ fromGatis (xs ++ [g]) (.otherKrt k) ↔
      (k = .trn ∨ k = .tumun ∨ k = .ktin) ∧
        ms = [high (spanOf xs + g.localIndex)] := by
  rw [lastGati]
  have qual : k.qualifies = true ↔ k = .trn ∨ k = .tumun ∨ k = .ktin := by
    cases k <;> decide
  by_cases hk : k.qualifies = true
  · simp [atGati, hk, qual.mp hk]
  · simp [atGati, hk, mt qual.mpr hk]

-- coverage: 6.2.51 | tavaiSimultaneous | Immediate gati and final ai receive distinct udāttas in one reading for arbitrary infinitive bases.
theorem tavaiSimultaneous (xs : List Gati) (g : Gati) (body : String) :
    let left := spanOf xs + g.localIndex
    let last := spanOf xs + width g.stem + width body + 1
    fromGatis (xs ++ [g]) (.tavai body) = [[high left, high last]] ∧
      left < last := by
  dsimp only
  rw [lastGati]
  refine ⟨rfl, ?_⟩
  have h := localIndex_bound g
  omega

example :
    fromGatis [.pari] (.tavai "pā") = [[high 0, high 4]] ∧
    fromGatis [.abhi] (.tavai "cari") = [[high 1, high 5]] := by decide

-- coverage: 6.2.52 | ancNonIk | Retention before añc with kvin for non-ik-final gatis in the given inventory, with prati excluded.
theorem ancNonIk (xs : List Gati) (g : Gati) (h : g.endsIk = false) :
    fromGatis (xs ++ [g]) (.kvin "añc") = [[high (spanOf xs + g.localIndex)]] ∧
    fromGatis (xs ++ [.prati]) (.kvin "añc") = [] ∧
    fromGatis (xs ++ [g]) .other = [] := by
  rw [lastGati, lastGati, lastGati]
  refine ⟨?_, rfl, rfl⟩
  simp [atGati, h]

-- coverage: 6.2.53 | ancIkExceptions | Of the ik-final gatis only ni and adhi retain their accent before añc with kvin, prior to sandhi.
theorem ancIkExceptions (xs : List Gati) (g : Gati) (h : g.endsIk = true)
    (ms : List Mark) :
    ms ∈ fromGatis (xs ++ [g]) (.kvin "añc") ↔
      (g = .ni ∨ g = .adhi) ∧ ms = [high (spanOf xs + g.localIndex)] := by
  rw [lastGati]
  simp [atGati, h]

example : fromGatis [.ni] (.kvin "añc") = [[high 0]] ∧
    fromGatis [.adhi] (.kvin "añc") = [[high 0]] ∧
    fromGatis [.ni] (.kvin "other") = [] := by decide


/-! ## Optional retention, 6.2.54–57

The examples use the ordinary compound-final alternative. For 6.2.55
we take the karmadhāraya reading of dvisuvarṇadhana. For 6.2.57 the
apposition is the class question of 2.1.63, supplied as a parsed compound.
The tags on the left express meaning, independently of its lexical accent.
-/

inductive Reading where
  | ordinary
  | commodity (material : String) (unit : Option String)
  | novice
  | senior
  deriving DecidableEq, Repr

structure Environment where
  head : String
  headKrt : Bool := false
  bond : Bond := .apposition
  reading : Reading := .ordinary
  deriving Repr

def goldMeasure : Reading → Bool
  | .commodity metal (some _) => metal == "gold"
  | _ => false

def admitsChoice (x : Member) (c : Environment) : Bool :=
  (x.stem == "īṣat" && !c.headKrt) ||
  (c.bond == .apposition && (
    (goldMeasure c.reading && c.head == "dhana") ||
    (x.stem == "prathama" && c.reading == .novice) ||
    x.stem == "katara" || x.stem == "katama"))

def variants (x : Member) (c : Environment) : Readings :=
  if admitsChoice x c then
    [[x.accent], [high (width x.stem + width c.head - 1)]]
  else []

/-- Each variant has just one accent, in contrast to the tavai case. -/
theorem onePerVariant {x : Member} {c : Environment} {ms : List Mark}
    (h : ms ∈ variants x c) : ms.length = 1 := by
  unfold variants at h
  split at h
  · simp at h
    rcases h with rfl | rfl <;> rfl
  · simp at h

/-- The two marks assigned by 6.2.51 cannot be one of the optional
single-mark outputs in 6.2.54–57, for any input lengths or pitches. -/
theorem simultaneousNotOptional (xs : List Gati) (g : Gati) (body : String)
    (x : Member) (c : Environment) (ms : List Mark)
    (h : ms ∈ fromGatis (xs ++ [g]) (.tavai body)) : ms ∉ variants x c := by
  rw [(tavaiSimultaneous xs g body).1, List.mem_singleton] at h
  subst ms
  intro h'
  have bad := onePerVariant h'
  simp at bad

/-- Both outputs are genuinely different for well-formed members. -/
theorem distinctVariants (x : Member) (c : Environment)
    (hx : x.accent.idx < width x.stem) (hy : 0 < width c.head) :
    (variants x c).Nodup := by
  have hne : x.accent ≠ high (width x.stem + width c.head - 1) := by
    intro he
    have h := congrArg Mark.idx he
    simp only [high] at h
    omega
  unfold variants
  split <;> simp [hne]

-- coverage: 6.2.54 | isatVariants | Īṣat with non-kṛt kaḍāra or piṅgala has two outputs, while kṛt bheda is outside the option.
theorem isatVariants :
    variants (ultimate "īṣat") {head := "kaḍāra"} = [[high 1], [high 4]] ∧
    variants (ultimate "īṣat") {head := "piṅgala"} = [[high 1], [high 4]] ∧
    variants (ultimate "īṣat") {head := "bheda", headKrt := true} = [] := by decide

-- coverage: 6.2.55 | measuredGold | In apposition with dhana a gold measure licenses two accent sites, with three independent counterexamples.
theorem measuredGold :
    variants (ultimate "dvisuvarṇa")
      {head := "dhana", reading := .commodity "gold" (some "suvarṇa")} =
        [[high 3], [high 5]] ∧
    variants (ultimate "prastha")
      {head := "dhana", reading := .commodity "grain" (some "prastha")} = [] ∧
    variants (ultimate "kāñcana")
      {head := "dhana", reading := .commodity "gold" none} = [] ∧
    variants (ultimate "niṣka")
      {head := "mālā", reading := .commodity "gold" (some "niṣka")} = [] := by decide

-- coverage: 6.2.56 | noviceContrast | Prathama before vaiyākaraṇa licenses the option for a beginner, excluding the rank reading.
theorem noviceContrast :
    variants (ultimate "prathama") {head := "vaiyākaraṇa", reading := .novice} =
      [[high 2], [high 7]] ∧
    variants (ultimate "prathama") {head := "vaiyākaraṇa", reading := .senior} =
      [] := by decide

-- coverage: 6.2.57 | interrogativeVariants | Appositional katara and katama before kaṭha each license two single-accent readings.
theorem interrogativeVariants :
    variants (ultimate "katara") {head := "kaṭha"} = [[high 2], [high 4]] ∧
    variants (ultimate "katama") {head := "kaṭha"} = [[high 2], [high 4]] ∧
    variants (ultimate "katara") {head := "kaṭha", bond := .genitive} = [] := by decide

end Panini.Batch.B136

