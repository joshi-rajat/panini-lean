import Std

/-!
# Pāṇini 7.1.45–64, local operations

Source text follows the project's 3983-rule table, entries 71045–71064.
Examples and readings follow *Pāṇinīya Aṣṭādhyāyī Pravacanam*, part 6,
7.1.45–64, https://jainqq.org/booktext/Paniniya_Ashtadhyayi_Pravachanam_Part_06/003301 .
The individual sections below give further references and restrictions.

Use SLP1 segments, e.g. A = ā, I = ī, f = ṛ, S = ś, z = ṣ, B = bh, D = dh.
Input includes lexical information and previously selected affixes. A pair
keeps a stem separate from its ending. These are local candidates before
subsequent sound changes, except where explicitly using an already formed
word. No global rule ordering, accent, or inference of Vedic attestations.
-/

namespace Panini.Batch.B162

abbrev Seg := List Char

inductive Register where
  | speech | vedic | rkEnd
  deriving DecidableEq, BEq

def Register.inVeda : Register → Bool
  | .speech => false
  | _ => true

def endsIn (s : Seg) (letters : String) : Bool :=
  match s.getLast? with
  | none => false
  | some c => letters.toList.contains c

/-! ## Vedic alternatives

Only the extra readings supplied by the numbered rules are returned here.
For ta we take two stem grades as inputs. A final marker p in these four
substitutes selects the strong stem and is itself removed. This models the
contrast illustrated by śṛṇota and dadhātana without deriving the grades.
-/

def attachTa (weak strong raw : Seg) : Seg :=
  if endsIn raw "p" then strong ++ raw.dropLast else weak ++ raw

def extraTa (r : Register) (weak strong : Seg) : List Seg :=
  if r.inVeda then
    ["tap", "tanap", "tana", "Tana"].map fun t => attachTa weak strong t.toList
  else []

-- coverage: 7.1.45 | taWithGrades | Four extra Vedic ta substitutes on given weak and strong stems, with p removed
theorem taWithGrades (weak strong : Seg) :
    extraTa .vedic weak strong =
      [strong ++ "ta".toList, strong ++ "tana".toList,
       weak ++ "tana".toList, weak ++ "Tana".toList] ∧
    extraTa .speech weak strong = [] := by
  constructor <;> rfl

example : (extraTa .vedic "SfRu".toList "SfRo".toList).head? =
    some "SfRota".toList := by decide

/-- Here the input ending is the morphological mas before final sandhi. -/
def extraMas (r : Register) (stem ending : Seg) : List Seg :=
  if r.inVeda && ending == "mas".toList then [stem ++ ending ++ ['i']] else []

-- coverage: 7.1.46 | masiReading | Append i to Vedic mas only at the marked ending boundary
theorem masiReading (stem : Seg) :
    extraMas .vedic stem "mas".toList = [stem ++ "masi".toList] ∧
    extraMas .speech stem "mas".toList = [] ∧
    extraMas .vedic stem "vas".toList = [] := by
  simp only [extraMas, List.append_assoc]
  exact ⟨rfl, rfl, rfl⟩

example : extraMas .vedic "vasA".toList "mas".toList = ["vasAmasi".toList] := by decide

/-- Four plain ktvā gerunds, supplied with their internal sound changes
already applied. The macron of the final ā is represented by A. -/
inductive Gerund where
  | dA | yaj | snA | pA
  deriving DecidableEq

def Gerund.plain : Gerund → Seg
  | .dA => "dattvA".toList
  | .yaj => "izwvA".toList
  | .snA => "snAtvA".toList
  | .pA => "pItvA".toList

/-- Separate attested branches. This does not assert that yak is confined
to dā or that the snātvī list contains only two forms. -/
def extraGerund (r : Register) (g : Gerund) : List Seg :=
  if r.inVeda then
    match g with
    | .dA => [g.plain ++ "ya".toList]
    | .yaj => [g.plain.dropLast ++ "Inam".toList]
    | .snA | .pA => [g.plain.dropLast ++ ['I']]
  else []

theorem noExtraGerund (g : Gerund) : extraGerund .speech g = [] := rfl

-- coverage: 7.1.47 | yakOnDatta | The extra Vedic yak branch appends ya in dattvāya
theorem yakOnDatta :
    extraGerund .vedic .dA = ["dattvAya".toList] ∧
    extraGerund .speech .dA = [] := by decide

-- coverage: 7.1.48 | yajEnding | Replace final ā of iṣṭvā with īnam in the Vedic nipātana
theorem yajEnding :
    extraGerund .vedic .yaj = ["izwvInam".toList] ∧
    extraGerund .speech .yaj = [] := by decide

-- coverage: 7.1.49 | snatviReadings | Vedic final ī in snātvī and pītvī with yaj excluded from that change
theorem snatviReadings :
    extraGerund .vedic .snA = ["snAtvI".toList] ∧
    extraGerund .vedic .pA = ["pItvI".toList] ∧
    "izwvI".toList ∉ extraGerund .vedic .yaj := by decide

/-! ## The two hosts of asuk

In 7.1.50 the Vedic branch extends the nominative plural ending. In 7.1.51
the stem receives the augment before kyac, independently of register. For
the latter use Kātyāyana's two narrower senses, with lexical inputs restricted
to simple stems. See https://www.sanskritlibrary.org/grammatical/data/A.7.1.51.html .
The output precedes vowel coalescence and any further operations of kyac.
-/

inductive Desire where
  | mating | craving | other

inductive AsContext where
  | jas | kyac (sense : Desire)

def selfDesire (w : Seg) : Desire → Bool
  | .mating => w == "aSva".toList || w == "vfza".toList
  | .craving => w == "kzIra".toList || w == "lavaRa".toList
  | .other => false

def addAs (w : Seg) : Seg := w ++ "as".toList

def asStep (r : Register) (w : Seg) : AsContext → Seg × Seg
  | .jas => (w, if r.inVeda && endsIn w "a" then addAs "as".toList else "as".toList)
  | .kyac sense => (if selfDesire w sense then addAs w else w, "ya".toList)

-- coverage: 7.1.50 | jasAfterShortA | Vedic asuk extends the jas reflex as after any short a in this branch
theorem jasAfterShortA (xs : Seg) :
    asStep .vedic (xs ++ ['a']) .jas = (xs ++ ['a'], "asas".toList) ∧
    asStep .speech (xs ++ ['a']) .jas = (xs ++ ['a'], "as".toList) ∧
    asStep .vedic (xs ++ ['i']) .jas = (xs ++ ['i'], "as".toList) := by
  simp only [asStep, endsIn, List.getLast?_concat]
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 7.1.51 | kyacSenses | Four simple stems take as before kyac under the two specific desire readings
theorem kyacSenses (r : Register) :
    asStep r "aSva".toList (.kyac .mating) = ("aSvaas".toList, "ya".toList) ∧
    asStep r "vfza".toList (.kyac .mating) = ("vfzaas".toList, "ya".toList) ∧
    asStep r "kzIra".toList (.kyac .craving) = ("kzIraas".toList, "ya".toList) ∧
    asStep r "lavaRa".toList (.kyac .craving) = ("lavaRaas".toList, "ya".toList) ∧
    asStep r "aSva".toList (.kyac .craving) = ("aSva".toList, "ya".toList) ∧
    asStep r "kzIra".toList (.kyac .other) = ("kzIra".toList, "ya".toList) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Genitive plural ām

We take simple stems already bearing their grammatical designations.
Pronominal suṭ takes priority over ordinary nuṭ. A locative ām of the
same shape is outside this operation. Compare the Kāśikā and Bālamanoramā
at https://sanskritdictionary.com/panini/7-1-52 . The ṣaṭ test below is
restricted to 1.1.24 (numeral ending in ṣ or n), excluding 1.1.25.
See https://sanskritvidya.com/panini/1/1/24 .

For śrī the comparison is on the branch lacking nadī status, since that
status would independently suffice under 7.1.54. See the Nyāsa at
https://akshara.ru/sutraani/7/1/56 . At ṛc pāda end the Kāśikā records
both gonām and gavām, https://ashtadhyayi.github.io/sutra-details/?sutra=7.1.57 .
We represent the two possibilities before any sound changes. In particular
there is no lengthening, alteration of go, or retroflexion here.
-/

inductive AmSource where
  | genPlural | locSingular

inductive Kind where
  | ordinary | pronoun | numeral
  deriving BEq

inductive Formation where
  | basic | nadi | ap
  deriving BEq

def am : Seg := "Am".toList

def triStep : Kind → Seg → Seg
  | .numeral, w => if w == "tri".toList then "traya".toList else w
  | _, w => w

def basicNut (k : Kind) (f : Formation) (w : Seg) : Bool :=
  endsIn w "aiufx" || f == .nadi || f == .ap ||
    (k == .numeral && (endsIn w "zn" || w == "catur".toList))

def amStep (r : Register) (src : AmSource) (k : Kind) (f : Formation)
    (input : Seg) : List (Seg × Seg) :=
  match src with
  | .locSingular => [(input, am)]
  | .genPlural =>
    let w := triStep k input
    if k == .pronoun && endsIn w "aA" then [(w, 's' :: am)]
    else if basicNut k f w ||
      (r.inVeda && (w == "SrI".toList || w == "grAmaRI".toList)) then
      [(w, 'n' :: am)]
    else if r == .rkEnd && w == "go".toList then [(w, 'n' :: am), (w, am)]
    else [(w, am)]

theorem locativeUnchanged (r : Register) (k : Kind) (f : Formation) (w : Seg) :
    amStep r .locSingular k f w = [(w, am)] := rfl

-- coverage: 7.1.52 | pronounOverride | Initial s of genitive ām takes precedence over nuṭ for pronominal a and feminine ā
theorem pronounOverride (r : Register) (x : Seg) :
    amStep r .genPlural .pronoun .basic (x ++ ['a']) =
      [(x ++ ['a'], 's' :: am)] ∧
    amStep r .genPlural .pronoun .ap (x ++ ['A']) =
      [(x ++ ['A'], 's' :: am)] := by
  simp only [amStep, triStep, endsIn, List.getLast?_concat]
  constructor <;> rfl

example : amStep .speech .genPlural .pronoun .basic "Bavat".toList =
    [("Bavat".toList, am)] := by decide

-- coverage: 7.1.53 | triBeforeNut | Replace numeral tri with traya then augment genitive ām, leaving a locative ām untouched
theorem triBeforeNut (r : Register) :
    amStep r .genPlural .numeral .basic "tri".toList =
      [("traya".toList, "nAm".toList)] ∧
    amStep r .locSingular .numeral .basic "tri".toList =
      [("tri".toList, "Am".toList)] := by
  constructor <;> rfl

-- coverage: 7.1.54 | shortAndFeminine | Ordinary short-vowel stems, nadī and āp prefix n to genitive ām
theorem shortAndFeminine (r : Register) (x : Seg) (v : Char)
    (hv : "aiufx".toList.contains v = true) :
    amStep r .genPlural .ordinary .basic (x ++ [v]) = [(x ++ [v], 'n' :: am)] ∧
    amStep r .genPlural .ordinary .nadi x = [(x, 'n' :: am)] ∧
    amStep r .genPlural .ordinary .ap x = [(x, 'n' :: am)] := by
  have hn : (Formation.nadi == Formation.nadi) = true := rfl
  have ha : (Formation.ap == Formation.ap) = true := rfl
  simp only [amStep, triStep, basicNut, endsIn, List.getLast?_concat,
    hv, hn, ha, Bool.or_true, Bool.true_or]
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 7.1.55 | numeralExtension | Any numeral ending in ṣ or n under 1.1.24, plus catur separately, takes nuṭ
theorem numeralExtension (r : Register) (x : Seg) (v : Char)
    (hv : "zn".toList.contains v = true) :
    amStep r .genPlural .numeral .basic (x ++ [v]) = [(x ++ [v], 'n' :: am)] ∧
    amStep r .genPlural .numeral .basic "catur".toList =
      [("catur".toList, 'n' :: am)] := by
  have last : endsIn (x ++ [v]) "zn" = true := by
    simp only [endsIn, List.getLast?_concat, hv]
  have ne : x ++ [v] ≠ "tri".toList := by
    intro h
    rw [h] at last
    exact (by decide : endsIn "tri".toList "zn" ≠ true) last
  have keep : triStep .numeral (x ++ [v]) = x ++ [v] := by
    simp only [triStep, beq_iff_eq, ne, if_false]
  have num : (Kind.numeral == Kind.numeral) = true := rfl
  constructor
  · simp only [amStep, keep, basicNut, num, last, Bool.true_or, Bool.true_and, Bool.or_true]
    rfl
  · rfl

example :
    amStep .speech .genPlural .numeral .basic "zaz".toList =
      [("zaz".toList, "nAm".toList)] ∧
    amStep .speech .genPlural .numeral .basic "paYcan".toList =
      [("paYcan".toList, "nAm".toList)] ∧
    amStep .speech .genPlural .numeral .basic "catur".toList =
      [("catur".toList, "nAm".toList)] ∧
    amStep .speech .genPlural .ordinary .basic "rAjan".toList =
      [("rAjan".toList, "Am".toList)] := by decide

-- coverage: 7.1.56 | vedicLongI | Vedic śrī and grāmaṇī take n even on the branch without nadī designation
theorem vedicLongI :
    amStep .vedic .genPlural .ordinary .basic "SrI".toList =
      [("SrI".toList, "nAm".toList)] ∧
    amStep .vedic .genPlural .ordinary .basic "grAmaRI".toList =
      [("grAmaRI".toList, "nAm".toList)] ∧
    amStep .speech .genPlural .ordinary .basic "SrI".toList =
      [("SrI".toList, "Am".toList)] ∧
    amStep .speech .genPlural .ordinary .nadi "SrI".toList =
      [("SrI".toList, "nAm".toList)] := by decide

-- coverage: 7.1.57 | goAtVerseEnd | On simple go only ṛc pāda end adds an optional n branch
theorem goAtVerseEnd (r : Register) :
    (("go".toList, "nAm".toList) ∈ amStep r .genPlural .ordinary .basic "go".toList
      ↔ r = .rkEnd) ∧
    ("go".toList, "Am".toList) ∈ amStep r .genPlural .ordinary .basic "go".toList := by
  cases r <;> decide

/-! ## Root-internal num

The root comes with separate it markers and a flag for a tudādi entry.
Unmarked spellings refer to the particular lexemes in the commentary,
including vid in the sense of acquisition. Homonym resolution and the
formation of the suffix are upstream. We analyze the root in isolation
from prefixes. The output still contains n before assimilation or deletion.

Normal placement uses 1.1.47. The special position in masj follows the
vārttika explained in *Pravacanam* under 7.1.60. For the iṭ exception and
the distinction between śap and other vowel onsets compare the Kāśikā at
https://sanskritdictionary.com/panini/7-1-62 and
https://sanskritdictionary.com/panini/7-1-63 . The labh operation stops
at 7.1.64, before the additional environments of 7.1.65–69.
-/

def vowel (c : Char) : Bool := "aAiIuUfFxXeEoO".toList.contains c

def jhal (c : Char) : Bool := "JBGQDjbgqdKPCWTcwtkpSzsh".toList.contains c

def initial (test : Char → Bool) : Seg → Bool
  | [] => false
  | c :: _ => test c

def insertNum : Seg → Seg
  | [] => []
  | c :: cs =>
    if cs.any vowel then c :: insertNum cs
    else if vowel c then c :: 'n' :: cs
    else c :: cs

theorem afterLastVowel (x y : Seg) (v : Char)
    (hv : vowel v = true) (hy : y.any vowel = false) :
    insertNum (x ++ v :: y) = x ++ v :: 'n' :: y := by
  induction x with
  | nil => simp [insertNum, hv, hy]
  | cons c xs ih => simp [insertNum, hv, ih]

def beforeFinal (w : Seg) : Seg := w.dropLast ++ ['n'] ++ w.getLast?.toList

structure Dhatu where
  body : Seg
  itMarkers : Seg
  tudadi : Bool

def simple (s : String) : Dhatu := ⟨s.toList, [], false⟩

def mucGroup : List Seg :=
  ["muc", "lup", "vid", "lip", "sic", "kft", "Kid", "piS"].map String.toList

inductive Next where
  | sha | shap
  | suffix (perfect withIt : Bool) (body : Seg)

def Next.segments : Next → Seg
  | .sha | .shap => ['a']
  | .suffix _ true w => 'i' :: w
  | .suffix _ false w => w

def Next.isSha : Next → Bool
  | .sha => true
  | _ => false

def Next.isShap : Next → Bool
  | .shap => true
  | _ => false

def Next.isLit : Next → Bool
  | .suffix perfect _ _ => perfect
  | _ => false

def Next.hasIt : Next → Bool
  | .suffix _ i _ => i
  | _ => false

def rootStep (d : Dhatu) (s : Next) : Seg :=
  let w := d.body
  let ac := initial vowel s.segments
  if d.itMarkers.contains 'i' then insertNum w
  else if d.tudadi && mucGroup.contains w then
    if s.isSha then insertNum w else w
  else if w == "masj".toList then
    if initial jhal s.segments then beforeFinal w else w
  else if w == "naS".toList then
    if initial jhal s.segments then insertNum w else w
  else if w == "raD".toList && s.hasIt && !s.isLit then w
  else if w == "raD".toList || w == "jaB".toList then
    if ac then insertNum w else w
  else if w == "raB".toList || w == "laB".toList then
    if s.isShap || s.isLit then w else if ac then insertNum w else w
  else w

-- coverage: 7.1.58 | iditPlacement | A short i among root it markers inserts n after the final vowel for any following suffix
theorem iditPlacement (x y markers : Seg) (v : Char) (tudadi : Bool) (s : Next)
    (hi : markers.contains 'i' = true) (hv : vowel v = true) (hy : y.any vowel = false) :
    rootStep ⟨x ++ v :: y, markers, tudadi⟩ s = x ++ v :: 'n' :: y := by
  simp only [rootStep, hi, if_true, afterLastVowel x y v hv hy]

example (s : Next) :
    rootStep ⟨"kuq".toList, ['i'], false⟩ s = "kunq".toList ∧
    rootStep ⟨"kuq".toList, ['I'], false⟩ s = "kuq".toList := by
  constructor <;> rfl

-- coverage: 7.1.59 | mucadiSha | Eight tudādi entries gain internal n before śa but the homophonous śap does not trigger it
theorem mucadiSha :
    mucGroup.map (fun w => rootStep ⟨w, [], true⟩ .sha) =
      ["munc", "lunp", "vind", "linp", "sinc", "kfnt", "Kind", "pinS"].map String.toList ∧
    mucGroup.map (fun w => rootStep ⟨w, [], true⟩ .shap) = mucGroup ∧
    rootStep (simple "vid") .sha = "vid".toList := by decide

-- coverage: 7.1.60 | jhalTargets | Before jhal insert n before the j of masj by the varttika and after a in naś
theorem jhalTargets (s : Next) :
    rootStep (simple "masj") s =
      (if initial jhal s.segments then "masnj".toList else "masj".toList) ∧
    rootStep (simple "naS") s =
      (if initial jhal s.segments then "nanS".toList else "naS".toList) := by
  constructor <;> rfl

example :
    rootStep (simple "masj") (.suffix false false "tf".toList) = "masnj".toList ∧
    rootStep (simple "masj") (.suffix false false "ya".toList) = "masj".toList ∧
    rootStep (simple "naS") (.suffix false false "a".toList) = "naS".toList := by decide

-- coverage: 7.1.61 | radhAndJabh | Both roots gain n exactly at vowel onset in ordinary suffixes without iṭ
theorem radhAndJabh (w : Seg) (perfect : Bool) :
    rootStep (simple "raD") (.suffix perfect false w) =
      (if initial vowel w then "ranD".toList else "raD".toList) ∧
    rootStep (simple "jaB") (.suffix perfect false w) =
      (if initial vowel w then "janB".toList else "jaB".toList) := by
  constructor <;> rfl

-- coverage: 7.1.62 | radhItException | Nonperfect iṭ blocks radh only, distinguishing an ordinary initial i and perfect iṭ
theorem radhItException (w : Seg) :
    rootStep (simple "raD") (.suffix false true w) = "raD".toList ∧
    rootStep (simple "raD") (.suffix true true w) = "ranD".toList ∧
    rootStep (simple "raD") (.suffix false false ('i' :: w)) = "ranD".toList ∧
    rootStep (simple "jaB") (.suffix false true w) = "janB".toList := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 7.1.63 | rabhExceptions | For rabh, ordinary vowel onset licenses n while śap and liṭ block it
theorem rabhExceptions (w : Seg) (withIt : Bool) :
    rootStep (simple "raB") (.suffix false false w) =
      (if initial vowel w then "ranB".toList else "raB".toList) ∧
    rootStep (simple "raB") .shap = "raB".toList ∧
    rootStep (simple "raB") (.suffix true withIt w) = "raB".toList := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 7.1.64 | labhExceptions | Extend the rabh vowel test and both exclusions to labh before any subsequent special rules
theorem labhExceptions (w : Seg) (withIt : Bool) :
    rootStep (simple "laB") (.suffix false false w) =
      (if initial vowel w then "lanB".toList else "laB".toList) ∧
    rootStep (simple "laB") .shap = "laB".toList ∧
    rootStep (simple "laB") (.suffix true withIt w) = "laB".toList := by
  exact ⟨rfl, rfl, rfl⟩

/-- The transfer in 7.1.64 preserves the trigger at every suffix in this model,
including the cases with iṭ and the homophonous śa and śap. -/
theorem sharedTrigger (s : Next) :
    (rootStep (simple "raB") s = "ranB".toList ↔
      rootStep (simple "laB") s = "lanB".toList) := by
  cases s with
  | sha | shap => decide
  | suffix perfect withIt w =>
    cases perfect
    · cases withIt
      · rw [(rabhExceptions w false).1, (labhExceptions w false).1]
        cases initial vowel w <;> decide
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [(rabhExceptions w withIt).2.2, (labhExceptions w withIt).2.2]
      decide

example : rootStep (simple "raB") (.suffix false false "aka".toList) = "ranB".toList ∧
    rootStep (simple "laB") (.suffix false false "aka".toList) = "lanB".toList ∧
    rootStep (simple "laB") (.suffix false false "ta".toList) = "laB".toList := by decide

end Panini.Batch.B162
