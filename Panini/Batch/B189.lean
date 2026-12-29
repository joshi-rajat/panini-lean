import Panini.Table

/-!
# Final substitutions, length and protraction, Aṣṭādhyāyī 8.2.68–86

Text from the pinned [sūtrapāṭha](https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt).
The operations below are local alternatives at the indicated step. They consume
previously analyzed morphology and segment boundaries. No later sandhi,
inference of lexical origin, full derivation order or continuous speech is modeled.
Sound inventories come from the Śivasūtra table. Inputs use consonants for hal
and vowels for ac, with quantity and accent supplied separately.
-/

namespace Panini.Batch.B189

inductive Quantity where
  | short | long | pluta
  deriving Repr, DecidableEq

inductive Accent where
  | anudatta | udatta | svarita
  deriving Repr, DecidableEq

inductive Segment where
  | c (base : Sound)
  | v (base : Sound) (q : Quantity) (accent : Accent)
  | ru
  deriving Repr, DecidableEq

open Segment

abbrev WordForm := List Segment

def shortV (base : Sound) : Segment := v base .short .anudatta
def longV (base : Sound) : Segment := v base .long .anudatta

/-!
### Final n, s, h or d

Kāśikā on [68](https://sanskritvidya.com/panini/8/2/68),
[69](https://sanskritvidya.com/panini/8/2/69),
[70](https://sanskritvidya.com/panini/8/2/70),
[71](https://sanskritvidya.com/panini/8/2/71),
[72](https://sanskritvidya.com/panini/8/2/72),
[73](https://sanskritvidya.com/panini/8/2/73),
[74](https://sanskritvidya.com/panini/8/2/74) and
[75](https://sanskritvidya.com/panini/8/2/75).

The input splits off the final consonant. The lexeme tests use citation
spellings with a uniform unmarked accent. Only ordinary non-r-initial
continuations of ahan are considered. In particular, the vārttikas on rūpa
etc. are outside this domain. The boundary distinguishes sup deleted by
ordinary lopa from luk and retains the identities of lost tip and sip.
The default ru for s (8.2.66) and the special d outcomes are alternatives
to be resolved here, before conversion to visarga or a surface stop.
-/

inductive Boundary where
  | internal | sup | supLopa | supLuk | nextWord | lostTip | lostSip
  deriving Repr, DecidableEq

inductive Origin where
  | ordinary | vyahrti | vasu | kvip (root : String) | verbal (root : String)
  deriving Repr, DecidableEq

def aha : WordForm := [shortV .a, c .h, shortV .a]
def amna : WordForm := [shortV .a, c .m, c .n, shortV .a]
def udha : WordForm := [longV .u, c .dh, shortV .a]
def ava : WordForm := [shortV .a, c .v, shortV .a]
def bhuva : WordForm := [c .bh, shortV .u, c .v, shortV .a]
def anadu : WordForm := [shortV .a, c .n, shortV .a, c .«ḍ», shortV .u]

def finalChoices (origin : Origin) (boundary : Boundary) (vedic : Bool)
    (left : WordForm) (last : Sound) : List Segment :=
  if boundary = .internal then [c last] else
  let usual := if last = .s then [ru] else [c last]
  match origin with
  | .verbal root =>
    if boundary = .lostSip ∧ (last = .s ∨ last = .d) then [ru, c .d]
    else if boundary = .lostTip ∧ last = .s ∧ root ≠ "as" then [c .d]
    else usual
  | .vasu => if last = .s then [c .d] else usual
  | .kvip root =>
    if last = .s ∧ (root = "sraṃs" ∨ root = "dhvaṃs") then [c .d] else usual
  | .ordinary | .vyahrti =>
    if last = .n ∧ left = aha then
      if boundary = .sup ∨ boundary = .supLopa then [ru] else [c .r]
    else if last = .h ∧ left = anadu then [c .d]
    else if vedic ∧ last = .s ∧
        (left ∈ [amna, udha, ava] ∨ (left = bhuva ∧ origin = .vyahrti)) then
      [ru, c .r]
    else usual

def wordChoices (origin : Origin) (boundary : Boundary) (vedic : Bool)
    (left : WordForm) (last : Sound) : List WordForm :=
  (finalChoices origin boundary vedic left last).map fun x => left ++ [x]

theorem interiorUnchanged (o : Origin) (vedic : Bool) (left : WordForm) (last : Sound) :
    wordChoices o .internal vedic left last = [left ++ [c last]] := by rfl

-- coverage: 8.2.68 | ahanWithSup | Final n of the simple noun ahan gives ru with overt or ordinarily elided sup.
theorem ahanWithSup (vedic : Bool) :
    wordChoices .ordinary .sup vedic aha .n = [aha ++ [ru]] ∧
    wordChoices .ordinary .supLopa vedic aha .n = [aha ++ [ru]] := by
  constructor <;> rfl

-- coverage: 8.2.69 | ahanWithoutSup | An ordinary non-r-initial continuation after sup-luk or without sup yields plain r.
theorem ahanWithoutSup (vedic : Bool) :
    wordChoices .ordinary .supLuk vedic aha .n = [aha ++ [c .r]] ∧
    wordChoices .ordinary .nextWord vedic aha .n = [aha ++ [c .r]] ∧
    c .r ∉ finalChoices .ordinary .sup vedic aha .n := by
  cases vedic <;> decide

-- coverage: 8.2.70 | vedicAlternation | The three citation forms ending in s allow both ru and r only in the Vedic register.
theorem vedicAlternation (left : WordForm) (h : left ∈ [amna, udha, ava]) :
    wordChoices .ordinary .nextWord true left .s = [left ++ [ru], left ++ [c .r]] ∧
    wordChoices .ordinary .nextWord false left .s = [left ++ [ru]] := by
  simp [wordChoices, finalChoices, h]

-- coverage: 8.2.71 | bhuvasRestriction | Vedic bhuvas alternates with plain r only in its mahāvyāhṛti use.
theorem bhuvasRestriction (vedic : Bool) :
    (c .r ∈ finalChoices .vyahrti .nextWord vedic bhuva .s ↔ vedic = true) ∧
    ru ∈ finalChoices .vyahrti .nextWord vedic bhuva .s ∧
    finalChoices .ordinary .nextWord vedic bhuva .s = [ru] := by
  cases vedic <;> decide

-- coverage: 8.2.72 | nominalD | At a sup boundary vasu-final s, sraṃs and dhvaṃs with kvip, and anaḍuh-final h give d.
theorem nominalD (left : WordForm) (vedic : Bool) :
    wordChoices .vasu .sup vedic left .s = [left ++ [c .d]] ∧
    wordChoices .vasu .sup vedic left .n = [left ++ [c .n]] ∧
    wordChoices (.kvip "sraṃs") .sup vedic left .s = [left ++ [c .d]] ∧
    wordChoices (.kvip "dhvaṃs") .sup vedic left .s = [left ++ [c .d]] ∧
    wordChoices .ordinary .sup vedic anadu .h = [anadu ++ [c .d]] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 8.2.73 | tipExcludesAs | For a root-final s exposed by loss of tip the dental stop is available exactly outside as.
theorem tipExcludesAs (root : String) (left : WordForm) (vedic : Bool) :
    c .d ∈ finalChoices (.verbal root) .lostTip vedic left .s ↔ root ≠ "as" := by
  by_cases h : root = "as" <;> simp [finalChoices, h]

-- coverage: 8.2.74 | sipAfterS | An exposed root-final s before lost sip has exactly the ru and d outputs.
theorem sipAfterS (root : String) (left : WordForm) (vedic : Bool) :
    wordChoices (.verbal root) .lostSip vedic left .s = [left ++ [ru], left ++ [c .d]] := by
  rfl

-- coverage: 8.2.75 | sipAfterD | An exposed root-final d can give ru or retain d before lost sip, unlike before lost tip.
theorem sipAfterD (root : String) (left : WordForm) (vedic : Bool) :
    wordChoices (.verbal root) .lostSip vedic left .d = [left ++ [ru], left ++ [c .d]] ∧
    wordChoices (.verbal root) .lostTip vedic left .d = [left ++ [c .d]] := by
  constructor <;> rfl

/-!
### Length of a short i or u in a root

Kāśikā and S. C. Vasu on [76](https://sanskritvidya.com/panini/8/2/76),
[77](https://sanskritvidya.com/panini/8/2/77),
[78](https://sanskritvidya.com/panini/8/2/78) and
[79](https://sanskritvidya.com/panini/8/2/79).

The caller splits the root as left, candidate vowel, right. The affix is
external to this split. The right edge may be a pada boundary, or the
first sound of a following affix may license lengthening internally.
The test for penultimate r/v counts the following sound *inside* the root.
Only transparent segments are in scope, excluding intervening lopa and
sthānivad issues. The forms kur and chur are recognized inside their
own root boundaries. Bha status is that of the r/v-final unit itself.
-/

structure LengthEnv where
  fromRoot : Bool
  pada : Bool
  bha : Bool
  deriving DecidableEq, Repr

def startsHal (xs : WordForm) : Bool :=
  match xs with
  | c base :: _ => decide (base ∈ decode .h 14)
  | _ => false

def permitsLength (env : LengthEnv) (left : WordForm) (nucleus : Sound)
    (right affix : WordForm) : Bool :=
  match right with
  | [c glide] =>
    let lexicalBlock := glide = .r ∧ nucleus = .u ∧ (left = [c .k] ∨ left = [c .ch])
    decide (glide ∈ [.r, .v] ∧ env.bha = false ∧ ¬ lexicalBlock ∧
      (env.pada = true ∨ startsHal affix = true))
  | [c glide, c finalSound] =>
    decide (glide ∈ [.r, .v] ∧ finalSound ∈ decode .h 14)
  | _ => false

def lengthen (env : LengthEnv) (left : WordForm) (target : Segment)
    (right affix : WordForm) : WordForm :=
  let result := match target with
    | v base .short accent =>
      if env.fromRoot ∧ base ∈ [.i, .u] ∧ permitsLength env left base right affix then
        v base .long accent
      else target
    | _ => target
  left ++ [result] ++ right ++ affix

def rootEnd : LengthEnv := ⟨true, true, false⟩
def withinRootWord : LengthEnv := ⟨true, false, false⟩

-- coverage: 8.2.76 | girAndDhur | Root-final r lengthens penultimate i in gir and u in dhur at a pada edge before later sandhi.
theorem girAndDhur (accent : Accent) (tail : WordForm) :
    lengthen rootEnd [c .g] (v .i .short accent) [c .r] tail =
      [c .g, v .i .long accent, c .r] ++ tail ∧
    lengthen rootEnd [c .dh] (v .u .short accent) [c .r] tail =
      [c .dh, v .u .long accent, c .r] ++ tail := by
  constructor <;> rfl

-- coverage: 8.2.77 | divBeforeHal | Internally the root div lengthens only before a consonant-initial affix.
theorem divBeforeHal (affix : WordForm) :
    lengthen withinRootWord [c .d] (shortV .i) [c .v] affix =
      [c .d, longV .i, c .v] ++ affix ↔ startsHal affix = true := by
  cases h : startsHal affix <;>
    simp [lengthen, permitsLength, withinRootWord, shortV, longV, h]

-- coverage: 8.2.78 | penultimateR | Before r plus a final consonant inside the root, short u lengthens independently of the affix.
theorem penultimateR (left affix : WordForm) (finalSound : Sound)
    (hal : finalSound ∈ decode .h 14) (accent : Accent) :
    lengthen withinRootWord left (v .u .short accent) [c .r, c finalSound] affix =
      left ++ [v .u .long accent] ++ [c .r, c finalSound] ++ affix := by
  simp [lengthen, permitsLength, withinRootWord, hal]

-- coverage: 8.2.79 | threeBlocks | A y-initial suffix fails to lengthen kur, chur and bha-designated dhur, contrasting with ordinary div.
theorem threeBlocks (tail : WordForm) :
    lengthen withinRootWord [c .k] (shortV .u) [c .r] (c .y :: tail) =
      [c .k, shortV .u, c .r, c .y] ++ tail ∧
    lengthen withinRootWord [c .ch] (shortV .u) [c .r] (c .y :: tail) =
      [c .ch, shortV .u, c .r, c .y] ++ tail ∧
    lengthen ⟨true, false, true⟩ [c .dh] (shortV .u) [c .r] (c .y :: tail) =
      [c .dh, shortV .u, c .r, c .y] ++ tail ∧
    lengthen withinRootWord [c .d] (shortV .i) [c .v] (c .y :: tail) =
      [c .d, longV .i, c .v, c .y] ++ tail := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem lengthContrasts :
    lengthen withinRootWord [c .g] (shortV .i) [c .r] [longV .au] =
      [c .g, shortV .i, c .r, longV .au] ∧
    lengthen ⟨false, false, false⟩ [c .d] (shortV .i) [c .v] [c .y] =
      [c .d, shortV .i, c .v, c .y] ∧
    lengthen withinRootWord [c .ch] (shortV .i) [c .r, shortV .i] [] =
      [c .ch, shortV .i, c .r, shortV .i] ∧
    lengthen rootEnd [c .bh] (shortV .a) [c .r] [] = [c .bh, shortV .a, c .r] := by
  decide

/-!
### The adas paradigm

See [8.2.80](https://sanskritvidya.com/panini/8/2/80) and
[8.2.81](https://sanskritvidya.com/panini/8/2/81), Kāśikā and Vasu.
The input is a form of adas after the earlier ending operations. A fused
vowel belongs to the stem window, and the remainder is passed through.
Plurality is semantic, including ade without a separate overt ending.
The admitted windows are ada, adā, adau, ade and unchanged adas. Accents
are carried as annotations. No exceptional compound or adri forms are covered.
-/

inductive Number where
  | singular | dual | plural
  deriving Repr, DecidableEq

def inflectAdas (number : Number) (stem ending : WordForm) : WordForm :=
  match stem with
  | [v .a .short first, c .d, v base qty accent] =>
    if base = .e ∧ number = .plural then
      [v .a .short first, c .m, v .i .long accent] ++ ending
    else if base ∈ [.a, .au, .e] ∧ qty ≠ .pluta then
      [v .a .short first, c .m, v .u qty accent] ++ ending
    else stem ++ ending
  | _ => stem ++ ending

-- coverage: 8.2.80 | adasQuantity | The ada and adā windows replace d by m and preserve vowel quantity on u, with adas itself excluded.
theorem adasQuantity (number : Number) (ending : WordForm) (first accent : Accent)
    (qty : Quantity) (h : qty ≠ .pluta) :
    inflectAdas number [v .a .short first, c .d, v .a qty accent] ending =
      [v .a .short first, c .m, v .u qty accent] ++ ending ∧
    inflectAdas number [shortV .a, c .d, shortV .a, c .s] ending =
      [shortV .a, c .d, shortV .a, c .s] ++ ending := by
  cases qty <;> simp_all [inflectAdas, shortV]

-- coverage: 8.2.81 | adePlural | In the ade window semantic plurality selects ī after m even when no separate ending survives.
theorem adePlural (number : Number) (ending : WordForm) :
    inflectAdas number [shortV .a, c .d, longV .e] ending =
      [shortV .a, c .m, longV .i] ++ ending ↔ number = .plural := by
  cases number <;> simp [inflectAdas, shortV, longV]

theorem adasExamples :
    inflectAdas .singular [shortV .a, c .d, shortV .a] [c .m] =
      [shortV .a, c .m, shortV .u, c .m] ∧
    inflectAdas .dual [shortV .a, c .d, longV .au] [] = [shortV .a, c .m, longV .u] ∧
    inflectAdas .plural [shortV .a, c .d, longV .e] [] = [shortV .a, c .m, longV .i] ∧
    inflectAdas .plural [shortV .a, c .d, longV .a] [c .n] =
      [shortV .a, c .m, longV .u, c .n] := by decide

/-!
### Sentence-final protraction and the eastern alternatives

Kāśikā on [82](https://sanskritvidya.com/panini/8/2/82),
[83](https://sanskritvidya.com/panini/8/2/83),
[84](https://sanskritvidya.com/panini/8/2/84),
[85](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.85.htm)
and [86](https://sanskritvidya.com/panini/8/2/86). For replies we restrict
the last word to a name or gotra as in the Siddhānta Kaumudī. The social
category is a tag in the source description of historical usage.

The last address word is supplied separately from earlier speech, with
one optional separate he/hai immediately before or after it. The inputs
are ordinary unprotracted words. We compute accent and protraction on
the vowel itself, omitting later pitch interactions and any splitting
of diphthongs. The eastern variants consider only the designated word.
-/

def raised : Segment → Segment
  | v base _ _ => v base .pluta .udatta
  | other => other

def raiseFirstVowel : WordForm → WordForm
  | [] => []
  | v base _ _ :: rest => v base .pluta .udatta :: rest
  | other :: rest => other :: raiseFirstVowel rest

def raiseTi (xs : WordForm) : WordForm := (raiseFirstVowel xs.reverse).reverse

theorem skipConsonants (cluster : List Sound) (rest : WordForm) (base : Sound)
    (qty : Quantity) (accent : Accent) :
    raiseFirstVowel (cluster.map c ++ v base qty accent :: rest) =
      cluster.map c ++ v base .pluta .udatta :: rest := by
  induction cluster with
  | nil => rfl
  | cons head tail ih => simp [raiseFirstVowel, ih]

-- coverage: 8.2.82 | lastVowelOnly | The governing operation gives the last vowel three morae and high accent, preserving every preceding segment and final consonant.
theorem lastVowelOnly (left : WordForm) (base : Sound) (qty : Quantity)
    (accent : Accent) (cluster : List Sound) :
    raiseTi (left ++ v base qty accent :: cluster.map c) =
      left ++ v base .pluta .udatta :: cluster.map c := by
  unfold raiseTi
  rw [List.reverse_append, List.reverse_cons, ← List.map_reverse, List.append_assoc]
  simp only [List.cons_append, List.nil_append, skipConsonants]
  simp

def vowelSegment : Segment → Bool
  | v .. => true
  | _ => false

def clusterAfter : WordForm → Bool
  | c _ :: c _ :: _ => true
  | _ => false

def easternSite (x : Segment) (rest : WordForm) : Bool :=
  match x with
  | v base qty _ =>
    decide (base ≠ .«ṛ» ∧ rest.any vowelSegment = true ∧
      (qty = .long ∨ clusterAfter rest = true))
  | _ => false

def earlierReadings : WordForm → List WordForm
  | [] => []
  | x :: rest =>
    (if easternSite x rest then [raised x :: rest] else []) ++
      (earlierReadings rest).map (x :: ·)

def readings (eastern : Bool) (word : WordForm) : List WordForm :=
  raiseTi word :: (if eastern then earlierReadings word else [])

inductive Particle where
  | he | hai
  deriving Repr, DecidableEq

def particleWord (particle : Particle) : WordForm :=
  [c .h, longV (if particle = .he then .e else .ai)]

inductive Speech where
  | ordinary
  | reply (toShudra nameOrGotra : Bool)
  | address (distant vocativeFinal : Bool)
  | withParticle (distant beforeName : Bool) (particle : Particle)
  deriving Repr, DecidableEq

def realize (speech : Speech) (eastern : Bool) (lead word : WordForm) : List WordForm :=
  let usual := (readings eastern word).map (lead ++ ·)
  match speech with
  | .ordinary => [lead ++ word]
  | .reply toShudra nameOrGotra =>
    if !toShudra && nameOrGotra then usual else [lead ++ word]
  | .address distant vocativeFinal =>
    if distant && vocativeFinal then usual else [lead ++ word]
  | .withParticle distant beforeName particle =>
    let p := particleWord particle
    let marked := if distant then raiseTi p else p
    if beforeName then [lead ++ marked ++ word] else [lead ++ word ++ marked]

-- coverage: 8.2.83 | replyConditions | In the non-eastern reading an eligible greeting reply protracts the final name, with two distinct exclusions.
theorem replyConditions (lead left : WordForm) (base : Sound) (qty : Quantity)
    (accent : Accent) (cluster : List Sound) :
    let word := left ++ v base qty accent :: cluster.map c
    realize (.reply false true) false lead word =
      [lead ++ (left ++ v base .pluta .udatta :: cluster.map c)] ∧
    realize (.reply true true) false lead word = [lead ++ word] ∧
    realize (.reply false false) false lead word = [lead ++ word] := by
  simp [realize, readings, lastVowelOnly]

-- coverage: 8.2.84 | distantCall | A final vocative is protracted in distant address, with nearby or nonfinal address left alone.
theorem distantCall (lead left : WordForm) (base : Sound) (qty : Quantity)
    (accent : Accent) (cluster : List Sound) :
    let word := left ++ v base qty accent :: cluster.map c
    realize (.address true true) false lead word =
      [lead ++ (left ++ v base .pluta .udatta :: cluster.map c)] ∧
    realize (.address false true) false lead word = [lead ++ word] ∧
    realize (.address true false) false lead word = [lead ++ word] := by
  simp [realize, readings, lastVowelOnly]

-- coverage: 8.2.85 | particleOverrides | With he or hai before or after a name in distant address, only the particle receives protraction.
theorem particleOverrides (lead word : WordForm) (eastern : Bool) (particle : Particle) :
    let marked := [c .h, v (if particle = .he then .e else .ai) .pluta .udatta]
    realize (.withParticle true true particle) eastern lead word = [lead ++ marked ++ word] ∧
    realize (.withParticle true false particle) eastern lead word = [lead ++ word ++ marked] ∧
    realize (.withParticle false true particle) eastern lead word =
      [lead ++ particleWord particle ++ word] := by
  cases particle <;> exact ⟨rfl, rfl, rfl⟩

theorem easternSingleSite (xs ys : WordForm) (h : ys ∈ earlierReadings xs) :
    ∃ (left : WordForm) (base : Sound) (qty : Quantity) (accent : Accent) (right : WordForm),
      xs = left ++ v base qty accent :: right ∧
      ys = left ++ v base .pluta .udatta :: right ∧
      base ≠ .«ṛ» ∧ right.any vowelSegment = true ∧
      (qty = .long ∨ clusterAfter right = true) := by
  induction xs generalizing ys with
  | nil => simp [earlierReadings] at h
  | cons x rest ih =>
    rw [earlierReadings, List.mem_append] at h
    rcases h with h | h
    · split at h
      · rename_i site
        obtain rfl := List.mem_singleton.mp h
        cases x with
        | c _ | ru => contradiction
        | v base qty accent =>
          refine ⟨[], base, qty, accent, rest, rfl, rfl, ?_⟩
          simpa only [easternSite, decide_eq_true_eq] using site
      · contradiction
    · obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp h
      obtain ⟨left, base, qty, accent, right, h1, h2, valid⟩ := ih zs hz
      exact ⟨x :: left, base, qty, accent, right,
        congrArg (x :: ·) h1, congrArg (x :: ·) h2, valid⟩

theorem easternSiteIncluded (left right : WordForm) (base : Sound)
    (qty : Quantity) (accent : Accent) (notR : base ≠ .«ṛ»)
    (nonfinal : right.any vowelSegment = true)
    (heavy : qty = .long ∨ clusterAfter right = true) :
    left ++ v base .pluta .udatta :: right ∈
      earlierReadings (left ++ v base qty accent :: right) := by
  induction left with
  | nil =>
    have site : easternSite (v base qty accent) right = true := by
      exact decide_eq_true ⟨notR, nonfinal, heavy⟩
    simp [earlierReadings, site, raised]
  | cons x rest ih =>
    rw [List.cons_append, List.cons_append, earlierReadings, List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨_, ih, rfl⟩)

-- coverage: 8.2.86 | easternReadingsIff | The additional eastern readings are exactly the single-site protractions of nonfinal heavy vowels other than vocalic r in the addressed word.
theorem easternReadingsIff (xs ys : WordForm) :
    ys ∈ earlierReadings xs ↔
    ∃ (left : WordForm) (base : Sound) (qty : Quantity) (accent : Accent) (right : WordForm),
      xs = left ++ v base qty accent :: right ∧
      ys = left ++ v base .pluta .udatta :: right ∧
      base ≠ .«ṛ» ∧ right.any vowelSegment = true ∧
      (qty = .long ∨ clusterAfter right = true) := by
  constructor
  · exact easternSingleSite xs ys
  · rintro ⟨left, base, qty, accent, right, rfl, rfl, notR, nonfinal, heavy⟩
    exact easternSiteIncluded left right base qty accent notR nonfinal heavy

/-- In Devadatta, e is long and the a before tt is heavy by position.
The other prefinal a is light. The ordinary final reading remains available. -/
def devadatta (first second third fourth : Segment) : WordForm :=
  [c .d, first, c .v, second, c .d, third, c .t, c .t, fourth]

theorem devadattaReadings :
    let plain := shortV .a
    let marked := v .a .pluta .udatta
    realize (.address true true) true [] (devadatta (longV .e) plain plain plain) =
      [devadatta (longV .e) plain plain marked,
       devadatta (v .e .pluta .udatta) plain plain plain,
       devadatta (longV .e) plain marked plain] ∧
    earlierReadings [c .k, shortV .«ṛ», c .«ṣ», c .«ṇ», shortV .a] = [] := by
  decide

end Panini.Batch.B189
