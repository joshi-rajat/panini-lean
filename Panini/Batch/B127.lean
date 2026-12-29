import Std

/-!
# Aṣṭādhyāyī 6.1.81–100, three local operations

Text as numbered in the pinned sūtrapāṭha. The principal source for the
examples, non-examples and priorities is Jayāditya and Vāmana's Kāśikāvṛtti,
ad 6.1.81–100, https://sa.wikisource.org/wiki/काशिका/षष्ठोऽध्यायः/प्रथमः_पादः .
See also the Vasu translations collected at
https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.81/ and
https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.100/ .

The caller supplies lexical and morphological analysis, continuous utterance,
and the boundary being examined. Outputs are unaccented IAST. Empty alternatives
mean that this fragment offers no analysis. No global rule scheduler, lexical
recognizer, or general-purpose reduplication or inflection is assumed.
-/

namespace Panini.Batch.B127

/-! ## The yát formations, 6.1.81–83

We start after guṇa has prepared an e before the suffix. The final ya or yā
is supplied here to show where the extra y comes from. Gender is an input,
and the yát suffix and its semantic licensing are taken as given.
-/

inductive Base where
  | ksi | ji | kri | bhi | vi | praVi
  deriving DecidableEq

inductive Sense where
  | possible | putUpForSale | duty | fearSource | other
  deriving DecidableEq

def onset : Base → String
  | .ksi => "kṣ"
  | .ji => "j"
  | .kri => "kr"
  | .bhi => "bh"
  | .vi => "v"
  | .praVi => "prav"

def expandE (b : Base) (sense : Sense) (vedic feminine : Bool) : Bool :=
  match b with
  | .ksi | .ji => sense == .possible
  | .kri => sense == .putUpForSale
  | .bhi => vedic && sense == .fearSource
  | .praVi => vedic && feminine
  | .vi => false

def yat (b : Base) (s : Sense) (vedic feminine : Bool) : String :=
  onset b ++ (if expandE b s vedic feminine then "ay" else "e") ++
    (if feminine then "yā" else "ya")

-- coverage: 6.1.81 | abilityYat | The two nonfeminine yat stems take ay exactly in the possibility reading in the finite sense inventory.
theorem abilityYat (s : Sense) (vedic : Bool) :
    (yat .ksi s vedic false = "kṣayya" ↔ s = .possible) ∧
    (yat .ji s vedic false = "jayya" ↔ s = .possible) := by
  cases s <;> cases vedic <;> decide

-- coverage: 6.1.82 | saleYat | For krī with yat distinguish goods offered for purchase from goods one needs to buy.
theorem saleYat (s : Sense) (vedic : Bool) :
    (yat .kri s vedic false = "krayya" ↔ s = .putUpForSale) ∧
    yat .kri .duty vedic false = "kreya" := by
  cases s <;> cases vedic <;> decide

-- coverage: 6.1.83 | vedicYat | Vedic bhayya in the fear-source use and feminine pravayyā with pra, including register and gender controls.
theorem vedicYat (vedic fem : Bool) :
    (yat .bhi .fearSource vedic false = "bhayya" ↔ vedic = true) ∧
    (yat .praVi .other vedic fem = "pravayyā" ↔ vedic = true ∧ fem = true) ∧
    yat .praVi .other vedic false = "praveya" ∧
    expandE .vi .other vedic fem = false := by
  cases vedic <;> cases fem <;> decide

/-! ## One joint replacement, 6.1.84–86

A unit in a list is an operand or replacement span. For example, ar counts
as one span containing a vowel with its r following it, not a single phoneme.
The shared boundary in the two morphological views is counted only once in
pronunciation. The views describe constituent membership only, in line with
the Kāśikā's restriction on operations that depend on individual sounds.
-/

structure Junction where
  before : List String
  left : String
  right : String
  after : List String

def Junction.source (j : Junction) : List String :=
  j.before ++ j.left :: j.right :: j.after

def Junction.surface (j : Junction) (joint : String) : List String :=
  j.before ++ joint :: j.after

def Junction.members (j : Junction) (joint : String) : List String × List String :=
  (j.before ++ [joint], joint :: j.after)

-- coverage: 6.1.84 | jointReplacement | An arbitrary pair at the specified boundary gives way to one span, preserving both flanks.
theorem jointReplacement (j : Junction) (out : String) :
    (j.surface out).length + 1 = j.source.length ∧
    (j.surface out).drop j.before.length = out :: j.after ∧
    (j.surface out).take j.before.length = j.before := by
  simp [Junction.source, Junction.surface, Nat.add_assoc]

-- coverage: 6.1.85 | sharedBoundary | The same replacement closes the left constituent and opens the right while occurring once at the junction.
theorem sharedBoundary (j : Junction) (out : String) :
    (j.members out).1.getLast? = some out ∧
    (j.members out).2.head? = some out ∧
    (j.members out).1 ++ (j.members out).2.tail = j.surface out := by
  simp [Junction.members, Junction.surface]

inductive Reader where
  | membership | satva | tuk

/-- The adjacent spans available to a subsequent operation. Excludes the
vārttika exceptions involving samprasāraṇa, ṅi and iṭ. -/
def Junction.visible (j : Junction) (out : String) : Reader → String × String
  | .membership => (out, out)
  | .satva | .tuk => (j.left, j.right)

-- coverage: 6.1.86 | invisibility | Ṣatva and tuk tests on a pair have their pre-fusion result for every replacement.
theorem invisibility (j : Junction) (out : String) (test : String × String → Bool) :
    test (j.visible out .satva) = test (j.left, j.right) ∧
    test (j.visible out .tuk) = test (j.left, j.right) := by
  exact ⟨rfl, rfl⟩

/-! ## Vowel selection, 6.1.87–97

The left member ends in a or ā apart from the special nominal o case.
The input distinguishes the āṭ augment from an ordinary long vowel,
the upasarga relation from mere juxtaposition, and verbal am from nominal
am. Ordinary inputs exclude later special rules, vārttika extensions and
Śākalya hiatus. Plain a/ā followed by a/ā is left to 6.1.101.
-/

inductive V where
  | a | aa | i | ii | u | uu | r | rr | l | e | ai | o | au
  deriving DecidableEq

def V.text : V → String
  | .a => "a" | .aa => "ā" | .i => "i" | .ii => "ī"
  | .u => "u" | .uu => "ū" | .r => "ṛ" | .rr => "ṝ" | .l => "ḷ"
  | .e => "e" | .ai => "ai" | .o => "o" | .au => "au"

def V.vrddhi : V → String
  | .a | .aa => "ā"
  | .i | .ii | .e | .ai => "ai"
  | .u | .uu | .o | .au => "au"
  | .r | .rr => "ār"
  | .l => "āl"

def V.isGuna : V → Bool
  | .a | .e | .o => true
  | _ => false

/-- Ordinary competing rules, with the four ec vowels treated specially. -/
def ordinary (v : V) : List String :=
  match v with
  | .i | .ii => ["e"]
  | .u | .uu => ["o"]
  | .r | .rr => ["ar"]
  | .l => ["al"]
  | .e | .ai | .o | .au => [v.vrddhi]
  | .a | .aa => []

inductive Quantity where
  | short | long

inductive Left where
  | pada (q : Quantity)
  | internal (q : Quantity)
  | upasarga (q : Quantity)
  | augmentAat
  | nominalO

inductive Right where
  | plain (v : V)
  | root (v : V)
  | denominative (v : V)
  | eti | edhate | uuth
  | accAm | accShas | verbalAm
  | om | fromAang (v : V) | us

/-- The 6.1.89 root tags here represent their e-initial forms only.
An unstrengthened i of the same root is entered as root i. The vowel in
fromAang is the current realization of the preverb after earlier sandhi. -/
def Right.vowel : Right → V
  | .plain v | .root v | .denominative v | .fromAang v => v
  | .eti | .edhate => .e
  | .uuth => .uu
  | .accAm | .accShas | .verbalAm => .a
  | .om => .o
  | .us => .u

/-- Ordered local alternatives. The e/o-initial denominative variation
reported by some teachers at 6.1.94 is outside this fragment. -/
def alternatives : Left → Right → List String
  | .nominalO, .accAm | .nominalO, .accShas => ["ā"]
  | .nominalO, _ => []
  | .augmentAat, y => [y.vowel.vrddhi]
  | _, .om => ["o"]
  | _, .fromAang v => [v.text]
  | _, .eti | _, .edhate => ["ai"]
  | _, .uuth => ["au"]
  | .upasarga _, .root .r => ["ār"]
  | .upasarga _, .denominative .r => ["ar", "ār"]
  | .upasarga _, .denominative .l => ["al", "āl"]
  | .upasarga _, .denominative .e | .upasarga _, .denominative .o => []
  | .upasarga _, .root .e => ["e"]
  | .upasarga _, .root .o => ["o"]
  | .internal _, .us => ["u"]
  | .internal .short, y => if y.vowel.isGuna then [y.vowel.text] else ordinary y.vowel
  | _, y => ordinary y.vowel

def Left.text : Left → String
  | .nominalO => "o"
  | .augmentAat | .pada .long | .internal .long | .upasarga .long => "ā"
  | _ => "a"

/-- Render every replacement without changing the surrounding material. -/
def realize (s : String) (x : Left) (y : Right) (t : String) : List String :=
  let j : Junction := ⟨[s], x.text, y.vowel.text, [t]⟩
  (alternatives x y).map fun z => String.join (j.surface z)

-- coverage: 6.1.87 | plainGuna | External a and ā with the seven ik vowels, including the r and l continuations.
theorem plainGuna (q : Quantity) :
    [V.i, .ii, .u, .uu, .r, .rr, .l].map
      (fun v => alternatives (.pada q) (.plain v)) =
    [["e"], ["e"], ["o"], ["o"], ["ar"], ["ar"], ["al"]] := by
  cases q <;> decide

-- coverage: 6.1.88 | plainVrddhi | Both lengths before all four ec vowels in ordinary external sandhi.
theorem plainVrddhi (q : Quantity) :
    [V.e, .ai, .o, .au].map (fun v => alternatives (.pada q) (.plain v)) =
      [["ai"], ["ai"], ["au"], ["au"]] := by
  cases q <;> decide

-- coverage: 6.1.89 | specialVrddhi | Eti and edhate override preverb pararūpa, ūṭh overrides guṇa, and plain i and ū remain distinct.
theorem specialVrddhi (q : Quantity) :
    alternatives (.upasarga q) .eti = ["ai"] ∧
    alternatives (.upasarga q) .edhate = ["ai"] ∧
    alternatives (.upasarga q) (.root .i) = ["e"] ∧
    alternatives (.internal q) .uuth = ["au"] ∧
    alternatives (.internal q) (.plain .uu) = ["o"] := by
  cases q <;> decide

-- coverage: 6.1.90 | augmentVrddhi | Āṭ gives vṛddhi for every plain onset in the inventory, distinct from ordinary long ā.
theorem augmentVrddhi (v : V) :
    alternatives .augmentAat (.plain v) = [v.vrddhi] ∧
    realize "" .augmentAat (.root .ii) "kṣata" = ["aikṣata"] ∧
    alternatives (.pada .long) (.root .ii) = ["e"] := by
  cases v <;> decide

-- coverage: 6.1.91 | preverbR | A related preverb before root-initial short ṛ, with non-preverb, non-root and long-vowel controls.
theorem preverbR (q : Quantity) :
    alternatives (.upasarga q) (.root .r) = ["ār"] ∧
    alternatives (.pada q) (.root .r) = ["ar"] ∧
    alternatives (.upasarga q) (.plain .r) = ["ar"] ∧
    alternatives (.upasarga q) (.root .rr) = ["ar"] := by
  cases q <;> decide

-- coverage: 6.1.92 | denominativeVariants | Āpiśali's optional vṛddhi for ṛ and ḷ denominatives, excluding long ṝ.
theorem denominativeVariants (q : Quantity) :
    alternatives (.upasarga q) (.denominative .r) = ["ar", "ār"] ∧
    alternatives (.upasarga q) (.denominative .l) = ["al", "āl"] ∧
    alternatives (.upasarga q) (.denominative .rr) = ["ar"] := by
  cases q <;> decide

-- coverage: 6.1.93 | nominalAccusatives | Nominal o plus am or śas gives ā before the retained m or s, excluding verbal am.
theorem nominalAccusatives :
    realize "g" .nominalO .accAm "m" = ["gām"] ∧
    realize "g" .nominalO .accShas "s" = ["gās"] ∧
    alternatives .nominalO .verbalAm = [] ∧
    alternatives .nominalO (.plain .a) = [] := by
  decide

-- coverage: 6.1.94 | preverbEng | Ordinary root e and o survive after a related preverb, with ordinary word and ai controls.
theorem preverbEng (q : Quantity) :
    alternatives (.upasarga q) (.root .e) = ["e"] ∧
    alternatives (.upasarga q) (.root .o) = ["o"] ∧
    alternatives (.pada q) (.root .e) = ["ai"] ∧
    alternatives (.pada q) (.root .o) = ["au"] ∧
    alternatives (.upasarga q) (.root .ai) = ["ai"] := by
  cases q <;> decide

-- coverage: 6.1.95 | particles | External a or ā before om and e or o traceable to āṅ, versus ordinary e and o.
theorem particles (q : Quantity) :
    alternatives (.pada q) .om = ["o"] ∧
    alternatives (.pada q) (.fromAang .o) = ["o"] ∧
    alternatives (.pada q) (.fromAang .e) = ["e"] ∧
    alternatives (.pada q) (.plain .o) = ["au"] ∧
    alternatives (.pada q) (.plain .e) = ["ai"] := by
  cases q <;> decide

-- coverage: 6.1.96 | internalUs | Non-pada-final a and ā before us preserve u, unlike the ordinary or pada-final contexts.
theorem internalUs (q : Quantity) :
    alternatives (.internal q) .us = ["u"] ∧
    alternatives (.pada q) .us = ["o"] ∧
    alternatives (.internal q) (.plain .u) = ["o"] := by
  cases q <;> decide

-- coverage: 6.1.97 | internalGuna | Non-final short a before a, e or o, with length, word-boundary and non-guṇa controls.
theorem internalGuna :
    realize "pac" (.internal .short) (.plain .a) "nti" = ["pacanti"] ∧
    realize "pac" (.internal .short) (.plain .e) "" = ["pace"] ∧
    alternatives (.internal .short) (.plain .o) = ["o"] ∧
    alternatives (.internal .long) (.plain .e) = ["ai"] ∧
    alternatives (.pada .short) (.plain .e) = ["ai"] ∧
    alternatives (.internal .short) (.plain .i) = ["e"] := by
  decide

/-- An exhaustive check on the denominative branch, including onsets
for which this fragment deliberately returns no proposal. -/
theorem variationIff (q : Quantity) (v : V) :
    1 < (alternatives (.upasarga q) (.denominative v)).length ↔ v = .r ∨ v = .l := by
  cases q <;> cases v <;> decide

theorem realizationCount (s t : String) (x : Left) (y : Right) :
    (realize s x y t).length = (alternatives x y).length := by
  simp [realize]

/-- The short-vowel test in the pit kṛt environment of pra + i + ya.
The contracted e is long. The original i licenses the intervening t.
Compare the Kāśikā on 6.1.86 citing 6.1.71. -/
def shortBeforeSuffix (j : Junction) (z : String) (mode : Reader) : Bool :=
  ["a", "i", "u", "ṛ", "ḷ"].contains (j.visible z mode).2

theorem pretya :
    let j : Junction := ⟨["pr"], "a", "i", ["ya"]⟩
    let choices := alternatives (.upasarga .short) (.root .i)
    choices.map (fun z => shortBeforeSuffix j z .membership) = [false] ∧
    choices.map (fun z => shortBeforeSuffix j z .tuk) = [true] ∧
    choices.map (fun z =>
      let extra := if shortBeforeSuffix j z .tuk then "t" else ""
      String.join (j.surface (z ++ extra))) = ["pretya"] := by
  decide

/-- In ko 'sya, take o as the already supplied joint replacement from
6.1.109. Only the vowel directly observable before s is checked here. -/
theorem koAsya :
    let j : Junction := ⟨["k"], "o", "a", ["sya"]⟩
    (j.visible "o" .membership).2 = "o" ∧
    (j.visible "o" .satva).2 = "a" ∧
    (j.visible "o" .satva).2 ≠ "o" := by
  decide

/-! ## Imitations, 6.1.98–100

The input word is a single copy, e.g. paṭat. The reduplicated mode
specifies grammatical repetition, as distinct from imitating an entire
sequence. We use the Kāśikā's multiple-vowel qualification at 6.1.98.
For this small alphabet, the prefix before final -at has at least one
simple vowel. No general IAST tokenizer is needed. For the iti alternatives
we display voiced d in the retained branch and run 6.1.87 on exposed a+i
in the other. In the ḍāc construction the second copy is supplied with
its final -at replaced by ā, following the ṭi-lopa analysis cited in
the Kāśikā. The operation checked here is at the inter-copy boundary.
-/

inductive Copying where
  | ordinary | imitation | reduplicated

inductive Following where
  | iti | dac | elsewhere

def coreBeforeAt (w : String) : Option String :=
  match w.toList.reverse with
  | 't' :: 'a' :: rev =>
      if rev.any (fun c => "aāiīuūṛṝḷeo".toList.contains c)
      then some (String.mk rev.reverse) else none
  | _ => none

def keepSecond (before x y after : String) : String :=
  let j : Junction := ⟨[before], x, y, [after]⟩
  String.join (j.surface j.right)

/-- Apply guṇa only when the output through the i of iti actually ends in ai
as two exposed vowels. Here the source is known to have an -at ending. -/
def finishIti (throughI : String) : List String :=
  match throughI.toList.reverse with
  | 'i' :: 'a' :: rev =>
    realize (String.mk rev.reverse) (.pada .short) (.plain .i) "ti"
  | _ => []

def imitate (w : String) (copying : Copying) (following : Following) : List String :=
  match coreBeforeAt w with
  | none => []
  | some core =>
    match copying, following with
    | .imitation, .iti => [keepSecond core "at" "i" "ti"]
    | .reduplicated, .iti =>
        let kept := w ++ core ++ "aditi"
        let reduced := keepSecond (w ++ core ++ "a") "t" "i" ""
        kept :: finishIti reduced
    | .reduplicated, .dac =>
        match core.toList with
        | [] => []
        | c :: rest =>
            [keepSecond (core ++ "a") "t" (String.singleton c) (String.mk rest ++ "ā")]
    | _, _ => []

-- coverage: 6.1.98 | imitationIti | In multi-vowel imitations final at merges with initial i of iti, with lexical, phonological and context exclusions.
theorem imitationIti :
    imitate "paṭat" .imitation .iti = ["paṭiti"] ∧
    imitate "ghaṭat" .imitation .iti = ["ghaṭiti"] ∧
    imitate "jagat" .ordinary .iti = [] ∧
    imitate "śrat" .imitation .iti = [] ∧
    imitate "maraṭ" .imitation .iti = [] ∧
    imitate "paṭat" .imitation .elsewhere = [] := by
  decide

-- coverage: 6.1.99 | doubledIti | In grammatical repetition only final t may be absorbed by i, yielding two outcomes and excluding full at contraction.
theorem doubledIti :
    keepSecond "paṭatpaṭa" "t" "i" "" = "paṭatpaṭai" ∧
    imitate "paṭat" .reduplicated .iti = ["paṭatpaṭaditi", "paṭatpaṭeti"] ∧
    "paṭatpaṭiti" ∉ imitate "paṭat" .reduplicated .iti := by
  decide

-- coverage: 6.1.100 | doubledDac | In two repeated sound imitations before ḍāc the first copy loses t to the second onset obligatorily.
theorem doubledDac :
    imitate "paṭat" .reduplicated .dac = ["paṭapaṭā"] ∧
    imitate "damat" .reduplicated .dac = ["damadamā"] ∧
    imitate "paṭat" .imitation .dac = [] := by
  decide

end Panini.Batch.B127
