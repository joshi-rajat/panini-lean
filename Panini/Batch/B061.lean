import Std

/-!
# Denotation and personal endings, Aṣṭādhyāyī 3.4.68–87

Text in rows 1201–1220 of the pinned corpus
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Two local computations are separated. The first takes an already analysed use
and licenses readings. The second takes a chosen lakāra, pada and agreement
slot and computes intermediate desinences. Neither licenses a stem or selects
the pada. No claim is made about complete sentences or final word forms.

For 68–74 see the Kāśikāvṛtti ad loc. and the Nyāsa at 68 in Sanskrit Documents
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.68.htm
through
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.74.htm
For 75–76 see the Kāśikā at
https://sanskritdictionary.com/panini/3-4-75 and
https://sanskritdictionary.com/panini/3-4-76 .
-/

namespace Panini.Batch.B061

inductive Role where
  | agent | object | process | instrument | recipient | source | locus
  deriving DecidableEq, Repr

/-- The semantic distinctions relevant to the restricted kta fragment. -/
inductive Sense where
  | motion | fixed | ingestion | other
  deriving DecidableEq, Repr

/-- One use of a verbal root. The object includes understood objects.
The absence of an object means an intransitive use, including an absolute
use where licensed. The onset flag marks a past initial phase (ādikarman).
Only the named root senses of the commentary are used for the string keys. -/
structure Use where
  root : String
  objectId : Option Nat := none
  sense : Sense := .other
  onset : Bool := false
  deriving Repr

def nonAgent (u : Use) : Role :=
  if u.objectId.isSome then .object else .process

inductive Formation where
  | lakara | krtya (lemma : String) | kta | khalartha
  deriving DecidableEq, Repr

def bhavyaGroup : List String :=
  ["bhavya", "geya", "pravacanīya", "upasthānīya", "janya", "āplāvya", "āpātya"]

/-- Root identifiers strip preverbs. The last entry denotes jīryati. -/
def slisGroup : List String := ["śliṣ", "śī", "sthā", "ās", "vas", "jan", "ruh", "jṝ"]

def addAgent (u : Use) : Formation → Bool
  | .lakara => true
  | .krtya stem => bhavyaGroup.contains stem
  | .kta => u.onset || u.objectId.isNone || u.sense == .motion || slisGroup.contains u.root
  | .khalartha => false

/-- A list expresses alternatives, without ranking. The first entry is the
non-agent reading shared by 69 and 70. For 76 the fixed uses considered here
are intransitive and the ingestion sense is literal eating or drinking. -/
def readings (u : Use) (f : Formation) : List Role :=
  [nonAgent u] ++ (if addAgent u f then [.agent] else []) ++
    (if f = .kta ∧ u.sense ≠ .other then [.locus] else [])

-- coverage: 3.4.68 | listedKrtyas | The seven lexical kṛtyas preserve their ordinary reading alongside the agent reading in the Nyāsa examples
theorem listedKrtyas (x : Nat) :
    ([("gā", "geya"), ("vac", "pravacanīya"), ("sthā", "upasthānīya")].map fun t =>
      readings ⟨t.1, some x, .other, false⟩ (.krtya t.2)) =
        List.replicate 3 [.object, .agent] ∧
    ([("bhū", "bhavya"), ("jan", "janya"), ("plu", "āplāvya"), ("pat", "āpātya")].map fun t =>
      readings ⟨t.1, none, .other, false⟩ (.krtya t.2)) =
        List.replicate 4 [.process, .agent] ∧
    readings ⟨"kṛ", some x, .other, false⟩ (.krtya "kartavya") = [.object] :=
  ⟨rfl, rfl, rfl⟩

-- coverage: 3.4.69 | lakaraReadings | For an analysed use the agent reading is available and the other reading depends on transitivity
theorem lakaraReadings (u : Use) (r : Role) :
    r ∈ readings u .lakara ↔
      r = .agent ∨ (r = .object ∧ u.objectId.isSome = true) ∨
        (r = .process ∧ u.objectId = none) := by
  cases u with
  | mk root obj s onset =>
    cases obj <;> cases r <;> simp [readings, addAgent, nonAgent]

-- coverage: 3.4.70 | restrictedKrt | Ordinary kṛtya and khalartha have just the valency dependent reading, as does nonexceptional transitive kta
theorem restrictedKrt (u : Use) (stem : String) (h : stem ∉ bhavyaGroup) (x : Nat) :
    readings u (.krtya stem) = [nonAgent u] ∧
    readings u .khalartha = [nonAgent u] ∧
    readings ⟨"kṛ", some x, .other, false⟩ .kta = [.object] := by
  refine ⟨?_, rfl, rfl⟩
  simp [readings, addAgent, h]

-- coverage: 3.4.71 | ktaOnset | An initial past phase adds the agent reading to kta even for a transitive root outside the motion and śliṣ groups
theorem ktaOnset (u : Use) (x : Nat) :
    .agent ∈ readings { u with onset := true } .kta ∧
    nonAgent u ∈ readings { u with onset := true } .kta ∧
    readings ⟨"kṛ", some x, .other, true⟩ .kta = [.object, .agent] ∧
    readings ⟨"kṛ", some x, .other, false⟩ .kta = [.object] ∧
    readings ⟨"kṛ", some x, .other, true⟩ .khalartha = [.object] := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩ <;> simp [readings, addAgent, nonAgent]

theorem nonAgent_ne (u : Use) : nonAgent u ≠ .agent ∧ nonAgent u ≠ .locus := by
  unfold nonAgent
  split <;> decide

-- coverage: 3.4.72 | ordinaryKtaAgent | Outside ādikarman the kta agent reading requires motion, intransitivity or a listed root in this fragment
theorem ordinaryKtaAgent (u : Use) (h : u.onset = false) :
    .agent ∈ readings u .kta ↔
      u.objectId = none ∨ u.sense = .motion ∨ u.root ∈ slisGroup := by
  have hn := Ne.symm (nonAgent_ne u).1
  simp [readings, addAgent, h, hn, or_assoc]
  <;> split <;> simp

/-!
For 73–75 a separate filter operates on the supplied candidate participants
of an event. Dāśa and goghna have their lexicalized gift and honoured-guest
uses here. The three fear words are a sample of bhīmādi. The residual uṇādi
case assumes a nonexceptional uṇādi derivative. It only tests exclusion by
75 and leaves its specific lexical sense to the caller. Process is outside
the six kārakas and is never passed as a candidate to this filter.
-/

inductive Noun where
  | dasha | goghna | unadi (stem : String)
  deriving DecidableEq, Repr

def selected (n : Noun) (r : Role) : Bool :=
  match n with
  | .dasha | .goghna => r == .recipient
  | .unadi stem =>
    if stem ∈ ["bhīma", "bhīṣma", "bhayānaka"] then r == .source
    else r != .source && r != .recipient && r != .process

def referents (n : Noun) (args : List (Role × Nat)) : List Nat :=
  (args.filter (fun a => selected n a.1)).map Prod.snd

-- coverage: 3.4.73 | giftRecipient | The two fixed lexical uses select the recipient in a gift frame with agent, object and recipient
theorem giftRecipient (donor gift guest : Nat) :
    let participants : List (Role × Nat) :=
      [(.agent, donor), (.object, gift), (.recipient, guest)]
    referents .dasha participants = [guest] ∧ referents .goghna participants = [guest] :=
  ⟨rfl, rfl⟩

-- coverage: 3.4.74 | fearSource | Three bhīmādi stems select the source of fear where ordinary uṇādi excludes that source
theorem fearSource (x y : Nat) :
    let args : List (Role × Nat) := [(.agent, x), (.source, y)]
    (["bhīma", "bhīṣma", "bhayānaka"].map fun s => referents (.unadi s) args) =
      [[y], [y], [y]] ∧
    referents (.unadi "tantu") [(.object, x), (.source, y), (.recipient, y)] = [x] :=
  ⟨rfl, rfl⟩

-- coverage: 3.4.75 | residualUnadi | The ordinary uṇādi filter eliminates both source and recipient from any list of kāraka candidates
theorem residualUnadi (stem : String) (h : stem ∉ ["bhīma", "bhīṣma", "bhayānaka"])
    (args : List (Role × Nat)) (x : Nat) :
    x ∈ referents (.unadi stem) args ↔
      ∃ r, (r, x) ∈ args ∧ r ≠ .source ∧ r ≠ .recipient ∧ r ≠ .process := by
  simp [referents, selected, h, and_assoc]
  constructor
  · rintro ⟨r, _, hr, hn, hu, hp, rfl⟩
    exact ⟨r, hr, hn, hu, hp⟩
  · rintro ⟨r, hr, hn, hu, hp⟩
    exact ⟨r, x, hr, hn, hu, hp, rfl⟩

-- coverage: 3.4.76 | locusKta | Fixedness, motion and ingestion add the locus reading specifically to kta while retaining the ordinary reading
theorem locusKta (u : Use) (f : Formation) :
    (.locus ∈ readings u f ↔ f = .kta ∧ u.sense ≠ .other) ∧
    nonAgent u ∈ readings u f := by
  have hn := Ne.symm (nonAgent_ne u).2
  unfold readings
  split <;> split <;> simp_all

theorem locusCases (x : Nat) :
    readings ⟨"ās", none, .fixed, false⟩ .kta = [.process, .agent, .locus] ∧
    readings ⟨"yā", some x, .motion, false⟩ .kta = [.object, .agent, .locus] ∧
    readings ⟨"bhuj", some x, .ingestion, false⟩ .kta = [.object, .locus] :=
  ⟨rfl, rfl, rfl⟩

/-!
## The scope of lasya and the tiṅ tables

The slot is supplied according to 1.4.101–102. The order is prathama,
madhyama, uttama, each with singular, dual, plural. We preserve the lakāra
of origin after substitution so that its ṭ marker remains available. Here
only laṭ, liṭ, loṭ and laṅ are considered. The marker fields record the
upadeśa of a new affix or a surviving mark on an internally edited affix.
See SK 2153–54 and SK 2173,
https://www.premabase.com/siddhanta-kaumudi/p44/textbook/index.html
and the discussion of 3.4.77–80 at
https://www.learnsanskrit.org/vyakarana/tinanta/tin-siddhi/ .
-/

inductive Lakara where
  | lat | lit | lot | lang
  deriving DecidableEq, Repr

def Lakara.tit : Lakara → Bool
  | .lang => false
  | _ => true

inductive Pada where
  | parasmai | atmane
  deriving DecidableEq, Repr

inductive Slot where
  | praSg | praDu | praPl | madSg | madDu | madPl | uttSg | uttDu | uttPl
  deriving DecidableEq, Repr

def slots : List Slot :=
  [.praSg, .praDu, .praPl, .madSg, .madDu, .madPl, .uttSg, .uttDu, .uttPl]

structure Ending where
  text : String
  rightIt : String := ""
  leftIt : String := ""
  deriving DecidableEq, Repr

def plain (s : String) : Ending := { text := s }

def Ending.citation (e : Ending) : String := e.leftIt ++ e.text ++ e.rightIt
def Ending.pit (e : Ending) : Bool := e.rightIt == "p"

def basic : Pada → Slot → Ending
  | .parasmai, .praSg => ⟨"ti", "p", ""⟩
  | .parasmai, .praDu => plain "tas"
  | .parasmai, .praPl => plain "jhi"
  | .parasmai, .madSg => ⟨"si", "p", ""⟩
  | .parasmai, .madDu => plain "thas"
  | .parasmai, .madPl => plain "tha"
  | .parasmai, .uttSg => ⟨"mi", "p", ""⟩
  | .parasmai, .uttDu => plain "vas"
  | .parasmai, .uttPl => plain "mas"
  | .atmane, .praSg => plain "ta"
  | .atmane, .praDu => plain "ātām"
  | .atmane, .praPl => plain "jha"
  | .atmane, .madSg => plain "thās"
  | .atmane, .madDu => plain "āthām"
  | .atmane, .madPl => plain "dhvam"
  | .atmane, .uttSg => ⟨"i", "ṭ", ""⟩
  | .atmane, .uttDu => plain "vahi"
  | .atmane, .uttPl => ⟨"mahi", "ṅ", ""⟩

inductive Token where
  | segment (s : String)
  | la (l : Lakara)
  | ting (origin : Lakara) (pada : Pada) (slot : Slot)
  deriving DecidableEq, Repr

def assign (p : Pada) (c : Slot) : Token → Token
  | .la l => .ting l p c
  | t => t

def Token.affix : Token → Option Ending
  | .ting _ p c => some (basic p c)
  | _ => none

-- coverage: 3.4.77 | lasyaScope | Tiṅ assignment changes a tagged lakāra surrounded by arbitrary lexical material and preserves its origin
theorem lasyaScope (p : Pada) (c : Slot) (l : Lakara) (xs ys : List String) :
    (xs.map Token.segment ++ [Token.la l] ++ ys.map Token.segment).map (assign p c) =
      xs.map Token.segment ++ [Token.ting l p c] ++ ys.map Token.segment := by
  simp [List.map_map, Function.comp_def, assign]

theorem noRetarget (p q : Pada) (c d : Slot) (t : Token) :
    assign q d (assign p c t) = assign p c t := by
  cases t <;> rfl

def assignedSeries (l : Lakara) (p : Pada) : List String :=
  slots.filterMap fun c => (assign p c (.la l)).affix.map Ending.citation

-- coverage: 3.4.78 | orderedTing | All eighteen marked desinences in agreement order, with no duplicate across the two padas
theorem orderedTing (l : Lakara) :
    let names := assignedSeries l .parasmai ++ assignedSeries l .atmane
    names = ["tip", "tas", "jhi", "sip", "thas", "tha", "mip", "vas", "mas",
             "ta", "ātām", "jha", "thās", "āthām", "dhvam", "iṭ", "vahi", "mahiṅ"] ∧
    names.Nodup := by
  refine ⟨rfl, ?_⟩
  change (["tip", "tas", "jhi", "sip", "thas", "tha", "mip", "vas", "mas",
           "ta", "ātām", "jha", "thās", "āthām", "dhvam", "iṭ", "vahi", "mahiṅ"] :
           List String).Nodup
  decide

/-!
### Ṭi replacement and perfect substitutions

In these endings each vowel is one IAST character. Scanning from the right
is therefore sufficient. For liṭ the two whole-affix substitutions precede
the default ṭi operation. The markers of eś and irec are kept separately.
See the Kāśikā on 81–82 at
https://brijs.github.io/ashtadhyayi-explorer/sutra/3.4.81/ and
https://sanskritdictionary.com/panini/3-4-82 .
-/

def isVowel (x : Char) : Bool := "aāiīuūṛṝḷeo".toList.contains x

def beforeLastVowel : List Char → List Char
  | [] => []
  | x :: xs => if isVowel x then xs else beforeLastVowel xs

def replaceTi (s : List Char) : List Char :=
  (beforeLastVowel s.reverse).reverse ++ ['e']

theorem scanCoda (coda stem : List Char) (v : Char) (hv : isVowel v = true)
    (hc : ∀ c ∈ coda, isVowel c = false) :
    beforeLastVowel (coda ++ v :: stem) = stem := by
  induction coda with
  | nil => simp [beforeLastVowel, hv]
  | cons a rest ih =>
    have ha := hc a (by simp)
    have hrest : ∀ c ∈ rest, isVowel c = false := fun c h => hc c (by simp [h])
    simp [beforeLastVowel, ha, ih hrest]

-- coverage: 3.4.79 | tiReplacement | In the default ṭit middle operation e replaces the last vowel together with any consonantal coda
theorem tiReplacement (stem coda : List Char) (v : Char) (hv : isVowel v = true)
    (hc : ∀ c ∈ coda, isVowel c = false) :
    replaceTi (stem ++ v :: coda) = stem ++ ['e'] := by
  have hr : ∀ c ∈ coda.reverse, isVowel c = false := by simpa using hc
  simp [replaceTi, List.append_assoc, scanCoda coda.reverse stem.reverse v hv hr]

def middle (l : Lakara) (c : Slot) : Ending :=
  let e := basic .atmane c
  if !l.tit then e else
    match l, c with
    | .lit, .praSg => ⟨"e", "ś", ""⟩
    | .lit, .praPl => ⟨"ire", "c", ""⟩
    | _, .madSg => plain "se"
    | _, _ => plain (String.mk (replaceTi e.text.toList))

theorem presentMiddle :
    (slots.map fun c => (middle .lat c).text) =
      ["te", "āte", "jhe", "se", "āthe", "dhve", "e", "vahe", "mahe"] := by
  rfl

theorem defaultMiddle (l : Lakara) (c : Slot) (ht : l.tit = true)
    (hs : c ≠ .madSg) (hp : l = .lit → c ≠ .praSg ∧ c ≠ .praPl) :
    middle l c = plain (String.mk (replaceTi (basic .atmane c).text.toList)) := by
  cases l <;> cases c <;> first | rfl | simp_all [Lakara.tit]

-- coverage: 3.4.80 | wholeThas | The ṭit middle second singular is se instead of the regular ṭi output, with laṅ left outside this operation
theorem wholeThas (l : Lakara) :
    middle l .madSg = (if l.tit then plain "se" else plain "thās") ∧
    String.mk (replaceTi (basic .atmane .madSg).text.toList) = "the" := by
  cases l <;> exact ⟨rfl, rfl⟩

-- coverage: 3.4.81 | perfectMiddle | In liṭ exactly the ta and jha slots change relative to the present middle table
theorem perfectMiddle (c : Slot) :
    (middle .lit .praSg).citation = "eś" ∧
    (middle .lit .praPl).citation = "irec" ∧
    (middle .lit c ≠ middle .lat c ↔ c = .praSg ∨ c = .praPl) := by
  refine ⟨rfl, rfl, ?_⟩
  cases c <;> decide

def perfectActive : Slot → Ending
  | .praSg | .uttSg => ⟨"a", "l", "ṇ"⟩
  | .praDu => plain "atus"
  | .praPl => plain "us"
  | .madSg => ⟨"tha", "l", ""⟩
  | .madDu => plain "athus"
  | .madPl => plain "a"
  | .uttDu => plain "va"
  | .uttPl => plain "ma"

/-!
### Optional substitution and the shared secondary operations

Only vid 'know' in direct contact with the ending receives the option.
Homonyms and intervening material use the ordinary branch. For brū the
change of the root belongs to the very same alternative as the new ending.
See the Kāśikā on 83 and the exposition of 84 at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.83.htm
https://sanskritvidya.com/panini/3/4/84 .

For parasmaipada loṭ and laṅ the model includes the shared operations of
3.4.99–101 on tas, thas, tha, vas and mas. Assume a regular jhi → anti by
7.1.3. Hi and ni are whole replacements, shielded from 86, with ni included
as context from 3.4.89. No Vedic alternants, augment, reduplication, grading,
further middle changes, hi deletion or final sandhi. The laṅ middle is shown
at the initial assignment stage only. See SK 2198–2203 and
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.85.htm
https://sanskritdictionary.com/panini/3-4-86
https://ashtadhyayi.github.io/sutra-details/?sutra=3.4.87 .
-/

inductive Base where
  | vidKnow | bru | ordinary (text : String)
  deriving DecidableEq, Repr

def Base.text : Base → String
  | .vidKnow => "vid"
  | .bru => "brū"
  | .ordinary s => s

def presentActive (b : Base) (c : Slot) : List (String × Ending) :=
  let main := (b.text, basic .parasmai c)
  match b with
  | .vidKnow => [main, ("vid", perfectActive c)]
  | .bru => if c ∈ slots.take 5 then [main, ("āh", perfectActive c)] else [main]
  | .ordinary _ => [main]

def changeFinalI (imperative : Bool) (e : Ending) : Ending :=
  match e.text.toList.reverse with
  | 'i' :: xs =>
    { e with text := String.mk (xs.reverse ++ (if imperative then ['u'] else [])) }
  | _ => e

def secondary (imperative : Bool) (c : Slot) : Ending :=
  let e := basic .parasmai c
  match c with
  | .praSg => changeFinalI imperative e
  | .praDu => plain "tām"
  | .praPl => changeFinalI imperative (plain "anti")
  | .madSg => if imperative then plain "hi" else changeFinalI false e
  | .madDu => plain "tam"
  | .madPl => plain "ta"
  | .uttSg => if imperative then plain "ni" else plain "am"
  | .uttDu | .uttPl => { e with text := String.mk e.text.toList.dropLast }

def refineToken (b : Base) : Token → List (String × Ending)
  | .ting l .atmane c => [(b.text, middle l c)]
  | .ting .lit .parasmai c => [(b.text, perfectActive c)]
  | .ting .lat .parasmai c => presentActive b c
  | .ting .lot .parasmai c => [(b.text, secondary true c)]
  | .ting .lang .parasmai c => [(b.text, secondary false c)]
  | _ => []

def forms (b : Base) (l : Lakara) (p : Pada) (c : Slot) : List (String × Ending) :=
  refineToken b (assign p c (.la l))

-- coverage: 3.4.82 | perfectActiveSeries | The nine obligatory liṭ parasmaipada replacements in order, including both ṇal markers
theorem perfectActiveSeries (b : Base) :
    (slots.flatMap fun c => (forms b .lit .parasmai c).map fun x => x.2.citation) =
      ["ṇal", "atus", "us", "thal", "athus", "a", "ṇal", "va", "ma"] ∧
    (slots.flatMap fun c => (forms b .lit .parasmai c).map fun x => x.2.text) =
      ["a", "atus", "us", "tha", "athus", "a", "a", "va", "ma"] :=
  ⟨rfl, rfl⟩

/-- Erasing the two markers of ṇal makes two singular slots coincide with
the unmarked a of the madhyama plural at the affix stage. -/
theorem perfectSyncretism (c : Slot) :
    ((perfectActive c).text = "a" ↔ c = .praSg ∨ c = .madPl ∨ c = .uttSg) ∧
    ((perfectActive c).citation = "ṇal" ↔ c = .praSg ∨ c = .uttSg) := by
  cases c <;> decide

-- coverage: 3.4.83 | knowOption | Each present parasmaipada slot for adjacent vid 'know' has two distinct endings while a homonym lacks the option
theorem knowOption (c : Slot) :
    forms .vidKnow .lat .parasmai c =
      [("vid", basic .parasmai c), ("vid", perfectActive c)] ∧
    (basic .parasmai c).text ≠ (perfectActive c).text ∧
    forms (.ordinary "vid") .lat .parasmai c = [("vid", basic .parasmai c)] := by
  refine ⟨rfl, ?_, rfl⟩
  cases c <;> decide

-- coverage: 3.4.84 | speakOption | Exactly the first five present parasmaipada slots have an alternative that changes both brū and the affix
theorem speakOption (c : Slot) :
    let main := ("brū", basic .parasmai c)
    forms .bru .lat .parasmai c =
      (if c = .praSg ∨ c = .praDu ∨ c = .praPl ∨ c = .madSg ∨ c = .madDu
       then [main, ("āh", perfectActive c)] else [main]) ∧
    ("āh", basic .parasmai c) ∉ forms .bru .lat .parasmai c ∧
    ("brū", perfectActive c) ∉ forms .bru .lat .parasmai c := by
  cases c <;> decide

theorem noMiddleOption (b : Base) (c : Slot) :
    forms b .lat .atmane c = [(b.text, middle .lat c)] := rfl

-- coverage: 3.4.85 | sharedSecondary | In regular parasmaipada exactly the tas, thas, tha, vas and mas slots share the same intermediate loṭ and laṅ endings
theorem sharedSecondary (c : Slot) :
    (secondary true c = secondary false c ↔
      c = .praDu ∨ c = .madDu ∨ c = .madPl ∨ c = .uttDu ∨ c = .uttPl) ∧
    ([Slot.praDu, .madDu, .madPl, .uttDu, .uttPl].map fun s => (secondary true s).text) =
      ["tām", "tam", "ta", "va", "ma"] := by
  refine ⟨?_, rfl⟩
  cases c <;> decide

-- coverage: 3.4.86 | imperativeU | The two regular i endings ti and anti give tu and antu while hi and ni retain their i
theorem imperativeU :
    ([Slot.praSg, .praPl, .madSg, .uttSg].map fun c => (secondary true c).text) =
      ["tu", "antu", "hi", "ni"] ∧
    ([Slot.praSg, .praPl].map fun c => (secondary false c).text) = ["t", "ant"] :=
  ⟨rfl, rfl⟩

-- coverage: 3.4.87 | imperativeHi | Loṭ parasmaipada second singular replaces pit sip by apit hi and blocks the regular final i change
theorem imperativeHi (b : Base) :
    let original := basic .parasmai .madSg
    original.pit = true ∧ forms b .lot .parasmai .madSg = [(b.text, plain "hi")] ∧
      (secondary true .madSg).pit = false ∧
      (changeFinalI true original).text ≠ (secondary true .madSg).text :=
  ⟨rfl, rfl, rfl, by decide⟩

end Panini.Batch.B061
