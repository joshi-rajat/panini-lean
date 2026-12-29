import Std

/-!
# Repeated expressions and postpositive forms, 8.1.7–26

The Kāśikā and Nyāsa are cited by sūtra number below. Text numbering follows
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Inputs are analyses of one site. We assume tokenization, intended meaning,
lexical class, inflection and syntactic relations. Spelling is IAST before
external sandhi. No account of pluti or later accent exceptions is intended.
An unchanged output is relative to these rules alone.
-/

namespace Panini.Batch.B182

inductive Case where
  | nom | acc | instr | dat | abl | gen | loc
  deriving DecidableEq, Repr

/-- Padas within the same sentence, nearest first. A non-nominal also counts. -/
inductive Prior where
  | nominal (c : Case)
  | other
  deriving DecidableEq, Repr

/-!
## Two separate copies before sandhi

Kāśikā on 8.1.7 distinguishes intended nearness in time or space from
mere vertical order. The attitudes of 8.1.8 belong to the speaker.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.7.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.8.htm
-/

inductive Use where
  | nearInTime | nearInSpace | vertical
  | jealousy | honour | anger | blame | threat | neutral
  deriving DecidableEq, Repr

inductive FreeRole where
  | particle | address | other
  deriving DecidableEq, Repr

def freeCopies (left : List Prior) (role : FreeRole) (x : String) (u : Use) :
    List String :=
  let twice := match role with
    | .particle => ["upari", "adhi", "adhas"].contains x &&
        [Use.nearInTime, .nearInSpace].contains u
    | .address => left.isEmpty &&
        [Use.jealousy, .honour, .anger, .blame, .threat].contains u
    | .other => false
  if twice then [x, x] else [x]

-- coverage: 8.1.7 | proximity_iff | Unsandhied particle tokens in the intended spatial and temporal readings.
theorem proximity_iff (left : List Prior) (x : String) (u : Use) :
    freeCopies left .particle x u = [x, x] ↔
    (x = "upari" ∨ x = "adhi" ∨ x = "adhas") ∧
    (u = .nearInTime ∨ u = .nearInSpace) := by
  cases u <;> simp [freeCopies]
  all_goals
    by_cases a : x = "upari" <;> by_cases b : x = "adhi" <;> simp [a, b]

-- coverage: 8.1.8 | openingAddress_iff | Two copies of a sentence-initial vocative for five speaker attitudes before pluti.
theorem openingAddress_iff (left : List Prior) (x : String) (u : Use) :
    freeCopies left .address x u = [x, x] ↔
    left = [] ∧ (u = .jealousy ∨ u = .honour ∨ u = .anger ∨ u = .blame ∨ u = .threat) := by
  cases u <;> simp [freeCopies]

example : freeCopies [] .particle "upari" .vertical = ["upari"] ∧
    freeCopies [.other] .address "māṇavaka" .honour = ["māṇavaka"] ∧
    freeCopies [] .other "devadattaḥ" .anger = ["devadattaḥ"] := by decide

/-!
## A word with an optional record of pitch

One pitch slot per vowel, including one per ai or au. The spelling
convention assumes that adjacent ai and au always denote diphthongs.
An absent record leaves pitch unspecified.
-/

inductive Pitch where
  | low | high | falling
  deriving DecidableEq, Repr

structure Word where
  text : String
  pitch : Option (List Pitch)
  deriving DecidableEq, Repr

def slots : List Char → Nat
  | [] => 0
  | 'a' :: 'i' :: cs | 'a' :: 'u' :: cs => (slots cs).succ
  | c :: cs =>
    if "aāiīuūṛṝḷḹeo".toList.contains c then (slots cs).succ else slots cs

def plain (x : String) : Word := ⟨x, none⟩

def unaccented (x : String) : Word :=
  ⟨x, some (List.replicate (slots x.toList) .low)⟩

def finalHigh (x : String) : Word :=
  ⟨x, some (match slots x.toList with
    | 0 => []
    | n + 1 => List.replicate n .low ++ [.high])⟩

/-!
## Repetition with compound-like treatment

8.1.9–10 transfer loss of an internal case ending and the masculine form
of the first member in the cited feminine examples. We do not assign
all the properties of genuine bahuvrīhis. 8.1.11 adds final high pitch
for the following repetitions. Here the base and the full word are
supplied, e.g. paṭu and paṭvī. We implement only the cited eka + e
vowel junction, otherwise assuming simple concatenation.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.9.htm
https://sanskritvidya.com/panini/8/1/10
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.11.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.12.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.13.htm

For 8.1.12 we handle the reduplication route for resemblance to a quality,
leaving the alternative jātiyar derivation outside this model. For 8.1.13
the list records both outcomes. Only the eka branch of distributive
repetition is in scope here.
-/

structure Nominal where
  base : String
  full : String
  quality : Bool
  deriving DecidableEq, Repr

inductive Reading where
  | distributive | speakerDistress | referentDistress | resemblance | effortless | ordinary
  deriving DecidableEq, Repr

def joined (w : Nominal) : String :=
  match w.base, w.full.toList with
  | "eka", 'e' :: cs => "ekai" ++ String.mk cs
  | _, _ => w.base ++ w.full

def nominalForms (w : Nominal) (r : Reading) : List Word :=
  let single := plain w.full
  match r with
  | .distributive => if w.base = "eka" then [plain (joined w)] else [single]
  | .speakerDistress => [plain (joined w)]
  | .resemblance => if w.quality then [finalHigh (joined w)] else [single]
  | .effortless =>
    if w.base = "priya" ∨ w.base = "sukha" then [finalHigh (joined w), single] else [single]
  | .referentDistress | .ordinary => [single]

-- coverage: 8.1.9 | repeatedEka | Distributive eka removes the first ending and combines vowels in two inflections.
theorem repeatedEka :
    nominalForms ⟨"eka", "ekam", false⟩ .distributive = [plain "ekaikam"] ∧
    nominalForms ⟨"eka", "ekayā", false⟩ .distributive = [plain "ekaikayā"] ∧
    nominalForms ⟨"eka", "ekayā", false⟩ .ordinary = [plain "ekayā"] := by decide

-- coverage: 8.1.10 | distressContrast | A distressed speaker uses a bare first member in gata examples of two genders.
theorem distressContrast :
    nominalForms ⟨"gata", "gatā", false⟩ .speakerDistress = [plain "gatagatā"] ∧
    nominalForms ⟨"gata", "gataḥ", false⟩ .speakerDistress = [plain "gatagataḥ"] ∧
    nominalForms ⟨"gata", "gatā", false⟩ .referentDistress = [plain "gatā"] := by decide

-- coverage: 8.1.11 | finalAccent | In the resemblance branch the bare first member joins the inflected second with final high pitch.
theorem finalAccent (w : Nominal) (q : w.quality = true) (n : Nat)
    (h : slots (joined w).toList = n + 1) :
    nominalForms w .resemblance =
      [⟨joined w, some (List.replicate n .low ++ [.high])⟩] := by
  simp only [nominalForms, q, if_true, finalHigh, h]

example : nominalForms ⟨"paṭu", "paṭvī", true⟩ .resemblance =
    [⟨"paṭupaṭvī", some [.low, .low, .low, .high]⟩] := by decide

-- coverage: 8.1.12 | resemblingQuality | Only inherent quality words take the reduplicative route for resemblance.
theorem resemblingQuality (w : Nominal) :
    nominalForms w .resemblance = [finalHigh (joined w)] ↔ w.quality = true := by
  cases h : w.quality <;> simp [nominalForms, h, plain, finalHigh]

example : nominalForms ⟨"agni", "agniḥ", false⟩ .resemblance = [plain "agniḥ"] ∧
    nominalForms ⟨"paṭu", "paṭuḥ", true⟩ .ordinary = [plain "paṭuḥ"] := by decide

-- coverage: 8.1.13 | effortlessOptions | Optional priya and sukha repetition for effortless action with instrumental examples.
theorem effortlessOptions :
    nominalForms ⟨"priya", "priyeṇa", true⟩ .effortless =
      [finalHigh "priyapriyeṇa", plain "priyeṇa"] ∧
    nominalForms ⟨"sukha", "sukhena", true⟩ .effortless =
      [finalHigh "sukhasukhena", plain "sukhena"] ∧
    nominalForms ⟨"priya", "priyaḥ", true⟩ .ordinary = [plain "priyaḥ"] ∧
    nominalForms ⟨"paṭu", "paṭunā", true⟩ .effortless = [plain "paṭunā"] := by decide

/-!
The two nipātana rules have special second members. We model just their
cited neuter forms. For dvi we spell the first member's nasal before d
as n. The five environments follow the Kāśikā, excluding its proposed
yogavibhāga for other uses. No negative claim about other lexical senses.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.14.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.15.htm
-/

inductive Idiom where
  | ownNature | ownPossession | secret | limit | separation | ritualVessels | manifestation
  | other
  deriving DecidableEq, Repr

def specialPair (x : String) (u : Idiom) : Option Word :=
  let neuter := x.dropRight 1 ++ "am"
  match u with
  | .ownNature | .ownPossession =>
    if x = "yathā" then some (finalHigh (x ++ neuter)) else none
  | .secret | .limit | .separation | .ritualVessels | .manifestation =>
    if x = "dvi" then some (finalHigh (x.dropRight 1 ++ "an" ++ neuter)) else none
  | .other => none

-- coverage: 8.1.14 | ownForm_iff | Two yathāsva readings yield the shortened neuter second member.
theorem ownForm_iff (u : Idiom) :
    specialPair "yathā" u = some (finalHigh "yathāyatham") ↔
    u = .ownNature ∨ u = .ownPossession := by
  cases u <;> decide

-- coverage: 8.1.15 | pairForm_iff | Irregular neuter dvandvam in the five specified environments only within this fragment.
theorem pairForm_iff (u : Idiom) :
    specialPair "dvi" u = some (finalHigh "dvandvam") ↔
    u = .secret ∨ u = .limit ∨ u = .separation ∨ u = .ritualVessels ∨ u = .manifestation := by
  cases u <;> decide

/-!
## Word scope, loss of accent, and personal pronouns

Kāśikā on 8.1.16–19 supplies the common scope. The left context stops
at the sentence boundary, even in prose. Foot-initial position refers
to a metrical pāda. A fragment includes a pronoun inside a compound
with its ending lost, as against an overtly inflected word at 8.1.20.
The model covers simple addresses without the later vocative exceptions.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.16.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.17.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.19.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.20.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.22.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.23.htm
-/

inductive Span where
  | whole | fragment
  deriving DecidableEq, Repr

inductive Pronoun where
  | yusmad | asmad
  deriving DecidableEq, Repr

inductive Number where
  | sg | du | pl
  deriving DecidableEq, Repr

inductive Role where
  | vocative
  | personal (p : Pronoun) (n : Number) (c : Case)
  | other
  deriving DecidableEq, Repr

inductive Relation where
  | direct | mediated
  deriving DecidableEq, Repr

inductive Seeing where
  | visual | cognitive
  deriving DecidableEq, Repr

inductive Link where
  | particle (x : String) (r : Relation)
  | perception (sense : Seeing) (r : Relation)
  deriving DecidableEq, Repr

structure Context where
  left : List Prior
  footStart : Bool
  links : List Link
  deriving DecidableEq, Repr

/-!
Kāśikā 8.1.24 requires direct association. 8.1.25 also admits mediated
association with a verb of seeing used cognitively. For 8.1.26 we follow
the first set of examples, leaving aside further proposals about anvādeśa.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.24.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.25.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.26.htm
-/

def blocks : Link → Bool
  | .particle x .direct => ["ca", "vā", "ha", "aha", "eva"].contains x
  | .perception .cognitive _ => true
  | _ => false

def allowsFull : List Prior → Bool
  | p :: _ :: _ => p == .nominal .nom
  | _ => false

/-- Called only for genitive, dative and accusative. Spellings precede sandhi. -/
def weakForm (p : Pronoun) (n : Number) (c : Case) : String :=
  match n, p with
  | .du, .yusmad => "vām"
  | .du, .asmad => "nau"
  | .pl, .yusmad => "vas"
  | .pl, .asmad => "nas"
  | .sg, .yusmad => if c = .acc then "tvā" else "te"
  | .sg, .asmad => if c = .acc then "mā" else "me"

/-- Return the string to deaccent and whether to keep the input as an alternative. -/
def request (ctx : Context) (span : Span) (role : Role) (w : Word) :
    Option (String × Bool) :=
  if span = .fragment ∨ ctx.left = [] ∨ ctx.footStart then none else
    match role with
    | .other => none
    | .vocative => some (w.text, false)
    | .personal p n c =>
      if (c = .gen ∨ c = .dat ∨ c = .acc) ∧ ctx.links.any blocks = false
      then some (weakForm p n c, allowsFull ctx.left)
      else none

def realize (ctx : Context) (span : Span) (role : Role) (w : Word) : List Word :=
  match request ctx span role w with
  | none => [w]
  | some (x, false) => [unaccented x]
  | some (x, true) => [unaccented x, w]

-- coverage: 8.1.16 | fragmentUnchanged | Only whole padas can undergo the modeled vocative and pronoun operations.
theorem fragmentUnchanged (ctx : Context) (role : Role) (w : Word) :
    realize ctx .fragment role w = [w] := by
  simp [realize, request]

-- coverage: 8.1.17 | initialUnchanged | No preceding word in this sentence precludes either operation.
theorem initialUnchanged (footStart : Bool) (links : List Link) (role : Role) (w : Word) :
    realize ⟨[], footStart, links⟩ .whole role w = [w] := by
  simp [realize, request]

theorem footInitialUnchanged (left : List Prior) (links : List Link) (role : Role) (w : Word) :
    realize ⟨left, true, links⟩ .whole role w = [w] := by
  simp [realize, request]

-- coverage: 8.1.18 | accentScope | Every changed word in this fragment has low pitch on every vowel and is outside foot-initial position.
theorem accentScope (ctx : Context) (span : Span) (role : Role) (w out : Word)
    (occurs : out ∈ realize ctx span role w) (changed : out ≠ w) :
    ctx.footStart = false ∧ out = unaccented out.text := by
  constructor
  · cases h : ctx.footStart with
    | false => rfl
    | true => simp [realize, request, h, changed] at occurs
  · unfold realize at occurs
    cases h : request ctx span role w with
    | none => simp [h, changed] at occurs
    | some pair =>
      obtain ⟨x, opt⟩ := pair
      cases opt <;> simp [h, changed] at occurs <;> subst out <;> rfl

-- coverage: 8.1.19 | addressAfterWord | A non-foot-initial simple vocative after a pada loses accent without changing its spelling.
theorem addressAfterWord (prev : Prior) (rest : List Prior) (links : List Link) (w : Word) :
    realize ⟨prev :: rest, false, links⟩ .whole .vocative w =
      [⟨w.text, some (List.replicate (slots w.text.toList) .low)⟩] := by
  rfl

example : realize ⟨[.other], false, []⟩ .whole .vocative
    ⟨"devadatta", some [.high, .low, .low, .low]⟩ =
    [⟨"devadatta", some [.low, .low, .low, .low]⟩] := by decide

def afterOne (prev : Prior) : Context := ⟨[prev], false, []⟩

-- coverage: 8.1.20 | dualForms | Whole dual personal pronouns after one word in three eligible cases with no blockers.
theorem dualForms (prev : Prior) (c : Case) (h : c = .gen ∨ c = .dat ∨ c = .acc)
    (you us : Word) :
    realize (afterOne prev) .whole (.personal .yusmad .du c) you = [unaccented "vām"] ∧
    realize (afterOne prev) .whole (.personal .asmad .du c) us = [unaccented "nau"] := by
  rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

-- coverage: 8.1.21 | pluralForms | Plural vas and nas in the same three cases before external sandhi.
theorem pluralForms (prev : Prior) (c : Case) (h : c = .gen ∨ c = .dat ∨ c = .acc)
    (you us : Word) :
    realize (afterOne prev) .whole (.personal .yusmad .pl c) you = [unaccented "vas"] ∧
    realize (afterOne prev) .whole (.personal .asmad .pl c) us = [unaccented "nas"] := by
  rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

-- coverage: 8.1.22 | singularObliques | Singular genitive and dative yield te and me outside exceptional contexts.
theorem singularObliques (prev : Prior) (c : Case) (h : c = .gen ∨ c = .dat)
    (you us : Word) :
    realize (afterOne prev) .whole (.personal .yusmad .sg c) you = [unaccented "te"] ∧
    realize (afterOne prev) .whole (.personal .asmad .sg c) us = [unaccented "me"] := by
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

-- coverage: 8.1.23 | singularAccusatives | Accusative singular selects tvā and mā in the one-predecessor context.
theorem singularAccusatives (prev : Prior) (you us : Word) :
    realize (afterOne prev) .whole (.personal .yusmad .sg .acc) you = [unaccented "tvā"] ∧
    realize (afterOne prev) .whole (.personal .asmad .sg .acc) us = [unaccented "mā"] := by
  exact ⟨rfl, rfl⟩

theorem excludedCases (ctx : Context) (p : Pronoun) (n : Number) (c : Case)
    (h : c = .nom ∨ c = .instr ∨ c = .abl ∨ c = .loc) (w : Word) :
    realize ctx .whole (.personal p n c) w = [w] := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [realize, request]

/-- Homophonous forms distinguish inflectional case from the spelling alone. -/
example : realize (afterOne .other) .whole (.personal .yusmad .du .instr) (plain "yuvābhyām") =
    [plain "yuvābhyām"] ∧
    realize (afterOne .other) .whole (.personal .yusmad .du .dat) (plain "yuvābhyām") =
    [unaccented "vām"] := by decide

theorem blockedByLink (ctx : Context) (p : Pronoun) (n : Number) (c : Case)
    (w : Word) {link : Link} (mem : link ∈ ctx.links) (block : blocks link = true) :
    realize ctx .whole (.personal p n c) w = [w] := by
  have h : ctx.links.any blocks = true := List.any_eq_true.mpr ⟨link, mem, block⟩
  simp [realize, request, h]

-- coverage: 8.1.24 | directParticle | Direct attachment of any of five particles blocks all eight weak forms.
theorem directParticle (ctx : Context) (p : Pronoun) (n : Number) (c : Case) (w : Word)
    (x : String) (mem : Link.particle x .direct ∈ ctx.links)
    (h : x = "ca" ∨ x = "vā" ∨ x = "ha" ∨ x = "aha" ∨ x = "eva") :
    realize ctx .whole (.personal p n c) w = [w] := by
  apply blockedByLink ctx p n c w mem
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

example : realize ⟨[.other, .nominal .nom], false, [.particle "ca" .mediated]⟩
    .whole (.personal .yusmad .sg .gen) (plain "tava") = [unaccented "te"] := by decide

-- coverage: 8.1.25 | cognitiveSeeing | Cognitive seeing blocks shortening through a direct or mediated relation.
theorem cognitiveSeeing (ctx : Context) (p : Pronoun) (n : Number) (c : Case) (w : Word)
    (r : Relation) (mem : Link.perception .cognitive r ∈ ctx.links) :
    realize ctx .whole (.personal p n c) w = [w] := by
  exact blockedByLink ctx p n c w mem rfl

example : realize ⟨[.nominal .nom], false, [.perception .visual .direct]⟩
    .whole (.personal .asmad .sg .acc) (plain "mām") = [unaccented "mā"] := by decide

-- coverage: 8.1.26 | afterPrecededNominative | Without blockers both weak and full forms occur after a nominative itself preceded by a word.
theorem afterPrecededNominative (prev : Prior) (rest : List Prior)
    (p : Pronoun) (n : Number) (c : Case) (h : c = .gen ∨ c = .dat ∨ c = .acc) (w : Word) :
    realize ⟨.nominal .nom :: prev :: rest, false, []⟩ .whole (.personal p n c) w =
      [unaccented (weakForm p n c), w] := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- Reverse order of the two preceding words and the optionality is lost. -/
example :
    realize ⟨[.nominal .nom, .nominal .loc], false, []⟩ .whole (.personal .asmad .sg .gen)
      (plain "mama") = [unaccented "me", plain "mama"] ∧
    realize ⟨[.nominal .loc, .nominal .nom], false, []⟩ .whole (.personal .asmad .sg .gen)
      (plain "mama") = [unaccented "me"] ∧
    realize ⟨[.nominal .nom, .nominal .loc], false, [.particle "eva" .direct]⟩
      .whole (.personal .asmad .sg .gen) (plain "mama") = [plain "mama"] := by decide

end Panini.Batch.B182
