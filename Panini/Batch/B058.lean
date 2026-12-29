import Std

/-!
# Aṣṭādhyāyī 3.4.8–27. Vedic formations and gerund selection

The sūtra text and inheritance are from ashtadhyayi-com/data at
1ad4bfdf66bf73763e4be689d37382e46288bfe4, entries 34008–34027.
Interpretation and example contrasts follow the Kāśikāvṛtti and Nyāsa
in the Sanskrit Documents edition, on the corresponding numbered pages.

* [3.4.8](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.8.htm)
* [3.4.9](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.9.htm)
* [3.4.10](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.10.htm)
* [3.4.11](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.11.htm)
* [3.4.12](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.12.htm)
* [3.4.13](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.13.htm)
* [3.4.14](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.14.htm)
* [3.4.15](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.15.htm)
* [3.4.16](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.16.htm)
* [3.4.17](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.17.htm)
* [3.4.18](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.18.htm)
* [3.4.19](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.19.htm)
* [3.4.20](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.20.htm)
* [3.4.21](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.21.htm)
* [3.4.22](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.22.htm)
* [3.4.23](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.23.htm)
* [3.4.24](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.24.htm)
* [3.4.25](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.25.htm)
* [3.4.26](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.26.htm)
* [3.4.27](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.27.htm)

Inputs give lexical identities and semantic analyses. Each operation computes
a local contribution in an isolated construction. Absence of a result only
rules out this route. The operations do not predict attestation or resolve
competition with all other rules. Accent, general stem changes, general it
deletion and subsequent substitutions such as lyap are outside the model.
-/

namespace Panini.Batch.B058

inductive Register where
  | vedic | ordinary
  deriving DecidableEq

inductive Modality where
  | conditionalBargain | fearedConsequence | otherLin
  deriving DecidableEq

/-- The Kāśikā takes the two special liṅ senses to require leṭ.
The comparison case is the optional Vedic leṭ of 3.4.7. -/
def vedicMoods : Register → Modality → List String
  | .ordinary, _ => []
  | .vedic, .otherLin => ["लिङ्", "लेट्"]
  | .vedic, _ => ["लेट्"]

-- coverage: 3.4.8 | forcedLet | Vedic leṭ alone for a bargain or feared consequence among three liṅ senses
theorem forcedLet (r : Register) (m : Modality) :
    vedicMoods r m = ["लेट्"] ↔
      r = .vedic ∧ (m = .conditionalBargain ∨ m = .fearedConsequence) := by
  cases r <;> cases m <;> decide

/-! ### 3.4.9–17

General inventories and extra context-specific licenses are kept separate.
An inventory is a pool of possible affixes before matching a particular
stem. Homophonous affixes retain their indicatory letters. The six
nipātanas have their own operation on an analyzed preverb and root.
-/

inductive Reading where
  | tum | krtya
  deriving DecidableEq

def generalPool : Register → Reading → List String
  | .ordinary, _ => []
  | .vedic, .tum =>
    ["से", "सेन्", "असे", "असेन्", "क्से", "कसेन्", "अध्यै", "अध्यैन्",
     "कध्यै", "कध्यैन्", "शध्यै", "शध्यैन्", "तवै", "तवेङ्", "तवेन्"]
  | .vedic, .krtya => ["तवै", "केन्", "केन्य", "त्वन्"]

theorem tumInventory (r : Register) :
    (generalPool r .tum).Nodup ∧
    ((generalPool r .tum).length = 15 ↔ r = .vedic) ∧
    (r = .ordinary → generalPool r .tum = []) := by
  cases r <;> decide

theorem sharedTavai (r : Register) :
    (generalPool r .krtya).filter (fun s => (generalPool r .tum).contains s) =
      (if r = .vedic then ["तवै"] else []) ∧
    (generalPool r .krtya).length = (if r = .vedic then 4 else 0) := by
  cases r <;> decide

/-- A small realization test on the Kāśikā examples for taven, taveṅ and
tvan. The stem alternants are lexical inputs. In these three suffixes the
final n or ṅ with virāma occupies precisely the last two code points. -/
def tAlternant : String → String → Option String
  | "गम्", "तवेन्" => some "गन्"
  | "कृ", "तवेन्" | "कृ", "त्वन्" => some "कर्"
  | "हृ", "तवेन्" => some "हर्"
  | "सू", "तवेङ्" => some "सू"
  | _, _ => none

def tForms (r : Register) (u : Reading) (x : String) : List String :=
  (generalPool r u).filterMap fun s =>
    (tAlternant x s).map fun base => base ++ s.dropRight 2

-- coverage: 3.4.9 | taveForms | Vedic tum pool of fifteen distinct affixes, realizing taven and taveṅ on four supplied stem alternants
theorem taveForms (r : Register) :
    (generalPool r .tum).Nodup ∧
    ((generalPool r .tum).length = 15 ↔ r = .vedic) ∧
    (["गम्", "कृ", "हृ", "सू"].flatMap (tForms r .tum) =
      if r = .vedic then ["गन्तवे", "कर्तवे", "हर्तवे", "सूतवे"] else []) := by
  refine ⟨(tumInventory r).1, (tumInventory r).2.1, ?_⟩
  cases r <;> decide

-- coverage: 3.4.14 | krtyaContrast | Shared tavai and different kṛ stem outputs of the Vedic kṛtya and tum pools
theorem krtyaContrast (r : Register) :
    (generalPool r .krtya).filter (fun s => (generalPool r .tum).contains s) =
      (if r = .vedic then ["तवै"] else []) ∧
    tForms r .krtya "कृ" = (if r = .vedic then ["कर्त्व"] else []) ∧
    tForms r .tum "कृ" = (if r = .vedic then ["कर्तवे"] else []) := by
  refine ⟨(sharedTavai r).1, ?_⟩
  cases r <;> decide

/-- The empty preverb means a bare root. Negative a- is entered as nañ. -/
def fixedWord : Register → Reading → String → String → Option String
  | .vedic, .tum, "प्र", "या" => some "प्रयै"
  | .vedic, .tum, "", "रुह्" => some "रोहिष्यै"
  | .vedic, .tum, "नञ्", "व्यथ्" => some "अव्यथिष्यै"
  | .vedic, .tum, "", "दृश्" => some "दृशे"
  | .vedic, .tum, "वि", "ख्या" => some "विख्ये"
  | .vedic, .krtya, "अव", "चक्ष्" => some "अवचक्षे"
  | _, _, _, _ => none

-- coverage: 3.4.10 | prescribedInfinitives | Three fixed forms subject to Vedic register, tum reading and exact preverb
theorem prescribedInfinitives (r : Register) (u : Reading) :
    (fixedWord r u "प्र" "या" = some "प्रयै" ↔ r = .vedic ∧ u = .tum) ∧
    (fixedWord r u "" "रुह्" = some "रोहिष्यै" ↔ r = .vedic ∧ u = .tum) ∧
    (fixedWord r u "नञ्" "व्यथ्" = some "अव्यथिष्यै" ↔ r = .vedic ∧ u = .tum) ∧
    fixedWord r u "" "या" = none ∧ fixedWord r u "" "व्यथ्" = none := by
  cases r <;> cases u <;> decide

-- coverage: 3.4.11 | sightForms | Bare dṛś and vi-khyā in Vedic tum use with contrasting preverbs
theorem sightForms (r : Register) (u : Reading) :
    (fixedWord r u "" "दृश्" = some "दृशे" ↔ r = .vedic ∧ u = .tum) ∧
    (fixedWord r u "वि" "ख्या" = some "विख्ये" ↔ r = .vedic ∧ u = .tum) ∧
    fixedWord r u "वि" "दृश्" = none ∧ fixedWord r u "" "ख्या" = none := by
  cases r <;> cases u <;> decide

-- coverage: 3.4.15 | avacakse | Vedic kṛtya ava-cakṣ contrasted with the bare root and tum use
theorem avacakse (r : Register) (u : Reading) :
    (fixedWord r u "अव" "चक्ष्" = some "अवचक्षे" ↔ r = .vedic ∧ u = .krtya) ∧
    fixedWord r u "" "चक्ष्" = none := by
  cases r <;> cases u <;> decide

inductive Governor where
  | sak | isvara | other
  deriving DecidableEq

def governedPool : Register → Reading → Governor → List String
  | .vedic, .tum, .sak => ["णमुल्", "कमुल्"]
  | .vedic, .tum, .isvara => ["तोसुन्", "कसुन्"]
  | _, _, _ => []

-- coverage: 3.4.12 | sakPair | Vedic tum construction with śak selects ṇamul and kamul as candidates
theorem sakPair (r : Register) (u : Reading) (g : Governor) :
    governedPool r u g = ["णमुल्", "कमुल्"] ↔
    r = .vedic ∧ u = .tum ∧ g = .sak := by
  cases r <;> cases u <;> cases g <;> decide

-- coverage: 3.4.13 | isvaraPair | Vedic tum construction with īśvara selects tosun and kasun as candidates
theorem isvaraPair (r : Register) (u : Reading) (g : Governor) :
    governedPool r u g = ["तोसुन्", "कसुन्"] ↔
    r = .vedic ∧ u = .tum ∧ g = .isvara := by
  cases r <;> cases u <;> cases g <;> decide

/-- One action is timed by reference to a second. Preverbs on the root
are disregarded. Kāśikā retains tumarthe in 3.4.16–17. -/
inductive Timing where
  | untilEvent | beforeEvent | unmarked
  deriving DecidableEq

def tosunRoots := ["स्था", "इ", "कृ", "वद्", "चर्", "हु", "तम्", "जन्"]
def kasunRoots := ["सृप्", "तृद्"]

def boundaryAffix (r : Register) (u : Reading) (t : Timing) (x : String) : Option String :=
  if r = .vedic ∧ u = .tum ∧ t ≠ .unmarked then
    if x ∈ tosunRoots then some "तोसुन्"
    else if x ∈ kasunRoots then some "कसुन्"
    else none
  else none

-- coverage: 3.4.16 | tosunBoundary | Eight roots under Vedic event timing in the tum sense
theorem tosunBoundary (r : Register) (u : Reading) (t : Timing) (x : String) :
    boundaryAffix r u t x = some "तोसुन्" ↔
    (r = .vedic ∧ u = .tum ∧ t ≠ .unmarked) ∧ x ∈ tosunRoots := by
  unfold boundaryAffix
  split <;> rename_i h <;> simp [h]

theorem rootPoolsDisjoint {x : String} (hx : x ∈ kasunRoots) : x ∉ tosunRoots := by
  simp [kasunRoots] at hx
  rcases hx with rfl | rfl <;> decide

-- coverage: 3.4.17 | kasunBoundary | Sṛp and tṛd retain the event restriction and select kasun despite the earlier tosun test
theorem kasunBoundary (r : Register) (u : Reading) (t : Timing) (x : String) :
    boundaryAffix r u t x = some "कसुन्" ↔
    (r = .vedic ∧ u = .tum ∧ t ≠ .unmarked) ∧ x ∈ kasunRoots := by
  unfold boundaryAffix
  by_cases hx : x ∈ kasunRoots
  · simp [hx, rootPoolsDisjoint hx]
  · by_cases h : x ∈ tosunRoots <;> simp [hx, h]

/-! ### 3.4.18–20

These are distinct ways of licensing ktvā before introducing the general
same-agent temporal construction. The local test follows the eastern view
in 18 and the northern view in 19. It does not exclude other formulations.
Distances in 20 are coordinates along the same directed route.
-/

inductive Suffix where
  | ktva | namul | khamun
  deriving DecidableEq

inductive Construction where
  | particle (word : String) (prohibitive : Bool)
  | transaction (lexicalRoot : String) (exchange : Bool)
  | beforeReaching (location landmark : Nat)
  | afterPassing (location landmark : Nat)

def exceptional : Construction → Option Suffix
  | .particle w p =>
    if p = true ∧ (w = "अलम्" ∨ w = "खलु") then some .ktva else none
  | .transaction x e => if x = "मेङ्" ∧ e = true then some .ktva else none
  | .beforeReaching a b => if a < b then some .ktva else none
  | .afterPassing a b => if b < a then some .ktva else none

-- coverage: 3.4.18 | prohibitiveParticles | Eastern ktvā license for prohibitive alam or khalu only
theorem prohibitiveParticles (w : String) (p : Bool) :
    exceptional (.particle w p) = some .ktva ↔
    p = true ∧ (w = "अलम्" ∨ w = "खलु") := by
  simp [exceptional]
  simp [← Decidable.or_iff_not_imp_left]

/-- Nyāsa identifies the root as meṅ with ā substitution. Its homonym
māṅ 'measure' is screened out even if the exchange flag is supplied. -/
-- coverage: 3.4.19 | exchangeRoot | Northern exchange use of lexical meṅ independent of prior time and excluding māṅ of measurement
theorem exchangeRoot (x : String) (e : Bool) :
    (exceptional (.transaction x e) = some .ktva ↔ x = "मेङ्" ∧ e = true) ∧
    exceptional (.transaction "माङ्" e) = none := by
  simp [exceptional]

-- coverage: 3.4.20 | landmarkDuality | A nearer location before reaching a landmark and a farther one after passing it
theorem landmarkDuality (a b : Nat) :
    exceptional (.beforeReaching a b) = exceptional (.afterPassing b a) ∧
    (exceptional (.beforeReaching a b) = some .ktva ↔ a < b) ∧
    exceptional (.afterPassing a a) = none := by
  simp [exceptional]

/-! ### 3.4.21–24

A closed interval represents an event or a whole run of repetitions.
The agent is an identifier. Strict precedence excludes overlaps and the
Kāśikā's special supplementary cases. The optional finite alternative in
24 is recorded explicitly. We do not enumerate ordinary finite paraphrases.
For a temporal adverb we model just the non-repetitive reading.
-/

structure Event where
  actor : Nat
  start : Nat
  finish : Nat
  ordered : start ≤ finish

def prior (a b : Event) : Prop := a.actor = b.actor ∧ a.finish < b.start

instance (a b : Event) : Decidable (prior a b) := by
  unfold prior
  infer_instance

inductive Cue where
  | plain (extraOccurrences : Nat)
  | yad (expectsContinuation : Bool) (extraOccurrences : Nat)
  | adverb (word : String)

inductive Realization where
  | single (suffix : Suffix)
  | twice (suffix : Suffix)
  | finite
  deriving DecidableEq

def byFrequency : Nat → List Realization
  | 0 => [.single .ktva]
  | _ + 1 => [.twice .namul, .twice .ktva]

def temporalWords := ["अग्रे", "प्रथम", "पूर्व"]

def sequenceForms (a b : Event) (c : Cue) : List Realization :=
  if prior a b then
    match c with
    | .plain n | .yad true n => byFrequency n
    | .yad false _ => []
    | .adverb w =>
      if w ∈ temporalWords then [.single .namul, .single .ktva, .finite]
      else byFrequency 0
  else []

-- coverage: 3.4.21 | earlierAgent | Plain nonrepeated ktvā exactly for strict precedence and identical actors on closed intervals
theorem earlierAgent (a b : Event) :
    sequenceForms a b (.plain 0) = [.single .ktva] ↔
    a.actor = b.actor ∧ a.finish < b.start := by
  simp [sequenceForms, byFrequency, prior]

/-- In a chain of three actions the first also qualifies relative to
the final action, as in the commentary's multiple gerund examples. -/
theorem chain (a b c : Event)
    (hab : sequenceForms a b (.plain 0) = [.single .ktva])
    (hbc : sequenceForms b c (.plain 0) = [.single .ktva]) :
    sequenceForms a c (.plain 0) = [.single .ktva] := by
  rw [earlierAgent] at hab hbc ⊢
  exact ⟨hab.1.trans hbc.1, Nat.lt_trans (Nat.lt_of_lt_of_le hab.2 b.ordered) hbc.2⟩

-- coverage: 3.4.22 | iteration | Any positive number of additional occurrences licenses doubled ṇamul and ktvā on the same temporal condition
theorem iteration (a b : Event) (n : Nat) :
    sequenceForms a b (.plain (n + 1)) = [.twice .namul, .twice .ktva] ↔
      a.actor = b.actor ∧ a.finish < b.start := by
  simp [sequenceForms, prior, byFrequency]

-- coverage: 3.4.23 | yadContrast | A self-contained yad clause suppresses both ordinary and repeated forms while a pending continuation preserves them
theorem yadContrast (a b : Event) (n : Nat) :
    sequenceForms a b (.yad false n) = [] ∧
    sequenceForms a b (.yad true n) = sequenceForms a b (.plain n) ∧
    (sequenceForms a b (.yad true n) ≠ [] ↔ prior a b) := by
  cases n <;> by_cases h : prior a b <;> simp [sequenceForms, h, byFrequency]

-- coverage: 3.4.24 | adverbAlternatives | Nonrepeated ṇamul and ktvā with a finite alternative for agre, prathama, pūrva under prior same-agent action
theorem adverbAlternatives (a b : Event) (w : String) :
    sequenceForms a b (.adverb w) = [.single .namul, .single .ktva, .finite] ↔
      prior a b ∧ (w = "अग्रे" ∨ w = "प्रथम" ∨ w = "पूर्व") := by
  by_cases h : prior a b <;> simp [sequenceForms, byFrequency, temporalWords, h]
  simp [← Decidable.or_iff_not_imp_left]

/-- Changing the actor or overlapping the two events blocks all three
branches, including optional forms. -/
theorem blockedSequence (a b : Event) (c : Cue)
    (h : a.actor ≠ b.actor ∨ b.start ≤ a.finish) :
    sequenceForms a b c = [] := by
  have hn : ¬prior a b := by
    intro hprior
    exact h.elim (fun h' => h' hprior.1) (fun h' => Nat.not_lt_of_ge h' hprior.2)
  simp [sequenceForms, hn]

/-! ### 3.4.25–27

For 25 and 26 we restrict attention to the same-agent prior setting
of the pinned anuvṛtti. In 25 the earlier contribution is uttering
a name in abuse. The model never infers a real change in the addressee.
The three taste words are the Kāśikā's examples, in stem form.
In 27 the manner adverb can modify the main verb or describe the
alteration of an object. Omitting kṛ preserves meaning only in the
first case. This is a small semantic test, without a time restriction.
-/

inductive Scope where
  | mainVerb
  | object (name : String)
  deriving DecidableEq

inductive Meaning where
  | modified (adverb verb : String)
  | changeThenAct (object adverb verb : String)
  deriving DecidableEq

def interpret (scope : Scope) (adv verb : String) (withKr : Bool) : Meaning :=
  match scope, withKr with
  | .object x, true => .changeThenAct x adv verb
  | _, _ => .modified adv verb

def tasteWords := ["स्वादु", "सम्पन्न", "लवण"]
def mannerWords := ["अन्यथा", "एवम्", "कथम्", "इत्थम्"]

inductive KrFrame where
  | naming (a b : Event) (objectUpapada abusive : Bool)
  | seasoning (a b : Event) (word : String)
  | manner (scope : Scope) (adv verb : String)

def krForms (root : String) (f : KrFrame) : List Suffix :=
  if root = "कृ" then
    match f with
    | .naming a b obj abuse =>
      if prior a b ∧ obj = true ∧ abuse = true then [.khamun] else []
    | .seasoning a b w =>
      if prior a b ∧ w ∈ tasteWords then [.namul, .ktva] else []
    | .manner scope adv verb =>
      if adv ∈ mannerWords ∧ interpret scope adv verb true = interpret scope adv verb false
      then [.namul] else []
  else []

-- coverage: 3.4.25 | abusiveNaming | Prior same-agent utterance with object upapada and abusive sense selects khamuñ for kṛ
theorem abusiveNaming (x : String) (a b : Event) (obj abuse : Bool) :
    krForms x (.naming a b obj abuse) = [.khamun] ↔
      x = "कृ" ∧ prior a b ∧ obj = true ∧ abuse = true := by
  by_cases hx : x = "कृ" <;> simp [krForms, hx]

-- coverage: 3.4.26 | flavoring | Three taste stems with prior same-agent kṛ license ṇamul alongside the ktvā alternative
theorem flavoring (x : String) (a b : Event) (w : String) :
    krForms x (.seasoning a b w) = [.namul, .ktva] ↔
      x = "कृ" ∧ prior a b ∧ (w = "स्वादु" ∨ w = "सम्पन्न" ∨ w = "लवण") := by
  by_cases hx : x = "कृ" <;> simp [krForms, hx, tasteWords]
  simp [← Decidable.or_iff_not_imp_left]

-- coverage: 3.4.27 | mannerOmission | For four adverbs kṛ may take ṇamul when omission preserves verb scope, excluding separately altered objects
theorem mannerOmission (x : String) (scope : Scope) (adv verb : String) :
    krForms x (.manner scope adv verb) = [.namul] ↔
      x = "कृ" ∧ (adv = "अन्यथा" ∨ adv = "एवम्" ∨ adv = "कथम्" ∨ adv = "इत्थम्") ∧
      scope = .mainVerb := by
  cases scope <;> by_cases hx : x = "कृ" <;> simp [krForms, hx, interpret, mannerWords]
  simp [← Decidable.or_iff_not_imp_left]

/-- Reading contrast in the commentary. Eating differently and turning
one's head before eating have different analyses. -/
example :
    krForms "कृ" (.manner .mainVerb "अन्यथा" "भुज्") = [.namul] ∧
    krForms "कृ" (.manner (.object "शिरस्") "अन्यथा" "भुज्") = [] ∧
    krForms "कृ" (.manner .mainVerb "तथा" "भुज्") = [] := by
  decide

example : exceptional (.particle "अलम्" false) = none ∧
    exceptional (.particle "मा" true) = none ∧
    exceptional (.particle "खलु" true) = some .ktva := by
  decide

example : boundaryAffix .vedic .tum .beforeEvent "इ" = some "तोसुन्" ∧
    boundaryAffix .vedic .tum .beforeEvent "तृद्" = some "कसुन्" ∧
    boundaryAffix .vedic .tum .unmarked "तृद्" = none ∧
    boundaryAffix .vedic .tum .untilEvent "गम्" = none := by
  decide

end Panini.Batch.B058
