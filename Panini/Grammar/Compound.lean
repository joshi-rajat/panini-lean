import Panini.Batch.B016
import Panini.Batch.B017
import Panini.Batch.B018
import Panini.Batch.B019
import Panini.Batch.B031
import Panini.Indeclinables

/-!
# From a relational particle to an avyayībhāva and its external ending

This fragment accepts analysed uses of anu, upa and su. A dependency is
the direct edge of B018. Stems are supplied in IAST with precomposed
vowels. The examples assume ordinary internal sup-luk and no aluk rule.
Joining the two supplied stems is used to inspect the final sound only.
We require that further stem formation and sandhi leave that sound
unchanged. The displayed endings are grammatical tokens before any
subsequent realization, including the realization of a retained ending.

Sources for the nominal steps include the Kāśikā on
https://avg-sanskrit.org/sutras/1-1-41.html and
https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/चतुर्थः_पादः
and its explicit contrast between upakumbha and sumadra at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.84.htm .
The B031 reading of bahulam is used for the two represented senses only.
-/

namespace Panini.Grammar.Compound

open Batch

/-! ## Internal positions and the separate outside position -/

def caseOf (row : Fin 7) : B031.Case :=
  match row.val with
  | 0 => .nom | 1 => .acc | 2 => .ins | 3 => .dat
  | 4 => .abl | 5 => .gen | _ => .loc

def numberOf : B018.Vacana → B031.Num
  | .eka => .sg | .dvi => .du | .bahu => .pl

def asSup (i : B018.Sup) : B031.NominalAffix :=
  .sup (caseOf (B018.caseAt i)) (numberOf (B018.numberAt i.val))

-- connects: Panini.Batch.B018 | Panini.Batch.B031 | slot_agrees | Translating the selected sup preserves case and number before any loss of the affix.
theorem slot_agrees (r : Fin 7) (v : B018.Vacana) :
    asSup (B018.selectSup r v) = .sup (caseOf r) (numberOf v) := by
  obtain ⟨hr, hv⟩ := B018.nominalColumns r v
  rw [asSup, hr, hv]

def interior (w : B018.Word) : Option (List String) :=
  match w.ending with
  | .sup i =>
    some (w.stem :: (B031.internal .inPratipadika (asSup i)).visible (B018.supNames.get i))
  | _ => none

/-- A general samāsa label supplies no evidence for this particular
route. Lexical grounds for avyaya are outside this analysis. -/
def byFormation (c : B018.Compound) : Bool :=
  match c.label with
  | .avyayibhava => Indeclinables.derivedAvyaya (.compound .avyayibhava)
  | .general => false

def prepare (c : B018.Compound) : Option (List String) :=
  if byFormation c then do
    let left ← interior c.first
    let right ← interior c.second
    return left ++ right
  else none

-- coverage: 1.1.41 | prepare_iff | The inherited avyayībhāva label supplies the derived designation, with no lexical override.
-- coverage: 2.4.71 | prepare_iff | Both nominal member endings undergo internal luk before the outside ending is examined.
-- connects: Panini.Batch.B018 | Panini.Indeclinables | prepare_iff | Only the avyayībhāva subtype gives a designation in this route through the ordinary binary proposals.
-- connects: Panini.Batch.B018 | Panini.Batch.B031 | prepare_iff | Successful stripping preserves both ordered stems and requires both original nominal positions.
theorem prepare_iff (c : B018.Compound) (parts : List String) :
    prepare c = some parts ↔
      c.label = .avyayibhava ∧ (∃ i, c.first.ending = .sup i) ∧
      (∃ j, c.second.ending = .sup j) ∧ parts = [c.first.stem, c.second.stem] := by
  rcases c with ⟨⟨t, s, a⟩, ⟨u, z, b⟩, rule, label⟩
  cases label <;> cases a <;> cases b <;>
    simp [prepare, byFormation, Indeclinables.derivedAvyaya, interior, asSup,
      B031.internal, B031.Action.visible, eq_comm]

inductive Sense where
  | proximity | prosperity
  deriving DecidableEq, Repr

def Sense.kind : Sense → B031.CompoundKind
  | .proximity => .proximity
  | .prosperity => .prosperity

/-- The compound branch stores the original words, the surviving stem
segments and the external action with its visible affix. A free phrase
retains the two input words without creating an external compound slot. -/
inductive Outcome where
  | joined (original : B018.Compound) (parts : List String)
      (action : B031.Action) (ending : List String)
  | phrase (noun particle : B018.Word)
  deriving DecidableEq, Repr

def expose (c : B018.Compound) (parts : List String) (outside : B018.Sup)
    (action : B031.Action) : Outcome :=
  .joined c parts action (action.visible (B018.supNames.get outside))

def finish (c : B018.Compound) (s : Sense) (outside : B018.Sup) : List Outcome :=
  match prepare c with
  | none => []
  | some parts =>
    (B031.external (.avyayibhava (String.join parts) s.kind) (asSup outside)).map
      (expose c parts outside)

/-- No member ending contributes to the final-sound test. -/
def stem (c : B018.Compound) : String := c.first.stem ++ c.second.stem

def actions (c : B018.Compound) (s : Sense) (outside : B018.Sup) : List B031.Action :=
  B031.external (.avyayibhava (stem c) s.kind) (asSup outside)

def outcomes (c : B018.Compound) (outside : B018.Sup) (xs : List B031.Action) :=
  xs.map (expose c [c.first.stem, c.second.stem] outside)

theorem finish_eq (c : B018.Compound) (s : Sense) (outside : B018.Sup)
    (hc : c.label = .avyayibhava) (h₁ : ∃ i, c.first.ending = .sup i)
    (h₂ : ∃ j, c.second.ending = .sup j) :
    finish c s outside = outcomes c outside (actions c s outside) := by
  have h := (prepare_iff c _).2 ⟨hc, h₁, h₂, rfl⟩
  rw [finish, h]
  simp [outcomes, actions, stem, String.join]

def Outcome.action? : Outcome → Option B031.Action
  | .joined _ _ a _ => some a
  | .phrase _ _ => none

theorem action_recovery (c : B018.Compound) (i : B018.Sup) (xs : List B031.Action) :
    (outcomes c i xs).filterMap Outcome.action? = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a :: (outcomes c i xs).filterMap Outcome.action? = _
    rw [ih]

-- coverage: 2.4.82 | ending_conditions | Non-a-final compounds lose the external sup, separately from the two internal deletions.
-- coverage: 2.4.83 | ending_conditions | Short-a-final members in the selected routes block external luk and allow am off the ablative.
-- coverage: 2.4.84 | ending_conditions | Both alternatives are retained for instrumental and proximity locative, with obligatory am for prosperity locative.
theorem ending_conditions (c : B018.Compound) (s : Sense) (i : B018.Sup) :
    let finalA := (stem c).toList.getLast? = some 'a'
    let k := caseOf (B018.caseAt i)
    (.luk ∈ actions c s i ↔ ¬ finalA) ∧
    (.replaceAm ∈ actions c s i ↔ finalA ∧ k ≠ .abl) ∧
    (actions c s i = [.keep, .replaceAm] ↔
      finalA ∧ (k = .ins ∨ (k = .loc ∧ s = .proximity))) ∧
    (actions c s i = [.keep] ↔ finalA ∧ k = .abl) := by
  dsimp only [actions, asSup, B031.external]
  by_cases h : (stem c).data.getLast? = some 'a'
  · cases caseOf (B018.caseAt i) <;> cases s <;> simp [h, B031.aFinalCases, Sense.kind]
  · simp [h]

/-! ## Two ordinary routes licensed by 2.1.6

Each particle has its own prior sup occurrence. The noun's case licensing
in the prior analysis is supplied here. The anu route below instead tests
the case of the noun against a relational analysis.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.6.htm
-/

structure Pair where
  graph : B018.Dependencies
  particleToken : Nat
  particleSup : B018.Sup
  noun : B018.Word
  deriving Repr

def Pair.particle (q : Pair) (p : B018.Particle) : B018.Word :=
  B018.particleWord p q.particleToken q.particleSup

def Pair.eligible (q : Pair) (p : B018.Particle) : Bool :=
  B018.linked q.graph (q.particle p) q.noun && (B018.nominalRow q.noun).isSome

def Pair.ordered (q : Pair) (p : B018.Particle) (n : Nat) : B018.Compound :=
  ⟨q.particle p, q.noun, n, .avyayibhava⟩

theorem heading (q : Pair) (p : B018.Particle) (n : Nat) (lo : 6 ≤ n) (hi : n ≤ 21) :
    B018.underHeadings q.graph (q.particle p) q.noun n =
      if q.eligible p then some (q.ordered p n) else none := by
  have hp : (B018.nominalRow (q.particle p)).isSome = true := rfl
  have h₁ : 3 < n ∧ n ≤ 72 := by omega
  have h₂ : 5 < n ∧ n < 22 := by omega
  simp [B018.underHeadings, hp, h₁, h₂, Pair.eligible, Pair.ordered]

theorem finish_ordered (q : Pair) (p : B018.Particle) (n : Nat)
    (s : Sense) (i : B018.Sup) (h : q.eligible p = true) :
    let c := q.ordered p n
    finish c s i = outcomes c i (actions c s i) := by
  exact finish_eq _ _ _ rfl ⟨q.particleSup, rfl⟩
    ((B018.nominalRowExists q.noun).mp (Bool.and_eq_true_iff.mp h).2)

def Sense.particle : Sense → B018.Particle
  | .proximity => .upa
  | .prosperity => .su

def Sense.reading : Sense → B018.Reading
  | .proximity => .proximity
  | .prosperity => .prosperity

def ordinary (q : Pair) (s : Sense) (i : B018.Sup) : List Outcome :=
  (B018.form q.graph s.particle q.particleToken q.particleSup q.noun s.reading).toList.flatMap
    (fun c => finish c s i)

-- coverage: 2.1.6 | ordinary_exact | Upa for proximity and su for prosperity require a linked subanta and preserve particle-first order through external case treatment.
-- connects: Panini.Batch.B018 | Panini.Batch.B031 | ordinary_exact | For both accepted 2.1.6 readings the ordered proposal feeds the internal and external affix operations without discarding alternatives.
theorem ordinary_exact (q : Pair) (s : Sense) (i : B018.Sup) :
    let c := q.ordered s.particle 6
    ordinary q s i =
      if q.eligible s.particle then outcomes c i (actions c s i) else [] := by
  have hp : B018.propose s.particle s.reading = some .ordinary := by cases s <;> rfl
  have h := heading q s.particle 6 (by decide) (by decide)
  rw [ordinary, B018.form, hp]
  change (B018.underHeadings q.graph (q.particle s.particle) q.noun 6).toList.flatMap
    (fun c => finish c s i) = _
  rw [h]
  split <;> rename_i e
  · simpa using finish_ordered q s.particle 6 s i e
  · rfl

/-! ## Optional anu with a nearby landmark

The Bālamanoramā on अनुर्यत्समया discusses both vanasya anu with a
contextual landmark and vanam anu when the landmark relation is itself
expressed. See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.14.htm
(numbered 2.1.15 here) and https://www.sanskritam.world/vyakaranam/sutraani/2/1/15 .
We keep those analyses separate. In the expressed reading we apply the
relational classification and accusative of 1.4.90 and 2.3.8. See
https://ashtadhyayi.github.io/suutra/2.3/2.3.8/ .
For the contextual reading we accept the genitive paraphrase only in
the absence of a verbal designation. This is an input restriction of the
exercise. The optional independent phrase is recorded as an ordered pair
of original words. Its phonological realization lies outside the model.
-/

inductive Landmark where
  | expressed | contextual | absent
  deriving DecidableEq, Repr

/-- B017 requires at most one previous verbal label. On prādi anu the
two verbal labels occur together, so the upasarga witness suffices. -/
def prior (v : Option B016.Verb) : Option B017.Verbal :=
  if (B016.classify (B016.particle .anu) v).upasarga then some .upasarga else none

def readings (m : Landmark) (v : Option B016.Verb) :=
  B017.analyses .anu (if m = .expressed then .reference .landmark else .other) (prior v)

-- coverage: 1.4.60 | verbal_contrast | For anu linked to a verb the earlier joint gati and upasarga classification supplies the fallback.
-- coverage: 1.4.90 | verbal_contrast | Explicit landmark anu overrides the verbal fallback and predicts the accusative.
-- connects: Panini.Batch.B016 | Panini.Batch.B017 | verbal_contrast | Compare the original joint designation, the fallback placement check and its suppression in the landmark analysis.
theorem verbal_contrast (v : B016.Verb) (x y : Nat) :
    B016.classify (B016.particle .anu) (some v) = ⟨.required, true⟩ ∧
    readings .expressed (some v) = [.kp (some .accusative)] ∧
    (readings .expressed (some v)).map (B017.verbalCheck .ordinary x y) = [none] ∧
    ((readings .absent (some v)).map (B017.verbalCheck .ordinary x y) = [some true] ↔
      y = x + 1) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  change [some (B017.placement .ordinary .upasarga x y)] = [some true] ↔ _
  simp [B017.ordinary_placement]

def caseRow : B017.Case → Fin 7
  | .accusative => 1 | .instrumental => 2 | .ablative => 4 | .locative => 6

/-- Test the actual case row of the dependent against a resolved
analysis. An unresolved input cannot count as an agreeing case. -/
def caseGate (q : Pair) (m : Landmark) (v : Option B016.Verb) : Bool :=
  match readings m v with
  | [.kp (some k)] => B018.nominalRow q.noun == some (caseRow k)
  | [.fallback none] => m == .contextual && B018.nominalRow q.noun == some 5
  | _ => false

-- coverage: 2.3.8 | dependent_iff | Compare the accusative landmark analysis with the contextual genitive paraphrase for anu.
-- connects: Panini.Batch.B017 | Panini.Batch.B018 | dependent_iff | Case predictions are checked against the actual sup row, rejecting nonnominal and mismatched members.
theorem dependent_iff (q : Pair) (m : Landmark) (v : Option B016.Verb) :
    caseGate q m v = true ↔
      (m = .expressed ∧ B018.nominalRow q.noun = some 1) ∨
      (m = .contextual ∧ v = none ∧ B018.nominalRow q.noun = some 5) := by
  cases m <;> cases v <;>
    simp [caseGate, readings, prior, B016.classify, B016.particle, B016.isPreverb,
      B016.pradi, B017.analyses, B017.candidates, B017.referenceParticles,
      B017.dependent, caseRow]

def branch (c : B018.Compound) (i : B018.Sup) : B019.Form → List Outcome
  | .joined .avyayibhava => finish c .proximity i
  | .phrase => [.phrase c.second c.first]
  | _ => []

/-- This query tests just proximity against a non-spatial use.
The distinct extent construction of 2.1.16 is outside the query. -/
def anu (q : Pair) (m : Landmark) (v : Option B016.Verb)
    (near : Bool) (i : B018.Sup) : List Outcome :=
  if caseGate q m v then
    (B018.underHeadings q.graph (q.particle .anu) q.noun 15).toList.flatMap fun c =>
      (B019.oriented .anu (if near then .near else .other) (m != .absent)).flatMap (branch c i)
  else []

-- coverage: 2.1.11 | anu_exact | Both compound and free phrase survive for an eligible proximity pair.
-- coverage: 2.1.15 | anu_exact | Anu precedes the nearby landmark in the optional compound and follows the noun in the chosen paraphrase.
-- connects: Panini.Batch.B018 | Panini.Batch.B019 | anu_exact | Dependency and nominal gates constrain the oriented anu alternatives.
-- connects: Panini.Batch.B019 | Panini.Batch.B031 | anu_exact | Each external case alternative stays on the compound branch and the phrase occurs only once.
theorem anu_exact (q : Pair) (m : Landmark) (v : Option B016.Verb)
    (near : Bool) (i : B018.Sup) :
    let c := q.ordered .anu 15
    anu q m v near i =
      if caseGate q m v && q.eligible .anu && near && m != .absent then
        outcomes c i (actions c .proximity i) ++ [.phrase q.noun (q.particle .anu)]
      else [] := by
  rw [anu, heading q .anu 15 (by decide) (by decide)]
  by_cases h : q.eligible .anu = true
  · have hf := finish_ordered q .anu 15 .proximity i h
    dsimp only [Pair.ordered] at hf
    cases m <;> cases near <;> simp [h, B019.oriented, B019.options, branch, hf, Pair.ordered]
  · simp [h]

-- coverage: 2.1.1 | anu_iff | The two objects must be distinct and connected in the supplied dependency graph.
-- coverage: 2.1.4 | anu_iff | The particle bears a sup and the dependent must be nominal in the case required for its reading.
theorem anu_iff (q : Pair) (m : Landmark) (v : Option B016.Verb)
    (near : Bool) (i : B018.Sup) :
    anu q m v near i ≠ [] ↔
      B018.linked q.graph (q.particle .anu) q.noun = true ∧ near = true ∧
      ((m = .expressed ∧ B018.nominalRow q.noun = some 1) ∨
       (m = .contextual ∧ v = none ∧ B018.nominalRow q.noun = some 5)) := by
  have nonempty (b : Bool) (ys : List Outcome) :
      (if b then ys ++ [.phrase q.noun (q.particle .anu)] else []) ≠ [] ↔ b = true := by
    cases b <;> simp
  rw [anu_exact, nonempty]
  simp only [Bool.and_eq_true, dependent_iff, Pair.eligible, bne_iff_ne]
  constructor
  · rintro ⟨⟨⟨hc, hl, _⟩, hn⟩, _⟩
    exact ⟨hl, hn, hc⟩
  · rintro ⟨hl, hn, hc⟩
    refine ⟨⟨⟨hc, hl, ?_⟩, hn⟩, ?_⟩
    · rcases hc with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> rfl
    · rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

/-- Invert the full search. Two compound alternatives require a
successful proximity analysis, a short-a-final stem and the correct
outside case. A free phrase cannot be mistaken for an ending choice. -/
theorem two_endings_iff (q : Pair) (m : Landmark) (v : Option B016.Verb)
    (near : Bool) (i : B018.Sup) :
    (anu q m v near i).filterMap Outcome.action? = [.keep, .replaceAm] ↔
      anu q m v near i ≠ [] ∧
      (stem (q.ordered .anu 15)).toList.getLast? = some 'a' ∧
      (caseOf (B018.caseAt i) = .ins ∨ caseOf (B018.caseAt i) = .loc) := by
  rw [anu_exact]
  split
  · rw [List.filterMap_append, action_recovery]
    simpa [Outcome.action?] using (ending_conditions (q.ordered .anu 15) .proximity i).2.2.1
  · simp

/-! ## Positive and negative controls -/

def sample (base : String) (ending : B018.Affix) : Pair :=
  ⟨[(1, 2)], 1, B018.selectSup 0 .eka, ⟨2, base, ending⟩⟩

/-- For vanam anu and an external instrumental, there are two compound
paths and one unmodified phrase. The source accusative is internal to
the compound. The retained ṭā belongs to the whole compound. -/
theorem forest :
    let q := sample "vana" (.sup (B018.selectSup 1 .eka))
    let c := q.ordered .anu 15
    anu q .expressed (some .gam) true (B018.selectSup 2 .eka) =
      [.joined c ["anu", "vana"] .keep ["ṭā"],
       .joined c ["anu", "vana"] .replaceAm ["am"],
       .phrase q.noun (q.particle .anu)] := by decide

theorem controls (i : B018.Sup) :
    let gen := sample "vana" (.sup (B018.selectSup 5 .eka))
    let acc := sample "vana" (.sup (B018.selectSup 1 .eka))
    anu gen .contextual none true i ≠ [] ∧
    anu gen .expressed none true i = [] ∧
    anu acc .contextual none true i = [] ∧
    anu acc .expressed none false i = [] ∧
    anu { acc with graph := [] } .expressed none true i = [] ∧
    anu (sample "gam" (.ting 0)) .expressed none true i = [] := by
  dsimp only
  exact ⟨(anu_iff ..).2 (by decide), rfl, rfl, rfl, rfl, rfl⟩

/-- The locative contrast persists throughout the external triplet when
the slots are treated as formal candidates. No independent claim of
dual or plural productivity for these indeclinables is intended. -/
theorem locative_contrast (v : B018.Vacana) :
    let i := B018.selectSup 6 v
    let proximity := sample "kumbha" (.sup (B018.selectSup 5 .eka))
    let prosperity := sample "madra" (.sup (B018.selectSup 5 .bahu))
    (ordinary proximity .proximity i).filterMap Outcome.action? = [.keep, .replaceAm] ∧
    (ordinary prosperity .prosperity i).filterMap Outcome.action? = [.replaceAm] ∧
    (ordinary (sample "agni" (.sup 15)) .proximity i).filterMap Outcome.action? = [.luk] := by
  cases v <;> decide

/-- Even for one fixed outside slot, using just the indeclinable
designation and final-a flag would conflate upakumbha and sumadra. -/
theorem no_shortcut (v : B018.Vacana) :
    ¬ ∃ f : Bool → Bool → List B031.Action, ∀ (q : Pair) (s : Sense),
      q.eligible s.particle = true →
      let c := q.ordered s.particle 6
      f (byFormation c) ((stem c).toList.getLast? == some 'a') =
        (ordinary q s (B018.selectSup 6 v)).filterMap Outcome.action? := by
  rintro ⟨f, h⟩
  have hp : f true true = [.keep, .replaceAm] :=
    (h (sample "kumbha" (.sup (B018.selectSup 5 .eka))) .proximity
      (by decide)).trans (locative_contrast v).1
  have hs : f true true = [.replaceAm] :=
    (h (sample "madra" (.sup (B018.selectSup 5 .bahu))) .prosperity
      (by decide)).trans (locative_contrast v).2.1
  rw [hp] at hs
  contradiction

end Panini.Grammar.Compound
