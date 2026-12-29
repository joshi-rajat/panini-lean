import Std

/-!
# 8.1.47–65. Restrictions on nighāta

The numbering follows the [pinned sūtras](https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt).
The interpretation, contrasts and small lexicons follow the
[Kāśikā, 8.1](https://sa.wikisource.org/wiki/काशिका/अष्टमोऽध्यायः/प्रथमः_पादः)
ad 47–65. In particular see [8.1.50](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.50.htm)
on the scope of śeṣa, [8.1.51](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.51.htm)
on partial overlap, and [8.1.58](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.58.htm)
on the independent first-verb exception.

Each function examines a local construction. Inputs are grammatically connected,
already analysed words within a sentence, in IAST before external sandhi. Positions
are effective pada positions, after any transparency rules for vocatives. We assume
an otherwise eligible target of 8.1.28 or, for address, 8.1.19. The default means
this construction contributes no exception. The callers supply lexical accents,
interpretations, register and argument reference. This does not reconstruct a parse,
choose lexical accents, apply pluta or ekaśruti, or resolve unrelated rules.
-/

namespace Panini.Batch.B184

inductive Pitch where
  | high | low | falling
  deriving DecidableEq

inductive Policy where
  | ordinary | retain | optional
  deriving DecidableEq

/-- The default lowers every syllable. Option gives both derivations, which
    can coincide on a word already low throughout. -/
def readings (p : Policy) (tones : List Pitch) : List (List Pitch) :=
  let lowered := tones.map (fun _ => Pitch.low)
  match p with
  | .ordinary => [lowered]
  | .retain => [tones]
  | .optional => [tones, lowered]

theorem readings_preserve_length (p : Policy) (ts out : List Pitch)
    (h : out ∈ readings p ts) : out.length = ts.length := by
  cases p <;> simp [readings] at h
  · simp [h]
  · simp [h]
  · rcases h with h | h <;> simp [h]

theorem optional_two_accents (tail : List Pitch) :
    readings .optional (.high :: tail) =
      [.high :: tail, .low :: tail.map (fun _ => .low)] ∧
    (.high :: tail) ≠ (.low :: tail.map (fun _ => .low)) := by
  simp [readings]

/-- For an input containing udātta, exact retention and complete lowering
    are distinguishable by the presence of that pitch at the output. -/
theorem high_available (p : Policy) (ts : List Pitch) (h : Pitch.high ∈ ts) :
    (∃ out ∈ readings p ts, Pitch.high ∈ out) ↔ p ≠ .ordinary := by
  cases p <;> simp [readings, h]

/-! ### Initial particles and intervening words -/

/-- A finite sample of inflected kim and its ḍatara/ḍatama derivatives. -/
def kimForms : List String := ["kaḥ", "kim", "kena", "kasmai", "kataraḥ", "katamaḥ"]

/-- The argument is the whole effective left context of the target tiṅ. -/
def opening : List String → Policy
  | [] => .ordinary
  | w :: rest =>
    if w = "jātu" ∨ (w ∈ kimForms ∧ rest.head? = some "cit") then .retain
    else if w = "āho" ∨ w = "utāho" then
      if rest.isEmpty then .retain else .optional
    else .ordinary

-- coverage: 8.1.47 | jatu_initial | Initial jātu allows intervening effective padas, a preceding kaṭam defeats it.
theorem jatu_initial (rest : List String) :
    opening ("jātu" :: rest) = .retain ∧
    opening ("kaṭam" :: "jātu" :: rest) = .ordinary := by
  simp [opening, kimForms]

-- coverage: 8.1.48 | kim_cit | Initial sampled kim forms followed directly by cit retain the connected verb's accent.
theorem kim_cit (k : String) (h : k ∈ kimForms) (rest : List String) :
    opening (k :: "cit" :: rest) = .retain := by
  simp [opening, h]

theorem kim_boundaries :
    opening ["kaḥ"] = .ordinary ∧
    opening ["devadattaḥ", "kim", "cit"] = .ordinary ∧
    opening ["katamaḥ", "cit"] = .retain := by decide

-- coverage: 8.1.49 | aho_adjacent | Initial āho or utāho immediately before the verb preserves its accent.
theorem aho_adjacent :
    opening ["āho"] = .retain ∧ opening ["utāho"] = .retain ∧
    opening ["devadattaḥ", "āho"] = .ordinary := by decide

-- coverage: 8.1.50 | aho_separated | With an intervening effective word, initial āho or utāho permits both readings.
theorem aho_separated (x : String) (rest : List String) :
    opening ("āho" :: x :: rest) = .optional ∧
    opening ("utāho" :: x :: rest) = .optional := by
  simp [opening, kimForms]

/-! ### A motion command and a second verb

Only paired active verbs or paired passives are considered. Nat labels are
referent identifiers. In each voice the comparison uses just the argument
expressed by the finite ending. gam and vraj are used in their motion senses.
-/

inductive Form where
  | imperative | future | present | optative
  deriving DecidableEq

inductive Person where
  | speaker | addressee | third
  deriving DecidableEq

inductive Voice where
  | active | passive

structure Verb where
  root : String
  form : Form
  person : Person
  upasargas : List String
  agents : List Nat
  patients : List Nat

def expressed (voice : Voice) (v : Verb) : List Nat :=
  match voice with
  | .active => v.agents
  | .passive => v.patients

def shared (voice : Voice) (a b : Verb) : Bool :=
  (expressed voice a).any (fun id => decide (id ∈ expressed voice b))

theorem shared_iff (voice : Voice) (a b : Verb) :
    shared voice a b = true ↔
      ∃ id, id ∈ expressed voice a ∧ id ∈ expressed voice b := by
  simp [shared]

def commandAccent (v : Verb) : Policy :=
  if v.upasargas = [] ∨ v.person = .speaker then .retain else .optional

def motionPair (voice : Voice) (a b : Verb) : Policy :=
  if a.form = .imperative ∧ a.root ∈ ["gam", "vraj"] ∧ shared voice a b = true then
    match b.form with
    | .future => .retain
    | .imperative => commandAccent b
    | _ => .ordinary
  else .ordinary

-- coverage: 8.1.51 | future_iff | For a later lṛṭ and same voice, a motion loṭ and any shared expressed referent suffice and are necessary here.
theorem future_iff (voice : Voice) (a b : Verb) (hf : b.form = .future) :
    motionPair voice a b = .retain ↔
      a.form = .imperative ∧ a.root ∈ ["gam", "vraj"] ∧
      ∃ id, id ∈ expressed voice a ∧ id ∈ expressed voice b := by
  simp [motionPair, hf, shared_iff]

-- coverage: 8.1.52 | unprefixed_command | An unprefixed second loṭ inherits the overlap and motion requirements.
theorem unprefixed_command (voice : Voice) (a b : Verb)
    (hf : b.form = .imperative) (hu : b.upasargas = []) :
    motionPair voice a b = .retain ↔
      a.form = .imperative ∧ a.root ∈ ["gam", "vraj"] ∧
      ∃ id, id ∈ expressed voice a ∧ id ∈ expressed voice b := by
  simp [motionPair, hf, commandAccent, hu, shared_iff]

-- coverage: 8.1.53 | prefixed_command | Under the shared motion condition only a prefixed non-speaker loṭ gets the option.
theorem prefixed_command (voice : Voice) (a b : Verb) (hf : b.form = .imperative)
    (ha : a.form = .imperative) (hm : a.root ∈ ["gam", "vraj"]) (hs : shared voice a b = true) :
    motionPair voice a b = .optional ↔ b.upasargas ≠ [] ∧ b.person ≠ .speaker := by
  simp [motionPair, hf, ha, hm, hs, commandAccent, not_or]

/-- Only the hanta + imperative construction is queried. The residual
    obligatory protection for hanta follows 8.1.30. -/
def exhortation (left : String) (v : Verb) : Policy :=
  if left = "hanta" ∧ v.form = .imperative then commandAccent v else .ordinary

-- coverage: 8.1.54 | hanta_option | Hanta allows both accents only for a prefixed non-speaker imperative in this construction.
theorem hanta_option (v : Verb) (hf : v.form = .imperative) :
    exhortation "hanta" v = .optional ↔ v.upasargas ≠ [] ∧ v.person ≠ .speaker := by
  simp [exhortation, hf, commandAccent, not_or]

def come : Verb := ⟨"gam", .imperative, .addressee, ["ā"], [1], [8]⟩
def seeTogether : Verb := ⟨"dṛś", .future, .speaker, [], [1, 2], [8]⟩
def enter : Verb := ⟨"viś", .imperative, .addressee, ["pra"], [1], [8]⟩

theorem participant_contrasts :
    motionPair .active come seeTogether = .retain ∧
    motionPair .active come { seeTogether with agents := [3] } = .ordinary ∧
    motionPair .active { come with form := .optative } seeTogether = .ordinary ∧
    motionPair .active { come with root := "pac" } seeTogether = .ordinary ∧
    motionPair .active come { seeTogether with form := .present } = .ordinary := by decide

theorem passive_patient_matters :
    let a : Verb := ⟨"gam", .imperative, .third, ["ā"], [1], [8]⟩
    let b : Verb := ⟨"dṛś", .imperative, .third, [], [2], [8]⟩
    motionPair .passive a b = .retain ∧
    motionPair .passive a { b with agents := [1], patients := [9] } = .ordinary := by
  decide

theorem command_contrasts :
    motionPair .active come enter = .optional ∧
    motionPair .active { come with person := .speaker }
      { enter with person := .speaker } = .retain ∧
    exhortation "hanta" enter = .optional ∧
    exhortation "hanta" { enter with person := .speaker } = .retain ∧
    exhortation "hanta" { enter with root := "kṛ", upasargas := [] } = .retain := by
  decide

/-! ### Address

Restrict anantike to the uncontroversial intermediate distance, leaving
the distant call outside the domain. The target is always a vocative.
-/

inductive Distance where
  | nearby | intermediate
  deriving DecidableEq

def address (distance : Distance) (left : List String) : Policy :=
  if distance = .intermediate ∧ left.reverse[1]? = some "ām" then .retain
  else .ordinary

-- coverage: 8.1.55 | am_gap | At intermediate distance, ām separated from the vocative by exactly one effective word prevents lowering.
theorem am_gap (earlier : List String) (word : String) :
    address .intermediate (earlier ++ ["ām", word]) = .retain ∧
    address .nearby (earlier ++ ["ām", word]) = .ordinary := by
  simp [address]

theorem address_boundaries :
    address .intermediate ["ām"] = .ordinary ∧
    address .intermediate ["ām", "pra", "pacasi"] = .ordinary ∧
    address .intermediate ["śākam", "pacasi"] = .ordinary := by decide

/-! ### Following particles and connected series

Here 8.1.56 is tested on the positive Vedic particle cases. The exclusion
of other postposed triggers from earlier rules is outside this fragment.
For 8.1.57 we take gati here as upasarga in accordance with the
[Kāśikā](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.57.htm).
The five cādi forms come from 8.1.24. The right context for 8.1.56–58 is
immediately adjacent.
-/

inductive Register where
  | ordinary | vedic
  deriving DecidableEq

def cadi : List String := ["ca", "vā", "ha", "aha", "eva"]

def following (r : Register) (ups : List String) (word : String) : Policy :=
  if r = .vedic ∧ word ∈ ["yad", "hi", "tu"] then .retain
  else if ups = [] ∧ (word ∈ ["cana", "cit", "iva"] ∨ word ∈ cadi) then .retain
  else .ordinary

-- coverage: 8.1.56 | vedic_followers | Vedic postposed yad, hi and tu preserve the tiṅ accent, independently of prefixation.
theorem vedic_followers (r : Register) (ups : List String) :
    (following r ups "yad" = .retain ∧ following r ups "hi" = .retain ∧
     following r ups "tu" = .retain) ↔ r = .vedic := by
  cases r <;> simp [following, cadi]

-- coverage: 8.1.57 | cana_cit_iva | For postposed cana, cit or iva protection requires absence of an upasarga.
theorem cana_cit_iva (r : Register) (ups : List String) (w : String)
    (h : w ∈ ["cana", "cit", "iva"]) : following r ups w = .retain ↔ ups = [] := by
  simp at h
  rcases h with rfl | rfl | rfl <;> simp [following]

/-- The remaining 8.1.57 examples. The construction of a repetition is
    supplied, then we check exact identity of the two finite forms. Nouns
    are the three sampled surface forms. Only low-accented kalpa and rūpa
    are in the suffix fragment. Competing suffix accent is outside it. -/
inductive NominalUse where
  | literal | disparaging | frequent
  deriving DecidableEq

inductive Continuation where
  | nominal (word : String) (usage : NominalUse)
  | taddhita (stem : String)
  | repetition (copy : String)

def extendedContext (ups : List String) (verb : String) (next : Continuation) : Policy :=
  if ups = [] then
    match next with
    | .nominal w u =>
      if w ∈ ["gotram", "bruvam", "pravacanam"] ∧ u ≠ .literal then .retain else .ordinary
    | .taddhita stem => if stem ∈ ["kalpa", "rūpa"] then .retain else .ordinary
    | .repetition copy => if copy = verb then .retain else .ordinary
  else .ordinary

theorem repetition_iff (ups : List String) (verb copy : String) :
    extendedContext ups verb (.repetition copy) = .retain ↔ ups = [] ∧ copy = verb := by
  by_cases h : ups = [] <;> simp [extendedContext, h]

theorem nominal_scope (ups : List String) (verb w : String) (u : NominalUse) :
    extendedContext ups verb (.nominal w u) = .retain ↔
      ups = [] ∧ w ∈ ["gotram", "bruvam", "pravacanam"] ∧ (u = .disparaging ∨ u = .frequent) := by
  by_cases h : ups = [] <;> cases u <;> simp [extendedContext, h, -List.mem_cons]

theorem extension_examples :
    extendedContext [] "pacati" (.taddhita "kalpa") = .retain ∧
    extendedContext [] "pacati" (.taddhita "rūpa") = .retain ∧
    extendedContext ["pra"] "prapacati" (.taddhita "kalpa") = .ordinary ∧
    extendedContext [] "pacati" (.nominal "gotram" .literal) = .ordinary ∧
    extendedContext [] "pacati" (.nominal "gotram" .disparaging) = .retain ∧
    extendedContext [] "pacati" (.repetition "pacati") = .retain ∧
    extendedContext [] "pacati" (.repetition "khādati") = .ordinary := by decide

-- coverage: 8.1.58 | cadi_postposed | The five cādi particles extend postverbal protection with the same prefix restriction.
theorem cadi_postposed (r : Register) (ups : List String) (w : String)
    (h : w ∈ cadi) : following r ups w = .retain ↔ ups = [] := by
  simp [cadi] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [following, cadi]

inductive Sense where
  | neutral | rebuke | allocation | restrictive | incredulous | contrast | numeral
  deriving DecidableEq

/-- A connected marker may precede the verb, follow it directly, or be
    understood. The last flag records the separate presence of eva before
    the verb, leaving its meaning to the sense annotation. -/
inductive Link where
  | before (w : String)
  | after (w : String)
  | omitted (w : String) (withEva : Bool)

def firstPolicy (r : Register) (s : Sense) : Link → Policy
  | .before w | .after w =>
    if w = "ca" ∨ w = "vā" ∨ (w = "ha" ∧ s = .rebuke) ∨
        (w = "aha" ∧ (s = .rebuke ∨ s = .allocation)) then .retain
    else if r = .vedic ∧ (w = "vai" ∨ w = "vāva" ∨
        ((w = "eka" ∨ w = "anya") ∧ s = .contrast)) then .optional
    else .ordinary
  | .omitted w withEva =>
    if withEva ∧ s = .restrictive ∧ (w = "ca" ∨ w = "aha") then .retain
    else if w ∈ cadi then .optional else .ordinary

/-- Earlier verbs count only within the given connected series. A following
    particle can protect even a later verb through the local rule. -/
def inSeries (r : Register) (s : Sense) (link : Link)
    (earlier : List Verb) (v : Verb) : Policy :=
  let byPosition := if earlier.isEmpty then firstPolicy r s link else .ordinary
  match link with
  | .after w => if following r v.upasargas w = .retain then .retain else byPosition
  | _ => byPosition

-- coverage: 8.1.59 | ca_va_position | Ca or vā protects the first verb on either side, with independent 8.1.58 protection for later unprefixed verbs.
theorem ca_va_position (r : Register) (s : Sense) (w : String)
    (h : w = "ca" ∨ w = "vā") (earlier : List Verb) (v : Verb) :
    (inSeries r s (.before w) earlier v = .retain ↔ earlier = []) ∧
    (inSeries r s (.after w) earlier v = .retain ↔ earlier = [] ∨ v.upasargas = []) := by
  rcases h with rfl | rfl <;> cases earlier <;>
    simp [inSeries, firstPolicy, following, cadi]

-- coverage: 8.1.60 | ha_rebuke | Preposed ha protects the initial verb precisely in a rebuke of a breach of custom.
theorem ha_rebuke (r : Register) (s : Sense) (earlier : List Verb) (v : Verb) :
    inSeries r s (.before "ha") earlier v = .retain ↔ earlier = [] ∧ s = .rebuke := by
  cases earlier <;> simp [inSeries, firstPolicy]

-- coverage: 8.1.61 | aha_senses | Preposed aha protects the first verb for distinct commissions as well as rebuke.
theorem aha_senses (r : Register) (s : Sense) (earlier : List Verb) (v : Verb) :
    inSeries r s (.before "aha") earlier v = .retain ↔
      earlier = [] ∧ (s = .rebuke ∨ s = .allocation) := by
  cases earlier <;> cases s <;> simp [inSeries, firstPolicy]

/-- Only the paired elliptical directions of the Kāśikā ad 8.1.62.
    Equal agent identifiers give understood ca, different agents give aha. -/
def pairedDirections (a b : Nat) : Link :=
  .omitted (if a = b then "ca" else "aha") true

-- coverage: 8.1.62 | restrictive_eva | With ca or aha understood in paired directions, restrictive eva protects the first verb obligatorily.
theorem restrictive_eva (r : Register) (s : Sense) (a b : Nat)
    (earlier : List Verb) (v : Verb) :
    inSeries r s (pairedDirections a b) earlier v = .retain ↔
      earlier = [] ∧ s = .restrictive := by
  by_cases h : a = b <;> cases earlier <;>
    simp [pairedDirections, h, inSeries, firstPolicy, cadi]

-- coverage: 8.1.63 | omitted_cadi | Without an overt eva, understood cādi gives optional retention only for the first verb.
theorem omitted_cadi (r : Register) (s : Sense) (w : String)
    (earlier : List Verb) (v : Verb) :
    inSeries r s (.omitted w false) earlier v = .optional ↔ earlier = [] ∧ w ∈ cadi := by
  cases earlier <;> simp [inSeries, firstPolicy]

-- coverage: 8.1.64 | vai_vava | Preposed vai or vāva permits both readings of the initial finite verb in Vedic usage.
theorem vai_vava (r : Register) (s : Sense) (w : String) (h : w = "vai" ∨ w = "vāva")
    (earlier : List Verb) (v : Verb) :
    inSeries r s (.before w) earlier v = .optional ↔ earlier = [] ∧ r = .vedic := by
  rcases h with rfl | rfl <;> cases earlier <;> simp [inSeries, firstPolicy]

-- coverage: 8.1.65 | contrastive_eka_anya | Preposed eka or anya in the sense of one versus another gives the first Vedic verb an option.
theorem contrastive_eka_anya (r : Register) (s : Sense) (w : String)
    (h : w = "eka" ∨ w = "anya") (earlier : List Verb) (v : Verb) :
    inSeries r s (.before w) earlier v = .optional ↔
      earlier = [] ∧ r = .vedic ∧ s = .contrast := by
  rcases h with rfl | rfl <;> cases earlier <;> simp [inSeries, firstPolicy]

theorem ca_interaction :
    let cook : Verb := ⟨"pac", .present, .third, ["pra"], [1], []⟩
    let eat : Verb := ⟨"khād", .present, .third, ["pra"], [1], []⟩
    inSeries .ordinary .neutral (.after "ca") [] cook = .retain ∧
    inSeries .ordinary .neutral (.after "ca") [cook] eat = .ordinary ∧
    inSeries .ordinary .neutral (.after "ca") [cook] { eat with upasargas := [] } = .retain := by
  decide

theorem semantic_boundaries :
    inSeries .ordinary .allocation (.before "ha") [] enter = .ordinary ∧
    inSeries .ordinary .allocation (.before "aha") [] enter = .retain ∧
    inSeries .ordinary .incredulous (.before "eva") [] enter = .ordinary ∧
    inSeries .vedic .numeral (.before "eka") [] enter = .ordinary ∧
    inSeries .ordinary .contrast (.before "anya") [] enter = .ordinary := by decide

theorem optional_series_readings :
    readings (inSeries .vedic .contrast (.before "eka") [] enter) [.low, .high] =
      [[.low, .high], [.low, .low]] ∧
    readings (inSeries .vedic .contrast (.before "eka") [enter] come) [.low, .high] =
      [[.low, .low]] := by decide

end Panini.Batch.B184
