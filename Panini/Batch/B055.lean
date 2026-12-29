import Std

/-!
# Local choices of kṛt and lakāra, Aṣṭādhyāyī 3.3.124–143

Text and numbering follow the project's 3983-rule recension. The linguistic
source throughout is the Kāśikā-vṛtti with the Nyāsa on these sūtras, available
individually in Sanskrit Documents (substitute the relevant rule number).
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.124.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.143.htm

These are local selection functions on analyses. The caller supplies lexical
identity, semantic readings and discourse setting. A list records alternatives,
without ranking them. Empty results indicate no contribution from the specified
fragment. The input strings are normalized IAST before sandhi. Neither a parser
nor a general account of accent, phonology or inflection is attempted.
-/

namespace Panini.Batch.B055

-- coverage: 3.3.124 | net_iff | Instrumental ā + nī with the net reading, including the lexicalized stem.
-- coverage: 3.3.125 | digging_iff | Both gha and ghañ for masculine ā + khan in instrument or locus readings.
-- coverage: 3.3.126 | ordinary_khal_iff | Simple non-ā bases in ordinary speech, with the three upapadas and their readings.
-- coverage: 3.3.127 | paired_khal_iff | Two upapadas with acquired state and the Kāśikā's respective agent and object pairing.
-- coverage: 3.3.128 | final_a_exception | In the simple construction final long ā selects yuc in place of khal.
-- coverage: 3.3.129 | motion_exception | In the simple construction a non-ā motion base switches to yuc in Vedic usage.
-- coverage: 3.3.130 | milking_iff | Only the Vedic su + duh instance of yuc with a non-motion root.

/-!
## Masculine nominal stems

The small lexicon covers the two ā-prefixed examples. 3.3.124 supplies a
nipātana. 3.3.125 retains ghañ through ca alongside gha. Additional affixes
in the discussion of the vārttikas are outside this fragment.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.125.htm
-/

inductive Krt where
  | gha | ghan | khal | yuc
  deriving DecidableEq, Repr

inductive Relation where
  | instrument | locus | event
  deriving DecidableEq, Repr

def masculine (preverb root : String) (rel : Relation) (net : Bool) : List (Krt × String) :=
  if preverb = "ā" then
    if root = "nī" ∧ rel = .instrument ∧ net = true then
      [(.ghan, "ānāya")]
    else if root = "khan" ∧ (rel = .instrument ∨ rel = .locus) then
      [(.gha, "ākhana"), (.ghan, "ākhāna")]
    else []
  else []

theorem net_iff (p r : String) (rel : Relation) (net : Bool) :
    (.ghan, "ānāya") ∈ masculine p r rel net ↔
      p = "ā" ∧ r = "nī" ∧ rel = .instrument ∧ net = true := by
  unfold masculine
  (repeat' split) <;> simp_all

theorem digging_iff (p r : String) (rel : Relation) (net : Bool) :
    masculine p r rel net = [(.gha, "ākhana"), (.ghan, "ākhāna")] ↔
      p = "ā" ∧ r = "khan" ∧ (rel = .instrument ∨ rel = .locus) := by
  unfold masculine
  (repeat' split) <;> simp_all

/-!
## Difficulty and ease

The role in an additional upapada is independent of the sense of the affix.
For 3.3.127 we adopt the paired reading of the Kāśikā and the change-of-state
restriction explained by the Nyāsa. The Tattvabodhinī reports disagreement
about that pairing. The two-upapada branch is confined to 3.3.127.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.126.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.127.htm

For simple constructions, Vedic motion readings retain the sense condition.
The extension to other Vedic roots is illustrated only by sudohanā-. No
generalization to unattested bases or treatment of the bhāṣā vārttika is
intended. Use a base's sound form after removing markers and supply whether
it has a motion reading in this use (e.g. upa + sad).
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.128.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.129.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.130.htm
-/

inductive Reading where
  | difficult | easy | slight
  deriving DecidableEq, Repr

inductive Role where
  | agent | object | other
  deriving DecidableEq, Repr

structure Companion where
  role : Role
  acquiredState : Bool
  deriving DecidableEq, Repr

def suits (word : String) (sense : Reading) : Bool :=
  match sense with
  | .difficult => word == "dus"
  | .easy => word == "īṣat" || word == "su"
  | .slight => false

def effort (word : String) (sense : Reading) (root : String)
    (second : Option Companion) (vedic motion : Bool) : Option Krt :=
  if suits word sense then
    match second with
    | some c =>
        if c.acquiredState = true ∧
            ((root = "bhū" ∧ c.role = .agent) ∨ (root = "kṛ" ∧ c.role = .object))
        then some .khal else none
    | none =>
        if root.toList.getLast? = some 'ā' ∨
            (vedic = true ∧ (motion = true ∨ (word = "su" ∧ root = "duh")))
        then some .yuc else some .khal
  else none

theorem ordinary_khal_iff (word root : String) (sense : Reading) (motion : Bool)
    (h : root.toList.getLast? ≠ some 'ā') :
    effort word sense root none false motion = some .khal ↔
      (word = "dus" ∧ sense = .difficult) ∨
      ((word = "īṣat" ∨ word = "su") ∧ sense = .easy) := by
  change root.data.getLast? ≠ some 'ā' at h
  cases sense <;> by_cases hu : word = "īṣat" <;> simp [effort, suits, h, hu]

theorem paired_khal_iff (word root : String) (sense : Reading) (c : Companion)
    (vedic motion : Bool) :
    effort word sense root (some c) vedic motion = some .khal ↔
      suits word sense = true ∧ c.acquiredState = true ∧
      ((root = "bhū" ∧ c.role = .agent) ∨ (root = "kṛ" ∧ c.role = .object)) := by
  rcases c with ⟨role, acquired⟩
  cases role <;> cases acquired <;> cases h : suits word sense <;> simp [effort, h]

theorem final_a_exception (word root : String) (sense : Reading) (vedic motion : Bool)
    (h₁ : suits word sense = true) (h₂ : root.toList.getLast? = some 'ā') :
    effort word sense root none vedic motion = some .yuc ∧
      effort word sense root none vedic motion ≠ some .khal := by
  change root.data.getLast? = some 'ā' at h₂
  simp [effort, h₁, h₂]

theorem motion_exception (word root : String) (sense : Reading)
    (h₁ : suits word sense = true) (h₂ : root.toList.getLast? ≠ some 'ā') :
    effort word sense root none true true = some .yuc ∧
      effort word sense root none false true = some .khal := by
  change root.data.getLast? ≠ some 'ā' at h₂
  simp [effort, h₁, h₂]

theorem milking_iff (word : String) (sense : Reading) (vedic : Bool) :
    effort word sense "duh" none vedic false = some .yuc ↔
      vedic = true ∧ word = "su" ∧ sense = .easy := by
  have hn : "duh".toList.getLast? ≠ some 'ā' := by decide
  by_cases hw : word = "su"
  · subst word
    cases sense <;> cases vedic <;> decide
  · cases h : suits word sense <;> simp [effort, h, hn, hw]

theorem effort_examples :
    effort "īṣat" .slight "kṛ" none false false = none ∧
    effort "dus" .easy "bhuj" none false false = none ∧
    effort "su" .easy "kṛ" none false false = some .khal ∧
    effort "su" .easy "kṛ" (some ⟨.agent, true⟩) false false = none ∧
    effort "su" .easy "bhū" (some ⟨.agent, false⟩) false false = none ∧
    effort "su" .easy "bhū" (some ⟨.agent, true⟩) false false = some .khal ∧
    effort "dus" .difficult "pā" none false false = some .yuc ∧
    effort "su" .easy "upasad" none true true = some .yuc ∧
    effort "su" .easy "duh" none true false = some .yuc := by decide

-- coverage: 3.3.131 | near_present | Optional laṭ on both sides of the present, restricted to ordinary finite same-day forms.
-- coverage: 3.3.132 | unspoken_hope | Implied hope allows general past and present alternatives to the future, without laṅ or liṭ.
-- coverage: 3.3.133 | quick_hope | Four speed expressions force lṛṭ under implicit hope, even in the ordinary luṭ domain.
-- coverage: 3.3.134 | explicit_hope_iff | An overt expression of hope selects liṅ even with a speed expression.

/-!
## Optional transfers and exceptions in finite verbs

Labels below use T for ṭ, N for ṅ and R for ṛ. The baseline is restricted to
the plain past (witnessed when relevant) and future. It excludes specialized
past environments such as the perfect. The near-present experiment concerns
same-day events only. Nearness is a judgment supplied by the speaker.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.131.htm
-/

inductive Lakara where
  | laT | luN | laN | liT | lRT | luT | liN | lRN
  deriving DecidableEq, Repr

inductive Direction where
  | past | future
  deriving DecidableEq, Repr

def baseline : Direction → Bool → Lakara
  | .past, false => .luN
  | .past, true => .laN
  | .future, false => .lRT
  | .future, true => .luT

def near (d : Direction) (close : Bool) : List Lakara :=
  [baseline d false] ++ if close then [.laT] else []

theorem near_present (d : Direction) (close : Bool) :
    baseline d false ∈ near d close ∧ (.laT ∈ near d close ↔ close = true) := by
  cases d <;> cases close <;> decide

/-!
In the future context of 3.3.132–134, hope may be implied or voiced.
Only the explicit triggers illustrated here are recognized. Nyāsa on
3.3.134 explains why the explicit expression outranks a speed expression.
The general past transfer adds luṅ, excluding laṅ and liṭ.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.132.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.133.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.134.htm
-/

def voiced (words : List String) : Bool :=
  words.any fun w => w == "āśaṃse" || w == "avakalpaye"

def speedy (words : List String) : Bool :=
  words.any fun w => ["kṣipram", "śīghram", "āśu", "tvaritam"].contains w

def prospect (words : List String) (implied otherDay : Bool) : List Lakara :=
  if voiced words then [.liN]
  else if implied then
    if speedy words then [.lRT]
    else [.luN, .laT, baseline .future otherDay]
  else [baseline .future otherDay]

theorem unspoken_hope (words : List String) (otherDay : Bool)
    (h₁ : voiced words = false) (h₂ : speedy words = false) :
    prospect words true otherDay = [.luN, .laT, baseline .future otherDay] ∧
    .laN ∉ prospect words true otherDay ∧ .liT ∉ prospect words true otherDay ∧
    prospect words false otherDay = [baseline .future otherDay] := by
  cases otherDay <;> simp [prospect, h₁, h₂, baseline]

theorem quick_hope (words : List String) (otherDay : Bool)
    (h₁ : voiced words = false) (h₂ : speedy words = true) :
    prospect words true otherDay = [.lRT] ∧ prospect words false true = [.luT] := by
  simp [prospect, h₁, h₂, baseline]

theorem explicit_hope_iff (words : List String) (implied otherDay : Bool) :
    .liN ∈ prospect words implied otherDay ↔
      "āśaṃse" ∈ words ∨ "avakalpaye" ∈ words := by
  have hv : voiced words = true ↔ "āśaṃse" ∈ words ∨ "avakalpaye" ∈ words := by
    simp [voiced, List.any_eq_true, or_and_right, and_or_left, exists_or]
  rw [← hv]
  cases v : voiced words
  · cases implied <;> cases otherDay <;> cases s : speedy words <;>
      simp [prospect, v, s, baseline]
  · simp [prospect, v]

theorem prospect_examples :
    prospect ["śīghram"] true true = [.lRT] ∧
    prospect ["kṣipram", "āśaṃse"] true true = [.liN] ∧
    prospect ["kṣipram"] false true = [.luT] ∧
    prospect [] true false = [.luN, .laT, .lRT] := by decide

-- coverage: 3.3.135 | suppress_remote | Continuity or adjacent like recurrences block laṅ and luṭ in otherwise non-today settings.
-- coverage: 3.3.136 | route_iff | Earlier portion of an explicitly delimited future route, with no independent suppression.
-- coverage: 3.3.137 | earlier_span_iff | Earlier future time segment excludes day or night reckoning in either the whole or the part.
-- coverage: 3.3.138 | both_futures_iff | Optional suppression exactly in the later segment of a qualifying future time division.

/-!
## When to suppress the specialized non-today form

In 3.3.135 adjacency means no intervening period of the same kind (e.g. the
next new moon). This differs from closeness to the utterance in 3.3.131.
Supply the count of intervening like periods, or none for no such comparison.
The baseline here is always an event outside today.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.135.htm

For a route or a span of time use ordered positions, counting from the
beginning. The cut is the first position in the later part. The limit is a
separate explicit endpoint for the whole. For time, count a division as
involving days/nights if either the whole or the part is so expressed.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.136.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.137.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.138.htm
-/

inductive Domain where
  | route
  | time (wholeInDays partInDays : Bool)
  deriving DecidableEq, Repr

structure Division where
  domain : Domain
  explicitLimit : Bool
  position : Nat
  cut : Nat
  deriving DecidableEq, Repr

def dividedFuture (x : Division) : List Lakara :=
  if x.explicitLimit then
    match x.domain with
    | .route => if x.position < x.cut then [.lRT] else [.luT]
    | .time whole part =>
        if whole || part then [.luT]
        else if x.position < x.cut then [.lRT] else [.lRT, .luT]
  else [.luT]

def distant (d : Direction) (continuous : Bool) (intervening : Option Nat)
    (division : Option Division) : List Lakara :=
  if continuous = true ∨ intervening = some 0 then [baseline d false]
  else
    match d, division with
    | .future, some x => dividedFuture x
    | _, _ => [baseline d true]

theorem suppress_remote (d : Direction) (continuous : Bool) (gap : Option Nat)
    (division : Option Division) (h : continuous = true ∨ gap = some 0) :
    distant d continuous gap division = [baseline d false] ∧
      baseline d true ∉ distant d continuous gap division := by
  unfold distant
  rw [if_pos h]
  cases d <;> decide

theorem route_iff (d : Direction) (limit : Bool) (i cut : Nat) :
    distant d false none (some ⟨.route, limit, i, cut⟩) = [.lRT] ↔
      d = .future ∧ limit = true ∧ i < cut := by
  cases d <;> cases limit <;> by_cases h : i < cut <;>
    simp [distant, dividedFuture, baseline, h]

theorem earlier_span_iff (whole part limit : Bool) (i cut : Nat) :
    distant .future false none (some ⟨.time whole part, limit, i, cut⟩) = [.lRT] ↔
      limit = true ∧ whole = false ∧ part = false ∧ i < cut := by
  cases limit <;> cases whole <;> cases part <;> by_cases h : i < cut <;>
    simp [distant, dividedFuture, h]

theorem both_futures_iff (d : Direction) (x : Division) :
    distant d false none (some x) = [.lRT, .luT] ↔
      d = .future ∧ x.explicitLimit = true ∧
      x.domain = .time false false ∧ x.cut ≤ x.position := by
  rcases x with ⟨dom, limit, i, cut⟩
  cases d with
  | past => simp [distant, baseline]
  | future =>
    cases dom with
    | route =>
      cases limit <;> by_cases h : i < cut <;> simp [distant, dividedFuture, h]
    | time whole part =>
      cases limit <;> cases whole <;> cases part <;> by_cases h : i < cut <;>
        simp [distant, dividedFuture, h] <;> omega

theorem boundary_examples :
    distant .future false (some 0) none = [.lRT] ∧
    distant .future false (some 1) none = [.luT] ∧
    distant .past false none (some ⟨.route, true, 1, 2⟩) = [.laN] ∧
    distant .future false none (some ⟨.route, true, 2, 2⟩) = [.luT] ∧
    distant .future false none (some ⟨.time false false, true, 2, 2⟩) = [.lRT, .luT] ∧
    distant .future false none (some ⟨.time true false, true, 1, 2⟩) = [.luT] ∧
    distant .future false none (some ⟨.time false true, true, 2, 2⟩) = [.luT] := by
  decide

-- coverage: 3.3.139 | future_conditional_iff | Non-realization forces lṛṅ in two future liṅ environments, including reproach with katham.
-- coverage: 3.3.140 | past_conditional_iff | Past non-realization forces lṛṅ for affirmative uta or api, outside the optional range.
-- coverage: 3.3.141 | optional_range_iff | Past liṅ survives alongside lṛṅ only for source rules strictly before 3.3.152 and after 3.3.141.
-- coverage: 3.3.142 | reproach_lat | Censure with api or jātu selects laṭ alone, even with non-realization.
-- coverage: 3.3.143 | reproach_katham | Censure with katham retains regular tense beside liṅ and laṭ, subject to past and future non-realization.

/-!
## Censure and non-realization

Two concrete grounds for liṅ are modeled. One lies inside the scope of
3.3.141 (katham in reproach, 3.3.143), the other begins at its exclusive
upper bound (affirmative uta or api with the force of bāḍham, 3.3.152).
The latter is included here solely to exercise the boundary. The clause
analysis supplies the intended force and whether the action fails to occur.
The particle by itself does not settle either question. The ordinary tense
alternatives are restricted to the four baseline forms from above.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.139.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.140.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.141.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.142.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.143.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.152.htm
-/

inductive Force where
  | reproach | affirmation | neutral
  deriving DecidableEq, Repr

inductive Particle where
  | api | jatu | katham | uta | other
  deriving DecidableEq, Repr

/-- Applied only to a construction with a liṅ ground. Source numbers are
relative to 3.3. The caller below computes them from the construction. -/
def applyFailure (d : Direction) (failed : Bool) (source : Nat)
    (forms : List Lakara) : List Lakara :=
  if failed then
    if d = .past ∧ 141 < source ∧ source < 152 then .lRN :: forms
    else [.lRN]
  else forms

def utterance (d : Direction) (otherDay failed : Bool) (force : Force)
    (word : Particle) : List Lakara :=
  match force, word with
  | .reproach, .api | .reproach, .jatu => [.laT]
  | .reproach, .katham => applyFailure d failed 143 [.liN, .laT, baseline d otherDay]
  | .affirmation, .uta | .affirmation, .api => applyFailure d failed 152 [.liN]
  | _, _ => [baseline d otherDay]

theorem future_conditional_iff (otherDay failed : Bool) (force : Force) (word : Particle) :
    utterance .future otherDay failed force word = [.lRN] ↔
      failed = true ∧ ((force = .reproach ∧ word = .katham) ∨
        (force = .affirmation ∧ (word = .uta ∨ word = .api))) := by
  cases force <;> cases word <;> cases failed <;> cases otherDay <;> decide

theorem past_conditional_iff (otherDay failed : Bool) (force : Force) (word : Particle) :
    utterance .past otherDay failed force word = [.lRN] ↔
      failed = true ∧ force = .affirmation ∧ (word = .uta ∨ word = .api) := by
  cases force <;> cases word <;> cases failed <;> cases otherDay <;> decide

theorem optional_range_iff (source : Nat) (forms : List Lakara) (h : .liN ∈ forms) :
    (.liN ∈ applyFailure .past true source forms ∧
     .lRN ∈ applyFailure .past true source forms) ↔ 141 < source ∧ source < 152 := by
  by_cases low : 141 < source <;> by_cases high : source < 152 <;>
    simp [applyFailure, h, low, high]

theorem reproach_lat (d : Direction) (otherDay failed : Bool) (word : Particle)
    (h : word = .api ∨ word = .jatu) :
    utterance d otherDay failed .reproach word = [.laT] ∧
      .lRN ∉ utterance d otherDay failed .reproach word := by
  rcases h with rfl | rfl <;> simp [utterance]

theorem reproach_katham (d : Direction) (otherDay : Bool) :
    utterance d otherDay false .reproach .katham = [.liN, .laT, baseline d otherDay] ∧
    utterance .past otherDay true .reproach .katham =
      [.lRN, .liN, .laT, baseline .past otherDay] ∧
    utterance .future otherDay true .reproach .katham = [.lRN] := by
  cases d <;> cases otherDay <;> decide

theorem api_contrast :
    utterance .past true true .affirmation .api = [.lRN] ∧
    utterance .past true true .reproach .api = [.laT] ∧
    utterance .past true true .neutral .api = [.laN] := by decide

end Panini.Batch.B055
