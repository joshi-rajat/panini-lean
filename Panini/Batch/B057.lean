import Std

/-!
Aṣṭādhyāyī 3.3.164–176 and 3.4.1–7. Local decisions about verbal forms.

Sources
* Sūtra numbering and text in the pinned ashtadhyayi-com/data edition
  https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
* Kāśikāvṛtti, ad 3.3.161–176 and 3.4.1–7, especially its contrasts with
  ordinary time statements, mismatched following verbs and different objects
  of the same verb. https://sa.wikisource.org/wiki/काशिकावृत्तिः/तृतीयोध्यायः
* The pada distinction in 3.4.2 also follows the Mahābhāṣya ad loc.
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/mahA-bhAShyam/sarva-prastutiH/3/04/

Inputs are analysed local constructions. A list gives alternatives contributed
by the rules under study, with no ranking. Negative results concern this
contribution alone. The functions stop at affix class, la-kāra or ending
selection. They do not inflect the roots, compute augments, or apply sandhi.
The semantic readings, syntactic links and particles have already been
identified. There is no inference of intentions from strings.
-/

namespace Panini.Batch.B057

inductive Lakara where
  | ling | lot | lung | lang | lit | lat | letVedic
  deriving DecidableEq, Repr

inductive Affix where
  | finite (l : Lakara)
  | krtya | tumun | trc | nini | ktic | kta
  deriving DecidableEq, Repr

/-- Tagged words in the construction. In particular, yad and conditional
yadi are different, as are the prohibitive māṅ and a homophonous mā. -/
inductive Word where
  | sma | yad | yadi | kala | samaya | vela | mang | otherMa | other
  deriving DecidableEq, Repr

/-- The first three readings are praiṣa, atisarga and prāptakāla.
The respectful request is adhīṣṭa. -/
inductive Force where
  | command | permission | due | request | assertion
  deriving DecidableEq, Repr

def directiveSense : Force → Bool
  | .command | .permission | .due => true
  | _ => false

/-- The starting choices come from 3.3.161–163. The timing flag denotes
an action scheduled beyond a muhūrta, without a numeric time conversion.
An occurrence of sma here must be the relevant accompanying particle. -/
def directives (f : Force) (later : Bool) (ws : List Word) : List Affix :=
  if directiveSense f then
    let base : List Affix := [.krtya, .finite .lot]
    if later then
      if .sma ∈ ws then [.finite .lot] else .finite .ling :: base
    else base
  else if f = .request then
    if .sma ∈ ws then [.finite .lot] else [.finite .ling, .finite .lot]
  else []

-- coverage: 3.3.164 | delayedDirective | Beyond a muhurta without sma, all three directive senses gain ling while keeping their earlier choices.
theorem delayedDirective (f : Force) (ws : List Word)
    (hf : directiveSense f = true) (hs : Word.sma ∉ ws) :
    directives f true ws = .finite .ling :: directives f false ws ∧
    Affix.finite .ling ∉ directives f false ws ∧
    Affix.krtya ∈ directives f true ws ∧
    Affix.finite .lot ∈ directives f true ws := by
  simp [directives, hf, hs]

-- coverage: 3.3.165 | restrictDelayed | Among directive readings lot alone requires both the later time and sma.
theorem restrictDelayed (f : Force) (later : Bool) (ws : List Word)
    (hf : directiveSense f = true) :
    directives f later ws = [.finite .lot] ↔ later = true ∧ Word.sma ∈ ws := by
  cases later <;> by_cases hs : Word.sma ∈ ws <;> simp [directives, hf, hs]

-- coverage: 3.3.166 | respectfulRequest | In a respectful request sma displaces ling and preserves lot independently of the delay.
theorem respectfulRequest (later : Bool) (ws : List Word) :
    (Affix.finite .ling ∈ directives .request later ws ↔ Word.sma ∉ ws) ∧
    Affix.finite .lot ∈ directives .request later ws := by
  by_cases hs : Word.sma ∈ ws <;> simp [directives, directiveSense, hs]

/-- Only the tumun versus liṅ contrast. The Kāśikā invokes praiṣa etc.
here to exclude the descriptive use of kāla. Its separate lyuṭ construction
(e.g. a genitive action noun) is outside this comparison. -/
def timeConstruction (f : Force) (ws : List Word) : List Affix :=
  if directiveSense f = true ∧ (.kala ∈ ws ∨ .samaya ∈ ws ∨ .vela ∈ ws) then
    if .yad ∈ ws then [.finite .ling] else [.tumun]
  else []

-- coverage: 3.3.167 | timeInfinitive | Tumun needs a time word in a directive reading and no accompanying yad.
theorem timeInfinitive (f : Force) (ws : List Word) :
    Affix.tumun ∈ timeConstruction f ws ↔
      (directiveSense f = true ∧ (.kala ∈ ws ∨ .samaya ∈ ws ∨ .vela ∈ ws)) ∧
      Word.yad ∉ ws := by
  unfold timeConstruction
  split
  · rename_i h
    by_cases hy : Word.yad ∈ ws <;> simp [h, hy]
  · rename_i h
    simp [h]

-- coverage: 3.3.168 | timeWithYad | Adding yad replaces tumun by ling in the licensed time construction only.
theorem timeWithYad (f : Force) (ws : List Word) :
    Affix.finite .ling ∈ timeConstruction f ws ↔
      (directiveSense f = true ∧ (.kala ∈ ws ∨ .samaya ∈ ws ∨ .vela ∈ ws)) ∧
      Word.yad ∈ ws := by
  unfold timeConstruction
  split
  · rename_i h
    by_cases hy : Word.yad ∈ ws <;> simp [h, hy]
  · rename_i h
    simp [h]

example : timeConstruction .assertion [.kala] = [] ∧
    timeConstruction .due [.yad] = [] ∧
    timeConstruction .due [.kala, .yad] = [.finite .ling] ∧
    timeConstruction .due [.kala, .yadi] = [.tumun] := by decide

/-- A list of possible readings allows a union of independent analyses.
Only ordinary patient kṛtyas are modelled, leaving aside exceptional
agentive kṛtyas discussed at 3.3.171. Necessity is a semantic qualification,
so the analysis does not demand a separate word avaśyam. -/
inductive Reading where
  | worthy | necessity | debt | ability
  deriving DecidableEq, Repr

inductive Focus where
  | agent | patient | predication
  deriving DecidableEq, Repr

def offer (p : Prop) [Decidable p] (a : Affix) : List Affix :=
  if p then [a] else []

@[simp] theorem mem_offer (p : Prop) [Decidable p] (a b : Affix) :
    b ∈ offer p a ↔ p ∧ b = a := by
  by_cases h : p <;> simp [offer, h]

def modal (rs : List Reading) : Focus → List Affix
  | .agent =>
      offer (.worthy ∈ rs) .trc ++ offer (.necessity ∈ rs ∨ .debt ∈ rs) .nini
  | .patient =>
      offer (.worthy ∈ rs ∨ .ability ∈ rs ∨ .necessity ∈ rs ∨ .debt ∈ rs) .krtya
  | .predication =>
      offer (.worthy ∈ rs ∨ .ability ∈ rs) (.finite .ling)

-- coverage: 3.3.169 | worthyAlternatives | A worthy reading is exactly what allows the agent trc with patient krtya and finite ling alternatives.
theorem worthyAlternatives (rs : List Reading) :
    (Affix.trc ∈ modal rs .agent ∧ Affix.krtya ∈ modal rs .patient ∧
      Affix.finite .ling ∈ modal rs .predication) ↔ Reading.worthy ∈ rs := by
  constructor
  · intro h
    simpa [modal] using h.1
  · intro h
    simp [modal, h]

-- coverage: 3.3.170 | niniQualification | Only necessity and indebtedness contribute nini, and only when expressing the agent.
theorem niniQualification (rs : List Reading) (focus : Focus) :
    Affix.nini ∈ modal rs focus ↔
      focus = .agent ∧ (Reading.necessity ∈ rs ∨ .debt ∈ rs) := by
  cases focus <;> simp [modal]

-- coverage: 3.3.171 | obligationAlternatives | Necessity and debt keep patient krtya available alongside the agentive nini choice.
theorem obligationAlternatives (rs : List Reading) :
    (Affix.krtya ∈ modal rs .patient ∧ Affix.nini ∈ modal rs .agent) ↔
      Reading.necessity ∈ rs ∨ Reading.debt ∈ rs := by
  constructor
  · intro h
    exact ((niniQualification rs .agent).mp h.2).2
  · intro h
    simp [modal, h]

-- coverage: 3.3.172 | abilityAlternatives | Excluding worthiness, ability distinguishes finite ling plus patient krtya from obligation alone.
theorem abilityAlternatives (rs : List Reading) (hw : Reading.worthy ∉ rs) :
    (Affix.finite .ling ∈ modal rs .predication ∧ Affix.krtya ∈ modal rs .patient)
      ↔ Reading.ability ∈ rs := by
  constructor
  · intro h
    simpa [modal, hw] using h.1
  · intro h
    simp [modal, h]

example : modal [.debt] .predication = [] ∧ modal [.ability] .agent = [] ∧
    modal [.worthy, .debt] .agent = [.trc, .nini] := by decide

inductive Use where
  | clause | properName | ordinaryNoun
  deriving DecidableEq, Repr

/-- Goal identifiers distinguish a desired but unrealized outcome from an
already attained one. In the naming branch the whole expression is a name.
The kta decision concerns this benedictive use only. -/
def benediction (wanted attained : List Nat) (goal : Nat) (u : Use) : List Affix :=
  if goal ∈ wanted ∧ goal ∉ attained then
    match u with
    | .clause => [.finite .ling, .finite .lot]
    | .properName => [.ktic, .kta]
    | .ordinaryNoun => []
  else []

-- coverage: 3.3.173 | benedictiveClause | Clausal ling and lot are alternatives for an intended blessing concerning an unattained desired goal.
theorem benedictiveClause (wanted attained : List Nat) (g : Nat) :
    benediction wanted attained g .clause = [.finite .ling, .finite .lot] ↔
    g ∈ wanted ∧ g ∉ attained := by
  unfold benediction
  split <;> rename_i h <;> simp [h]

-- coverage: 3.3.174 | benedictiveName | Both ktic and kta in the blessing analysis require a name and an as yet unrealized goal.
theorem benedictiveName (wanted attained : List Nat) (g : Nat) (u : Use) :
    (Affix.ktic ∈ benediction wanted attained g u ∧
      Affix.kta ∈ benediction wanted attained g u) ↔
    (g ∈ wanted ∧ g ∉ attained) ∧ u = .properName := by
  unfold benediction
  split
  · rename_i h
    cases u <;> simp [h]
  · rename_i h
    simp [h]

example : benediction [4, 5] [5] 5 .clause = [] ∧
    benediction [4, 5] [5] 4 .ordinaryNoun = [] := by decide

/-- The input begins at the relevant preverb particle. A following sma
must immediately follow māṅ in this normalized local sequence. -/
def prohibit (ws : List Word) (prior : List Lakara) : List Lakara :=
  match ws with
  | .mang :: rest =>
      if rest.head? = some .sma then [.lung, .lang] else [.lung]
  | _ => prior

-- coverage: 3.3.175 | prohibitOverride | Mang with no immediately following sma replaces arbitrary prior lakara choices by lung alone.
theorem prohibitOverride (ws : List Word) (prior : List Lakara)
    (h : ws.head? ≠ some .sma) (l : Lakara) :
    l ∈ prohibit (.mang :: ws) prior ↔ l = .lung := by
  simp [prohibit, h]

-- coverage: 3.3.176 | followingSma | Lang is added exactly for sma immediately after mang, with lung retained in both branches.
theorem followingSma (ws : List Word) (prior : List Lakara) :
    (Lakara.lang ∈ prohibit (.mang :: ws) prior ↔ ws.head? = some .sma) ∧
    Lakara.lung ∈ prohibit (.mang :: ws) prior := by
  by_cases h : ws.head? = some .sma <;> simp [prohibit, h]

example : prohibit [.otherMa, .sma] [.lot] = [.lot] ∧
    prohibit [.mang, .other, .sma] [.lot, .lat] = [.lung] := by decide

/-! ### Dependence and time -/

inductive Time where
  | past | present | future
  deriving DecidableEq, Repr

structure Anchor where
  id : Nat
  time : Time
  deriving DecidableEq, Repr

structure Modifier where
  governor : Option Nat
  defaultTime : Time
  deriving DecidableEq, Repr

/-- A modifier is interpreted at the time of the action it qualifies.
The governor key encodes the direction of the viśeṣaṇa–viśeṣya link.
DefaultTime describes the affix's usual value, not an event chronology. -/
def interpret (m : Modifier) (a : Anchor) : Time :=
  if m.governor = some a.id then a.time else m.defaultTime

-- coverage: 3.4.1 | reconcileTime | Distinct default and head times agree under interpretation exactly when the modifier is attached to this head.
theorem reconcileTime (m : Modifier) (a : Anchor) (different : m.defaultTime ≠ a.time) :
    interpret m a = a.time ↔ m.governor = some a.id := by
  by_cases h : m.governor = some a.id <;> simp [interpret, h, different]

/-- Compare kṛtaḥ ... śvo bhavitā and the present-based possession
description gomān with a past head, alongside an unrelated head. -/
example : interpret ⟨some 2, .past⟩ ⟨2, .future⟩ = .future ∧
    interpret ⟨some 3, .present⟩ ⟨3, .past⟩ = .past ∧
    interpret ⟨some 3, .present⟩ ⟨2, .past⟩ = .present := by decide

/-! ### Repeated action and coordination

The sample lexicon and the choice of pada are limited to the senses in
the Kāśikā examples. The abbreviations lu, adhi, wander and consume
represent lū, adhi-i, aṭ and abhy-ava-hṛ. An argument key distinguishes
two occurrences such as walking to different places.
-/

inductive Root where
  | lu | chid | adhi | path | wander | bhuj | pa | khad | consume
  deriving DecidableEq, Repr

inductive Pada where
  | parasmai | atmane
  deriving DecidableEq, Repr

def pada : Root → Pada
  | .adhi | .bhuj => .atmane
  | _ => .parasmai

structure Action where
  root : Root
  argument : Nat
  deriving DecidableEq, Repr

inductive Person where
  | speaker | addressee | third
  deriving DecidableEq, Repr

inductive Count where
  | singular | dual | plural
  deriving DecidableEq, Repr

structure Slot where
  person : Person
  number : Count
  deriving DecidableEq, Repr

def secondPlural : Slot := ⟨.addressee, .plural⟩

structure FiniteVerb where
  root : Root
  slot : Slot
  time : Time
  deriving DecidableEq, Repr

inductive Ending where
  | hi | sva | ta | dhvam
  deriving DecidableEq, Repr

def replacement : Pada → Ending
  | .parasmai => .hi
  | .atmane => .sva

def retained : Pada → Ending
  | .parasmai => .ta
  | .atmane => .dhvam

inductive Mark where
  | ordinary (slot : Slot) (time : Time)
  | lot (ending : Ending)
  deriving DecidableEq, Repr

structure Clause where
  preliminary : List (Action × Mark)
  following : FiniteVerb
  deriving DecidableEq, Repr

/-- Only uniform choices across the members of a coordinated group are
generated. The repeated action is displayed twice as in the examples,
independently of the actual number of occurrences. -/
inductive Plan where
  | ordinary | substitute | retainPlural
  deriving DecidableEq, Repr

def lotPlans (s : Slot) : List Plan :=
  .substitute :: (if s = secondPlural then [.retainPlural] else [])

def mark (p : Plan) (v : FiniteVerb) (a : Action) : Mark :=
  match p with
  | .ordinary => .ordinary v.slot v.time
  | .substitute => .lot (replacement (pada a.root))
  | .retainPlural => .lot (retained (pada a.root))

def realize (v : FiniteVerb) (xs : List Action) (p : Plan) : Clause :=
  ⟨xs.map (fun a => (a, mark p v a)), v⟩

/-- There is one initial performance. Further performances or intensity
give the two readings of kriyāsamabhihāra. -/
def iterated (a : Action) (further : Nat) (intense : Bool) (v : FiniteVerb) :
    List Clause :=
  if (further > 0 ∨ intense = true) ∧ a.root = v.root then
    (lotPlans v.slot).map (realize v [a, a])
  else []

-- coverage: 3.4.2 | iterationEndings | Repetition or intensity with a matching follower yields pada-sensitive hi or sva and optional ta or dhvam only in second plural.
theorem iterationEndings (a : Action) (n : Nat) (intense : Bool)
    (v : FiniteVerb) (e : Ending) :
    Clause.mk [(a, .lot e), (a, .lot e)] v ∈ iterated a n intense v ↔
      ((n > 0 ∨ intense = true) ∧ a.root = v.root) ∧
      (e = replacement (pada a.root) ∨
        (v.slot = secondPlural ∧ e = retained (pada a.root))) := by
  unfold iterated
  split
  · rename_i h
    simp only [h, true_and]
    by_cases hp : v.slot = secondPlural <;> simp [lotPlans, hp, realize, mark, h.2]
  · rename_i h
    simp only [h, false_and, List.not_mem_nil]

-- coverage: 3.4.4 | sameRootFollower | For a repeated action a clause exists exactly when the following verb uses the identical root.
theorem sameRootFollower (a : Action) (v : FiniteVerb) :
    iterated a 1 false v ≠ [] ↔ a.root = v.root := by
  by_cases h : a.root = v.root <;> simp [iterated, h, lotPlans]

example : iterated ⟨.lu, 2⟩ 1 false ⟨.chid, secondPlural, .past⟩ = [] ∧
    iterated ⟨.adhi, 3⟩ 1 false ⟨.path, secondPlural, .present⟩ = [] ∧
    iterated ⟨.adhi, 3⟩ 0 false ⟨.adhi, secondPlural, .future⟩ = [] := by decide

example : (iterated ⟨.adhi, 3⟩ 0 true ⟨.adhi, secondPlural, .future⟩).map
    (fun c => c.preliminary.map Prod.snd) =
      [[.lot .sva, .lot .sva], [.lot .dhvam, .lot .dhvam]] := by decide

/-- Restricted semantic inclusion. A single root can generalize across
different objects. The sample also groups eating, drinking and chewing
under abhyavahāra. No other lexical hierarchy is assumed. -/
def covers (general specific : Root) : Bool :=
  decide (general = specific ∨
    (general = .consume ∧ specific ∈ [.bhuj, .pa, .khad]))

/-- A nontrivial group is represented with two distinct actions first.
This permits arbitrary further actions. -/
def properGroup (a b : Action) (more : List Action) (r : Root) : Bool :=
  decide (a ≠ b) && (a :: b :: more).all (fun x => covers r x.root)

def coordinated (a b : Action) (more : List Action) (v : FiniteVerb) :
    List Clause :=
  if properGroup a b more v.root then
    (.ordinary :: lotPlans v.slot).map (realize v (a :: b :: more))
  else []

-- coverage: 3.4.3 | coordinationOptions | In a licensed group ordinary and substituted lot realizations coexist, with a third uniform choice in the second plural.
theorem coordinationOptions (a b : Action) (more : List Action) (v : FiniteVerb)
    (hg : properGroup a b more v.root = true) :
    realize v (a :: b :: more) .ordinary ∈ coordinated a b more v ∧
    realize v (a :: b :: more) .substitute ∈ coordinated a b more v ∧
    (coordinated a b more v).length = (if v.slot = secondPlural then 3 else 2) := by
  by_cases hp : v.slot = secondPlural <;> simp [coordinated, hg, lotPlans, hp]

-- coverage: 3.4.5 | generalFollower | For two distinct initial actions the following verb must cover every action, including arbitrarily many additional ones.
theorem generalFollower (a b : Action) (more : List Action) (v : FiniteVerb) :
    coordinated a b more v ≠ [] ↔
      a ≠ b ∧ ∀ x ∈ a :: b :: more, covers v.root x.root = true := by
  have h : coordinated a b more v ≠ [] ↔ properGroup a b more v.root = true := by
    by_cases hg : properGroup a b more v.root = true <;> simp [coordinated, hg]
  rw [h]
  simp only [properGroup, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]

/-- A mixed group uses the individual padas even with one following verb. -/
example :
    (coordinated ⟨.bhuj, 1⟩ ⟨.pa, 2⟩ [⟨.khad, 3⟩]
      ⟨.consume, secondPlural, .present⟩).map (fun c => c.preliminary.map Prod.snd) =
    [[.ordinary secondPlural .present, .ordinary secondPlural .present,
        .ordinary secondPlural .present],
     [.lot .sva, .lot .hi, .lot .hi],
     [.lot .dhvam, .lot .ta, .lot .ta]] := by decide

example :
    coordinated ⟨.bhuj, 1⟩ ⟨.pa, 2⟩ [⟨.khad, 3⟩] ⟨.bhuj, secondPlural, .past⟩ = [] ∧
    coordinated ⟨.bhuj, 1⟩ ⟨.pa, 2⟩ [⟨.lu, 3⟩] ⟨.consume, secondPlural, .past⟩ = [] ∧
    coordinated ⟨.wander, 1⟩ ⟨.wander, 1⟩ [] ⟨.wander, secondPlural, .past⟩ = [] ∧
    coordinated ⟨.wander, 1⟩ ⟨.wander, 2⟩ [] ⟨.wander, secondPlural, .past⟩ ≠ [] := by
  decide

/-! ### Optional Vedic alternatives -/

inductive Register where
  | ordinary | vedic
  deriving DecidableEq, Repr

/-- The normal choices are supplied externally. As in 3.4.1 the link is
a directed syntactic dependency. No equality of time labels is required. -/
def vedicTenses (r : Register) (m : Modifier) (a : Anchor) (base : List Lakara) :
    List Lakara :=
  base ++ (if r = .vedic ∧ m.governor = some a.id then [.lung, .lang, .lit] else [])

-- coverage: 3.4.6 | optionalTenses | A linked Vedic context adds lung, lang and lit irrespective of time while preserving all ordinary alternatives.
theorem optionalTenses (r : Register) (m : Modifier) (a : Anchor)
    (base : List Lakara) (l : Lakara) :
    l ∈ vedicTenses r m a base ↔
      l ∈ base ∨ ((r = .vedic ∧ m.governor = some a.id) ∧ l ∈ [.lung, .lang, .lit]) := by
  unfold vedicTenses
  split <;> rename_i h <;> simp only [List.mem_append, h, true_and, false_and,
    List.not_mem_nil, or_false]

/-- The input is the live alternatives for a single meaning, before any
later special rule such as 3.4.8. A live liṅ choice supplies liṅ-artha. -/
def vedicMood (r : Register) (base : List Affix) : List Affix :=
  base ++ offer (r = .vedic ∧ .finite .ling ∈ base) (.finite .letVedic)

-- coverage: 3.4.7 | optionalLet | In Vedic speech an available ling choice enables let without suppressing the prior choices.
theorem optionalLet (r : Register) (base : List Affix) (x : Affix) :
    x ∈ vedicMood r base ↔
      x ∈ base ∨ ((r = .vedic ∧ Affix.finite .ling ∈ base) ∧ x = .finite .letVedic) := by
  simp only [vedicMood, List.mem_append, mem_offer]

/-- Composing 3.3.167–168 with 3.4.7 tests all the lexical and semantic
conditions together. Neither the time noun nor the Vedic register alone
supplies a liṅ meaning. -/
theorem vedicTimeClause (r : Register) (f : Force) (ws : List Word) :
    Affix.finite .letVedic ∈ vedicMood r (timeConstruction f ws) ↔
      r = .vedic ∧
      ((directiveSense f = true ∧ (.kala ∈ ws ∨ .samaya ∈ ws ∨ .vela ∈ ws)) ∧
       Word.yad ∈ ws) := by
  have absent : Affix.finite .letVedic ∉ timeConstruction f ws := by
    unfold timeConstruction
    split
    · split <;> simp
    · simp
  simp only [optionalLet, absent, timeWithYad, and_true, false_or]

example : vedicTenses .vedic ⟨some 1, .present⟩ ⟨1, .future⟩ [.lat] =
      [.lat, .lung, .lang, .lit] ∧
    vedicTenses .vedic ⟨none, .present⟩ ⟨1, .future⟩ [.lat] = [.lat] ∧
    vedicMood .ordinary (timeConstruction .due [.samaya, .yad]) = [.finite .ling] ∧
    vedicMood .vedic (timeConstruction .due [.samaya]) = [.tumun] ∧
    vedicMood .vedic (timeConstruction .due [.samaya, .yad]) =
      [.finite .ling, .finite .letVedic] := by decide

end Panini.Batch.B057
