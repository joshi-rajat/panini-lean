import Std

/-!
# Aṣṭādhyāyī 3.2.112–131 • past readings and present participles

This is a local selector of lakāras and kṛt affixes. Lists give alternatives,
with no ranking implied by their order. A discourse analysis, intended
temporal distinctions, root identity, pada and semantic roles are inputs.
There is no parsing, stem formation, accent assignment or inflection.

Sources
* Numbering and sūtra text follow the pinned data, entries 881–900.
  https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
* Kāśikāvṛtti, ad 3.2.110–131, especially the paired examples at 114,
  the controls at 117, 120 and 122, and the contrast at 126.
  https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/द्वितीयः_पादः
* Padamañjarī, ad 3.2.112–114, 120, 124–131. Used for the memory sense,
  the special status of address, the past nanu example, and the distinction
  between the substitutions and the independent suffixes from 128 onward.
  https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
* Pada choice for replacements, 1.4.99–100 and 3.2.124
  https://ashtadhyayi.com/sutraani/3/2/124
  https://www.learnsanskrit.org/vyakarana/krt/shatr-and-shanac/
* Nyāsa on the agent restriction and iṅ/dhāri
  https://ashtadhyayi.com/sutraani/3/2/128
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.130.htm
-/

namespace Panini.Batch.B045

/-- Distinguish lakāra from the time the speaker is describing. -/
inductive Lakara where
  | lung | lang | lit | lrt | lat
  deriving DecidableEq, Repr

open Lakara

/-- The general past of 3.2.110 or an expressly pre-today past (3.2.111).
Directness concerns the speaker's awareness, independently of person.
No exceptional liṭ for emphatic denial is considered here. -/
inductive Past where
  | general | directEarlier | indirectEarlier
  deriving DecidableEq, Repr

def Past.ordinary : Past → Lakara
  | .general => lung
  | .directEarlier => lang
  | .indirectEarlier => lit

/-! ### 3.2.112–114 • recalled events

The memory construction here is restricted to direct recollection.
The word yad in 113 is a complementizer. A second event is relevant in
114 when the first serves to recall the second. The selector concerns
one recalled predicate and makes no claim about mixing lakāras in a pair.
-/

inductive Cue where
  | abhijanasi | smarasi | budhyase (memorySense : Bool)
  deriving DecidableEq, Repr

def Cue.reminds : Cue → Bool
  | .abhijanasi | .smarasi => true
  | .budhyase memorySense => memorySense

inductive Continuation where
  | single | cuesFurtherEvent
  deriving DecidableEq, Repr

def recollection (earlier : Bool) (cue : Cue) (yad : Bool) (next : Continuation) :
    List Lakara :=
  let past : Past := if earlier then .directEarlier else .general
  if earlier && cue.reminds then
    if next == .cuesFurtherEvent then [lrt, past.ordinary]
    else if yad then [past.ordinary] else [lrt]
  else [past.ordinary]

-- coverage: 3.2.112 | simpleRecall | Direct recall without yad licenses lrt precisely for earlier past and a memory reading in the cue sample.
theorem simpleRecall (earlier : Bool) (cue : Cue) :
    recollection earlier cue false .single = [lrt] ↔
      earlier = true ∧ cue.reminds = true := by
  cases earlier <;> cases cue with
  | budhyase m => cases m <;> decide
  | _ => decide

-- coverage: 3.2.113 | complementBlocks | With yad, simple direct recollection retains the ordinary past form for either temporal reading.
theorem complementBlocks (earlier : Bool) (cue : Cue) :
    recollection earlier cue true .single =
      [(if earlier then Past.directEarlier else Past.general).ordinary] ∧
    lrt ∉ recollection earlier cue true .single := by
  cases earlier <;> cases cue with
  | budhyase m => cases m <;> decide
  | _ => decide

-- coverage: 3.2.114 | linkedRecall | Earlier direct recollection offers both lrt and lang exactly for a further event recalled through the first, with or without yad.
theorem linkedRecall (cue : Cue) (yad : Bool) (next : Continuation) :
    recollection true cue yad next = [lrt, lang] ↔
      cue.reminds = true ∧ next = .cuesFurtherEvent := by
  cases yad <;> cases next <;> cases cue with
  | budhyase m => cases m <;> decide
  | _ => decide

/-- The same predicate in another sense cannot activate the exception. -/
example : recollection true (.budhyase false) false .cuesFurtherEvent = [lang] := by
  decide

/-! ### 3.2.115–119, 122 • narration

Consider a plain declaration or question, ha or śaśvat alone, or a
combination of purā and sma. Combinations between these three groups are
outside this fragment. Recency describes the *event asked about*. We use
no fixed chronological threshold. For purā without sma the otherwise
applicable form survives alongside the two special options.
-/

inductive Emphasis where
  | ha | sasvat
  deriving DecidableEq, Repr

inductive Narrative where
  | plain (question recent : Bool)
  | marked (word : Emphasis)
  | temporal (pura sma : Bool)
  deriving DecidableEq, Repr

def narrate (past : Past) (style : Narrative) : List Lakara :=
  if past == .general then [past.ordinary]
  else
    match style with
    | .temporal pura sma =>
        if sma then [lat]
        else if pura then [lung, lat, past.ordinary]
        else [past.ordinary]
    | .marked _ =>
        if past == .indirectEarlier then [lang, past.ordinary] else [past.ordinary]
    | .plain question recent =>
        if past == .indirectEarlier && question && recent then [lang, past.ordinary]
        else [past.ordinary]

-- coverage: 3.2.115 | unmarkedPerfect | In a plain past statement lit singles out the indirect pre-today reading, regardless of recency.
theorem unmarkedPerfect (past : Past) (recent : Bool) :
    lit ∈ narrate past (.plain false recent) ↔ past = .indirectEarlier := by
  cases past <;> cases recent <;> decide

-- coverage: 3.2.116 | markedOption | Ha and sasvat each add lang to lit exactly for an indirect earlier event in the narrative sample.
theorem markedOption (past : Past) (word : Emphasis) :
    narrate past (.marked word) = [lang, lit] ↔ past = .indirectEarlier := by
  cases past <;> cases word <;> decide

-- coverage: 3.2.117 | recentQuestion | The plain two-form choice requires both a question and a recent indirect pre-today event.
theorem recentQuestion (past : Past) (question recent : Bool) :
    narrate past (.plain question recent) = [lang, lit] ↔
      past = .indirectEarlier ∧ question = true ∧ recent = true := by
  cases past <;> cases question <;> cases recent <;> decide

-- coverage: 3.2.118 | indirectSma | Sma displaces lit in indirect earlier narration even with pura.
theorem indirectSma (pura : Bool) :
    narrate .indirectEarlier (.temporal pura true) = [lat] ∧
    lit ∈ narrate .indirectEarlier (.temporal pura false) := by
  cases pura <;> decide

-- coverage: 3.2.119 | directSma | Sma also displaces lang in direct earlier narration, with the general past outside this extension.
theorem directSma (pura : Bool) :
    narrate .directEarlier (.temporal pura true) = [lat] ∧
    lang ∈ narrate .directEarlier (.temporal pura false) ∧
    narrate .general (.temporal pura true) = [lung] := by
  cases pura <;> decide

-- coverage: 3.2.122 | puraWithoutSma | In earlier narration pura adds lung and lat to the ordinary form only without sma.
theorem puraWithoutSma (past : Past) (pura sma : Bool) :
    narrate past (.temporal pura sma) = [lung, lat, past.ordinary] ↔
      past ≠ .general ∧ pura = true ∧ sma = false := by
  cases past <;> cases pura <;> cases sma <;> decide

/-! ### 3.2.120–121 • a reply about a just-completed action

The pinned data's anuvṛtti field carries anadyatane into 120–121.
Here we follow the Kāśikā's explicit bhūtasāmānya reading and its luṅ
examples. Restrict the sample further to the immediate context discussed
in the Padamañjarī. The prior question and the answering function are
independently checked. This isolates the reply exception from narratives.
-/

inductive Particle where
  | nanu | na | nu | absent
  deriving DecidableEq, Repr

def reply (questionBefore answersIt : Bool) (word : Particle) : List Lakara :=
  let ordinary := Past.general.ordinary
  if questionBefore && answersIt then
    match word with
    | .nanu => [lat]
    | .na | .nu => [lat, ordinary]
    | .absent => [ordinary]
  else [ordinary]

-- coverage: 3.2.120 | nanuReply | In the immediate past dialogue sample nanu requires lat only in an actual answer to a preceding question.
theorem nanuReply (q a : Bool) (w : Particle) :
    reply q a w = [lat] ↔ q = true ∧ a = true ∧ w = .nanu := by
  cases q <;> cases a <;> cases w <;> decide

-- coverage: 3.2.121 | optionalReply | Na or nu preserves lung alongside lat precisely in such replies.
theorem optionalReply (q a : Bool) (w : Particle) :
    reply q a w = [lat, lung] ↔ q = true ∧ a = true ∧ (w = .na ∨ w = .nu) := by
  cases q <;> cases a <;> cases w <;> decide

/-- A word on its own, even nanu, cannot introduce this past laṭ. -/
theorem noUnpromptedLat (w : Particle) (a : Bool) :
    lat ∉ reply false a w := by
  simp [reply, Past.ordinary]

/-! ### 3.2.123–127 • an ongoing event and the two substitutes

A single uninterrupted occurrence is represented by a half-open interval.
A tick at the start belongs to the event, one at completion does not.
Outside it, this particular rule has no output. The past uses of laṭ
above are independent of this temporal test.

For 124–126 the input is a syntactic site, with numerical identifiers for
referents. Address is a first-case use. The second kind of site is a
same-subject nominative construction. Mere coordination and links to
substances or qualities do not suffice. We omit exceptional nominative
uses (including san brāhmaṇaḥ), compounds, and further vārttikas.
Retaining a lakāra indicates that this local substitution has not applied.
-/

structure Event where
  start : Nat
  finish : Nat
  deriving DecidableEq, Repr

def Event.ongoing (e : Event) (now : Nat) : Bool :=
  decide (e.start ≤ now ∧ now < e.finish)

def ordinaryPresent (e : Event) (now : Nat) : Option Lakara :=
  if e.ongoing now then some lat else none

-- coverage: 3.2.123 | presentExactly | The ordinary present selector emits lat exactly from the start to just before completion of one continuous event.
theorem presentExactly (e : Event) (now : Nat) (l : Lakara) :
    ordinaryPresent e now = some l ↔ (e.start ≤ now ∧ now < e.finish) ∧ l = lat := by
  by_cases h : e.start ≤ now ∧ now < e.finish <;>
    simp [ordinaryPresent, Event.ongoing, h, eq_comm]

theorem completionExcluded (e : Event) : ordinaryPresent e e.finish = none := by
  simp [ordinaryPresent, Event.ongoing]

inductive Pada where
  | parasmai | atmane
  deriving DecidableEq, Repr

/-- Distinguish śānac, śānan and cānaś even when they resemble one another
after the markers have been removed. -/
inductive Affix where
  | satr | sanac | sanan | canas
  deriving DecidableEq, Repr

def participle : Pada → Affix
  | .parasmai => .satr
  | .atmane => .sanac

inductive Nominal where
  | first (address : Bool)
  | accusative | instrumental | dative | ablative | genitive | locative
  deriving DecidableEq, Repr

def Nominal.nonFirst : Nominal → Bool
  | .first _ => false
  | _ => true

inductive Relation where
  | sign | cause | coordination
  deriving DecidableEq, Repr

inductive Target where
  | action | substance | quality
  deriving DecidableEq, Repr

inductive Site where
  | agrees (head : Nat) (nominal : Nominal)
  | linked (relation : Relation) (target : Target)
  deriving DecidableEq, Repr

def Site.trigger (bearer : Nat) : Site → Bool
  | .agrees head c => bearer == head && (c.nonFirst || c == .first true)
  | .linked r t => (r == .sign || r == .cause) && t == .action

inductive Outcome where
  | retained (l : Lakara)
  | replaced (affix : Affix)
  deriving DecidableEq, Repr

/-- Apply just the laṭ substitution, leaving unrelated inputs untouched. -/
def replaceLat (p : Pada) (bearer : Nat) (site : Site) (l : Lakara) : Outcome :=
  if l == lat && site.trigger bearer then .replaced (participle p)
  else .retained l

-- coverage: 3.2.124 | obliqueAgreement | A non-first-case head licenses the pada-specific replacement of lat exactly under coreference.
theorem obliqueAgreement (bearer head : Nat) (c : Nominal) (p : Pada)
    (hc : c.nonFirst = true) :
    replaceLat p bearer (.agrees head c) lat = .replaced (participle p) ↔
      bearer = head := by
  by_cases h : bearer = head <;> simp [replaceLat, Site.trigger, hc, h]

-- coverage: 3.2.125 | firstCaseAddress | In ordinary first-case agreement the vocative extension applies exactly to an addressed coreferent.
theorem firstCaseAddress (bearer head : Nat) (address : Bool) (p : Pada) :
    replaceLat p bearer (.agrees head (.first address)) lat = .replaced (participle p) ↔
      bearer = head ∧ address = true := by
  by_cases h : bearer = head <;> cases address <;>
    simp [replaceLat, Site.trigger, Nominal.nonFirst, h]

-- coverage: 3.2.126 | linkedAction | A same-subject link licenses replacement for a sign or cause of an action, excluding mere coordination and other targets.
theorem linkedAction (bearer : Nat) (r : Relation) (t : Target) (p : Pada) :
    replaceLat p bearer (.linked r t) lat = .replaced (participle p) ↔
      (r = .sign ∨ r = .cause) ∧ t = .action := by
  cases r <;> cases t <;> simp [replaceLat, Site.trigger]

/-- The sat designation can be tested from the affix alone. Here it is
used only on replacements. No rule deriving future forms is assumed. -/
def Affix.sat : Affix → Bool
  | .satr | .sanac => true
  | .sanan | .canas => false

def Outcome.sat : Outcome → Bool
  | .retained _ => false
  | .replaced a => a.sat

theorem satRange (a : Affix) : a.sat = true ↔ ∃ p, participle p = a := by
  constructor
  · cases a with
    | satr => exact fun _ => ⟨.parasmai, rfl⟩
    | sanac => exact fun _ => ⟨.atmane, rfl⟩
    | _ => simp [Affix.sat]
  · rintro ⟨p, rfl⟩
    cases p <;> rfl

-- coverage: 3.2.127 | satAfterReplacement | Both pada outputs bear sat exactly when this replacement succeeds, independently of temporal reference.
theorem satAfterReplacement (p : Pada) (bearer : Nat) (site : Site) (l : Lakara) :
    (replaceLat p bearer site l).sat = true ↔ l = lat ∧ site.trigger bearer = true := by
  by_cases h : site.trigger bearer = true <;> cases l <;> cases p <;>
    simp [replaceLat, Outcome.sat, Affix.sat, participle, h]

/-- Compose the ordinary temporal selector with syntactic substitution. -/
def presentAt (e : Event) (now : Nat) (p : Pada) (bearer : Nat) (site : Site) :
    Option Outcome :=
  (ordinaryPresent e now).map (replaceLat p bearer site)

theorem presentSat (e : Event) (now : Nat) (p : Pada) (bearer : Nat) (site : Site) :
    (presentAt e now p bearer site).map Outcome.sat = some true ↔
      (e.start ≤ now ∧ now < e.finish) ∧ site.trigger bearer = true := by
  by_cases h : e.start ≤ now ∧ now < e.finish <;>
    simp [presentAt, ordinaryPresent, Event.ongoing, h, satAfterReplacement]

/-- The Padamañjarī on 124 and 127 allows both pada choices for the
past nanu reply with māṃ, at the abstract stage of kurvantam/kurvāṇam. -/
theorem pastReplySat (p : Pada) (me : Nat) :
    (reply true true .nanu).map
      (fun l => (replaceLat p me (.agrees me .accusative) l).sat) = [true] := by
  simp [reply, satAfterReplacement, Site.trigger, Nominal.nonFirst]

example : presentAt ⟨3, 7⟩ 3 .parasmai 1 (.agrees 1 .accusative) =
    some (.replaced .satr) := by decide

example : presentAt ⟨3, 7⟩ 6 .atmane 1 (.agrees 1 .instrumental) =
    some (.replaced .sanac) := by decide

example : presentAt ⟨3, 7⟩ 6 .atmane 1 (.agrees 2 .instrumental) =
    some (.retained lat) := by decide

example : presentAt ⟨3, 7⟩ 6 .parasmai 1 (.linked .sign .quality) =
    some (.retained lat) := by decide

example : presentAt ⟨3, 7⟩ 7 .parasmai 1 (.linked .sign .action) = none := by decide

/-! ### 3.2.128–131 • suffixes supplied directly to the base

We follow the Kāśikā, Nyāsa and Padamañjarī on 128 in treating these
as agent-denoting suffixes in their own right. Thus the pada controlling
a laṭ substitute is irrelevant here. The sampled bases include adhi + iṅ
for study and dhāri for the causative base of dhṛ. The 129 readings
concern a disposition, a stage of life indicated by the action, or a
capacity. The effort and enemy conditions describe the agent.

The function gives candidate affixes of just these four rules. Each
membership theorem tests an independent license. No claims are made
about conflict resolution where multiple descriptions coincide.
-/

inductive Base where
  | pung | yaj | adhiIng | dhari | dvis | pac | vah | bhusa
  deriving DecidableEq, Repr

inductive Denotation where
  | agent | object | activity
  deriving DecidableEq, Repr

inductive Reading where
  | occurrence | disposition | stageOfLife | capacity
  deriving DecidableEq, Repr

structure Description where
  base : Base
  denotes : Denotation
  reading : Reading
  arduous : Bool
  enemy : Bool
  deriving DecidableEq, Repr

def Description.special (d : Description) : Affix → Bool
  | .sanan => d.base == .pung || d.base == .yaj
  | .canas =>
      d.reading == .disposition || d.reading == .stageOfLife || d.reading == .capacity
  | .satr =>
      ((d.base == .adhiIng || d.base == .dhari) && !d.arduous) ||
        (d.base == .dvis && d.enemy)
  | .sanac => false

def direct (e : Event) (now : Nat) (d : Description) : List Affix :=
  [Affix.sanan, .canas, .satr].filter fun f =>
    e.ongoing now && d.denotes == .agent && d.special f

/-- The shared temporal and semantic restriction. -/
def PresentAgent (e : Event) (now : Nat) (d : Description) : Prop :=
  (e.start ≤ now ∧ now < e.finish) ∧ d.denotes = .agent

private theorem directCriterion (e : Event) (now : Nat) (d : Description) (f : Affix) :
    f ∈ direct e now d ↔ PresentAgent e now d ∧ d.special f = true := by
  cases f <;> simp [direct, PresentAgent, Event.ongoing, Description.special]

-- coverage: 3.2.128 | directSanan | Sanan is available exactly for a present agent of pung or yaj in the sampled bases.
theorem directSanan (e : Event) (now : Nat) (d : Description) :
    .sanan ∈ direct e now d ↔ PresentAgent e now d ∧
      (d.base = .pung ∨ d.base = .yaj) := by
  simp [directCriterion, Description.special]

-- coverage: 3.2.129 | directCanas | Canas requires a present agent and a disposition, life-stage or capacity reading in the sample.
theorem directCanas (e : Event) (now : Nat) (d : Description) :
    .canas ∈ direct e now d ↔ PresentAgent e now d ∧
      (d.reading = .disposition ∨ d.reading = .stageOfLife ∨ d.reading = .capacity) := by
  simp [directCriterion, Description.special, or_assoc]

-- coverage: 3.2.130 | effortlessAgent | For adhi plus ing and for dhari direct satr requires a present agent who performs the action without difficulty.
theorem effortlessAgent (e : Event) (now : Nat) (d : Description)
    (base : d.base = .adhiIng ∨ d.base = .dhari) :
    .satr ∈ direct e now d ↔ PresentAgent e now d ∧ d.arduous = false := by
  rcases base with b | b <;> simp [directCriterion, Description.special, b]

-- coverage: 3.2.131 | enemyAgent | For dvis the agent must be an enemy, with no inherited ease condition.
theorem enemyAgent (e : Event) (now : Nat) (d : Description) (base : d.base = .dvis) :
    .satr ∈ direct e now d ↔ PresentAgent e now d ∧ d.enemy = true := by
  simp [directCriterion, Description.special, base]

theorem noDirectNonAgent (e : Event) (now : Nat) (d : Description)
    (h : d.denotes ≠ .agent) : direct e now d = [] := by
  simp [direct, h]

theorem noDirectAfterFinish (e : Event) (now : Nat) (d : Description)
    (h : e.finish ≤ now) : direct e now d = [] := by
  simp [direct, Event.ongoing, Nat.not_lt_of_ge h]

/-- Śānac in a laṭ replacement and śānan directly from yaj are distinct. -/
example :
    presentAt ⟨1, 5⟩ 2 .atmane 4 (.agrees 4 .accusative) = some (.replaced .sanac) ∧
    direct ⟨1, 5⟩ 2 ⟨.yaj, .agent, .occurrence, false, false⟩ = [.sanan] := by decide

/-- In the same way adhi + iṅ can give direct śatṛ despite its middle pada. -/
example :
    presentAt ⟨1, 5⟩ 2 .atmane 4 (.linked .cause .action) = some (.replaced .sanac) ∧
    direct ⟨1, 5⟩ 2 ⟨.adhiIng, .agent, .occurrence, false, false⟩ = [.satr] ∧
    direct ⟨1, 5⟩ 2 ⟨.adhiIng, .agent, .occurrence, true, false⟩ = [] := by decide

/-- Mere dislike does not supply the agent's enemy status. -/
example : direct ⟨1, 5⟩ 2 ⟨.dvis, .agent, .occurrence, false, false⟩ = [] := by decide

end Panini.Batch.B045
