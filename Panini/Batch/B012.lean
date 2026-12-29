import Std

/-!
# 1.3.73–92. Choice of the two pada series

Text and anuvṛtti from the pinned ashtadhyayi-com/data revision
1ad4bfdf66bf73763e4be689d37382e46288bfe4, entries 13073–13092.
The following sources supply the interpretation, examples and contrasts.

* [Kāśikāvṛtti on 1.3.72–92](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/)
* [Kāśikā and Siddhāntakaumudī on 1.3.77](https://ashtadhyayi.com/sutraani/1/3/77)
* [Kāśikā on 3.1.8–13](https://ashtadhyayi.com/kashika/10) for the nominal suffix contrasts
* [Siddhāntakaumudī, bhvādi](https://www.ashtadhyayi.com/kaumudi/43)
  and [Kāśikā, 1.3.91–92](https://ashtadhyayi.com/kashika/4) for the nested root groups

The result is a list of admissible ending series for ordinary kartari uses.
An empty list marks a construction outside that domain. We do not generate
surface endings or parse a sentence. The input supplies a lexical reading,
one preverb at most, and the intended beneficiary of the principal result.
Only readings without competing earlier rules are in scope. In particular
1.3.12 for ram and dyutādi and 1.3.72 for a few roots are local background
assumptions. Special senses, homonyms, other derivations and vārttika
extensions are excluded. No claim is made that every feature combination
is attested.
-/

namespace Panini.Batch.B012

inductive Pada where
  | parasmai | atmane
  deriving DecidableEq, Repr

open Pada

inductive Role where
  | agent | patient | process | karmaKartari
  deriving DecidableEq

/-- The third reading has the same beneficiary as the second, signalled
by another nearby word such as sva. -/
inductive Fruit where
  | other | agent | byWord
  deriving DecidableEq

inductive Basis where
  | residual | fruitDependent | fixedMiddle | optional
  deriving DecidableEq

def byFruit : Fruit → List Pada
  | .other => [parasmai]
  | .agent => [atmane]
  | .byWord => [parasmai, atmane]

def realize : Basis → Fruit → List Pada
  | .residual, _ => [parasmai]
  | .fruitDependent, f => byFruit f
  | .fixedMiddle, _ => [atmane]
  | .optional, _ => [parasmai, atmane]

inductive Preverb where
  | bare | apa | sam | ud | aa | anu | paraa | abhi | prati | ati | pra | pari | vi | upa | adhi
  deriving DecidableEq

inductive Topic where
  | grantha | ordinary
  deriving DecidableEq

inductive Valency where
  | transitive | intransitive
  deriving DecidableEq

/-- Ordinary transitive yam and jñā. For ram both valencies are distinguished.
The reading of mṛṣ is 'endure'. We do not extend 1.3.82 to vah. -/
inductive Simple where
  | vad | yam (topic : Topic) | jna | pac | kr | ksip | vah | mrs | ram (val : Valency) | ya

def simpleBasis (r : Simple) (p : Preverb) : Basis :=
  match r, p with
  | .vad, .apa | .yam .ordinary, .sam | .yam .ordinary, .ud
  | .yam .ordinary, .aa | .jna, .bare => .fruitDependent
  | .kr, .anu | .kr, .paraa | .ksip, .abhi | .ksip, .prati
  | .ksip, .ati | .vah, .pra | .mrs, .pari => .residual
  | .kr, _ | .ksip, _ | .vah, _ | .mrs, _ | .pac, _ => .fruitDependent
  | .ram _, .vi | .ram _, .aa | .ram _, .pari => .residual
  | .ram .intransitive, .upa => .optional
  | .ram .transitive, .upa => .residual
  | .ram _, _ => .fixedMiddle
  | _, _ => .residual

/-! ### Causatives

The semantic classes below are finite lexical readings. In particular bhuj
means 'eat', pā 'drink', vas 'dwell'. We omit ad and dheṭ. The frame stores
the arguments before adding ṇic. Its agent is the original actor, distinct
from the causer as a grammatical role. A previously causativized input is
considered only for the 1.3.88 contrast, exemplified by ā-ruh.
-/

inductive CRoot where
  | budh | yudh | nash | jan | iNg | pru | dru | sru
  | gr | ash | bhuj | cal | cup | kamp
  | aas | shii | shush | kr | pac | ruh
  | paa | dam | yam | yas | muh | ruc | nrt | vad | vas
  deriving DecidableEq

inductive Participant where
  | person | animal | thing
  deriving DecidableEq

structure Frame where
  subject : Participant
  object : Option Participant
  priorNic : Bool := false

def enumerated : CRoot → Bool
  | .budh | .yudh | .nash | .jan | .iNg | .pru | .dru | .sru => true
  | _ => false

inductive Sense where
  | ingestion | shaking | other
  deriving DecidableEq

def sense : CRoot → Sense
  | .gr | .ash | .bhuj | .paa => .ingestion
  | .cal | .cup | .kamp | .nrt => .shaking
  | _ => .other

def protectedRoot : CRoot → Preverb → Bool
  | .paa, _ | .dam, _ | .ruc, _ | .nrt, _ | .vad, _ | .vas, _
  | .yam, .aa | .yas, .aa | .muh, .pari => true
  | _, _ => false

def frameTrigger (x : Frame) : Bool :=
  !x.priorNic && x.object.isNone && x.subject != .thing

/-- 1.3.89 cancels the two general exceptions, restoring 1.3.74.
The independent lexical list of 1.3.86 takes priority over frame tests. -/
def causalBasis (r : CRoot) (p : Preverb) (x : Frame) : Basis :=
  if enumerated r then .residual
  else if protectedRoot r p then .fruitDependent
  else if sense r != .other || frameTrigger x then .residual
  else .fruitDependent

/-! ### Independent optionality in 1.3.90–92 -/

inductive NominalSuffix where
  | kyac | kyang | kyash
  deriving DecidableEq

/-- The 22-entry dyut through kṛp sequence in the Kaumudī numbering
741–762. The five members from vṛt on form a subgroup. -/
inductive DyutAdi where
  | dyut | shvit | mid | svid | ruc | ghut | rut | lut | luth
  | shubh | kshubh | nabh | tubh | srams | dhvams | bhrams | srambh
  | vrt | vrdh | shrdh | syand | krp
  deriving DecidableEq

def vrtAdi : DyutAdi → Bool
  | .vrt | .vrdh | .shrdh | .syand | .krp => true
  | _ => false

/-- A single environment at a time. Luṭ and hence 1.3.93 are outside scope. -/
inductive Environment where
  | present | aorist | future | condition | desiderative
  deriving DecidableEq

def dyutBasis (r : DyutAdi) : Environment → Basis
  | .aorist => .optional
  | .future | .condition | .desiderative => if vrtAdi r then .optional else .fixedMiddle
  | .present => .fixedMiddle

inductive Formation where
  | simple (r : Simple) (p : Preverb)
  | nic (r : CRoot) (p : Preverb) (x : Frame)
  | nominal (s : NominalSuffix)
  | dyut (r : DyutAdi) (e : Environment)

def basis : Formation → Basis
  | .simple r p => simpleBasis r p
  | .nic r p x => causalBasis r p x
  | .nominal .kyac => .residual
  | .nominal .kyang => .fixedMiddle
  | .nominal .kyash => .optional
  | .dyut r e => dyutBasis r e

def choices (v : Formation) (f : Fruit) : List Pada := realize (basis v) f

def select : Role → Formation → Fruit → List Pada
  | .agent, v, f => choices v f
  | _, _, _ => []

/-! ### Scope of the benefit condition and of the residual rule -/

-- coverage: 1.3.73 | vadWithApa | Ordinary vad, all modeled preverbs and three benefit readings
theorem vadWithApa (p : Preverb) (f : Fruit) :
    choices (.simple .vad p) f = if p = .apa then byFruit f else [parasmai] := by
  cases p <;> rfl

-- coverage: 1.3.74 | ordinaryNic | Causative of transitive kr or pac with an original object
theorem ordinaryNic (s t : Participant) (f : Fruit) :
    choices (.nic .kr .bare ⟨s, some t, false⟩) f = byFruit f ∧
    choices (.nic .pac .bare ⟨s, some t, false⟩) f = byFruit f := by
  exact ⟨rfl, rfl⟩

-- coverage: 1.3.75 | yamTopic | Transitive yam requires sam, ud or aa and excludes a grantha topic
theorem yamTopic (p : Preverb) (t : Topic) (f : Fruit) :
    choices (.simple (.yam t) p) f =
      if t = .ordinary ∧ (p = .sam ∨ p = .ud ∨ p = .aa) then byFruit f else [parasmai] := by
  cases p <;> cases t <;> rfl

-- coverage: 1.3.76 | bareJna | Ordinary transitive jna with or without a single preverb
theorem bareJna (p : Preverb) (f : Fruit) :
    choices (.simple .jna p) f = if p = .bare then byFruit f else [parasmai] := by
  cases p <;> rfl

-- coverage: 1.3.77 | explicitUnion | Explicitly signalled benefit licenses exactly the union of the two ordinary choices
theorem explicitUnion (v : Formation) (d : Pada) :
    d ∈ choices v .byWord ↔ d ∈ choices v .agent ∨ d ∈ choices v .other := by
  unfold choices
  cases basis v <;> cases d <;> decide

/-- One example in each part of the five-rule inherited domain. -/
theorem fiveContexts :
    [Formation.simple .pac .bare, .simple .vad .apa,
      .nic .kr .bare ⟨.person, some .thing, false⟩,
      .simple (.yam .ordinary) .sam, .simple .jna .bare].all
        (fun v => choices v .byWord == [parasmai, atmane]) = true := by decide

-- coverage: 1.3.78 | residualExactly | Parasmaipada alone exactly in ordinary kartari cases lacking an atmanepada option
theorem residualExactly (r : Role) (v : Formation) (f : Fruit) :
    select r v f = [parasmai] ↔ r = .agent ∧ atmane ∉ choices v f := by
  cases r
  · change choices v f = [parasmai] ↔ Role.agent = .agent ∧ atmane ∉ choices v f
    unfold choices
    cases basis v <;> cases f <;> decide
  all_goals simp [select]

theorem excludedRoles (r : Role) (v : Formation) (f : Fruit) (h : r ≠ .agent) :
    select r v f = [] := by cases r <;> simp_all [select]

example (f : Fruit) : choices (.simple .ya .bare) f = [parasmai] := rfl

/-! ### Prefix restrictions overriding the earlier middle licenses -/

-- coverage: 1.3.79 | krOverride | anu and paraa defeat the benefit condition on ordinary kr
theorem krOverride (p : Preverb) (f : Fruit) :
    choices (.simple .kr p) f =
      if p = .anu ∨ p = .paraa then [parasmai] else byFruit f := by
  cases p <;> rfl

-- coverage: 1.3.80 | ksipOverride | abhi, prati and ati defeat the benefit condition on ksip
theorem ksipOverride (p : Preverb) (f : Fruit) :
    choices (.simple .ksip p) f =
      if p = .abhi ∨ p = .prati ∨ p = .ati then [parasmai] else byFruit f := by
  cases p <;> rfl

-- coverage: 1.3.81 | vahOverride | pra with vah across benefit readings on the narrow reading of 1.3.82
theorem vahOverride (p : Preverb) (f : Fruit) :
    choices (.simple .vah p) f = if p = .pra then [parasmai] else byFruit f := by
  cases p <;> rfl

-- coverage: 1.3.82 | mrsOverride | pari with mrs in the sense of enduring
theorem mrsOverride (p : Preverb) (f : Fruit) :
    choices (.simple .mrs p) f = if p = .pari then [parasmai] else byFruit f := by
  cases p <;> rfl

-- coverage: 1.3.83 | ramOverride | vi, aa and pari force the parasmai series for both ram valencies
theorem ramOverride (v : Valency) (f : Fruit) :
    choices (.simple (.ram v) .vi) f = [parasmai] ∧
    choices (.simple (.ram v) .aa) f = [parasmai] ∧
    choices (.simple (.ram v) .pari) f = [parasmai] ∧
    choices (.simple (.ram v) .abhi) f = [atmane] := by
  cases v <;> exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 1.3.84 | upaRam | upa with ram permits parasmai and forces it precisely for transitive use
theorem upaRam (v : Valency) (f : Fruit) :
    parasmai ∈ choices (.simple (.ram v) .upa) f ∧
    (choices (.simple (.ram v) .upa) f = [parasmai] ↔ v = .transitive) := by
  cases v <;> cases f <;> decide

-- coverage: 1.3.85 | ramOptionalIff | Among all modeled preverbs only intransitive upa-ram has both series
theorem ramOptionalIff (p : Preverb) (v : Valency) (f : Fruit) :
    choices (.simple (.ram v) p) f = [parasmai, atmane] ↔
      p = .upa ∧ v = .intransitive := by
  cases p <;> cases v <;> cases f <;> decide

/-! ### The scope and cancellation of the causative overrides -/

-- coverage: 1.3.86 | eightCausatives | Listed roots override benefit independently of the original object or subject
theorem eightCausatives (r : CRoot) (p : Preverb) (s : Participant)
    (o : Option Participant) (f : Fruit)
    (h : r ∈ [CRoot.budh, .yudh, .nash, .jan, .iNg, .pru, .dru, .sru]) :
    choices (.nic r p ⟨s, o, false⟩) f = [parasmai] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

-- coverage: 1.3.87 | semanticCausatives | Six ingestion and motion readings override benefit even outside the frame condition
theorem semanticCausatives (r : CRoot) (p : Preverb) (s : Participant)
    (o : Option Participant) (f : Fruit)
    (h : r ∈ [CRoot.gr, .ash, .bhuj, .cal, .cup, .kamp]) :
    choices (.nic r p ⟨s, o, false⟩) f = [parasmai] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

-- coverage: 1.3.88 | frameExactly | On six neutral roots with agent benefit all three original-frame conditions are necessary and sufficient
theorem frameExactly (r : CRoot) (p : Preverb) (x : Frame)
    (h : r ∈ [CRoot.aas, .shii, .shush, .kr, .pac, .ruh]) :
    choices (.nic r p x) .agent = [parasmai] ↔
      x.priorNic = false ∧ x.object = none ∧ x.subject ≠ .thing := by
  have eq : causalBasis r p x = if frameTrigger x then .residual else .fruitDependent := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  change realize (causalBasis r p x) .agent = [parasmai] ↔ _
  rw [eq]
  rcases x with ⟨s, o, prior⟩
  cases s <;> cases o <;> cases prior <;> simp [frameTrigger, realize, byFruit]

-- coverage: 1.3.89 | restoreBenefit | Six roots and three preverb-root pairs cancel the semantic and frame overrides only
theorem restoreBenefit (r : CRoot) (p : Preverb) (s : Participant)
    (o : Option Participant) (f : Fruit)
    (h : r ∈ [CRoot.paa, .dam, .ruc, .nrt, .vad, .vas] ∨
      ((r = .yam ∨ r = .yas) ∧ p = .aa) ∨ (r = .muh ∧ p = .pari)) :
    choices (.nic r p ⟨s, o, false⟩) f = byFruit f := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl) | ⟨rfl|rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- The prefix on muh matters, and even a protected ingestion root
still distinguishes the beneficiary. -/
theorem protectedContrast :
    choices (.nic .muh .pari ⟨.person, none, false⟩) .agent = [atmane] ∧
    choices (.nic .muh .bare ⟨.person, none, false⟩) .agent = [parasmai] ∧
    choices (.nic .paa .bare ⟨.person, some .thing, false⟩) .agent = [atmane] ∧
    choices (.nic .paa .bare ⟨.person, some .thing, false⟩) .other = [parasmai] := by
  decide

/-! ### Suffix and tense contrasts -/

-- coverage: 1.3.90 | kyashExactly | Only kyash has both options among kyac, kyang and kyash formations
theorem kyashExactly (s : NominalSuffix) (f : Fruit) :
    choices (.nominal s) f = [parasmai, atmane] ↔ s = .kyash := by
  cases s <;> cases f <;> decide

-- coverage: 1.3.91 | dyutAorist | Every root in the modeled dyutadi sequence has both options in lun but only atmane in the present
theorem dyutAorist (r : DyutAdi) (f : Fruit) :
    choices (.dyut r .aorist) f = [parasmai, atmane] ∧
    choices (.dyut r .present) f = [atmane] := by
  exact ⟨rfl, rfl⟩

private theorem vrtGroup (r : DyutAdi) :
    vrtAdi r = true ↔ r ∈ [DyutAdi.vrt, .vrdh, .shrdh, .syand, .krp] := by
  cases r <;> decide

-- coverage: 1.3.92 | vrtExactly | The five vrtadi members alone add parasmai before sya in future or conditional and before san
theorem vrtExactly (r : DyutAdi) (e : Environment) (f : Fruit) :
    choices (.dyut r e) f = [parasmai, atmane] ↔ e = .aorist ∨
      (r ∈ [DyutAdi.vrt, .vrdh, .shrdh, .syand, .krp] ∧
        e ∈ [Environment.future, .condition, .desiderative]) := by
  rw [← vrtGroup]
  change realize (dyutBasis r e) f = _ ↔ _
  cases e <;> cases h : vrtAdi r <;> simp [dyutBasis, h, realize]

end Panini.Batch.B012
