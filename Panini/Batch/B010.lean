import Std

/-!
# Local pada selection for six roots, Aṣṭādhyāyī 1.3.33–52

Text and inherited roots follow the sūtras in
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt .
Interpretation and contrasts follow the Kāśikāvṛtti ad 1.3.33–52 and 1.3.78,
https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/तृतीयः_पादः .
In particular, read aśarīre in 37 from the sūtra, restrict the three senses
of 38 using 39, and carry articulate speech alone from 48 into 49.

The input is a parsed, non-derived kartari use with lexical sense, preverbs
and semantic roles already supplied. Assume no independent pada rule applies
(including 1.3.32 and rules about the agent receiving the fruit of the action).
The output is the contribution of this block, with the residual alternative
of 1.3.78. There is no surface-form analysis, stem formation or inflection.

The argument list is assumed complete, including understood objects, with
at most one direct object in the linguistic examples. The list lemmas also
hold on arbitrary lists. For 37 the only internal non-bodily items in this
fragment are mental states. The speech fragment separates single-speaker
uses from pairs of ordinary utterances by two different speakers.
-/

namespace Panini.Batch.B010

inductive Pada where
  | atmanepada | parasmaipada
  deriving DecidableEq, Repr

inductive Choice where
  | required | optional | residual
  deriving DecidableEq, Repr

def Choice.padas : Choice → List Pada
  | .required => [.atmanepada]
  | .optional => [.atmanepada, .parasmaipada]
  | .residual => [.parasmaipada]

theorem both_padas_iff (d : Choice) :
    (.atmanepada ∈ d.padas ∧ .parasmaipada ∈ d.padas) ↔ d = .optional := by
  cases d <;> decide

private def award (condition : Prop) [Decidable condition] : Choice :=
  if condition then .required else .residual

@[simp] private theorem award_required (p : Prop) [Decidable p] :
    award p = .required ↔ p := by
  by_cases h : p <;> simp [award, h]

/-- Complete preverb patterns in the fragment. The two compound patterns
are included for the Kāśikā examples with vad. -/
inductive Preverbs where
  | bare | adhi | vi | upa | para | aa | pra | apa | sam | prati | anu | ava
  | samPra | viPra
  deriving DecidableEq, Repr

inductive Theme where
  | sound
  | feeling (bearer : Nat)
  | body (bearer : Nat)
  | bodyPart (bearer : Nat)
  | other
  deriving DecidableEq, Repr

inductive Argument where
  | object (x : Theme)
  | instrument (x : Theme)
  | locus (x : Theme)
  deriving DecidableEq, Repr

def objectOf : Argument → Option Theme
  | .object x => some x
  | _ => none

def objects (xs : List Argument) : List Theme := xs.filterMap objectOf

@[simp] theorem mem_objects (x : Theme) (xs : List Argument) :
    x ∈ objects xs ↔ Argument.object x ∈ xs := by
  rw [objects, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hx⟩
    cases a <;> simp [objectOf] at hx
    subst_vars
    exact ha
  · intro h
    exact ⟨.object x, h, rfl⟩

theorem no_objects_iff (xs : List Argument) :
    objects xs = [] ↔ ∀ x, Argument.object x ∉ xs := by
  constructor
  · intro h x hx
    have hmem := (mem_objects x xs).mpr hx
    simp [h] at hmem
  · intro h
    cases ho : objects xs with
    | nil => rfl
    | cons x tail =>
      exact False.elim (h x ((mem_objects x xs).mp (by rw [ho]; simp)))

structure Frame where
  actor : Nat
  pre : Preverbs
  args : List Argument
  deriving DecidableEq, Repr

inductive KrSense where
  | overcome | remainUndefeated | ordinary
  deriving DecidableEq, Repr

inductive NiSense where
  | honor | lift | becomeTeacher | ascertain | payWages | dischargeDebt | expend
  | lead | subdue
  deriving DecidableEq, Repr

inductive KramSense where
  | unimpeded | zeal | expansion | rise | stride | begin | go
  deriving DecidableEq, Repr

inductive JnaSense where
  | deny | rememberLongingly | ordinary
  deriving DecidableEq, Repr

inductive SpeechAct where
  | illuminate | soothe | understand | exert | differ | solicitPrivately | plain
  deriving DecidableEq, Repr

inductive Source where
  | human | bird | lute
  deriving DecidableEq, Repr

/-- Equality of ticks models simultaneous utterance. A claim identifier
denotes a proposition before affirmation or denial. -/
structure Utterance where
  source : Source
  tick : Nat
  claim : Nat
  affirm : Bool
  deriving DecidableEq, Repr

inductive GrEntry where
  | tudadi | kryadi
  deriving DecidableEq, Repr

inductive GrSense where
  | swallow | pledge | assent
  deriving DecidableEq, Repr

inductive Use where
  | kr (sense : KrSense)
  | ni (sense : NiSense)
  | kram (sense : KramSense)
  | jna (sense : JnaSense)
  | vad (source : Source) (act : SpeechAct)
  | vadPair (a b : Utterance)
  | gr (entry : GrEntry) (sense : GrSense)
  deriving DecidableEq, Repr

/-- 38–43. Unprefixed kram has a new option only where 38 did not
already require ātmanepada (aprāpta-vibhāṣā). -/
def kramChoice (p : Preverbs) (s : KramSense) : Choice :=
  if s ∈ [KramSense.unimpeded, .zeal, .expansion] ∧
      p ∈ [Preverbs.bare, .upa, .para] then .required
  else if p = .bare then .optional
  else award ((p = .aa ∧ s = .rise) ∨ (p = .vi ∧ s = .stride) ∨
              (p ∈ [Preverbs.pra, .upa] ∧ s = .begin))

/-- 48, 50. In the paired fragment, opposition on one proposition
relaxes an existing requirement (prāpta-vibhāṣā). -/
def pairChoice (a b : Utterance) : Choice :=
  if a.source = .human ∧ b.source = .human ∧ a.tick = b.tick then
    if a.claim = b.claim ∧ a.affirm ≠ b.affirm then .optional else .required
  else .residual

def select (v : Use) (f : Frame) : Choice :=
  let os := objects f.args
  match v with
  | .kr s =>
    award ((f.pre = .adhi ∧ s ∈ [KrSense.overcome, .remainUndefeated]) ∨
           (f.pre = .vi ∧ (.sound ∈ os ∨ os = [])))
  | .ni s =>
    award (s ∈ [NiSense.honor, .lift, .becomeTeacher, .ascertain, .payWages,
                .dischargeDebt, .expend] ∨ .feeling f.actor ∈ os)
  | .kram s => kramChoice f.pre s
  | .jna s =>
    award ((f.pre ≠ .bare ∧ s = .deny) ∨ os = [] ∨
           (f.pre ∈ [Preverbs.sam, .prati] ∧ s ≠ .rememberLongingly))
  | .vad speaker act =>
    award (speaker = .human ∧
           (act ∈ [SpeechAct.illuminate, .soothe, .understand, .exert, .differ,
                   .solicitPrivately] ∨ (f.pre = .anu ∧ os = [])))
  | .vadPair a b => pairChoice a b
  | .gr entry s =>
    award (entry = .tudadi ∧
           (f.pre = .ava ∨ (f.pre = .sam ∧ s ∈ [GrSense.pledge, .assent])))

/-- All decisions factor through the object projection of the argument list. -/
theorem select_congr_objects (v : Use) (a : Nat) (p : Preverbs)
    (xs ys : List Argument) (h : objects xs = objects ys) :
    select v ⟨a, p, xs⟩ = select v ⟨a, p, ys⟩ := by
  cases v <;> simp [select, h]

theorem adding_instrument (v : Use) (f : Frame) (x : Theme) :
    select v { f with args := .instrument x :: f.args } = select v f :=
  select_congr_objects v f.actor f.pre _ _ rfl

-- coverage: 1.3.33 | adhi_kr_iff | Both readings of prasahana with adhi and kr, irrespective of argument roles.
theorem adhi_kr_iff (a : Nat) (xs : List Argument) (s : KrSense) :
    select (.kr s) ⟨a, .adhi, xs⟩ = .required ↔
      s = .overcome ∨ s = .remainUndefeated := by
  simp [select]

-- coverage: 1.3.34 | vi_kr_transitive_iff | A sound must be a direct object in the transitive vi-kr fragment.
theorem vi_kr_transitive_iff (a : Nat) (xs : List Argument) (s : KrSense)
    (x : Theme) (hx : Argument.object x ∈ xs) :
    select (.kr s) ⟨a, .vi, xs⟩ = .required ↔ Argument.object .sound ∈ xs := by
  have hn : objects xs ≠ [] := fun h => (no_objects_iff xs).mp h x hx
  simp [select, hn]

-- coverage: 1.3.35 | vi_kr_intransitive_iff | Without a sound object, vi-kr requires the middle exactly when there is no object.
theorem vi_kr_intransitive_iff (a : Nat) (xs : List Argument) (s : KrSense)
    (hs : Argument.object .sound ∉ xs) :
    select (.kr s) ⟨a, .vi, xs⟩ = .required ↔ ∀ x, Argument.object x ∉ xs := by
  simp [select, hs, no_objects_iff]

-- coverage: 1.3.36 | ni_senses_iff | Seven senses of ni contrasted with ordinary leading and subduing outside the internal-object case.
theorem ni_senses_iff (f : Frame) (s : NiSense)
    (h : Argument.object (.feeling f.actor) ∉ f.args) :
    select (.ni s) f = .required ↔ s ≠ .lead ∧ s ≠ .subdue := by
  cases s <;> simp [select, h]

-- coverage: 1.3.37 | ni_internal_iff | For subduing with ni, the actor's own feeling must be an object. Body parts and instruments fail.
theorem ni_internal_iff (f : Frame) :
    select (.ni .subdue) f = .required ↔
      Argument.object (.feeling f.actor) ∈ f.args := by
  simp [select]

theorem ni_bearer_iff (a b : Nat) :
    select (.ni .subdue) ⟨a, .vi, [.object (.feeling b)]⟩ = .required ↔ a = b := by
  rw [ni_internal_iff]
  simp

example : select (.ni .subdue) ⟨3, .vi, [.instrument (.feeling 3),
    .object (.bodyPart 3)]⟩ = .residual := by decide

example : select (.kr .ordinary) ⟨3, .vi, [.instrument .sound,
    .object .other]⟩ = .residual := by decide

-- coverage: 1.3.38 | bare_kram_required_iff | Among unprefixed uses, unimpeded progress, zeal and expansion require atmanepada.
theorem bare_kram_required_iff (a : Nat) (xs : List Argument) (s : KramSense) :
    select (.kram s) ⟨a, .bare, xs⟩ = .required ↔
      s = .unimpeded ∨ s = .zeal ∨ s = .expansion := by
  change kramChoice .bare s = .required ↔ _
  cases s <;> decide

-- coverage: 1.3.39 | kram_triad_preverbs_iff | In those three senses, only upa and para preserve the requirement among modeled prefixes.
theorem kram_triad_preverbs_iff (f : Frame) (s : KramSense)
    (h : s = .unimpeded ∨ s = .zeal ∨ s = .expansion) :
    select (.kram s) f = .required ↔
      f.pre = .bare ∨ f.pre = .upa ∨ f.pre = .para := by
  change kramChoice f.pre s = .required ↔ _
  generalize f.pre = p
  rcases h with rfl | rfl | rfl <;> cases p <;> decide

-- coverage: 1.3.40 | aa_kram_iff | With aa, only rising selects atmanepada in the kram fragment.
theorem aa_kram_iff (a : Nat) (xs : List Argument) (s : KramSense) :
    select (.kram s) ⟨a, .aa, xs⟩ = .required ↔ s = .rise := by
  change kramChoice .aa s = .required ↔ _
  cases s <;> decide

-- coverage: 1.3.41 | vi_kram_iff | With vi, only the sense of moving the feet selects atmanepada.
theorem vi_kram_iff (a : Nat) (xs : List Argument) (s : KramSense) :
    select (.kram s) ⟨a, .vi, xs⟩ = .required ↔ s = .stride := by
  change kramChoice .vi s = .required ↔ _
  cases s <;> decide

-- coverage: 1.3.42 | kram_common_sense_iff | The intersection of pra and upa requirements is the shared sense of beginning.
theorem kram_common_sense_iff (a : Nat) (xs : List Argument) (s : KramSense) :
    (select (.kram s) ⟨a, .pra, xs⟩ = .required ∧
     select (.kram s) ⟨a, .upa, xs⟩ = .required) ↔ s = .begin := by
  change (kramChoice .pra s = .required ∧ kramChoice .upa s = .required) ↔ _
  cases s <;> decide

-- coverage: 1.3.43 | kram_optional_iff | Two padas are available precisely for bare kram outside the three senses of 1.3.38.
theorem kram_optional_iff (f : Frame) (s : KramSense) :
    select (.kram s) f = .optional ↔
      f.pre = .bare ∧ s ≠ .unimpeded ∧ s ≠ .zeal ∧ s ≠ .expansion := by
  change kramChoice f.pre s = .optional ↔ _
  by_cases h : f.pre = .bare
  · rw [h]
    cases s <;> decide
  · simp only [kramChoice, h, if_false, false_and, iff_false, award]
    split <;> simp
    split <;> decide

example : kramChoice .upa .zeal = .required ∧ kramChoice .pra .zeal = .residual ∧
    kramChoice .upa .go = .residual ∧ kramChoice .sam .zeal = .residual := by
  decide

-- coverage: 1.3.44 | apa_jna_iff | For transitive apa-jna, denial is distinguished from knowledge and longing.
theorem apa_jna_iff (a : Nat) (s : JnaSense) (x : Theme) (xs : List Argument)
    (h : Argument.object x ∈ xs) :
    select (.jna s) ⟨a, .apa, xs⟩ = .required ↔ s = .deny := by
  have hn : objects xs ≠ [] := fun ho => (no_objects_iff xs).mp ho x h
  simp [select, hn]

-- coverage: 1.3.45 | jna_intransitive_iff | Bare ordinary jna selects atmanepada exactly in the absence of a direct object.
theorem jna_intransitive_iff (a : Nat) (xs : List Argument) :
    select (.jna .ordinary) ⟨a, .bare, xs⟩ = .required ↔
      ∀ x, Argument.object x ∉ xs := by
  simp [select, no_objects_iff]

-- coverage: 1.3.46 | sam_prati_jna_iff | Transitive sam or prati with jna excludes longing recollection.
theorem sam_prati_jna_iff (a : Nat) (p : Preverbs) (s : JnaSense)
    (x : Theme) (xs : List Argument) (h : Argument.object x ∈ xs)
    (hp : p = .sam ∨ p = .prati) :
    select (.jna s) ⟨a, p, xs⟩ = .required ↔ s ≠ .rememberLongingly := by
  have hn : objects xs ≠ [] := fun ho => (no_objects_iff xs).mp ho x h
  rcases hp with rfl | rfl <;> cases s <;> simp [select, hn]

example : select (.jna .ordinary) ⟨1, .bare, [.instrument .other]⟩ = .required ∧
    select (.jna .ordinary) ⟨1, .bare, [.instrument .sound, .object .other]⟩ =
      .residual := by decide

-- coverage: 1.3.47 | vad_special_iff | Six senses of human vad distinguished from plain speech outside the anu case.
theorem vad_special_iff (f : Frame) (s : SpeechAct) (h : f.pre ≠ .anu) :
    select (.vad .human s) f = .required ↔ s ≠ .plain := by
  cases s <;> simp [select, h]

-- coverage: 1.3.48 | paired_vad_atma_iff | Atmanepada is available for ordinary paired utterances exactly for simultaneous human speakers.
theorem paired_vad_atma_iff (a b : Utterance) (f : Frame) :
    .atmanepada ∈ (select (.vadPair a b) f).padas ↔
      a.source = .human ∧ b.source = .human ∧ a.tick = b.tick := by
  change .atmanepada ∈ (pairChoice a b).padas ↔ _
  unfold pairChoice
  split
  · rename_i h
    split <;> simp [Choice.padas, h]
  · rename_i h
    simp [Choice.padas, h]

-- coverage: 1.3.49 | anu_vad_iff | With anu and plain solo vad, both a human speaker and absence of objects are necessary.
theorem anu_vad_iff (a : Nat) (xs : List Argument) (speaker : Source) :
    select (.vad speaker .plain) ⟨a, .anu, xs⟩ = .required ↔
      speaker = .human ∧ ∀ x, Argument.object x ∉ xs := by
  simp [select, no_objects_iff]

-- coverage: 1.3.50 | paired_vad_optional_iff | Opposite stances on one claim relax the requirement only in simultaneous human speech.
theorem paired_vad_optional_iff (a b : Utterance) (f : Frame) :
    select (.vadPair a b) f = .optional ↔
      (a.source = .human ∧ b.source = .human ∧ a.tick = b.tick) ∧
      a.claim = b.claim ∧ a.affirm ≠ b.affirm := by
  change pairChoice a b = .optional ↔ _
  unfold pairChoice
  split
  · split <;> simp_all
  · simp_all

theorem pair_order_irrelevant (a b : Utterance) :
    pairChoice a b = pairChoice b a := by
  have h : (a.source = .human ∧ b.source = .human ∧ a.tick = b.tick) ↔
      (b.source = .human ∧ a.source = .human ∧ b.tick = a.tick) := by
    constructor <;> rintro ⟨x, y, z⟩ <;> exact ⟨y, x, z.symm⟩
  simp only [pairChoice, h, eq_comm (a := a.claim), ne_comm (a := a.affirm)]

example : pairChoice ⟨.human, 3, 7, true⟩ ⟨.human, 3, 7, false⟩ = .optional ∧
    pairChoice ⟨.human, 3, 7, true⟩ ⟨.human, 4, 7, false⟩ = .residual ∧
    pairChoice ⟨.human, 3, 7, true⟩ ⟨.human, 3, 8, false⟩ = .required ∧
    pairChoice ⟨.bird, 3, 7, true⟩ ⟨.bird, 3, 7, false⟩ = .residual := by decide

example : select (.vad .lute .plain) ⟨1, .anu, []⟩ = .residual ∧
    select (.vad .human .plain) ⟨1, .anu, [.object .sound]⟩ = .residual := by decide

-- coverage: 1.3.51 | ava_gr_iff | With ava, the tudadi entry of gr receives the rule, excluding the homonymous kryadi entry.
theorem ava_gr_iff (a : Nat) (xs : List Argument) (entry : GrEntry) (s : GrSense) :
    select (.gr entry s) ⟨a, .ava, xs⟩ = .required ↔ entry = .tudadi := by
  simp [select]

-- coverage: 1.3.52 | sam_gr_iff | With sam, the inherited tudadi root requires the sense of undertaking or assent.
theorem sam_gr_iff (a : Nat) (xs : List Argument) (entry : GrEntry) (s : GrSense) :
    select (.gr entry s) ⟨a, .sam, xs⟩ = .required ↔
      entry = .tudadi ∧ s ≠ .swallow := by
  cases s <;> simp [select]

example : select (.gr .tudadi .swallow) ⟨1, .sam, [.object .other]⟩ = .residual ∧
    select (.gr .tudadi .swallow) ⟨1, .bare, [.object .other]⟩ = .residual := by
  decide

@[simp] private theorem award_ne_optional (p : Prop) [Decidable p] :
    award p ≠ .optional := by
  unfold award
  split <;> decide

/-- Across the entire fragment, two and only two patterns yield both padas.
The first adds an alternative and the second relaxes a requirement. -/
theorem both_padas_characterization (v : Use) (f : Frame) :
    (.atmanepada ∈ (select v f).padas ∧ .parasmaipada ∈ (select v f).padas) ↔
      (∃ s, v = .kram s ∧ f.pre = .bare ∧ s ≠ .unimpeded ∧
        s ≠ .zeal ∧ s ≠ .expansion) ∨
      (∃ a b, v = .vadPair a b ∧
        (a.source = .human ∧ b.source = .human ∧ a.tick = b.tick) ∧
        a.claim = b.claim ∧ a.affirm ≠ b.affirm) := by
  rw [both_padas_iff]
  cases v with
  | kram s => simp [kram_optional_iff]
  | vadPair a b => simp [paired_vad_optional_iff, and_assoc]
  | _ => simp [select]

end Panini.Batch.B010
