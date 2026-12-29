import Panini.Batch.B031
import Panini.Batch.B033
import Panini.Batch.B055
import Panini.Batch.B056
import Panini.Batch.B127
import Panini.Batch.B158
import Panini.Batch.B170
import Panini.Derivation.ItAugment

/-!
# Attitude, grammatical cue and the conditional, 3.3.142–152

The Kāśikā on 139–152 distinguishes the optional past range from
the construction beginning at uta/api. It expressly rules out lṛṅ
when liṅ has no ground, in particular at 142, 146 and 151. The
yadā/yadi supplement under 147 is confined here to the two objections.
For wonder with yadi the present fragment supplies no derivation.
Its absence makes no judgment about other grounds for liṅ.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.141.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.146.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.147.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.152.htm

One syntactically relevant cue is supplied before sandhi. Kim kila is
one unit, yad ca represents yac ca, and the three existential verbs
have their existential sense. Agentive causative yaj in third singular
parasmaipada follows the running example of the Kāśikā. We use the same
verb for the entire comparison, including assurance. The result spells
the verb only. The analysed cue is retained separately. The temporal
control for katham is limited to a non-today past laṅ or either future.
Other time rules, external sandhi, accent and choice of pada are outside
the comparison.
-/

namespace Panini.Derivation.ModalParticles

open Panini.Batch

abbrev Lakara := B055.Lakara
abbrev Objection := B056.Objection

inductive Time where
  | earlierDay | todayFuture | laterDay
  deriving Repr, DecidableEq

def Time.direction : Time → B055.Direction
  | .earlierDay => .past
  | .todayFuture | .laterDay => .future

def Time.otherDay (t : Time) := t != .todayFuture

def Time.usual (t : Time) : Lakara := B055.baseline t.direction t.otherDay

inductive Cue where
  | absent | api | jatu | katham | kah | katarah | katamah
  | kimKila | kila | asti | bhavati | vidyate
  | yad | yada | yadi | yadCa | yatra | uta
  deriving Repr, DecidableEq

def Cue.tokens : Cue → B056.Cue
  | .absent => [] | .api => ["अपि"] | .jatu => ["जातु"] | .katham => ["कथम्"]
  | .kah => ["कः"] | .katarah => ["कतरः"] | .katamah => ["कतमः"]
  | .kimKila => ["किम्", "किल"] | .kila => ["किल"]
  | .asti => ["अस्ति"] | .bhavati => ["भवति"] | .vidyate => ["विद्यते"]
  | .yad => ["यद्"] | .yada => ["यदा"] | .yadi => ["यदि"]
  | .yadCa => ["यद्", "च"] | .yatra => ["यत्र"] | .uta => ["उत"]

inductive Attitude where
  | censure | object (why : Objection) | wonder | assurance
  deriving Repr, DecidableEq

/-- The argument to the range test is computed from the actual
licensing construction, including the upper boundary itself. -/
inductive Source where
  | blocked | apiJatu | how | interrogative | objection | existential
  | narrow | sharedObjection | sharedCensure | sharedWonder | residual | emphatic
  deriving Repr, DecidableEq

def Source.number : Source → Nat
  | .blocked => 0
  | .apiJatu => 142 | .how => 143 | .interrogative => 144
  | .objection => 145 | .existential => 146 | .narrow => 147
  | .sharedObjection => 148 | .sharedCensure => 149 | .sharedWonder => 150
  | .residual => 151 | .emphatic => 152

def source : Attitude → Cue → Source
  | .censure, .api | .censure, .jatu => .apiJatu
  | .censure, .katham => .how
  | .censure, .kah | .censure, .katarah | .censure, .katamah => .interrogative
  | .censure, .yadCa | .censure, .yatra => .sharedCensure
  | .object _, .kimKila | .object _, .asti | .object _, .bhavati
  | .object _, .vidyate => .existential
  | .object _, .jatu | .object _, .yad | .object _, .yada | .object _, .yadi => .narrow
  | .object _, .yadCa | .object _, .yatra => .sharedObjection
  | .object _, _ => .objection
  | .wonder, .yadCa | .wonder, .yatra => .sharedWonder
  | .wonder, .yadi => .blocked
  | .wonder, _ => .residual
  | .assurance, .uta | .assurance, .api => .emphatic
  | _, _ => .blocked

def Source.normal (t : Time) : Source → List Lakara
  | .blocked => []
  | .apiJatu => [.laT]
  | .how => [.liN, .laT, t.usual]
  | .interrogative | .objection => [.liN, .lRT]
  | .existential | .residual => [.lRT]
  | .narrow | .sharedObjection | .sharedCensure | .sharedWonder | .emphatic => [.liN]

def finite : B056.Form → Option Lakara
  | .lin => some .liN | .lrt => some .lRT | .lat => some .laT
  | _ => none

def initial (t : Time) : Attitude → Cue → List Lakara
  | .censure, .api => B055.utterance t.direction t.otherDay false .reproach .api
  | .censure, .jatu => B055.utterance t.direction t.otherDay false .reproach .jatu
  | .censure, .katham => B055.utterance t.direction t.otherDay false .reproach .katham
  | .censure, c => (B056.react .censure c.tokens).filterMap finite
  | .object _, .yada | .object _, .yadi => [.liN]
  | .object r, c => (B056.react (.object r) c.tokens).filterMap finite
  | .wonder, c => (B056.react .wonder c.tokens).filterMap finite
  | .assurance, c =>
    match c.tokens with
    | [w] => (B056.emphatic w .assurance).filterMap finite
    | _ => []

/-- The presence of liṅ matters independently of the rule's position.
In 146, for example, lṛṭ is obligatory even under non-realization. -/
def modes (t : Time) (failed : Bool) (a : Attitude) (c : Cue) : List Lakara :=
  let forms := initial t a c
  if .liN ∈ forms then B055.applyFailure t.direction failed (source a c).number forms
  else forms

-- connects: Panini.Batch.B055 | Panini.Batch.B056 | classification | Reconcile censure with api, jātu and katham and the later censure, objection, wonder and assurance constructions.
-- coverage: 3.3.142 | classification | Api and jātu under censure have laṭ to the exclusion of liṅ and the baseline.
-- coverage: 3.3.143 | classification | Censure with katham alone retains the selected time form alongside liṅ and laṭ.
-- coverage: 3.3.144 | classification | The three interrogative examples under censure give liṅ and lṛṭ without laṭ.
-- coverage: 3.3.145 | classification | Both objections receive the pair with and without an interrogative outside the special cue classes.
-- coverage: 3.3.146 | classification | Among the objection cues only the kim kila unit and the three existentials have lṛṭ alone.
-- coverage: 3.3.147 | classification | Jātu and yad select liṅ alone in both objections, also extended to yadā and yadi by the vārttika.
-- coverage: 3.3.148 | classification | Yac ca and yatra select liṅ alone under either objection.
-- coverage: 3.3.149 | classification | Censure shares the two cues of 148, without inheriting the narrow exceptions of 147.
-- coverage: 3.3.150 | classification | Wonder gives liṅ with exactly yac ca and yatra in this comparison.
-- coverage: 3.3.151 | classification | Residual wonder takes lṛṭ outside yadi, which receives no license here.
-- coverage: 3.3.152 | classification | The affirmative sense selects liṅ for uta and api only.
theorem classification (t : Time) (a : Attitude) (c : Cue) :
    initial t a c = (source a c).normal t := by
  cases a <;> cases c <;> rfl

/-- A form-level description with no arithmetic on sūtra numbers. -/
def Source.outcome (t : Time) (failed : Bool) (s : Source) : List Lakara :=
  if !failed then s.normal t
  else match s with
  | .blocked | .apiJatu | .existential | .residual => s.normal t
  | .emphatic => [.lRN]
  | _ => if t = .earlierDay then .lRN :: s.normal t else [.lRN]

-- connects: Panini.Batch.B055 | Panini.Batch.B056 | resolve | The two stages combine without allowing a lṛṭ-only exception to trigger conditional replacement.
theorem resolve (t : Time) (f : Bool) (a : Attitude) (c : Cue) :
    modes t f a c = (source a c).outcome t f := by
  unfold modes
  rw [classification]
  generalize source a c = s
  cases s <;> cases f <;> cases t <;> decide

-- coverage: 3.3.139 | conditional_iff | In both future time cells non-realization with a liṅ ground forces lṛṅ.
-- coverage: 3.3.140 | conditional_iff | Non-realization with a past liṅ ground includes lṛṅ even at emphatic uta or api.
theorem conditional_iff (t : Time) (f : Bool) (a : Attitude) (c : Cue) :
    (.lRN ∈ modes t f a c ↔ f ∧ .liN ∈ initial t a c) ∧
    (modes t f a c = [.lRN] ↔
      f ∧ .liN ∈ initial t a c ∧ (t ≠ .earlierDay ∨ a = .assurance)) := by
  rw [resolve, classification]
  have he : source a c = .emphatic → a = .assurance := by
    cases a <;> cases c <;> simp [source]
  have hb : a = .assurance → source a c = .emphatic ∨ source a c = .blocked := by
    rintro rfl
    cases c <;> decide
  generalize source a c = s at *
  cases s <;> cases f <;> cases t <;>
    simp [Source.outcome, Source.normal, Time.usual, Time.direction,
      Time.otherDay, B055.baseline] at * <;> simp_all <;> decide

-- coverage: 3.3.141 | optional_past | For past non-realization both liṅ and lṛṅ survive exactly at grounds before the assurance boundary.
theorem optional_past (a : Attitude) (c : Cue) :
    (.liN ∈ modes .earlierDay true a c ∧ .lRN ∈ modes .earlierDay true a c) ↔
      .liN ∈ initial .earlierDay a c ∧ source a c ≠ .emphatic := by
  rw [resolve, classification]
  cases source a c <;> decide


/-! ## The exemplified verb

Causative ṇic contributes i. In this sample that i is retained before
śap and iṭ-bearing sya or tāsi and receives guṇa. Its e gives ay before
the following vowel. We show the third singular only. For the two
augment systems compare the Kāśikā on the following rules.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.33.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.80.htm
-/

abbrev Sounds := List Char

def causative : B033.Stem → Option Sounds
  | .add (.bare (.verb w)) (.sanadi .Ric) =>
    some (B170.strengthen (.ordinary .nit) w.toList ++ ['i'])
  | _ => none

def expand (b : Sounds) (s : B175.Affix) : Option Sounds :=
  match (B175.regular b .simple s).reverse with
  | 'e' :: tail =>
    if B175.vowels.contains s.first then
      some (tail.reverse ++ (B126.ecExpansion .e).map (fun x => B175.code x.radical))
    else none
  | _ => none

def withIt (suffix : List String) : Sounds :=
  (String.join (B166.place (B166.usualIt .ardha suffix) suffix)).toList

def sya : Sounds :=
  match withIt ["s", "y", "a"] with
  | ['i', 's', 'y', 'a'] =>
    match B194.inflect .affix [.sound .i] [.sound .y] with
    | [.sound .i, .sound .«ṣ», .sound .y] => ['i','z','y','a']
    | _ => ['i','s','y','a']
  | xs => xs

def attach (x : B033.Stem) (kind : B175.Kind) (affix : Sounds)
    (pit := false) : Option Sounds := do
  let b ← causative x
  let first :: tail := affix | none
  let base ← expand b {kind, first, rest := tail, pit}
  return base ++ affix

def thematic (x : B033.Stem) : Option Sounds :=
  attach x .sarvaOther (B035.body .shap).toList true

def prospective (x : B033.Stem) (l : B033.Lakara) : Option Sounds := do
  match ← B033.future x l with
  | .add inner .sya => attach inner .ardha sya
  | .add inner .tAsi => attach inner .ardha (withIt ["t", "A", "s"])
  | _ => none

def primary := (B062.raw .para .prathama .sg).map ItAugment.code
def secondary := (B062.secondary .para .prathama .sg).map ItAugment.code
def optative := (B062.ling .potential .para .prathama .sg).sounds.map ItAugment.code

def augmented (l : B154.Lakara) (xs : Sounds) : Sounds :=
  match xs with
  | [] => []
  | c :: tail => (B154.augment .ordinary false l c tail).1

def potential (xs : Sounds) : Option Sounds := do
  match xs.reverse, B168.processEnding xs .optative optative with
  | 'a' :: tail, ['i','y','t'] =>
    let afterY := (B126.glideResidue (.p .y) [.p .t]).map (fun x => B175.code x.radical)
    let [v] := B127.alternatives (.internal .short) (.plain .i) | none
    return tail.reverse ++ v.toList ++ afterY ++ ['t']
  | _, _ => none

def iast (xs : Sounds) : String :=
  String.mk <| xs.map fun
    | 'A' => 'ā' | 'z' => 'ṣ' | c => c

/-- The other two past categories of B055 are outside the time sample.
Their absence from all selected outputs is proved below. -/
def conjugate (x : B033.Stem) (l : Lakara) : Option Sounds := do
  match l with
  | .laT => return (← thematic x) ++ primary
  | .laN => return augmented .lan ((← thematic x) ++ secondary)
  | .liN => potential (← thematic x)
  | .lRT => return (← prospective x .lfT) ++ primary
  | .lRN => return augmented .lrn ((← prospective x .lfN) ++ secondary)
  | .luT =>
    match B031.lut ⟨.parasmai, .third, .sg⟩ with
    | .da => return B158.ditEdit true (← prospective x .luT) ++ ['A']
    | _ => none
  | _ => none

def spell (l : Lakara) : List String :=
  let f := match l with
    | .lRT | .lRN | .luT => B033.Following.ardhadhatuka
    | _ => B033.Following.other
  (B033.derive (.verb "yaj") .cause f).filterMap fun x => (conjugate x l).map iast

def expected : Lakara → Option String
  | .laT => some "yājayati" | .liN => some "yājayet"
  | .laN => some "ayājayat" | .lRT => some "yājayiṣyati"
  | .lRN => some "ayājayiṣyat" | .luT => some "yājayitā"
  | _ => none

-- connects: Panini.Batch.B033 | Panini.Batch.B170 | stem_steps | The ṇic extension strengthens the penultimate a of yaj, retaining i as the site of guṇa.
-- connects: Panini.Batch.B175 | Panini.Batch.B126 | stem_steps | From the same derived root both present and future expose ay before their vowel-initial material.
-- connects: Panini.Batch.B166 | Panini.Batch.B194 | stem_steps | Adding iṭ to sya supplies the trigger for the internal ṣ.
-- coverage: 3.1.26 | stem_steps | Causative ṇic follows yaj.
-- coverage: 7.2.116 | stem_steps | The penultimate vowel of yaj lengthens before ṇic.
-- coverage: 7.3.84 | stem_steps | Regular guṇa of causative i feeds the ay before śap and augmented sya.
-- coverage: 6.1.78 | stem_steps | Guṇa e expands to ay before the vowels of these suffixes.
-- coverage: 7.2.35 | stem_steps | Sya and tāsi acquire initial iṭ in this causative.
-- coverage: 8.3.59 | stem_steps | Suffixal s immediately after the augment appears as ṣ.
theorem stem_steps :
    let x := B033.extended (.verb "yaj") .Ric
    B033.derive (.verb "yaj") .cause .other = [x] ∧
    causative x = some "yAji".toList ∧
    thematic x = some "yAjaya".toList ∧
    withIt ["s","y","a"] = "isya".toList ∧
    prospective x .lfT = some "yAjayizya".toList ∧
    prospective x .lfN = prospective x .lfT ∧
    prospective x .luT = some "yAjayitAs".toList := by decide

-- connects: Panini.Batch.B062 | Panini.Batch.B168 | optative_steps | The two nonfinal s sounds of the potential ending disappear before yā becomes iy.
-- connects: Panini.Batch.B126 | Panini.Batch.B127 | optative_steps | Y loss before t and the a-i junction yield the final et.
-- coverage: 3.4.103 | optative_steps | Potential yāsuṭ on the third singular parasmaipada ending.
-- coverage: 3.4.107 | optative_steps | Suṭ gives the second s before t in the optative.
-- coverage: 7.2.79 | optative_steps | Both nonfinal s sounds disappear from yās-st.
-- coverage: 7.2.80 | optative_steps | After the thematic a, initial yā becomes iy.
-- coverage: 6.1.66 | optative_steps | The glide of iy before t disappears in yājayet.
-- coverage: 6.1.87 | optative_steps | The short a and i contract to e in the optative.
theorem optative_steps :
    optative = "yAsst".toList ∧
    B168.firstPass .optative optative = "yAt".toList ∧
    B168.processEnding "yAjaya".toList .optative optative = "iyt".toList ∧
    potential "yAjaya".toList = some "yAjayet".toList := by decide

-- connects: Panini.Batch.B033 | Panini.Batch.B062 | spelling | Sya in lṛṭ and lṛṅ selects different third singular endings.
-- connects: Panini.Batch.B031 | Panini.Batch.B158 | spelling | Luṭ combines tāsi and ḍā by loss of the final vowel and following s.
-- connects: Panini.Batch.B154 | Panini.Batch.B062 | spelling | Both laṅ and lṛṅ combine initial a with secondary t.
-- coverage: 3.1.33 | spelling | Third singular sya and tāsi outcomes of causal yaj.
-- coverage: 3.4.100 | spelling | Ti contrasts with secondary t in the two future-stem forms.
-- coverage: 6.4.71 | spelling | The initial augment appears in ayājayat and ayājayiṣyat.
-- coverage: 2.4.85 | spelling | Third singular luṭ with ḍā gives yājayitā.
theorem spelling (l : Lakara) : spell l = (expected l).toList := by
  cases l <;> decide


/-! ## Reading the finite verb back -/

def words (t : Time) (f : Bool) (a : Attitude) (c : Cue) : List String :=
  (modes t f a c).flatMap spell

def parse (w : String) : Option Lakara :=
  [B055.Lakara.laT, .liN, .laN, .lRT, .lRN, .luT].find? fun l => expected l == some w

theorem parse_iff (w : String) (l : Lakara) :
    parse w = some l ↔ w ∈ spell l := by
  rw [spelling]
  constructor
  · intro h
    unfold parse at h
    have hh := List.find?_some h
    have he : expected l = some w := beq_iff_eq.mp hh
    simp [he]
  · intro h
    cases l <;> simp [expected] at h <;> subst w <;> decide

theorem modes_valid (t : Time) (f : Bool) (a : Attitude) (c : Cue) :
    (modes t f a c).all (fun l => (expected l).isSome) = true ∧
    (modes t f a c).Nodup := by
  rw [resolve]
  cases source a c <;> cases t <;> cases f <;> decide

/-- No selected alternative is lost by spelling or confused with a
different lakāra, even in the four-way past katham case. -/
-- connects: Panini.Batch.B055 | Panini.Batch.B062 | verb_roundtrip | All modes licensed by the conditional comparison have recoverable third singular realizations.
-- connects: Panini.Batch.B056 | Panini.Batch.B033 | verb_roundtrip | The particle-based alternatives survive conjugation of causative yaj.
theorem verb_roundtrip (t : Time) (f : Bool) (a : Attitude) (c : Cue) :
    (words t f a c).filterMap parse = modes t f a c := by
  have good := (modes_valid t f a c).1
  unfold words
  generalize modes t f a c = ls at *
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.all_cons, Bool.and_eq_true] at good
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp good.1
    have hspell : spell l = [w] := by rw [spelling, hw]; rfl
    have hparse : parse w = some l := (parse_iff _ _).mpr (by simp [hspell])
    rw [List.flatMap_cons, List.filterMap_append, hspell, ih good.2]
    simp [hparse]

theorem word_iff (t : Time) (f : Bool) (a : Attitude) (c : Cue) (w : String) :
    w ∈ words t f a c ↔ ∃ l, parse w = some l ∧ l ∈ modes t f a c := by
  simp [words, List.mem_flatMap, parse_iff, and_comm]

def attitudes : List Attitude :=
  [.censure, .object .disbelief, .object .intolerance, .wonder, .assurance]

theorem covered (a : Attitude) : a ∈ attitudes := by
  cases a with
  | object r => cases r <;> decide
  | _ => decide

def analyse (t : Time) (f : Bool) (c : Cue) (w : String) : List Attitude :=
  match parse w with
  | none => []
  | some l => attitudes.filter fun a => (modes t f a c).contains l

theorem analyse_iff (t : Time) (f : Bool) (a : Attitude) (c : Cue) (w : String) :
    a ∈ analyse t f c w ↔ w ∈ words t f a c := by
  rw [word_iff]
  unfold analyse
  cases parse w <;> simp [covered]

theorem conditional_word (t : Time) (f : Bool) (a : Attitude) (c : Cue) :
    "ayājayiṣyat" ∈ words t f a c ↔ f ∧ .liN ∈ initial t a c := by
  have h : parse "ayājayiṣyat" = some .lRN := by decide
  rw [word_iff]
  simp [h, (conditional_iff t f a c).1]

theorem objections_indistinguishable (t : Time) (f : Bool) (c : Cue) (w : String) :
    .object .disbelief ∈ analyse t f c w ↔ .object .intolerance ∈ analyse t f c w := by
  rw [analyse_iff, analyse_iff, words, words, resolve, resolve]
  cases c <;> rfl

-- connects: Panini.Batch.B055 | Panini.Batch.B056 | upper_bound | Normal assurance from B056 remains consistent with B055 even for non-realization at the exclusive limit.
theorem upper_bound (t : Time) (f : Bool) :
    modes t f .assurance .uta = B055.utterance t.direction t.otherDay f .affirmation .uta ∧
    modes t f .assurance .api = B055.utterance t.direction t.otherDay f .affirmation .api ∧
    modes t f .censure .api = B055.utterance t.direction t.otherDay f .reproach .api ∧
    modes t f .censure .katham = B055.utterance t.direction t.otherDay f .reproach .katham := by
  cases t <;> cases f <;> decide


/-! ## If time and non-realization are unobserved -/

/-- Union of the six time and failure cells, for one licensing source. -/
def Source.possible : Source → List Lakara
  | .blocked => []
  | .apiJatu => [.laT]
  | .how => [.liN, .laT, .laN, .lRT, .luT, .lRN]
  | .interrogative | .objection => [.liN, .lRT, .lRN]
  | .existential | .residual => [.lRT]
  | _ => [.liN, .lRN]

theorem any_cell (p : Time → Bool → Prop) :
    (∃ t f, p t f) ↔ (p .earlierDay false ∨ p .earlierDay true) ∨
      (p .todayFuture false ∨ p .todayFuture true) ∨
      (p .laterDay false ∨ p .laterDay true) := by
  constructor
  · rintro ⟨t,f,h⟩
    cases t <;> cases f <;> simp [h]
  · rintro ((h|h)|(h|h)|(h|h)) <;> exact ⟨_,_,h⟩

theorem possible_iff (s : Source) (l : Lakara) :
    l ∈ s.possible ↔ ∃ t f, l ∈ s.outcome t f := by
  rw [any_cell]
  cases s <;> cases l <;> decide

def recover (c : Cue) (l : Lakara) : List Attitude :=
  attitudes.filter fun a => (source a c).possible.contains l

def inferReadings (c : Cue) (w : String) : List Attitude :=
  match parse w with
  | none => []
  | some l => recover c l

theorem inverse_iff (c : Cue) (w : String) (a : Attitude) :
    a ∈ inferReadings c w ↔ ∃ t f, w ∈ words t f a c := by
  simp only [word_iff, resolve]
  unfold inferReadings
  cases parse w <;> simp [recover, covered, possible_iff]

/-- With the cue but no tense or failure information certain forms
still identify censure, and three residual future cases identify wonder. -/
def identifies (c : Cue) (l : Lakara) : Prop :=
  (l = .laT ∧ c ∈ [Cue.api, .jatu, .katham]) ∨
  (l ∈ [B055.Lakara.laN, .luT] ∧ c = .katham) ∨
  (l = .lRT ∧ c ∈ [Cue.jatu, .yad, .yada])

instance (c : Cue) (l : Lakara) : Decidable (identifies c l) := by
  unfold identifies
  infer_instance

theorem singleton (c : Cue) (l : Lakara) :
    ((recover c l).length = 1 ↔ identifies c l) ∧
    (identifies c l → recover c l = [if l = .lRT then .wonder else .censure]) := by
  cases c <;> cases l <;> decide

theorem unique_iff (c : Cue) (w : String) :
    (inferReadings c w).length = 1 ↔ ∃ l, parse w = some l ∧ identifies c l := by
  unfold inferReadings
  cases parse w <;> simp [(singleton _ _).1]

theorem shared_examples :
    inferReadings .yadCa "yājayet" =
      [.censure, .object .disbelief, .object .intolerance, .wonder] ∧
    inferReadings .yatra "ayājayiṣyat" = inferReadings .yadCa "yājayet" ∧
    inferReadings .yatra "yājayiṣyati" = [] ∧
    inferReadings .yadi "yājayiṣyati" = [] ∧
    inferReadings .yada "yājayiṣyati" = [.wonder] ∧
    inferReadings .kimKila "ayājayiṣyat" = [] ∧
    inferReadings .kila "ayājayiṣyat" = [.object .disbelief, .object .intolerance] := by
  decide

theorem context_examples :
    words .earlierDay true .censure .katham =
      ["ayājayiṣyat", "yājayet", "yājayati", "ayājayat"] ∧
    words .laterDay false .censure .katham = ["yājayet", "yājayati", "yājayitā"] ∧
    words .laterDay true .censure .katham = ["ayājayiṣyat"] ∧
    analyse .earlierDay true .api "yājayati" = [.censure] ∧
    analyse .earlierDay true .api "yājayet" = [.object .disbelief, .object .intolerance] ∧
    analyse .earlierDay true .api "ayājayiṣyat" =
      [.object .disbelief, .object .intolerance, .assurance] := by
  decide

end Panini.Derivation.ModalParticles
