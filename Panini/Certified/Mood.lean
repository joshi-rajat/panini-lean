import Panini.RuleExact
import Panini.Batch.B018

/-!
# Local affix selection in the latter part of 3.3

The input is a dhātu or a competing nonverbal base together with the
analysis of *this* predication. The output is an actual affix before
substitution, person/number choice, augment rules and phonology.
`units` gives all linked upapadas in order, one list per complete
construction, before sandhi. In particular [yad, ca] and [kim, kila]
are units in their own right. Other items in the utterance, e.g. the
yadi of an unrelated clause, are outside this dependency domain.
`following` on a prohibitive records the immediately following word
in the original sequence, independently of that filtering.

Each theorem concerns the named prescription. A base rule is evaluated
before a later specific restriction on it. Thus 145 supplies its two
ordinary choices and 146–148 give the replacements. Similarly 153
precedes 157, 154 precedes 155, 161–162 precede 166 and 167 precedes
168. An additive rule can license just its new branch. In particular
158 contributes tumun and 159 restores liṅ, never loṭ.

We include 139–141 in the liṅ environments of 143–156 and 159. The Kāśikā
distinguishes nonrealization through an impediment from mere reference
to the future. Its past option ends *before* 152. No lṛṅ is inserted
by a rule which has removed the liṅ ground (146 and 151). Other
certificates concern the stated local alternatives only, including
157 at its joint grant of liṅ and loṭ.

The pinned text of 146 includes lṛṭ. The Kāśikā edition linked below
omits it from the heading but explicitly prescribes it in the gloss.
For the extent of kiṃvṛtta see also Nyāsa and Bālamanoramā at
<https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.144.htm>.
-/
namespace Panini.Certified.Mood

/-- The regular temporal alternatives which 143 and 155 can leave in force. -/
inductive Tense where
  | lat | lit | lut | lrt | lang | lung
  deriving DecidableEq

inductive Affix where
  | tense (t : Tense) | ling | lot | lrng | tumun | ktic | kta | other
  deriving DecidableEq

inductive Time where
  | past | present | future | unspecified
  deriving DecidableEq

inductive Base where
  | wishVerb | assessmentVerb | verb | nominal
  deriving DecidableEq

/-- An underlying stem and a case-number slot, independent of gender
and surface allomorphy. The fourth class covers unrelated stems. -/
inductive Interrogative where
  | kim | katara | katama | other
  deriving DecidableEq

inductive Following where
  | sma | other | boundary
  deriving DecidableEq

/-- Lexemes. Uninflected kim in the particle complex is distinguished
from a declined kim. The three verbal cues are in their existential
uses. A lexical splitting of māṅ from mā follows the alternative
reported on 175. -/
inductive Word where
  | katham | declined (stem : Interrogative) (slot : Batch.B018.Sup)
  | kim | kila | asti | bhavati | vidyate | jatu | yad | ca | yatra | yada | yadi
  | uta | api | kaccit | alam | sma | kala | samaya | vela
  | mang (following : Following) | ma | other
  deriving DecidableEq

/-- Result of the semantic analysis. Respectful employment and
conferring permission are kept separate, as are vidhi and praiṣa. -/
inductive Sense where
  | censure | disbelief | intolerance | wonder | assurance | question | concealment
  | desire | confidenceInAbility | mereProbability
  | injunction | bindingInvitation | freeInvitation | respectfulEmployment
  | deliberation | request | dispatch | permission | dueTime | other
  deriving DecidableEq

/-- A governing predicate, with the identity of its subject and the
event which is the content of that attitude. Incidental co-actions
do not occupy the content slot. -/
structure Governor where
  base : Base
  actor : Nat
  content : Nat
  addressee : Option Nat := none

structure Query where
  proposed : Affix
  base : Base := .verb
  sense : Sense := .other
  units : List (List Word) := []
  time : Time := .unspecified
  prevented : Bool := false
  ordinary : List Tense := []
  event : Nat := 0
  actor : Nat := 0
  speaker : Nat := 0
  desirer : Nat := 0
  disclosedTo : Option Nat := none
  governor : Option Governor := none
  causes : List (Nat × Nat) := []
  now : Nat := 0
  start : Nat := 0
  tickScale : Nat := 0
  good : Bool := false
  attained : Bool := false
  nameOfWhole : Option String := none

inductive Stage where
  | early | late | direct
  deriving DecidableEq

/-- 139–141 applied at the indicated position of a liṅ ground.
`direct` supplies the rule's own list without invoking that process. -/
def resolve (stage : Stage) (q : Query) (xs : List Affix) : List Affix :=
  if stage == .direct || !q.prevented then xs
  else match q.time with
    | .future => [.lrng]
    | .past => if stage == .early then .lrng :: xs else [.lrng]
    | _ => xs

def offer (stage : Stage) (test : Query → Bool) (forms : Query → List Affix)
    (q : Query) : List Affix :=
  if q.base == .nominal || !test q then [] else resolve stage q (forms q)

def run (stage : Stage) (test : Query → Bool) (forms : Query → List Affix)
    (q : Query) : Bool :=
  decide (q.proposed ∈ offer stage test forms q)

/-- Reference semantics as permissions and exclusions, with no list of
generated candidates. -/
def Verb (q : Query) := q.base = .verb ∨ q.base = .wishVerb ∨ q.base = .assessmentVerb

def Interrupted (q : Query) :=
  q.prevented = true ∧ (q.time = .past ∨ q.time = .future)

def Early (q : Query) (ordinary : Prop) :=
  (ordinary ∧ ¬(q.prevented = true ∧ q.time = .future)) ∨
  (q.proposed = .lrng ∧ Interrupted q)

def Late (q : Query) (ordinary : Prop) :=
  (ordinary ∧ ¬Interrupted q) ∨ (q.proposed = .lrng ∧ Interrupted q)

private theorem run_iff (s t f q) :
    run s t f q = true ↔ Verb q ∧ t q = true ∧ q.proposed ∈ resolve s q (f q) := by
  have hv : q.base ≠ .nominal ↔ Verb q := by unfold Verb; cases q.base <;> simp
  simp only [run, offer, decide_eq_true_eq]
  by_cases h : q.base = .nominal
  · simp [h, ← hv]
  · cases k : t q <;> simp [h, ← hv]

private theorem early_iff (q : Query) (xs : List Affix) :
    q.proposed ∈ resolve .early q xs ↔ Early q (q.proposed ∈ xs) := by
  cases h : q.time <;> cases k : q.prevented <;> simp [resolve, Early, Interrupted, h, k, or_comm]

private theorem late_iff (q : Query) (xs : List Affix) :
    q.proposed ∈ resolve .late q xs ↔ Late q (q.proposed ∈ xs) := by
  cases h : q.time <;> cases k : q.prevented <;> simp [resolve, Late, Interrupted, h, k]

private theorem direct_iff (q : Query) (xs : List Affix) :
    q.proposed ∈ resolve .direct q xs ↔ q.proposed ∈ xs := by simp [resolve]

def paired (q : Query) := q.units.any (fun u => u == [.yad, .ca] || u == [.yatra])
def Paired (q : Query) := [.yad, .ca] ∈ q.units ∨ [.yatra] ∈ q.units
def objecting (q : Query) := q.sense == .disbelief || q.sense == .intolerance
def Objection (q : Query) := q.sense = .disbelief ∨ q.sense = .intolerance

private theorem paired_iff (q : Query) : paired q = true ↔ Paired q := by
  simp [paired, Paired, List.any_eq_true, and_or_left, exists_or]

private theorem objecting_iff (q : Query) : objecting q = true ↔ Objection q := by
  simp [objecting, Objection]

def single (x : Affix) (_ : Query) := [x]
def two (x y : Affix) (_ : Query) := [x, y]
def regular (q : Query) := q.ordinary.map Affix.tense
def Temporal (q : Query) := ∃ t ∈ q.ordinary, q.proposed = .tense t

private theorem regular_iff (q : Query) : q.proposed ∈ regular q ↔ Temporal q := by
  simp [regular, Temporal, eq_comm]


def katham (q : Query) := q.sense == .censure && decide ([Word.katham] ∈ q.units)
def kathamForms (q : Query) := Affix.ling :: .tense .lat :: regular q

def Katham (q : Query) :=
  Verb q ∧ q.sense = .censure ∧ [.katham] ∈ q.units ∧
    Early q (q.proposed = .ling ∨ q.proposed = .tense .lat ∨ Temporal q)

-- coverage: 3.3.143 | exactKatham | Censure with katham adds liṅ and laṭ while preserving the regular temporal choices under the early lṛṅ schedule.
-- reading: 3.3.143 | exactKatham | Kāśikā reads vibhāṣā as leaving ordinary time affixes available and ca as adding laṭ. | Linked units, censure, time, impediment and independently available temporal affixes. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactKatham : RuleExact "3.3.143" (run .early katham kathamForms) Katham := by
  constructor
  · intro q
    simp [run_iff, early_iff, katham, kathamForms, regular_iff, Katham, and_assoc]
  · exact ⟨{proposed := .tense .lit, sense := .censure, units := [[.katham]],
            time := .past, ordinary := [.lit]}, by decide⟩
  · exact ⟨{proposed := .ling, sense := .censure, units := [[.katham]],
            time := .future, prevented := true}, by decide⟩

def interrogative : List Word → Bool
  | [.declined .kim _] | [.declined .katara _] | [.declined .katama _] => true
  | _ => false

def kimCensure (q : Query) := q.sense == .censure && q.units.any interrogative

def Interrogated (q : Query) :=
  ∃ s i, [.declined s i] ∈ q.units ∧ (s = .kim ∨ s = .katara ∨ s = .katama)

private theorem interrogative_iff (q : Query) :
    q.units.any interrogative = true ↔ Interrogated q := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨u, hu, h⟩
    unfold interrogative at h
    split at h
    · exact ⟨_, _, hu, Or.inl rfl⟩
    · exact ⟨_, _, hu, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, _, hu, Or.inr (Or.inr rfl)⟩
    · contradiction
  · rintro ⟨s, i, h, rfl | rfl | rfl⟩ <;> exact ⟨_, h, rfl⟩

def KimCensure (q : Query) :=
  Verb q ∧ q.sense = .censure ∧ Interrogated q ∧
    Early q (q.proposed = .ling ∨ q.proposed = .tense .lrt)

-- coverage: 3.3.144 | exactKim | Every case and number of kim, katara or katama licenses liṅ and lṛṭ in censure with early conditional substitution.
-- reading: 3.3.144 | exactKim | Nyāsa and Bālamanoramā include both ḍatara and ḍatama. The vibhāṣā and laṭ of 143 cease. | Declined stem analysis, sup slot, linked units, censure, time and impediment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.144.htm
theorem exactKim : RuleExact "3.3.144" (run .early kimCensure (two .ling (.tense .lrt))) KimCensure := by
  constructor
  · intro q
    simp [run_iff, early_iff, kimCensure, interrogative_iff, two, KimCensure, and_assoc,
      -List.any_eq_true]
  · exact ⟨{proposed := .lrng, sense := .censure, units := [[.declined .katama 19]],
            time := .past, prevented := true}, by decide⟩
  · exact ⟨{proposed := .tense .lat, sense := .censure,
            units := [[.declined .kim 0]]}, by decide⟩

def ObjectionChoices (q : Query) :=
  Verb q ∧ Objection q ∧ Early q (q.proposed = .ling ∨ q.proposed = .tense .lrt)

-- coverage: 3.3.145 | exactObjection | Both disbelief and intolerance license both liṅ and lṛṭ regardless of kiṃvṛtta before specializations, with the early conditional schedule.
-- reading: 3.3.145 | exactObjection | Kāśikā drops censure and rejects pairwise distribution. The general rule is tested before 146–148. | Semantic analysis, dhātu status, time and impediment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactObjection : RuleExact "3.3.145" (run .early objecting (two .ling (.tense .lrt))) ObjectionChoices := by
  constructor
  · intro q
    simp [run_iff, early_iff, objecting_iff, two, ObjectionChoices]
  · exact ⟨{proposed := .ling, sense := .intolerance}, by decide⟩
  · exact ⟨{proposed := .tense .lat, sense := .disbelief}, by decide⟩

def exclusiveFuture (q : Query) := objecting q && q.units.any (fun u =>
  u == [.kim, .kila] || u == [.asti] || u == [.bhavati] || u == [.vidyate])

def ExclusiveFuture (q : Query) :=
  Verb q ∧ Objection q ∧
  ([.kim, .kila] ∈ q.units ∨ [.asti] ∈ q.units ∨ [.bhavati] ∈ q.units ∨ [.vidyate] ∈ q.units) ∧
  q.proposed = .tense .lrt

-- coverage: 3.3.146 | exactExclusiveFuture | The complete kiṃ kila construction and the three existential expressions restrict either objection to lṛṭ even under impediment.
-- reading: 3.3.146 | exactExclusiveFuture | Kāśikā names asti, bhavati and vidyate and removes the liṅ ground entirely. | Lexemes in their analyzed senses, linked units and objection sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactExclusiveFuture : RuleExact "3.3.146"
    (run .direct exclusiveFuture (single (.tense .lrt))) ExclusiveFuture := by
  constructor
  · intro q
    simp [run_iff, direct_iff, exclusiveFuture, objecting_iff, single, ExclusiveFuture,
      List.any_eq_true, and_or_left, exists_or, or_assoc, and_assoc]
    simp [← and_or_left, and_assoc]
  · exact ⟨{proposed := .tense .lrt, sense := .disbelief, units := [[.bhavati]],
            time := .future, prevented := true}, by decide⟩
  · exact ⟨{proposed := .tense .lrt, sense := .disbelief, units := [[.kim], [.kila]]}, by decide⟩


/-- 147 in the sūtra, with the two additions of its vārttika
kept separate. The additions do not turn yadi into yad in 151 or 155. -/
def jatuYad (q : Query) :=
  objecting q && q.units.any (fun u => u == [.jatu] || u == [.yad])

def JatuYad (q : Query) :=
  Verb q ∧ Objection q ∧ ([.jatu] ∈ q.units ∨ [.yad] ∈ q.units) ∧
    Early q (q.proposed = .ling)

-- coverage: 3.3.147 | exactJatuYad | Jātu or yad gives liṅ in either objection, with early lṛṅ substitution.
-- reading: 3.3.147 | exactJatuYad | Kāśikā's sūtra reading displaces lṛṭ. The separate vārttika on yadā and yadi is outside this prescription. | Linked units, objection sense, time and impediment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactJatuYad : RuleExact "3.3.147" (run .early jatuYad (single .ling)) JatuYad := by
  constructor
  · intro q
    simp [run_iff, early_iff, jatuYad, objecting_iff, single, JatuYad,
      List.any_eq_true, and_or_left, exists_or, and_assoc]
    simp [← and_or_left, and_assoc]
  · exact ⟨{proposed := .ling, sense := .intolerance, units := [[.jatu]]}, by decide⟩
  · exact ⟨{proposed := .tense .lrt, sense := .disbelief, units := [[.yad]]}, by decide⟩

def pairedUse (test : Query → Bool) (q : Query) := paired q && test q
def pairedRule (test : Query → Bool) := run .early (pairedUse test) (single .ling)

private theorem pairedRule_iff (test : Query → Bool) (q : Query) :
    pairedRule test q = true ↔
      Verb q ∧ test q = true ∧ Paired q ∧ Early q (q.proposed = .ling) := by
  simp [pairedRule, run_iff, pairedUse, paired_iff, -List.any_eq_true, early_iff, single,
    and_assoc, and_left_comm, and_comm]

def PairedObjection (q : Query) :=
  Verb q ∧ Objection q ∧ Paired q ∧ Early q (q.proposed = .ling)

-- coverage: 3.3.148 | exactPairedObjection | Either yac ca or yatra restricts both senses from 145 to liṅ subject to the early lṛṅ schedule.
-- reading: 3.3.148 | exactPairedObjection | Kāśikā explicitly excludes one-to-one pairing between the two constructions and two senses. | Linked units with pre-sandhi segmentation, objection sense, time and impediment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactPairedObjection : RuleExact "3.3.148" (pairedRule objecting) PairedObjection := by
  constructor
  · intro q
    rw [pairedRule_iff, objecting_iff]
    rfl
  · exact ⟨{proposed := .ling, sense := .intolerance, units := [[.yad, .ca]]}, by decide⟩
  · exact ⟨{proposed := .tense .lrt, sense := .disbelief, units := [[.yatra]]}, by decide⟩

def senseIs (s : Sense) (q : Query) := q.sense == s

def PairedCensure (q : Query) :=
  Verb q ∧ q.sense = .censure ∧ Paired q ∧ Early q (q.proposed = .ling)

-- coverage: 3.3.149 | exactPairedCensure | The yac ca and yatra restriction to liṅ extends to censure with the early conditional schedule.
-- reading: 3.3.149 | exactPairedCensure | Kāśikā carries both upapadas of 148 and replaces the earlier objection senses with garhā. | Linked units, censure analysis, time and impediment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactPairedCensure : RuleExact "3.3.149" (pairedRule (senseIs .censure)) PairedCensure := by
  constructor
  · intro q
    simp [pairedRule_iff, senseIs, PairedCensure]
  · exact ⟨{proposed := .ling, sense := .censure, units := [[.yatra]]}, by decide⟩
  · exact ⟨{proposed := .ling, sense := .censure, units := [[.yad], [.ca]]}, by decide⟩

def PairedWonder (q : Query) :=
  Verb q ∧ q.sense = .wonder ∧ Paired q ∧ Early q (q.proposed = .ling)

-- coverage: 3.3.150 | exactPairedWonder | Wonder with yac ca or yatra takes liṅ subject to early conditional substitution.
-- reading: 3.3.150 | exactPairedWonder | Kāśikā identifies citrīkaraṇa with wonder and retains the full pair from 148. | Linked units, wonder analysis, time and impediment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactPairedWonder : RuleExact "3.3.150" (pairedRule (senseIs .wonder)) PairedWonder := by
  constructor
  · intro q
    simp [pairedRule_iff, senseIs, PairedWonder]
  · exact ⟨{proposed := .lrng, sense := .wonder, units := [[.yad, .ca]],
            prevented := true, time := .future}, by decide⟩
  · exact ⟨{proposed := .ling, sense := .wonder, units := [[.yad]]}, by decide⟩

def hasWord (q : Query) (w : Word) := q.units.any (fun u => decide (w ∈ u))
def Occurs (q : Query) (w : Word) := ∃ u ∈ q.units, w ∈ u

private theorem hasWord_iff (q w) : hasWord q w = true ↔ Occurs q w := by
  simp [hasWord, Occurs]

private theorem absent_iff (q w) : hasWord q w = false ↔ ¬Occurs q w := by
  simp [← hasWord_iff]

def residual (q : Query) := senseIs .wonder q && !(paired q || hasWord q .yadi)
def Residual (q : Query) :=
  Verb q ∧ q.sense = .wonder ∧ ¬Paired q ∧ ¬Occurs q .yadi ∧ q.proposed = .tense .lrt

-- coverage: 3.3.151 | exactResidual | Residual wonder excludes both units of 150 and any linked yadi and selects lṛṭ alone.
-- reading: 3.3.151 | exactResidual | Kāśikā takes ayadau to exclude yadi, leaving no liṅ ground for lṛṅ. | Linked units, token identity and wonder analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactResidual : RuleExact "3.3.151" (run .direct residual (single (.tense .lrt))) Residual := by
  constructor
  · intro q
    have hp : paired q = false ↔ ¬Paired q := by simp [← paired_iff]
    simp [run_iff, direct_iff, residual, senseIs, hp, absent_iff, single, Residual, and_assoc]
  · exact ⟨{proposed := .tense .lrt, sense := .wonder, units := [[.yad]]}, by decide⟩
  · exact ⟨{proposed := .tense .lrt, sense := .wonder, units := [[.yadi]]}, by decide⟩

def assured (q : Query) := senseIs .assurance q && (hasWord q .uta || hasWord q .api)
def Assured (q : Query) :=
  Verb q ∧ q.sense = .assurance ∧ (Occurs q .uta ∨ Occurs q .api) ∧ Late q (q.proposed = .ling)

-- coverage: 3.3.152 | exactAssured | Uta and api in the sense of bāḍham give liṅ and start mandatory lṛṅ for prevented past actions.
-- reading: 3.3.152 | exactAssured | Kāśikā excludes questioning and concealment and ends the earlier past option here. | Linked particle with its semantic effect, time and impediment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactAssured : RuleExact "3.3.152" (run .late assured (single .ling)) Assured := by
  constructor
  · intro q
    simp [run_iff, late_iff, assured, senseIs, hasWord_iff, single, Assured, and_assoc]
  · exact ⟨{proposed := .lrng, sense := .assurance, units := [[.uta]],
            time := .past, prevented := true}, by decide⟩
  · exact ⟨{proposed := .ling, sense := .assurance, units := [[.api]],
            time := .past, prevented := true}, by decide⟩


/-- Disclosure is represented by an act of expression with a recipient.
No identity requirement on that recipient is imposed by 153. -/
def reveal (q : Query) :=
  senseIs .desire q && q.desirer == q.speaker && q.disclosedTo.isSome && !hasWord q .kaccit

def Reveal (q : Query) :=
  Verb q ∧ q.sense = .desire ∧ q.desirer = q.speaker ∧
    (∃ a, q.disclosedTo = some a) ∧ ¬Occurs q .kaccit ∧ Late q (q.proposed = .ling)

-- coverage: 3.3.153 | exactReveal | The speaker's disclosure of their own wish licenses liṅ unless kaccit occurs, subject to mandatory conditional substitution.
-- reading: 3.3.153 | exactReveal | Kāśikā reads kāmapravedana as manifestation of one's own intent. This is the general provision before the explicit wish-verb rules. | Speaker, desire holder, expression event with recipient, linked words, time and impediment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactReveal : RuleExact "3.3.153" (run .late reveal (single .ling)) Reveal := by
  constructor
  · intro q
    simp [run_iff, late_iff, reveal, senseIs, absent_iff, single, Reveal, and_assoc,
      Option.isSome_iff_exists]
  · exact ⟨{proposed := .ling, sense := .desire, disclosedTo := some 1}, by decide⟩
  · exact ⟨{proposed := .ling, sense := .desire, disclosedTo := some 1,
            units := [[.kaccit]]}, by decide⟩

/-- The confidence analysis means judging the ability actually sufficient
for the action. Mere probability is a distinct reading. -/
def confidence (q : Query) := senseIs .confidenceInAbility q && !hasWord q .alam

def Confidence (q : Query) :=
  Verb q ∧ q.sense = .confidenceInAbility ∧ ¬Occurs q .alam ∧ Late q (q.proposed = .ling)

-- coverage: 3.3.154 | exactConfidence | A confident judgment of sufficient ability takes liṅ with the meaning of alam implicit and the word absent, subject to lṛṅ.
-- reading: 3.3.154 | exactConfidence | Kāśikā excludes mere likelihood and explicit alam. This is the prescription before 155. | Semantic distinction of sufficiency from probability, linked words, time and impediment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactConfidence : RuleExact "3.3.154" (run .late confidence (single .ling)) Confidence := by
  constructor
  · intro q
    simp [run_iff, late_iff, confidence, senseIs, absent_iff, single, Confidence, and_assoc]
  · exact ⟨{proposed := .ling, sense := .confidenceInAbility}, by decide⟩
  · exact ⟨{proposed := .ling, sense := .confidenceInAbility, units := [[.alam]]}, by decide⟩

/-- The external semantic classes include all verbs of the given
meaning. Link the governed event explicitly to the relevant predicate. -/
def governs (b : Base) (q : Query) (f : Governor → Bool) :=
  match q.governor with
  | some g => g.content == q.event && g.base == b && f g
  | none => false

def Governs (b : Base) (q : Query) (p : Governor → Prop) :=
  ∃ g, q.governor = some g ∧ g.base = b ∧ g.content = q.event ∧ p g

private theorem governs_iff (b q f) :
    governs b q f = true ↔ Governs b q (fun g => f g = true) := by
  cases h : q.governor <;> simp [governs, Governs, h, and_assoc]
  exact and_left_comm

def expressAssessment (q : Query) :=
  confidence q && governs .assessmentVerb q (fun _ => true) && !hasWord q .yad

def optionalLing (q : Query) := Affix.ling :: regular q

def ExpressAssessment (q : Query) :=
  Verb q ∧ q.sense = .confidenceInAbility ∧ ¬Occurs q .alam ∧
    Governs .assessmentVerb q (fun _ => True) ∧ ¬Occurs q .yad ∧
    Late q (q.proposed = .ling ∨ Temporal q)

-- coverage: 3.3.155 | exactAssessment | With an explicit verb of assessment and no yad, liṅ becomes optional alongside regular tense choices in the environment of 154.
-- reading: 3.3.155 | exactAssessment | Kāśikā carries the full sufficiency and implicit alam condition, and reads ayadi here as excluding yad. | Semantic verb class, event dependency, linked words, temporal grants, time and impediment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactAssessment : RuleExact "3.3.155"
    (run .late expressAssessment optionalLing) ExpressAssessment := by
  constructor
  · intro q
    simp [run_iff, late_iff, expressAssessment, confidence, senseIs, absent_iff, governs_iff,
      optionalLing, regular_iff, ExpressAssessment, and_assoc]
  · exact ⟨{proposed := .tense .lrt, sense := .confidenceInAbility, time := .future,
            ordinary := [.lrt], governor := some ⟨.assessmentVerb, 0, 0, none⟩}, by decide⟩
  · exact ⟨{proposed := .ling, sense := .confidenceInAbility, units := [[.yad]],
            governor := some ⟨.assessmentVerb, 0, 0, none⟩}, by decide⟩

def causal (q : Query) :=
  q.time == .future && q.causes.any (fun edge => edge.1 == q.event || edge.2 == q.event)

def Causal (q : Query) :=
  Verb q ∧ q.time = .future ∧
    ((∃ result, (q.event, result) ∈ q.causes) ∨ (∃ cause, (cause, q.event) ∈ q.causes)) ∧
    Late q (q.proposed = .ling ∨ q.proposed = .tense .lrt)

-- coverage: 3.3.156 | exactCausal | Either endpoint of a future causal relation takes liṅ or lṛṭ and takes lṛṅ upon nonrealization.
-- reading: 3.3.156 | exactCausal | Kāśikā carries vibhāṣā and uses the repetition of liṅ to restrict the rule to future actions. | Directed semantic cause and effect pairs, target event, time and impediment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactCausal : RuleExact "3.3.156" (run .late causal (two .ling (.tense .lrt))) Causal := by
  constructor
  · intro q
    have endpoints :
        q.causes.any (fun e => e.1 == q.event || e.2 == q.event) = true ↔
        ((∃ r, (q.event, r) ∈ q.causes) ∨ (∃ c, (c, q.event) ∈ q.causes)) := by
      simp [List.any_eq_true, Prod.exists, and_or_left, exists_or]
    simp [run_iff, late_iff, causal, endpoints, -List.any_eq_true, two, Causal, and_assoc]
  · exact ⟨{proposed := .tense .lrt, causes := [(2, 0)], time := .future}, by decide⟩
  · exact ⟨{proposed := .ling, causes := [(0, 2)], time := .present}, by decide⟩


/-!
An explicit wish verb has an actor of its own. The fields
`desirer` and `disclosedTo` on the target in 153 are replaced by
the governor's actor and recipient here. The Bālamanoramā reads
157 with different agents and an expression of the speaker's
intention to another. The common-agent rules can also be used
to report someone else's wish. Their dependency test excludes
icchan karoti when someone acts while wishing for something else.
-/

def differentWish (q : Query) := governs .wishVerb q fun g =>
  g.actor != q.actor && g.actor == q.speaker &&
    g.addressee.any (fun a => a != q.speaker)

def DifferentWish (q : Query) :=
  Verb q ∧ Governs .wishVerb q (fun g =>
    g.actor ≠ q.actor ∧ g.actor = q.speaker ∧ ∃ a, g.addressee = some a ∧ a ≠ q.speaker) ∧
    (q.proposed = .ling ∨ q.proposed = .lot)

private theorem addressesOther (g : Governor) (s : Nat) :
    g.addressee.any (fun a => a != s) = true ↔ ∃ a, g.addressee = some a ∧ a ≠ s := by
  cases h : g.addressee <;> simp [h]

-- coverage: 3.3.157 | exactDifferentWish | A wish verb expressing the speaker's intent to another licenses liṅ and loṭ on the desired act of a different agent.
-- reading: 3.3.157 | exactDifferentWish | Bālamanoramā requires distinct actors and disclosure to another. Local joint grant before separate conditional rules. | Wish-verb meaning, content relation, speaker, recipient and participant identities. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.157.htm
theorem exactDifferentWish : RuleExact "3.3.157"
    (run .direct differentWish (two .ling .lot)) DifferentWish := by
  constructor
  · intro q
    simp [run_iff, direct_iff, differentWish, governs_iff, addressesOther,
      two, DifferentWish, and_assoc]
  · exact ⟨{proposed := .lot, actor := 1, governor := some ⟨.wishVerb, 0, 0, some 1⟩}, by decide⟩
  · exact ⟨{proposed := .lot, actor := 0, governor := some ⟨.wishVerb, 0, 0, some 1⟩}, by decide⟩

def sharedWish (q : Query) := governs .wishVerb q (fun g => g.actor == q.actor)
def Common (q : Query) := Governs .wishVerb q (fun g => g.actor = q.actor)

private theorem sharedWish_iff (q : Query) : sharedWish q = true ↔ Common q := by
  simp [sharedWish, governs_iff, Common]

def Infinitive (q : Query) := Verb q ∧ Common q ∧ q.proposed = .tumun

-- coverage: 3.3.158 | exactInfinitive | A shared agent of wishing and of the wished-for action licenses tumun on the latter.
-- reading: 3.3.158 | exactInfinitive | Kāśikā measures identity against the tumun base. An unrelated simultaneous act cannot be the wish content. | Wish predicate, content event, actor identities and verbal base. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactInfinitive : RuleExact "3.3.158" (run .direct sharedWish (single .tumun)) Infinitive := by
  constructor
  · intro q
    simp [run_iff, direct_iff, sharedWish_iff, single, Infinitive]
  · exact ⟨{proposed := .tumun, actor := 3, governor := some ⟨.wishVerb, 3, 0, none⟩}, by decide⟩
  · exact ⟨{proposed := .tumun, actor := 3, governor := some ⟨.wishVerb, 3, 1, none⟩}, by decide⟩

def Restored (q : Query) := Verb q ∧ Common q ∧ Late q (q.proposed = .ling)

-- coverage: 3.3.159 | exactRestored | The common-agent construction regains the liṅ branch with lṛṅ for impeded past or future realization.
-- reading: 3.3.159 | exactRestored | Kāśikā and Nyāsa take this as restoring liṅ alongside the separate tumun of 158, leaving loṭ displaced. | Wish meaning, dependency and shared actor, time and impediment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.159.htm
theorem exactRestored : RuleExact "3.3.159" (run .late sharedWish (single .ling)) Restored := by
  constructor
  · intro q
    simp [run_iff, late_iff, sharedWish_iff, single, Restored]
  · exact ⟨{proposed := .ling, governor := some ⟨.wishVerb, 0, 0, none⟩}, by decide⟩
  · exact ⟨{proposed := .lot, governor := some ⟨.wishVerb, 0, 0, none⟩}, by decide⟩

def presentWish (q : Query) := q.time == .present && q.base == .wishVerb
def PresentWish (q : Query) :=
  q.base = .wishVerb ∧ q.time = .present ∧ (q.proposed = .ling ∨ q.proposed = .tense .lat)

-- coverage: 3.3.160 | exactPresentWish | The wish predicate itself takes optional liṅ beside laṭ in the present.
-- reading: 3.3.160 | exactPresentWish | Kāśikā changes the locus to the verb expressing desire and drops the shared-agent requirement. | Predicate meaning and time. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactPresentWish : RuleExact "3.3.160"
    (run .direct presentWish (two .ling (.tense .lat))) PresentWish := by
  constructor
  · intro q
    cases h : q.base <;> simp [run_iff, direct_iff, presentWish, two, PresentWish, Verb, h]
  · exact ⟨{proposed := .tense .lat, base := .wishVerb, time := .present}, by decide⟩
  · exact ⟨{proposed := .ling, base := .wishVerb, time := .past}, by decide⟩

/-- These six senses qualify the meaning expressed through the suffix.
No inference from an isolated token is presumed. -/
def directives (q : Query) := decide (q.sense ∈
  [Sense.injunction, .bindingInvitation, .freeInvitation, .respectfulEmployment,
    .deliberation, .request])

def Directive (q : Query) :=
  q.sense = .injunction ∨ q.sense = .bindingInvitation ∨ q.sense = .freeInvitation ∨
    q.sense = .respectfulEmployment ∨ q.sense = .deliberation ∨ q.sense = .request

private theorem directives_iff (q : Query) : directives q = true ↔ Directive q := by
  simp [directives, Directive]

def DirectiveLing (q : Query) := Verb q ∧ Directive q ∧ q.proposed = .ling
def DirectiveLot (q : Query) := Verb q ∧ Directive q ∧ q.proposed = .lot

-- coverage: 3.3.161 | exactDirectiveLing | Liṅ is prescribed for injunction, both invitation types, respectful employment, deliberation and request.
-- reading: 3.3.161 | exactDirectiveLing | Kāśikā distinguishes obligatory and free invitations and treats the six as qualifiers of affix meaning before special rules. | Semantic force of the predication and verbal status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactDirectiveLing : RuleExact "3.3.161"
    (run .direct directives (single .ling)) DirectiveLing := by
  constructor
  · intro q
    simp [run_iff, direct_iff, directives_iff, single, DirectiveLing]
  · exact ⟨{proposed := .ling, sense := .bindingInvitation}, by decide⟩
  · exact ⟨{proposed := .ling, sense := .question}, by decide⟩

-- coverage: 3.3.162 | exactDirectiveLot | Loṭ is added over precisely the six uses of 161.
-- reading: 3.3.162 | exactDirectiveLot | Kāśikā carries all six senses into the separate loṭ grant including deliberation and request. | Semantic force of the predication and verbal status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactDirectiveLot : RuleExact "3.3.162"
    (run .direct directives (single .lot)) DirectiveLot := by
  constructor
  · intro q
    simp [run_iff, direct_iff, directives_iff, single, DirectiveLot]
  · exact ⟨{proposed := .lot, sense := .deliberation}, by decide⟩
  · exact ⟨{proposed := .lot, sense := .dueTime}, by decide⟩


/-!
For 165 and 166 we test the exceptional loṭ alone. No assumption is
made here about which individual kṛtya a stem could otherwise take.
Times are counts of ticks on a shared clock. One muhūrta occupies
`tickScale + 1` ticks, so the scale can be arbitrarily fine.
-/

def directions (q : Query) :=
  decide (q.sense ∈ [Sense.dispatch, .permission, .dueTime])
def Direction (q : Query) :=
  q.sense = .dispatch ∨ q.sense = .permission ∨ q.sense = .dueTime

private theorem directions_iff (q : Query) : directions q = true ↔ Direction q := by
  simp [directions, Direction]

def afterInterval (q : Query) := decide (q.now + (q.tickScale + 1) < q.start)
def Beyond (q : Query) := ∃ d : Nat, q.start = q.now + (q.tickScale + 1) + (d + 1)

private theorem beyond_iff (q : Query) : afterInterval q = true ↔ Beyond q := by
  rw [afterInterval, decide_eq_true_eq, Beyond]
  constructor
  · intro h
    exact ⟨q.start - (q.now + (q.tickScale + 1)) - 1, by omega⟩
  · rintro ⟨d, h⟩
    omega

def delayedSma (q : Query) := directions q && afterInterval q && hasWord q .sma
def DelayedSma (q : Query) :=
  Verb q ∧ Direction q ∧ Beyond q ∧ Occurs q .sma ∧ q.proposed = .lot

-- coverage: 3.3.165 | exactDelayedSma | An action beyond one muhūrta in dispatch, permission or due time with sma takes loṭ alone.
-- reading: 3.3.165 | exactDelayedSma | Kāśikā carries the time and three sense restrictions of 164 and displaces both liṅ and the kṛtyas. | Temporal coordinates and precision, linked particle and sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactDelayedSma : RuleExact "3.3.165"
    (run .direct delayedSma (single .lot)) DelayedSma := by
  constructor
  · intro q
    simp [run_iff, direct_iff, delayedSma, directions_iff, beyond_iff,
      hasWord_iff, single, DelayedSma, and_assoc]
  · exact ⟨{proposed := .lot, sense := .dispatch, units := [[.sma]], start := 2}, by decide⟩
  · exact ⟨{proposed := .lot, sense := .dispatch, units := [[.sma]], start := 1}, by decide⟩

def respectfulSma (q : Query) := senseIs .respectfulEmployment q && hasWord q .sma
def RespectfulSma (q : Query) :=
  Verb q ∧ q.sense = .respectfulEmployment ∧ Occurs q .sma ∧ q.proposed = .lot

-- coverage: 3.3.166 | exactRespectfulSma | In respectful employment sma restricts the choice to loṭ at every temporal distance.
-- reading: 3.3.166 | exactRespectfulSma | Kāśikā carries sma and Bālamanoramā explicitly drops the preceding delay restriction. The liṅ of 161 is displaced. | Linked particle and sense of respectful employment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.166.htm
theorem exactRespectfulSma : RuleExact "3.3.166"
    (run .direct respectfulSma (single .lot)) RespectfulSma := by
  constructor
  · intro q
    simp [run_iff, direct_iff, respectfulSma, senseIs, hasWord_iff, single,
      RespectfulSma, and_assoc]
  · exact ⟨{proposed := .lot, sense := .respectfulEmployment, units := [[.sma]]}, by decide⟩
  · exact ⟨{proposed := .ling, sense := .respectfulEmployment, units := [[.sma]]}, by decide⟩

def timeNominal (q : Query) :=
  directions q && (hasWord q .kala || hasWord q .samaya || hasWord q .vela)

def TimeNominal (q : Query) :=
  Direction q ∧ (Occurs q .kala ∨ Occurs q .samaya ∨ Occurs q .vela)

private theorem timeNominal_iff (q : Query) : timeNominal q = true ↔ TimeNominal q := by
  simp [timeNominal, TimeNominal, directions_iff, hasWord_iff, or_assoc]

def TimeInfinitive (q : Query) := Verb q ∧ TimeNominal q ∧ q.proposed = .tumun

-- coverage: 3.3.167 | exactTimeInfinitive | Kāla, samaya or velā in the three praiṣa senses licenses tumun.
-- reading: 3.3.167 | exactTimeInfinitive | Kāśikā carries praiṣa and its companions to exclude descriptive uses. This tests the grant before 168, with lyuṭ from independent vāsarūpa outside the rule. | Linked nominal lexemes and semantic force. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactTimeInfinitive : RuleExact "3.3.167"
    (run .direct timeNominal (single .tumun)) TimeInfinitive := by
  constructor
  · intro q
    simp [run_iff, direct_iff, timeNominal_iff, single, TimeInfinitive]
  · exact ⟨{proposed := .tumun, sense := .dueTime, units := [[.vela]]}, by decide⟩
  · exact ⟨{proposed := .tumun, sense := .other, units := [[.kala]]}, by decide⟩

def withYad (q : Query) := timeNominal q && hasWord q .yad
def TimeLing (q : Query) := Verb q ∧ TimeNominal q ∧ Occurs q .yad ∧ q.proposed = .ling

-- coverage: 3.3.168 | exactTimeLing | Linked yad replaces the tumun of 167 with liṅ in the same three senses and with the same time nominals.
-- reading: 3.3.168 | exactTimeLing | Kāśikā specifies yad. The commentary preserves the praiṣa senses even with yad and excludes a merely descriptive kāla. | Linked nominal and particle identities, semantic force. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.168.htm
theorem exactTimeLing : RuleExact "3.3.168" (run .direct withYad (single .ling)) TimeLing := by
  constructor
  · intro q
    simp [run_iff, direct_iff, withYad, timeNominal_iff, hasWord_iff, single,
      TimeLing, and_assoc]
  · exact ⟨{proposed := .ling, sense := .permission, units := [[.samaya], [.yad]]}, by decide⟩
  · exact ⟨{proposed := .ling, sense := .permission, units := [[.samaya], [.yadi]]}, by decide⟩


/-- In a blessing the semantic object of desire is the attainment
of a desired good. Attainment is evaluated before that act.
The same liṅ affix is here in the āśis environment. -/
def blessing (q : Query) := senseIs .desire q && q.good && !q.attained
def Blessing (q : Query) :=
  q.sense = .desire ∧ q.good = true ∧ q.attained = false

private theorem blessing_iff (q : Query) : blessing q = true ↔ Blessing q := by
  simp [blessing, senseIs, Blessing, and_assoc]

def Benediction (q : Query) :=
  Verb q ∧ Blessing q ∧ (q.proposed = .ling ∨ q.proposed = .lot)

-- coverage: 3.3.173 | exactBenediction | A wish for the attainment of an as yet unattained good licenses both liṅ and loṭ.
-- reading: 3.3.173 | exactBenediction | Kāśikā takes āśis to qualify the root meaning. This liṅ enters later benedictive morphology. | Desire for attainment, value of the object and prior attainment status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactBenediction : RuleExact "3.3.173"
    (run .direct blessing (two .ling .lot)) Benediction := by
  constructor
  · intro q
    simp [run_iff, direct_iff, blessing_iff, two, Benediction]
  · exact ⟨{proposed := .ling, sense := .desire, good := true}, by decide⟩
  · exact ⟨{proposed := .lot, sense := .desire, good := true, attained := true}, by decide⟩

def nameBlessing (q : Query) := blessing q && q.nameOfWhole.isSome

def NameBlessing (q : Query) :=
  Verb q ∧ Blessing q ∧ (∃ n, q.nameOfWhole = some n) ∧
    (q.proposed = .ktic ∨ q.proposed = .kta)

-- coverage: 3.3.174 | exactNameBlessing | The same blessing in an expression constituting a name licenses the two nominalizing choices ktic and kta.
-- reading: 3.3.174 | exactNameBlessing | Kāśikā requires saṃjñā of the whole and expressly preserves kta beside ktic. | Object and attainment analysis of the wish, intended naming function of the whole. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactNameBlessing : RuleExact "3.3.174"
    (run .direct nameBlessing (two .ktic .kta)) NameBlessing := by
  constructor
  · intro q
    simp [run_iff, direct_iff, nameBlessing, blessing_iff, Option.isSome_iff_exists,
      two, NameBlessing, and_assoc]
  · exact ⟨{proposed := .ktic, sense := .desire, good := true,
            nameOfWhole := some "bhūti"}, by decide⟩
  · exact ⟨{proposed := .kta, sense := .desire, good := true}, by decide⟩

def prohibitive (q : Query) := q.units.flatten.any (fun w => match w with
  | .mang _ => true
  | _ => false)

def Prohibitive (q : Query) :=
  Verb q ∧ (∃ f, Occurs q (.mang f)) ∧ q.proposed = .tense .lung

private theorem prohibitive_iff (q : Query) :
    prohibitive q = true ↔ ∃ f, Occurs q (.mang f) := by
  rw [prohibitive, List.any_eq_true]
  constructor
  · rintro ⟨w, hw, h⟩
    split at h
    · exact ⟨_, List.mem_flatten.mp hw⟩
    · contradiction
  · rintro ⟨f, hf⟩
    exact ⟨.mang f, List.mem_flatten.mpr hf, rfl⟩

-- coverage: 3.3.175 | exactProhibitive | Linked māṅ imposes luṅ over competing lakāras, prior to the additional option of 176.
-- reading: 3.3.175 | exactProhibitive | Kāśikā reports an alternative distinguishing the homophonous particle mā without the marker. This rule tests actual māṅ. | Lexical analysis of the particle and its relation to the dhātu. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactProhibitive : RuleExact "3.3.175"
    (run .direct prohibitive (single (.tense .lung))) Prohibitive := by
  constructor
  · intro q
    simp [run_iff, direct_iff, prohibitive_iff, single, Prohibitive]
  · exact ⟨{proposed := .tense .lung, units := [[.mang .other]]}, by decide⟩
  · exact ⟨{proposed := .tense .lung, units := [[.ma]]}, by decide⟩

def prohibitiveSma (q : Query) := hasWord q (.mang .sma)
def ProhibitiveSma (q : Query) :=
  Verb q ∧ Occurs q (.mang .sma) ∧
    (q.proposed = .tense .lang ∨ q.proposed = .tense .lung)

-- coverage: 3.3.176 | exactProhibitiveSma | When sma directly follows māṅ, laṅ is available together with luṅ.
-- reading: 3.3.176 | exactProhibitiveSma | Kāśikā identifies sma as the following word of māṅ and carries luṅ through ca. | Lexical particle identity, dependency and original next-word analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactProhibitiveSma : RuleExact "3.3.176"
    (run .direct prohibitiveSma (two (.tense .lang) (.tense .lung))) ProhibitiveSma := by
  constructor
  · intro q
    simp [run_iff, direct_iff, prohibitiveSma, hasWord_iff, two, ProhibitiveSma]
  · exact ⟨{proposed := .tense .lang, units := [[.mang .sma], [.sma]]}, by decide⟩
  · exact ⟨{proposed := .tense .lang, units := [[.mang .other], [.other], [.sma]]}, by decide⟩

end Panini.Certified.Mood
