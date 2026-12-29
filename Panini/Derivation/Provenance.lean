import Panini.Batch.B075
import Panini.Batch.B078
import Panini.Batch.B083
import Panini.Batch.B084
import Panini.Batch.B085
import Panini.Batch.B139

/-!
# Texts, their promulgators and their pupils

The Kāśikāvṛtti distinguishes a narrative about Yayāti, instruction
transmitted by a teacher, and independent discovery. The first takes
an accusative topic and the other two an instrumental agent. The further
derivative for a student or knower takes *the text* in the accusative.
Its ending disappears under 4.2.64. For a teacher-qualified pupil this
distinction remains relevant to a directional compound under 6.2.104.

* [Kāśikā 4.2.59, 64, 66, 112–114](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/)
* [Kāśikā 4.3.87, 101–111, 115](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/)
* [Nyāsa on 4.3.101, including iñ in Āpiśali](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.101.htm)
* [Iñ in the gotra reading, numbered 4.2.112 in this project](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.112.htm)
* [Kāśikā on restrictions on independent use](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.66.htm)
* [Yāyāta in directional compounds](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.103.htm)
* [Pāṇinīya as pupil or treatise](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.104.htm)

The caller chooses a semantically suitable taddhita construction. Inputs
supply the cases in its paraphrase. This is a sample of teaching traditions
and named works, without independent chronological or biographical claims.
The manual pairings test eligibility for the *special* branch only. A
failure never rules out an unrelated use. Outputs are uninflected IAST
stems and a local accent instruction, without external sandhi.
-/

namespace Panini.Derivation.Provenance

open Panini.Batch

abbrev Case := B084.Case
abbrev Purpose := B075.Purpose
abbrev Activity := B084.Activity

inductive Course where
  | grammar (scholar : B085.Scholar)
  | katha | caraka | tittiri | kasyapa | bhallava | saunaka
  | paired (teacher : B085.Teacher) (work : B085.Work)
  deriving DecidableEq, Repr

def teacherName : B085.Teacher → String
  | .«kalāpin» => "kalāpin"
  | .chagalin => "chagalin"
  | .«pārāśarya» => "pārāśarya"
  | .«śilālin» => "śilālin"
  | .karmanda => "karmanda"
  | .«kṛśāśva» => "kṛśāśva"

def Course.speaker : Course → B084.Speaker
  | .grammar .«pāṇini» => { name := "pāṇini" }
  | .grammar .«āpiśali» => { name := "āpiśali" }
  | .katha => { name := "kaṭha", lineage := ["vaiśampāyana"] }
  | .caraka => { name := "caraka" }
  | .tittiri => { name := "tittiri" }
  | .kasyapa => { name := "kāśyapa", sage := true }
  | .bhallava => { name := "bhāllava", sage := true, ancient := true }
  | .saunaka => { name := "śaunaka" }
  | .paired t _ => { name := teacherName t, lineage :=
      match t with
      | .«kalāpin» => ["vaiśampāyana"]
      | .chagalin => ["kalāpin", "vaiśampāyana"]
      | _ => [] }

def Course.genre : Course → B084.Genre
  | .grammar _ => .other
  | .kasyapa => .kalpa
  | .bhallava => .brahmana
  | .paired _ w => if w = .vedic then .mantra else .other
  | _ => .mantra

/-- Only the two ordinary grammar bases need a surviving background
choice here. The manuals use their dedicated rules after the prokta
guard. The provisional affix is not a claim about an unrelated work. -/
def Course.prior : Course → B084.Affix
  | .grammar s =>
    let candidate := match s with
      | .«pāṇini» => B078.basic "pARini".toList .nonPlace
      | .«āpiśali» => B078.gotra "ApiSali".toList .other
    if .cha ∈ candidate then .cha else .«aṇ»
  | .kasyapa | .saunaka | .bhallava => .cha
  | _ => .«aṇ»

/-- The two grammars can also be named on their own. The other sampled
courses require the agent derivation, including the four manual cases
explicitly mentioned in the Kāśikā on 4.2.66. -/
def Course.free : Course → Bool
  | .grammar _ => true
  | _ => false

def outer (k : Course) : Purpose → Option B075.Analysis
  | .alone => if k.free then some .independent else none
  | .agent v r u => B075.license (.elided .aR) (v = .acc ∧ (r = true ∨ u = true))

/-- The prior plan preserves the suffix before the 4.3.108–111
exceptions. An override replaces the prior choice. An inner luk
belongs to 4.3.107 and is independent of the outer analysis. -/
structure Transmission where
  prior : B084.Plan
  overrideAffix : Option B085.Affix
  stem : String
  deriving DecidableEq, Repr

def applyRules (k : Course) (p : B084.Plan) : Option Transmission := do
  match k with
  | .paired t w =>
    let q := B085.Reading.taught t w
    let a ← (B085.select .instrumental q).head?
    let spellings ← B085.stems .instrumental q
    let word ← spellings.head?
    return ⟨p, some a, word⟩
  | _ =>
    let word ← B084.simpleStem p
    return ⟨p, none, word⟩

def transmit (k : Course) (c : Case) (a : Activity) : Option Transmission :=
  (B084.prokta k.speaker c a k.genre k.prior).bind (applyRules k)

structure Teaching where
  text : Transmission
  useOfText : B075.Analysis
  deriving DecidableEq, Repr

def teaching (k : Course) (c : Case) (a : Activity) (p : Purpose) : Option Teaching := do
  let text ← transmit k c a
  let useOfText ← outer k p
  return ⟨text, useOfText⟩

/-- Each teacher has a particular kind of work in the paired branch.
The two manuals follow the order of their respective teacher lists. -/
def assignment : B085.Teacher → B085.Work
  | .«kalāpin» | .chagalin => .vedic
  | .«pārāśarya» | .karmanda => .«bhikṣuSūtra»
  | .«śilālin» | .«kṛśāśva» => .«naṭaSūtra»

def valid : Course → Prop
  | .paired t w => w = assignment t
  | _ => True

def allowed (k : Course) : Purpose → Prop
  | .alone => k.free = true
  | .agent v r u => v = .acc ∧ (r = true ∨ u = true)


/-! ## Which affix survives -/

def Course.initial (k : Course) : B084.Plan :=
  B084.transmission k.speaker k.genre k.prior

def replacement : B085.Teacher → B085.Affix
  | .«kalāpin» => .«aṇ»
  | .chagalin => .«ḍhinuk»
  | .«pārāśarya» | .«śilālin» => .«ṇini»
  | .karmanda | .«kṛśāśva» => .ini

/-- The expected unaccented stems, including the -in finals before
inflection. Values on unpaired inputs are never returned by transmit. -/
def expected : Course → String
  | .grammar .«pāṇini» => "pāṇinīya"
  | .grammar .«āpiśali» => "āpiśala"
  | .katha => "kaṭha"
  | .caraka => "caraka"
  | .tittiri => "taittirīya"
  | .kasyapa => "kāśyapin"
  | .bhallava => "bhāllavin"
  | .saunaka => "śaunakin"
  | .paired .«kalāpin» _ => "kālāpa"
  | .paired .chagalin _ => "chāgaleyin"
  | .paired .«pārāśarya» _ => "pārāśarin"
  | .paired .«śilālin» _ => "śailālin"
  | .paired .karmanda _ => "karmandin"
  | .paired .«kṛśāśva» _ => "kṛśāśvin"

def result (k : Course) : Transmission :=
  ⟨k.initial, match k with | .paired t _ => some (replacement t) | _ => none, expected k⟩

instance (k : Course) : Decidable (valid k) := by
  unfold valid
  cases k <;> simp only <;> infer_instance

instance (k : Course) (p : Purpose) : Decidable (allowed k p) := by
  cases p <;> unfold allowed <;> infer_instance

def usage : Purpose → B075.Analysis
  | .alone => .independent
  | .agent .. => .elided .aR

-- coverage: 4.2.112 | grammar_prior | Āpiśali is taken as an iñ-gotra with more than two vowels, so its ordinary cha is displaced.
-- coverage: 4.2.114 | grammar_prior | Vṛddha Pāṇini takes cha in the ordinary grammar derivation.
-- connects: Panini.Batch.B078 | Panini.Batch.B084 | grammar_prior | Despite two vṛddha names, the earlier derivational history yields distinct promulgation suffixes.
theorem grammar_prior (clan : B078.Clan) :
    B078.basic "pARini".toList .nonPlace = [.cha] ∧
    B078.basic "ApiSali".toList .nonPlace = [.cha] ∧
    B078.gotra "ApiSali".toList clan = [.aN] ∧
    (Course.grammar .«pāṇini»).initial.visible = some .cha ∧
    (Course.grammar .«āpiśali»).initial.visible = some .«aṇ» := by
  cases clan <;> decide

-- coverage: 4.3.102 | early_choices | Tittiri gives chaṇ on the mantra route to taittirīya.
-- coverage: 4.3.103 | early_choices | Kāśyapa as a sage gives ṇini in the Kalpa example.
-- coverage: 4.3.105 | early_choices | The ancient sage Bhāllava's Brāhmaṇa gives ṇini.
-- coverage: 4.3.106 | early_choices | Śaunaka gives ṇini in the sampled mantra reading.
theorem early_choices :
    [Course.tittiri, .kasyapa, .bhallava, .saunaka].map
      (fun k => (k.initial.visible, B084.simpleStem k.initial)) =
        [(some .«chaṇ», some "taittirīya"), (some .«ṇini», some "kāśyapin"),
         (some .«ṇini», some "bhāllavin"), (some .«ṇini», some "śaunakin")] := by
  rfl

-- coverage: 4.3.104 | pupil_overrides | Both pupils, like Kaṭha, receive a provisional ṇini through the direct teacher.
-- coverage: 4.3.108 | pupil_overrides | Kalāpin's special aṇ displaces direct-pupil ṇini.
-- coverage: 4.3.109 | pupil_overrides | Chagalin's special ḍhinuk replaces direct-pupil ṇini, yielding chāgaleyin.
-- connects: Panini.Batch.B084 | Panini.Batch.B085 | pupil_overrides | The actual direct-pupil selection precedes two different special replacements.
theorem pupil_overrides :
    let k := Course.paired .«kalāpin» .vedic
    let c := Course.paired .chagalin .vedic
    [Course.katha, k, c].map (fun q => q.initial.suffix) = [.«ṇini», .«ṇini», .«ṇini»] ∧
    transmit k .instr .promulgate = some ⟨k.initial, some .«aṇ», "kālāpa"⟩ ∧
    transmit c .instr .promulgate = some ⟨c.initial, some .«ḍhinuk», "chāgaleyin"⟩ := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 4.3.110 | paired_only | Pārāśarya with the mendicants' manual and Śilālin with the actors' manual receive ṇini.
-- coverage: 4.3.111 | paired_only | Karmanda and Kṛśāśva receive ini with the same respective manuals, excluding crossed assignments.
-- connects: Panini.Batch.B084 | Panini.Batch.B085 | paired_only | Special manual and Vedic plans replace the initial plan only on the corresponding subject.
theorem paired_only (t : B085.Teacher) (w : B085.Work) :
    let k := Course.paired t w
    applyRules k k.initial =
      if w = assignment t then some ⟨k.initial, some (replacement t), expected k⟩
      else none := by
  cases t <;> cases w <;> rfl

theorem inner_eq (k : Course) :
    applyRules k k.initial = if valid k then some (result k) else none := by
  cases k with
  | grammar s => cases s <;> rfl
  | paired t w => exact paired_only t w
  | _ => rfl

-- coverage: 4.3.101 | transmit_eq | Require an instrumental promulgator even when a later special suffix is available.
theorem transmit_eq (k : Course) (c : Case) (a : Activity) :
    transmit k c a = if c = .instr ∧ a = .promulgate ∧ valid k
    then some (result k) else none := by
  unfold transmit B084.prokta
  by_cases hc : c = .instr <;> by_cases ha : a = .promulgate <;>
    simp [hc, ha]
  exact inner_eq k

-- coverage: 4.2.59 | outer_agent | Both study and knowledge independently license the agent suffix on an accusative text.
-- coverage: 4.2.64 | outer_agent | The agent ending on every prokta base is elided independently of the teacher or underlying suffix.
theorem outer_agent (k : Course) (t : B075.Tradition) (v : B075.Vibhakti) (r u : Bool) :
    outer k (.agent v r u) = B075.study (.prokta t) v r u ∧
    (outer k (.agent v r u) = some (.elided .aR) ↔
      v = .acc ∧ (r = true ∨ u = true)) := by
  exact ⟨rfl, by simp [outer]⟩

theorem outer_eq (k : Course) (p : Purpose) :
    outer k p = if allowed k p then some (usage p) else none := by
  cases p <;> rfl

-- connects: Panini.Batch.B075 | Panini.Batch.B084 | teaching_iff | Instrumental promulgation and accusative study or knowledge are two separately checked steps.
theorem teaching_iff (k : Course) (c : Case) (a : Activity) (p : Purpose) (y : Teaching) :
    teaching k c a p = some y ↔
      c = .instr ∧ a = .promulgate ∧ valid k ∧ allowed k p ∧
        ⟨result k, usage p⟩ = y := by
  unfold teaching
  rw [transmit_eq, outer_eq]
  split <;> split <;> simp_all [and_assoc]
  all_goals grind



theorem teaching_some (k : Course) (c : Case) (a : Activity) (p : Purpose) :
    (teaching k c a p).isSome = true ↔
      c = .instr ∧ a = .promulgate ∧ valid k ∧ allowed k p := by
  simp [Option.isSome_iff_exists, teaching_iff]

-- coverage: 4.2.66 | alone_iff | Only the grammar examples allow a bare prokta text here, excluding the Vedic and paired manual examples.
-- connects: Panini.Batch.B075 | Panini.Batch.B085 | alone_iff | A licensed promulgation for a manual still needs the further study or knowledge construction.
theorem alone_iff (k : Course) (c : Case) (a : Activity) :
    (teaching k c a .alone).isSome = true ↔
      c = .instr ∧ a = .promulgate ∧ ∃ s, k = .grammar s := by
  rw [teaching_some]
  cases k <;> simp [valid, allowed, Course.free]

theorem agreement (p : Purpose) :
    outer (.grammar .«pāṇini») p = B075.proktaUse .paniniGrammar p ∧
    outer .katha p = B075.proktaUse .kathaVeda p := by
  cases p <;> exact ⟨rfl, rfl⟩

theorem luk_iff (k : Course) :
    k.initial.visible = none ↔ k = .katha ∨ k = .caraka := by
  cases k with
  | grammar s => cases s <;> decide
  | paired t w => cases t <;> cases w <;> decide
  | _ => decide

-- coverage: 4.3.107 | two_deletions | Kaṭha and Caraka alone in this fragment delete both suffixes, preserving the different inner histories.
-- connects: Panini.Batch.B075 | Panini.Batch.B084 | two_deletions | A valid student name can hide both the prokta suffix and the independent student suffix.
theorem two_deletions (k : Course) (c : Case) (a : Activity) (p : Purpose) :
    (∃ y, teaching k c a p = some y ∧ y.text.prior.visible = none ∧
      y.useOfText = .elided .aR ∧ y.text.stem = k.speaker.name) ↔
      c = .instr ∧ a = .promulgate ∧ (k = .katha ∨ k = .caraka) ∧
        ∃ r u, p = .agent .acc r u ∧ (r = true ∨ u = true) := by
  constructor
  · rintro ⟨y, ht, hl, hu, _⟩
    obtain ⟨hc, ha, _, hp, rfl⟩ := (teaching_iff ..).mp ht
    refine ⟨hc, ha, (luk_iff k).mp hl, ?_⟩
    cases p with
    | alone => contradiction
    | agent v r u =>
      change v = .acc ∧ _ at hp
      exact ⟨r, u, by rw [hp.1], hp.2⟩
  · rintro ⟨rfl, rfl, hk, r, u, rfl, h⟩
    rcases hk with rfl | rfl
    all_goals
      refine ⟨_, (teaching_iff ..).mpr ⟨rfl, rfl, trivial, ⟨rfl, h⟩, rfl⟩, rfl, rfl, rfl⟩

/-! ## A subject of composition, independent discovery, or teaching -/

def topicStem : B083.Topic → String
  | .yayati => "yayāti"
  | .subhadra => "subhadrā"
  | .sariraka => "śārīraka"

def written (c : Case) (t : B083.Topic) (r : B083.Referent) : Option String := do
  let given := if c = .acc then B083.CaseRole.accusative else .other
  let a ← (B083.directed given (.madeAbout t) r).head?
  let f ← match a with
    | .«aṇ» => some B084.Affix.«aṇ»
    | .cha => some B084.Affix.cha
    | _ => none
  B084.simpleStem (B084.attach (topicStem t) f)

def title : B083.Topic → String
  | .yayati => "yāyāta"
  | .subhadra => "saubhadra"
  | .sariraka => "śārīrakīya"

-- coverage: 4.3.87 | title_eq | Require the accusative topic and an actual book for all three sampled titles.
-- connects: Panini.Batch.B083 | Panini.Batch.B084 | title_eq | Render the governed affix after the topic, including ordinary aṇ and the vṛddha cha case.
theorem title_eq (c : Case) (t : B083.Topic) (r : B083.Referent) :
    written c t r = if c = .acc ∧ r = .book then some (title t) else none := by
  by_cases h : c = .acc
  · subst c
    cases t <;> cases r <;> rfl
  · simp [written, B083.directed, B083.governed, h]

def discovery (c : Case) (s : B085.Scholar) (h : B085.Learning) : Option String := do
  let v := if c = .instr then B085.Vibhakti.instrumental else .other
  let xs ← B085.stems v (.discovery s h)
  xs.head?

-- coverage: 4.3.115 | discovery_eq | Only independent knowledge licenses the two instrumental discovery readings.
-- connects: Panini.Batch.B084 | Panini.Batch.B085 | discovery_eq | The stem for discovery equals the promulgated grammar stem despite the distinct semantic tests.
theorem discovery_eq (c : Case) (s : B085.Scholar) (h : B085.Learning) :
    discovery c s h =
      if h = .independently then
        (teaching (.grammar s) c .promulgate .alone).map (·.text.stem)
      else none := by
  by_cases hc : c = .instr
  · subst c
    cases s <;> cases h <;> rfl
  · simp [discovery, teaching, transmit_eq, hc]
    cases s <;> cases h <;>
      change ∀ a : List String, some [] = some a → a = []
    all_goals simp



/-! ## Directional compounds formed after derivation

A student or knower may qualify as a pupil in the teacher's tradition.
That extra fact is explicit. Studying a text alone does not infer a
personal relationship. For the two narrative examples we supply the
ākhyāna sense. The śārīraka example and the unextended grammatical
works are treatises. Any grade change occurred before compounding,
outside the heading 7.3.10. We query the local instruction only.
See [Kāśikā 6.2.105](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.105.htm).
-/

inductive Query where
  | school (k : Course) (a : Activity) (p : Purpose) (pupil : Bool)
  | subject (t : B083.Topic) (referent : B083.Referent)
  | innovation (s : B085.Scholar) (how : B085.Learning)

def Query.stem (c : Case) : Query → Option String
  | .school k a p _ => (teaching k c a p).map (·.text.stem)
  | .subject t r => written c t r
  | .innovation s h => discovery c s h

def Query.licensed (c : Case) : Query → Prop
  | .school k a p _ => c = .instr ∧ a = .promulgate ∧ valid k ∧ allowed k p
  | .subject _ r => c = .acc ∧ r = .book
  | .innovation _ h => c = .instr ∧ h = .independently

def Query.spelling : Query → String
  | .school k .. => expected k
  | .subject t _ => title t
  | .innovation s _ => expected (.grammar s)

theorem school_stem_iff (k : Course) (a : Activity) (p : Purpose) (c : Case) (w : String) :
    (teaching k c a p).map (·.text.stem) = some w ↔
      (c = .instr ∧ a = .promulgate ∧ valid k ∧ allowed k p) ∧ expected k = w := by
  simp [teaching_iff, result, and_assoc]

theorem stem_iff (q : Query) (c : Case) (w : String) :
    q.stem c = some w ↔ q.licensed c ∧ q.spelling = w := by
  cases q with
  | school k a p _ => exact school_stem_iff k a p c w
  | subject t r => simp [Query.stem, Query.licensed, Query.spelling, title_eq]
  | innovation s h =>
    rw [Query.stem, discovery_eq]
    cases h
    · rw [if_pos rfl, school_stem_iff]
      simp [Query.licensed, Query.spelling, valid, allowed, Course.free]
    · simp [Query.licensed]

def Query.sense : Query → B139.Denotation
  | .school _ _ (.agent ..) pupil => if pupil then .pupil else .other
  | .subject .yayati _ | .subject .subhadra _ => .story
  | _ => .treatise

def Query.teacher : Query → Option String
  | .school k .. => some k.speaker.name
  | _ => none

def Query.grade : Query → B139.Grade
  | .school .tittiri .. | .school (.paired .«kalāpin» _) ..
  | .school (.paired .chagalin _) .. | .school (.paired .«śilālin» _) ..
  | .subject .yayati _ | .subject .subhadra _ => .elsewhere
  | _ => .unchanged

def instruction (q : Query) (c : Case) (left : String) : Option B139.Instruction :=
  (q.stem c).map fun w => B139.directional left w q.sense q.teacher q.grade

def attracts : Query → Prop
  | .school _ _ (.agent ..) pupil => pupil = true
  | .subject t _ => t = .yayati ∨ t = .subhadra
  | _ => False

theorem no_homonym (q : Query) : q.spelling ≠ "cānarāṭa" := by
  cases q with
  | subject t r => rw [Query.spelling]; cases t <;> decide
  | innovation s h => rw [Query.spelling]; cases s <;> decide
  | school k a p b =>
    change expected k ≠ _
    cases k with
    | grammar s => cases s <;> decide
    | paired t w => cases t <;> simp [expected]
    | _ => decide

theorem grade_outside (q : Query) : q.grade ≠ .under7310 := by
  cases q with
  | innovation => exact nofun
  | subject t _ => cases t <;> exact nofun
  | school k a p b =>
    cases k with
    | paired t w => cases t <;> exact nofun
    | _ => exact nofun

theorem eligible_sense (q : Query) :
    (q.sense ∈ [B139.Denotation.village, .country, .story] ∨
      (q.sense = .pupil ∧ q.teacher ≠ none)) ↔ attracts q := by
  cases q with
  | innovation => simp [Query.sense, attracts]
  | subject t _ => cases t <;> simp [Query.sense, attracts]
  | school k a p b =>
    cases p <;> cases b <;> simp [Query.sense, Query.teacher, attracts]

-- coverage: 6.2.103 | accent_iff | The two derived narrative titles attract left-final accent after the three sampled directional stems.
-- coverage: 6.2.104 | accent_iff | Teacher-qualified pupils, excluding a bare treatise or unqualified knower with the same letters.
-- connects: Panini.Batch.B083 | Panini.Batch.B139 | accent_iff | A book named for an accusative narrative subject qualifies in the directional compound.
-- connects: Panini.Batch.B075 | Panini.Batch.B139 | accent_iff | Student history survives the elision of its suffix and changes the compound instruction.
theorem accent_iff (q : Query) (c : Case) (left : String) :
    instruction q c left = some (.require .leftFinal) ↔
    q.licensed c ∧ left ∈ ["pūrva", "apara", "uttara"] ∧ attracts q := by
  have test : B139.directional left q.spelling q.sense q.teacher q.grade =
      .require .leftFinal ↔ left ∈ ["pūrva", "apara", "uttara"] ∧ attracts q := by
    simp only [B139.directional, B139.firstIf_iff, decide_eq_true_eq, no_homonym q,
      grade_outside q, or_false, false_or, and_false, eligible_sense]
  have step (f : String → B139.Instruction) (o : Option String) :
      o.map f = some (.require .leftFinal) ↔
        ∃ w, o = some w ∧ f w = .require .leftFinal :=
    Option.map_eq_some (x := o) (f := f)
  rw [instruction, step]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨ok, rfl⟩ := (stem_iff ..).mp hw
    exact ⟨ok, test.mp h⟩
  · rintro ⟨ok, h⟩
    exact ⟨_, (stem_iff ..).mpr ⟨ok, rfl⟩, test.mpr h⟩



/-! ## Recovering readings of the two grammar stems

This closed comparison includes three explanations of the same stem.
The optional observation is the instruction from the sampled compound
rules. A pass leaves other accent rules open.
-/

inductive Gloss where
  | treatise | pupil | discovery
  deriving DecidableEq, Repr

def exampleOf (s : B085.Scholar) : Gloss → Query
  | .treatise => .school (.grammar s) .promulgate .alone false
  | .pupil => .school (.grammar s) .promulgate (.agent .acc true false) true
  | .discovery => .innovation s .independently

def recover (s : B085.Scholar) (word left : String)
    (observed : Option B139.Instruction := none) : List Gloss :=
  [Gloss.treatise, .pupil, .discovery].filter fun g =>
    let q := exampleOf s g
    decide (q.stem .instr = some word) &&
      (observed.isNone || decide (instruction q .instr left = observed))

-- connects: Panini.Batch.B075 | Panini.Batch.B085 | homography | Student formation with elision and independent discovery converge with ordinary prokta for both scholars.
theorem homography (s : B085.Scholar) (g : Gloss) :
    (exampleOf s g).stem .instr = some (expected (.grammar s)) := by
  cases g <;> cases s <;> rfl

theorem accent_separates (s : B085.Scholar) (g : Gloss) (l : String) :
    instruction (exampleOf s g) .instr l =
    some (if g = .pupil ∧ l ∈ ["pūrva", "apara", "uttara"]
          then B139.Instruction.require .leftFinal else .pass) := by
  rw [instruction, homography]
  cases g <;> cases s <;>
    simp [exampleOf, Query.sense, Query.teacher, Query.grade, B139.directional,
      B139.firstIf, expected]

theorem recover_exact (s : B085.Scholar) (w l : String)
    (hl : l ∈ ["pūrva", "apara", "uttara"]) :
    recover s w l none =
      (if w = expected (.grammar s) then [.treatise, .pupil, .discovery] else []) ∧
    recover s w l (some (.require .leftFinal)) =
      (if w = expected (.grammar s) then [.pupil] else []) ∧
    recover s w l (some .pass) =
      (if w = expected (.grammar s) then [.treatise, .discovery] else []) := by
  by_cases h : w = expected (.grammar s)
  · subst w
    simp only [recover, List.filter_cons, homography, accent_separates, hl]
    simp
  · have hn := Ne.symm h
    simp [recover, List.filter_cons, homography, hn, h]

theorem excluded :
    teaching .katha .instr .promulgate .alone = none ∧
    teaching .katha .instr .promulgate (.agent .gen true true) = none ∧
    teaching .katha .instr .promulgate (.agent .acc false false) = none ∧
    teaching (.paired .chagalin .vedic) .instr .compose (.agent .acc true false) = none ∧
    teaching (.paired .karmanda .«naṭaSūtra») .instr .promulgate (.agent .acc true true) = none ∧
    discovery .instr .«pāṇini» .byInstruction = none ∧
    written .acc .yayati .palace = none ∧
    written .instr .yayati .book = none := by
  repeat' apply And.intro
  all_goals rfl

theorem controls :
    (teaching .katha .instr .promulgate (.agent .acc false true)) =
      some ⟨⟨⟨"kaṭha", .«ṇini», true⟩, none, "kaṭha"⟩, .elided .aR⟩ ∧
    (teaching .caraka .instr .promulgate (.agent .acc true false)) =
      some ⟨⟨⟨"caraka", .«aṇ», true⟩, none, "caraka"⟩, .elided .aR⟩ ∧
    (teaching (.paired .chagalin .vedic) .instr .promulgate (.agent .acc true true)) =
      some ⟨⟨⟨"chagalin", .«ṇini», false⟩, some .«ḍhinuk», "chāgaleyin"⟩, .elided .aR⟩ ∧
    instruction (.subject .yayati .book) .acc "pūrva" = some (.require .leftFinal) ∧
    instruction (.subject .sariraka .book) .acc "pūrva" = some .pass ∧
    recover .«pāṇini» "pāṇinīya" "pūrva" = [.treatise, .pupil, .discovery] ∧
    recover .«pāṇini» "pāṇinīya" "pūrva" (some (.require .leftFinal)) = [.pupil] ∧
    recover .«āpiśali» "āpiśala" "apara" (some .pass) = [.treatise, .discovery] := by
  repeat' apply And.intro
  all_goals rfl


end Panini.Derivation.Provenance
