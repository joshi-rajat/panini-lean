import Panini.RuleExact
import Panini.Certified.OriginSense
import Panini.Batch.B082
import Panini.Batch.B083
import Panini.Batch.B084

/-!
# Local śaiṣika readings in 4.3.53–109

The reference text is the Kāśikāvṛtti (Puṣpā edition) on chapter 4.3,
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
with supplementary references at the relevant points. Rule numbers follow
the pinned sūtrapāṭha. Independent vārttikas are outside the statements.

* At the semantic headings the decision opens a particular sense for
  inherited affix selection (yathāvihitam). We refine OriginSense's
  residual channel on the *first dependent* nominal of the paraphrase.
* At an affix rule the operation lists the local candidates on that
  channel, before apavāda resolution, accent, it loss or other changes.
  For example the general anatomical rule can fire at a site where the
  more specific 4.3.62 subsequently displaces it. We count both using
  the derivative and retaining the original expression under 4.1.82
  unless tadviṣayatā excludes that alternative (4.2.66).
  An empty response means no contribution by that rule.
* Stems are normalized IAST lexical keys, including the lexical value
  of an analyzed compound. Constituent keys are given before sandhi.
  Morphology, lexical senses, syntactic dependencies, syllable analyses
  and traditional identifications are supplied independently. Tests on
  these features concern the intended reading, never all homonyms.
-/

namespace Panini.Certified.RegionalSense

open Panini.Batch
open OriginSense (Vibhakti)

inductive Meaning where
  | presence | birth | commentary | coming | firstAppearance
  | goes | issuesTowards | madeOn | residence | ancestry | devotion
  | expounded | authored | other
  deriving DecidableEq

inductive Referent where
  | sound | ornament | chapter | verse | road | envoy | gate | book
  | caravan | person | building | other
  deriving DecidableEq

inductive Body where
  | part | neckVessels | other
  deriving DecidableEq

inductive Connection where
  | teaching | kin | other
  deriving DecidableEq

inductive Topic where
  | somaSacrifice | otherSacrifice | pravaraBySage | other
  deriving DecidableEq

inductive Entity where
  | mountain | otherPlace | time | deity | person | otherSentient | otherInanimate
  deriving DecidableEq

inductive Mark where
  | «aṇ» | «añ» | cha | «chaṇ» | «ñya» | «ḍhak» | «ḍhañ» | yak
  | «ṭhak» | «ṭhañ» | «ṣṭhan» | vun | «vuñ» | yat | kha | kan
  | «rūpya» | «mayaṭ» | «ṇini» | «ḍhinuk» | other (id : Nat)
  deriving DecidableEq

/-- The case of the related possessor is distinct from that of the stem.
`topicName` identifies a conventional name of something to be explained,
as opposed to a thing that merely happens to be explained on one occasion.
`principal` distinguishes the intended point of departure from a stop.
A revenue site produces the share accruing to an owner. -/
structure Site where
  stem : String
  source : Nat := 1
  head : Nat := 2
  order : List Nat := [1,2]
  links : List (Nat × Nat) := [(1,2)]
  nominal : Bool := true
  role : Vibhakti := .loc
  owner : Vibhakti := .gen
  sense : Meaning := .presence
  target : Referent := .other
  body : Body := .other
  compound : Option B082.Compound := none
  first : String := ""
  last : String := ""
  caseMeaning : Bool := false
  topicName : Bool := false
  topic : Topic := .other
  sounds : List B082.Sound := []
  principal : Bool := true
  revenue : Bool := false
  tie : Connection := .other
  cause : Bool := false
  kind : Entity := .otherInanimate
  person : B084.Profile := {}

/-- Route through the open continuation of the preceding senses. -/
def frame (f : Site) (c : Vibhakti) : OriginSense.Frame :=
  { stem := f.stem, source := f.source, head := f.head, order := f.order,
    links := f.links, role := f.role, relation := .remaining c }

def route (c : Vibhakti) (m : Meaning) (f : Site) : Bool :=
  f.nominal && f.sense == m && OriginSense.openFor (.further c) (frame f c)

def InSense (c : Vibhakti) (m : Meaning) (f : Site) : Prop :=
  OriginSense.Supported (frame f c) ∧ f.nominal = true ∧ f.role = c ∧ f.sense = m

theorem routed (c : Vibhakti) (m : Meaning) (f : Site) :
    route c m f = true ↔ InSense c m f := by
  simp [route, OriginSense.opens, OriginSense.Expresses, OriginSense.environment,
    InSense, frame, and_assoc, and_left_comm, and_comm]

inductive Action where
  | defer (order : List Nat)
  | attach (source : Nat) (base : String) (mark : Mark)
  deriving DecidableEq

structure Ask where
  input : Site
  answer : Action

def attach (f : Site) (m : Mark) := Action.attach f.source f.stem m

def attempt (f : Site) (m : Mark) : Ask := ⟨f, attach f m⟩

def award (q : Ask) (ok : Bool) (xs : List Action) : Bool :=
  ok && (.defer q.input.order :: xs).contains q.answer

def give (q : Ask) (ok : Bool) (marks : List Mark) : Bool :=
  award q ok (marks.map (attach q.input))

def Retain (q : Ask) : Prop := q.answer = .defer q.input.order

def Offer (q : Ask) (m : Mark) : Prop :=
  Retain q ∨ q.answer = .attach q.input.source q.input.stem m

def Pair (q : Ask) (m n : Mark) : Prop :=
  Offer q m ∨ q.answer = .attach q.input.source q.input.stem n

theorem awarded (q : Ask) (ok : Bool) (xs : List Action) :
    award q ok xs = true ↔ ok = true ∧ (Retain q ∨ q.answer ∈ xs) := by
  simp [award, Retain]

theorem one (q : Ask) (ok : Bool) (m : Mark) :
    give q ok [m] = true ↔ ok = true ∧ Offer q m := by
  simp [give, awarded, Offer, attach]

theorem two (q : Ask) (ok : Bool) (m n : Mark) :
    give q ok [m,n] = true ↔ ok = true ∧ Pair q m n := by
  simp [give, awarded, Pair, Offer, attach, or_assoc]

theorem three (q : Ask) (ok : Bool) (m n k : Mark) :
    give q ok [m,n,k] = true ↔ ok = true ∧
      (Pair q m n ∨ q.answer = attach q.input k) := by
  simp [give, awarded, Pair, Offer, attach, or_assoc]

/-! ## Being in a place, with no restriction to time -/

def located := route .loc .presence
def Here := InSense .loc .presence

-- coverage: 4.3.53 | exactPresence | Open the locative occurrence sense for the inherited affixes, distinct from birth.
-- reading: 4.3.53 | exactPresence | Kāśikā takes bhava as existence and ends kālāt and tad asya. | Nominal status, dependency order, case and intended relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactPresence : RuleExact "4.3.53" located Here := by
  exact ⟨routed .loc .presence, ⟨{stem := "srughna"}, rfl⟩, ⟨{stem := "srughna", sense := .birth}, rfl⟩⟩

def localMarks (q : Ask) (further : Bool) (marks : List Mark) :=
  give q (located q.input && further) marks

theorem localOne (q : Ask) (b : Bool) (m : Mark) :
    localMarks q b [m] = true ↔ Here q.input ∧ b = true ∧ Offer q m := by
  simp [localMarks, one, exactPresence.iff_spec, and_assoc]

def part (q : Ask) :=
  localMarks q (q.input.body != .other) [.yat]

def PartSense (q : Ask) : Prop :=
  Here q.input ∧ (q.input.body = .part ∨ q.input.body = .neckVessels) ∧ Offer q .yat

-- coverage: 4.3.55 | exactAnatomy | Select yat for a location denoting a part of a living body.
-- reading: 4.3.55 | exactAnatomy | Kāśikā restricts śarīra to a living creature, prior to special prescriptions. | Denotation of the source including anatomical versus figurative divisions. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactAnatomy : RuleExact "4.3.55" part PartSense := by
  refine ⟨?_, ⟨attempt {stem := "danta", body := .part} .yat, rfl⟩,
    ⟨attempt {stem := "senā"} .yat, rfl⟩⟩
  intro q
  cases h : q.input.body <;> simp [part, localOne, PartSense, h]

def leatherBag (q : Ask) :=
  localMarks q (B082.drtiGroup.contains q.input.stem) [.«ḍhañ»]

def Six (q : Ask) : Prop :=
  Here q.input ∧
  (q.input.stem = "dṛti" ∨ q.input.stem = "kukṣi" ∨ q.input.stem = "kalaśi" ∨
   q.input.stem = "vasti" ∨ q.input.stem = "asti" ∨ q.input.stem = "ahi") ∧ Offer q .«ḍhañ»

-- coverage: 4.3.56 | exactSix | Attach ḍhañ at exactly the six nominal locations dṛti through ahi.
-- reading: 4.3.56 | exactSix | Kāśikā excludes the finite verb asti, with kukṣi among the exceptions to anatomical yat. | Lexical stem identity, syntactic status and occurrence frame. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactSix : RuleExact "4.3.56" leatherBag Six := by
  refine ⟨?_, ⟨attempt {stem := "asti"} .«ḍhañ», rfl⟩,
    ⟨attempt {stem := "asti", nominal := false} .«ḍhañ», rfl⟩⟩
  intro q
  simp [leatherBag, localOne, B082.drtiGroup, Six]

/-- The plural in the sūtra reflects the many neck vessels. Nyāsa
explicitly rejects a restriction to plural inflection. -/
def neck (q : Ask) :=
  localMarks q (q.input.stem == "grīvā" && q.input.body == .neckVessels) [.«aṇ», .«ḍhañ»]

def NeckSense (q : Ask) : Prop :=
  Here q.input ∧ q.input.stem = "grīvā" ∧ q.input.body = .neckVessels ∧ Pair q .«aṇ» .«ḍhañ»

-- coverage: 4.3.57 | exactNeck | Offer aṇ and ḍhañ for grīvā denoting the neck vessels under the occurrence reading.
-- reading: 4.3.57 | exactNeck | Kāśikā and Nyāsa construe the plural by reference to dhamanīs, including collective reference, and ca carries ḍhañ. | Analyzed denotation and stem, independent of grammatical number. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.57.htm
theorem exactNeck : RuleExact "4.3.57" neck NeckSense := by
  refine ⟨?_, ⟨attempt {stem := "grīvā", body := .neckVessels} .«aṇ», rfl⟩,
    ⟨attempt {stem := "grīvā", body := .neckVessels} .yat, rfl⟩⟩
  intro q
  simp [neck, localMarks, two, exactPresence.iff_spec, NeckSense, and_assoc]

def deep (q : Ask) := localMarks q (q.input.stem == "gambhīra") [.«ñya»]

def DeepSense (q : Ask) : Prop :=
  Here q.input ∧ q.input.stem = "gambhīra" ∧ Offer q .«ñya»

-- coverage: 4.3.58 | exactDeep | Give ñya after gambhīra in the locative presence reading.
-- reading: 4.3.58 | exactDeep | Kāśikā on the sūtra proper, separate from the bahir and other supplementary items. | Normalized stem, intended sense and connected nominal analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactDeep : RuleExact "4.3.58" deep DeepSense := by
  refine ⟨?_, ⟨attempt {stem := "gambhīra"} .«ñya», rfl⟩,
    ⟨attempt {stem := "gambhīra", role := .gen} .«ñya», rfl⟩⟩
  intro q
  simp [deep, localOne, DeepSense]


def indeclinable (f : Site) := f.compound == some .avyayibhava

def pariGroup (q : Ask) :=
  localMarks q (indeclinable q.input &&
    B082.parimukhadi.contains (q.input.first,q.input.last)) [.«ñya»]

def PariSense (q : Ask) : Prop :=
  Here q.input ∧ q.input.compound = some .avyayibhava ∧
  (q.input.first,q.input.last) ∈ B082.parimukhadi ∧ Offer q .«ñya»

-- coverage: 4.3.59 | exactPari | Select ñya only when the avyayībhāva belongs to the seventeen parimukhādi compounds.
-- reading: 4.3.59 | exactPari | Kāśikā and Nyāsa require both the gaṇa and compound type, excluding upakūla. | Compound analysis with unsandhied members, including patha in anupatha. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.59.htm
theorem exactPari : RuleExact "4.3.59" pariGroup PariSense := by
  refine ⟨?_, ⟨attempt {stem := "paryoṣṭha", compound := some .avyayibhava, first := "pari", last := "oṣṭha"} .«ñya», rfl⟩,
    ⟨attempt {stem := "upakūla", compound := some .avyayibhava, first := "upa", last := "kūla"} .«ñya», rfl⟩⟩
  intro q
  simp [pariGroup, indeclinable, localOne, PariSense, and_assoc]

def interior (q : Ask) :=
  localMarks q (indeclinable q.input && q.input.first == "antar" && q.input.caseMeaning) [.«ṭhañ»]

def InteriorSense (q : Ask) : Prop :=
  Here q.input ∧ q.input.compound = some .avyayibhava ∧
  q.input.first = "antar" ∧ q.input.caseMeaning = true ∧ Offer q .«ṭhañ»

-- coverage: 4.3.60 | exactInterior | Offer ṭhañ for occurrence in an antar-initial avyayībhāva.
-- reading: 4.3.60 | exactInterior | Kāśikā carries the compound type and describes antar in the sense of a case, with no restriction on the second member. | Preanalyzed constituent structure and case use of the initial indeclinable. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactInterior : RuleExact "4.3.60" interior InteriorSense := by
  refine ⟨?_, ⟨attempt {stem := "antargeha", compound := some .avyayibhava, first := "antar", last := "geha", caseMeaning := true} .«ṭhañ», rfl⟩,
    ⟨attempt {stem := "antargeha", compound := some .ordinary, first := "antar", last := "geha", caseMeaning := true} .«ṭhañ», rfl⟩⟩
  intro q
  simp [interior, indeclinable, localOne, InteriorSense, and_assoc]

def village (q : Ask) :=
  localMarks q (indeclinable q.input && ["pari","anu"].contains q.input.first &&
    q.input.last == "grāma") [.«ṭhañ»]

def VillageSense (q : Ask) : Prop :=
  Here q.input ∧ q.input.compound = some .avyayibhava ∧
    (q.input.first = "pari" ∨ q.input.first = "anu") ∧
    q.input.last = "grāma" ∧ Offer q .«ṭhañ»

-- coverage: 4.3.61 | exactVillage | Give ṭhañ for pari or anu followed by grāma in an occurrence avyayībhāva.
-- reading: 4.3.61 | exactVillage | Kāśikā reads grāma as the last member and continues avyayībhāva and ṭhañ. | Compound members and type, connected locative use. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactVillage : RuleExact "4.3.61" village VillageSense := by
  refine ⟨?_, ⟨attempt {stem := "anugrāma", compound := some .avyayibhava, first := "anu", last := "grāma"} .«ṭhañ», rfl⟩,
    ⟨attempt {stem := "anuyava", compound := some .avyayibhava, first := "anu", last := "yava"} .«ṭhañ», rfl⟩⟩
  intro q
  simp [village, indeclinable, localOne, VillageSense, and_assoc]

def tongueFinger (q : Ask) :=
  localMarks q (["jihvāmūla","aṅguli"].contains q.input.stem) [.cha]

def TongueFinger (q : Ask) : Prop :=
  Here q.input ∧ (q.input.stem = "jihvāmūla" ∨ q.input.stem = "aṅguli") ∧ Offer q .cha

-- coverage: 4.3.62 | exactTongueFinger | Offer cha after jihvāmūla and aṅguli under tatra bhava.
-- reading: 4.3.62 | exactTongueFinger | Kāśikā gives a lexical exception to body-part yat. | Stem identity and case linked to the occurrence meaning. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactTongueFinger : RuleExact "4.3.62" tongueFinger TongueFinger := by
  refine ⟨?_, ⟨attempt {stem := "aṅguli", body := .part} .cha, rfl⟩,
    ⟨attempt {stem := "aṅguli", body := .part} .yat, rfl⟩⟩
  intro q
  simp [tongueFinger, localOne, TongueFinger]

def endsInGroup (f : Site) := f.compound.isSome && f.last == "varga"
def GroupEnd (f : Site) := (∃ k, f.compound = some k) ∧ f.last = "varga"

theorem groupEnd_iff (f : Site) : endsInGroup f = true ↔ GroupEnd f := by
  simp [endsInGroup, GroupEnd, Option.isSome_iff_exists]

def group (q : Ask) := localMarks q (endsInGroup q.input) [.cha]

def GroupSense (q : Ask) : Prop :=
  Here q.input ∧ GroupEnd q.input ∧ Offer q .cha

-- coverage: 4.3.63 | exactGroup | Attach cha under tatra bhava after a stem with final member varga.
-- reading: 4.3.63 | exactGroup | Kāśikā on kavarga and cavarga, distinguishing bare varga of digādi from a varga-final expression. | Last lexical constituent and complex stem status, no sound restriction on cha. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactGroup : RuleExact "4.3.63" group GroupSense := by
  refine ⟨?_, ⟨attempt {stem := "kavarga", compound := some .ordinary, first := "ka", last := "varga", target := .sound} .cha, rfl⟩,
    ⟨attempt {stem := "varga"} .cha, rfl⟩⟩
  intro q
  simp [group, localOne, groupEnd_iff, GroupSense]

def alternatives (q : Ask) :=
  localMarks q (endsInGroup q.input && q.input.target != .sound) [.yat, .kha, .cha]

def Alternatives (q : Ask) : Prop :=
  Here q.input ∧ GroupEnd q.input ∧ q.input.target ≠ .sound ∧
    (Pair q .yat .kha ∨ q.answer = attach q.input .cha)

-- coverage: 4.3.64 | exactAlternatives | For non-sound referents of varga-final occurrence derivatives allow yat, kha and retained cha.
-- reading: 4.3.64 | exactAlternatives | Kāśikā construes aśabde on the derivative and preserves cha through anyatarasyām. | Compound analysis and type of thing occurring in the group. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactAlternatives : RuleExact "4.3.64" alternatives Alternatives := by
  refine ⟨?_, ⟨attempt {stem := "vāsudevavarga", compound := some .ordinary, first := "vāsudeva", last := "varga", target := .person} .kha, rfl⟩,
    ⟨attempt {stem := "kavarga", compound := some .ordinary, first := "ka", last := "varga", target := .sound} .kha, rfl⟩⟩
  intro q
  simp [alternatives, localMarks, three, exactPresence.iff_spec, groupEnd_iff,
    Alternatives, and_assoc]

def ornament (q : Ask) :=
  localMarks q (["karṇa","lalāṭa"].contains q.input.stem && q.input.target == .ornament) [.kan]

def OrnamentSense (q : Ask) : Prop :=
  Here q.input ∧ (q.input.stem = "karṇa" ∨ q.input.stem = "lalāṭa") ∧
    q.input.target = .ornament ∧ Offer q .kan

-- coverage: 4.3.65 | exactOrnament | Offer kan after karṇa or lalāṭa only when the occurrence derivative denotes an ornament.
-- reading: 4.3.65 | exactOrnament | Kāśikā distinguishes the two ornamental readings from ordinary anatomical yat. | Source stem and intended referent, prior to feminine formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactOrnament : RuleExact "4.3.65" ornament OrnamentSense := by
  refine ⟨?_, ⟨attempt {stem := "karṇa", body := .part, target := .ornament} .kan, rfl⟩,
    ⟨attempt {stem := "karṇa", body := .part, target := .sound} .kan, rfl⟩⟩
  intro q
  simp [ornament, localOne, OrnamentSense, and_assoc]

theorem nonSound_keeps_cha (f : Site) :
    alternatives (attempt f .cha) = true ↔
    group (attempt f .cha) = true ∧ f.target ≠ .sound := by
  simp [exactAlternatives.iff_spec, Alternatives, exactGroup.iff_spec, GroupSense,
    Offer, attempt, attach, and_assoc]


/-! ## A name of an object of exposition

The locative and genitive constructions run together through 4.3.73.
`topicName` is a lexical use. It excludes the Kāśikā's example of
explaining Pāṭaliputra by comparing another city. -/

def subject (f : Site) :=
  f.topicName && (route .gen .commentary f || located f)

def Subject (f : Site) : Prop :=
  f.topicName = true ∧ (InSense .gen .commentary f ∨ Here f)

def onText (s : String) : Site :=
  {stem := s, topicName := true, role := .gen, sense := .commentary}

-- coverage: 4.3.66 | exactSubject | Open both genitive explanation and locative occurrence for a recognized name of an object of exposition.
-- reading: 4.3.66 | exactSubject | Kāśikā carries the preceding sentence by ca, governing both readings jointly for the ensuing exceptions. | Analyzed lexical use as a subject name and nominal dependency in the paraphrase. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactSubject : RuleExact "4.3.66" subject Subject := by
  refine ⟨?_, ⟨onText "sup", rfl⟩,
    ⟨{stem := "pāṭaliputra", role := .gen, sense := .commentary}, rfl⟩⟩
  intro f
  simp [subject, Subject, routed, exactPresence.iff_spec]

def textMarks (q : Ask) (b : Bool) (ms : List Mark) :=
  give q (subject q.input && b) ms

theorem textOne (q : Ask) (b : Bool) (m : Mark) :
    textMarks q b [m] = true ↔ Subject q.input ∧ b = true ∧ Offer q m := by
  simp [textMarks, one, exactSubject.iff_spec, and_assoc]

/-- The transcription distinguishes each independent vowel, with a
single entry for each diphthong. Consonants can follow the last vowel. -/
def manyHigh (vs : List Bool) := decide (3 ≤ vs.length) && vs.getLast? == some true

def FinalHigh (vs : List Bool) : Prop :=
  ∃ earlier, vs = earlier ++ [true] ∧ 2 ≤ earlier.length

theorem manyHigh_iff (vs : List Bool) : manyHigh vs = true ↔ FinalHigh vs := by
  simp only [manyHigh, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.getLast?_eq_some_iff, FinalHigh]
  constructor
  · rintro ⟨hl, u, rfl⟩
    exact ⟨u, rfl, by simpa using hl⟩
  · rintro ⟨u, rfl, hu⟩
    exact ⟨by simpa using hu, u, rfl⟩

def many (q : Ask) :=
  textMarks q (manyHigh (B082.vowelAccents q.input.sounds)) [.«ṭhañ»]

def Many (q : Ask) : Prop :=
  Subject q.input ∧ FinalHigh (B082.vowelAccents q.input.sounds) ∧ Offer q .«ṭhañ»

-- coverage: 4.3.67 | exactMany | Offer ṭhañ for an exposition subject with at least three vowels and final udātta in either reading.
-- reading: 4.3.67 | exactMany | Kāśikā excludes the single vowel and distinguishes the two-vowel class of 4.3.72. | Analyzed sequence of consonants and accent-bearing vowels, with udātta marked true. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactMany : RuleExact "4.3.67" many Many := by
  refine ⟨?_, ⟨attempt {onText "ṣatvaṇatva" with sounds := [.vowel false,.vowel false,.vowel false,.vowel true]} .«ṭhañ», rfl⟩,
    ⟨attempt {onText "sup" with sounds := [.consonant,.vowel true,.consonant]} .«ṭhañ», rfl⟩⟩
  intro q
  simp [many, textOne, manyHigh_iff, Many]

def sacrifices (q : Ask) :=
  textMarks q ([Topic.somaSacrifice,.otherSacrifice].contains q.input.topic) [.«ṭhañ»]

def Sacrifices (q : Ask) : Prop :=
  Subject q.input ∧
    (q.input.topic = .somaSacrifice ∨ q.input.topic = .otherSacrifice) ∧ Offer q .«ṭhañ»

-- coverage: 4.3.68 | exactRites | Give ṭhañ in either text reading to names of both Soma and non-Soma sacrifices, independently of final accent.
-- reading: 4.3.68 | exactRites | Kāśikā takes yajña to include the asomayāga and the plurals as classes, not literal keywords. | Sacrificial classification of the named subject, case and intended sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactRites : RuleExact "4.3.68" sacrifices Sacrifices := by
  refine ⟨?_, ⟨attempt {onText "pākayajña" with topic := .otherSacrifice} .«ṭhañ», rfl⟩,
    ⟨attempt {stem := "pākayajña", topic := .otherSacrifice} .«ṭhañ», rfl⟩⟩
  intro q
  simp [sacrifices, textOne, Sacrifices]

def chapters (q : Ask) :=
  textMarks q (q.input.topic == .pravaraBySage && q.input.target == .chapter) [.«ṭhañ»]

def Chapters (q : Ask) : Prop :=
  Subject q.input ∧ q.input.topic = .pravaraBySage ∧ q.input.target = .chapter ∧ Offer q .«ṭhañ»

-- coverage: 4.3.69 | exactChapters | Attach ṭhañ for a sage's name denoting a pravara text only when the derivative denotes a chapter.
-- reading: 4.3.69 | exactChapters | Kāśikā requires text reference and construes adhyāyeṣu on the referent of either derivative, excluding an ṛc. | Sage-name use for a pravara, textual unit and semantic relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactChapters : RuleExact "4.3.69" chapters Chapters := by
  refine ⟨?_, ⟨attempt {onText "vasiṣṭha" with topic := .pravaraBySage, target := .chapter} .«ṭhañ», rfl⟩,
    ⟨attempt {onText "vasiṣṭha" with topic := .pravaraBySage, target := .verse} .«ṭhañ», rfl⟩⟩
  intro q
  simp [chapters, textOne, Chapters, and_assoc]

def offering (q : Ask) :=
  textMarks q (B083.offerings.contains q.input.stem) [.«ṣṭhan»]

def Offering (q : Ask) : Prop :=
  Subject q.input ∧ (q.input.stem = "pauroḍāśa" ∨ q.input.stem = "puroḍāśa") ∧ Offer q .«ṣṭhan»

-- coverage: 4.3.70 | exactOffering | Give ṣṭhan to the two offering-related titles in either exposition reading.
-- reading: 4.3.70 | exactOffering | Kāśikā distinguishes the mantra and the associated work from the literal cake. | Analyzed name use of pauroḍāśa or puroḍāśa, with case and meaning. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactOffering : RuleExact "4.3.70" offering Offering := by
  refine ⟨?_, ⟨attempt (onText "pauroḍāśa") .«ṣṭhan», rfl⟩,
    ⟨attempt {stem := "puroḍāśa"} .«ṣṭhan», rfl⟩⟩
  intro q
  simp [offering, textOne, B083.offerings, Offering]

def metre (q : Ask) := textMarks q (q.input.stem == "chandas") [.yat,.«aṇ»]

def Metre (q : Ask) : Prop :=
  Subject q.input ∧ q.input.stem = "chandas" ∧ Pair q .yat .«aṇ»

-- coverage: 4.3.71 | exactMetre | Select yat and aṇ for chandas as the subject name in both inherited readings.
-- reading: 4.3.71 | exactMetre | Kāśikā replaces the otherwise available disyllabic ṭhak by this pair. | Lexical identity, subject-name use and related case. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactMetre : RuleExact "4.3.71" metre Metre := by
  refine ⟨?_, ⟨attempt {stem := "chandas", topicName := true} .yat, rfl⟩,
    ⟨attempt (onText "chandas") .«ṭhak», rfl⟩⟩
  intro q
  simp [metre, textMarks, two, exactSubject.iff_spec, Metre, and_assoc]

def shape (f : Site) :=
  (B082.vowelAccents f.sounds).length == 2 ||
  B083.finalR f.stem || B083.namedBases.contains f.stem

def Shape (f : Site) : Prop :=
  (∃ a b, B082.vowelAccents f.sounds = [a,b]) ∨
  (∃ xs, f.stem.toList = xs ++ ['ṛ']) ∨ f.stem ∈ B083.namedBases

theorem twoAccents (vs : List Bool) : vs.length = 2 ↔ ∃ a b, vs = [a,b] := by
  match vs with
  | [] | [_] | [_,_] | _::_::_::_ => simp

theorem shape_iff (f : Site) : shape f = true ↔ Shape f := by
  simp [shape, Shape, B083.finalR, List.getLast?_eq_some_iff, twoAccents, or_assoc]

def ordinaryText (q : Ask) := textMarks q (shape q.input) [.«ṭhak»]

def OrdinaryText (q : Ask) : Prop :=
  Subject q.input ∧ Shape q.input ∧ Offer q .«ṭhak»

-- coverage: 4.3.72 | exactTextShape | Offer ṭhak for two vowels, final ṛ or the named terms in either exposition reading before lexical overrides.
-- reading: 4.3.72 | exactTextShape | Kāśikā includes nāman, ākhyāta and their combination alongside brāhmaṇa, ṛc, prathama, adhvara and puraścaraṇa. | Analyzed vowel sequence, normalized final sound, lexical term and text relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactTextShape : RuleExact "4.3.72" ordinaryText OrdinaryText := by
  refine ⟨?_, ⟨attempt (onText "caturhotṛ") .«ṭhak», rfl⟩,
    ⟨attempt {onText "sup" with sounds := [.consonant,.vowel true,.consonant]} .«ṭhak», rfl⟩⟩
  intro q
  simp [ordinaryText, textOne, shape_iff, OrdinaryText]

/-- Follow the printed list including nirukta. Its citation upaniṣat
is represented by the underlying lexical key upaniṣad. -/
def rgayana : List String :=
  ["ṛgayana","padavyākhyāna","chandomāna","chandobhāṣā","chandoviciti",
   "nyāya","punarukta","nirukta","vyākaraṇa","nigama","vāstuvidyā",
   "aṅgavidyā","kṣatravidyā","utpāta","utpāda","saṃvatsara","muhūrta",
   "nimitta","upaniṣad","śikṣā"]

def specialText (q : Ask) :=
  textMarks q (rgayana.contains q.input.stem) [.«aṇ»]

def SpecialText (q : Ask) : Prop :=
  Subject q.input ∧ q.input.stem ∈ rgayana ∧ Offer q .«aṇ»

-- coverage: 4.3.73 | exactRgayanas | Give aṇ to all twenty ṛgayanādi subjects in either reading, overriding shape-based affixes.
-- reading: 4.3.73 | exactRgayanas | Kāśikā in the Puṣpā edition, including nirukta in its gaṇa, takes aṇ as an express exception. | Normalized subject name, dependency and meaning. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactRgayanas : RuleExact "4.3.73" specialText SpecialText := by
  refine ⟨?_, ⟨attempt (onText "upaniṣad") .«aṇ», rfl⟩,
    ⟨attempt (onText "nyāya") .«ṭhak», rfl⟩⟩
  intro q
  simp [specialText, textOne, SpecialText]

/-- The overlap of two-vowel topics and lexical exceptions is real.
The local default is distinct from the result after giving priority. -/
def textAfterExceptions (q : Ask) :=
  if rgayana.contains q.input.stem then specialText q
  else if q.input.stem == "chandas" then metre q
  else ordinaryText q

theorem survivesAsThak (f : Site) :
    textAfterExceptions (attempt f .«ṭhak») = true ↔
    Subject f ∧ Shape f ∧ f.stem ∉ rgayana ∧ f.stem ≠ "chandas" := by
  by_cases hr : f.stem ∈ rgayana <;> by_cases hc : f.stem = "chandas" <;>
    simp [textAfterExceptions, attempt, hr, hc, exactMetre.iff_spec, Metre,
      exactRgayanas.iff_spec, SpecialText, exactTextShape.iff_spec, OrdinaryText,
      Pair, Offer, Retain, attach, hr] <;> simp_all

theorem textOverlap :
    let f := {onText "nyāya" with sounds := [B082.Sound.vowel true,.vowel false]}
    ordinaryText (attempt f .«ṭhak») = true ∧
    textAfterExceptions (attempt f .«ṭhak») = false ∧
    textAfterExceptions (attempt f .«aṇ») = true := by decide


/-! ## Arrival from the intended source -/

def fromPlace (s : String) : Site := {stem := s, role := .abl, sense := .coming}

def arrival (f : Site) := f.principal && route .abl .coming f

def Arrival (f : Site) : Prop := InSense .abl .coming f ∧ f.principal = true

-- coverage: 4.3.74 | exactArrival | Open the inherited affix channel for coming from a principal ablative source.
-- reading: 4.3.74 | exactArrival | Kāśikā requires the intended apādāna, excluding incidental points on the way. | Source role in the journey, nominal dependency and meaning. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactArrival : RuleExact "4.3.74" arrival Arrival := by
  refine ⟨?_, ⟨fromPlace "srughna", rfl⟩,
    ⟨{fromPlace "vṛkṣamūla" with principal := false}, rfl⟩⟩
  intro f
  simp [arrival, Arrival, routed, and_comm]

def fromMark (q : Ask) (b : Bool) (m : Mark) :=
  give q (arrival q.input && b) [m]

theorem fromOne (q : Ask) (b : Bool) (m : Mark) :
    fromMark q b m = true ↔ Arrival q.input ∧ b = true ∧ Offer q m := by
  simp [fromMark, one, exactArrival.iff_spec, and_assoc]

def revenue (q : Ask) := fromMark q q.input.revenue .«ṭhak»

def Revenue (q : Ask) : Prop :=
  Arrival q.input ∧ q.input.revenue = true ∧ Offer q .«ṭhak»

-- coverage: 4.3.75 | exactRevenue | Give ṭhak at a principal source of income in the arrival sense.
-- reading: 4.3.75 | exactRevenue | Kāśikā takes āyasthāna as the place producing the owner's share, before 4.3.76. | Economic denotation, nominal case and whether the source is principal. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactRevenue : RuleExact "4.3.75" revenue Revenue := by
  refine ⟨?_, ⟨attempt {fromPlace "śulkaśālā" with revenue := true} .«ṭhak», rfl⟩,
    ⟨attempt {fromPlace "ākara" with revenue := true, principal := false} .«ṭhak», rfl⟩⟩
  exact fun q => fromOne q _ _

def sundika : List String :=
  ["śuṇḍika","kṛkaṇa","sthaṇḍila","udapāna","upala","tīrtha","bhūmi","tṛṇa","parṇa"]

def namedSource (q : Ask) := fromMark q (sundika.contains q.input.stem) .«aṇ»

def NamedSource (q : Ask) : Prop :=
  Arrival q.input ∧ q.input.stem ∈ sundika ∧ Offer q .«aṇ»

-- coverage: 4.3.76 | exactSundika | Give aṇ on the nine śuṇḍikādi sources of arrival including the revenue-site overlap.
-- reading: 4.3.76 | exactSundika | Kāśikā treats aṇ as an explicit override, with the gaṇa itself as the stem restriction. | Normalized stem and principal ablative source in the coming reading. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactSundika : RuleExact "4.3.76" namedSource NamedSource := by
  refine ⟨?_, ⟨attempt {fromPlace "udapāna" with revenue := true} .«aṇ», rfl⟩,
    ⟨attempt {fromPlace "udapāna" with revenue := true} .«ṭhak», rfl⟩⟩
  intro q
  simp [namedSource, fromOne, NamedSource]

def related (f : Site) := f.tie != .other

def Related (f : Site) := f.tie = .teaching ∨ f.tie = .kin

theorem related_iff (f : Site) : related f = true ↔ Related f := by
  cases h : f.tie <;> simp [related, Related, h]

def bond (q : Ask) := fromMark q (related q.input) .«vuñ»

def Bond (q : Ask) : Prop :=
  Arrival q.input ∧ Related q.input ∧ Offer q .«vuñ»

-- coverage: 4.3.77 | exactBond | Give vuñ to a source term expressing a link through learning or descent.
-- reading: 4.3.77 | exactBond | Kāśikā treats both classes as relational terms in the coming sense before ṛ-final specialization. | Relation denoted by the source expression, independently of the person's other attributes. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactBond : RuleExact "4.3.77" bond Bond := by
  refine ⟨?_, ⟨attempt {fromPlace "upādhyāya" with tie := .teaching} .«vuñ», rfl⟩,
    ⟨attempt {fromPlace "devadatta" with kind := .person} .«vuñ», rfl⟩⟩
  intro q
  simp [bond, fromOne, related_iff, Bond]

def bondR (q : Ask) :=
  fromMark q (related q.input && B083.finalR q.input.stem) .«ṭhañ»

def BondR (q : Ask) : Prop :=
  Arrival q.input ∧ Related q.input ∧ (∃ xs, q.input.stem.toList = xs ++ ['ṛ']) ∧ Offer q .«ṭhañ»

-- coverage: 4.3.78 | exactBondR | Give ṭhañ for ṛ-final sources only in the inherited learning and kinship classes.
-- reading: 4.3.78 | exactBondR | Kāśikā and Nyāsa exclude unrelated savitṛ and observe that no long-ṝ relational bases arise here. | Underlying nominal ending and independently known relation, plus arrival frame. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.78.htm
theorem exactBondR : RuleExact "4.3.78" bondR BondR := by
  refine ⟨?_, ⟨attempt {fromPlace "hotṛ" with tie := .teaching} .«ṭhañ», rfl⟩,
    ⟨attempt (fromPlace "savitṛ") .«ṭhañ», rfl⟩⟩
  intro q
  simp [bondR, fromOne, related_iff, B083.finalR, List.getLast?_eq_some_iff, BondR, and_assoc]

def father (q : Ask) :=
  give q (arrival q.input && q.input.stem == "pitṛ") [.yat,.«ṭhañ»]

def Father (q : Ask) : Prop :=
  Arrival q.input ∧ q.input.stem = "pitṛ" ∧ Pair q .yat .«ṭhañ»

-- coverage: 4.3.79 | exactFather | Give both yat and ṭhañ for pitṛ in the arrival sense.
-- reading: 4.3.79 | exactFather | Kāśikā reads ca as carrying the preceding ṭhañ beside yat on the named stem. | The lexical item pitṛ and the principal source construction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactFather : RuleExact "4.3.79" father Father := by
  refine ⟨?_, ⟨attempt {fromPlace "pitṛ" with tie := .kin} .yat, rfl⟩,
    ⟨attempt {fromPlace "mātṛ" with tie := .kin} .yat, rfl⟩⟩
  intro q
  simp [father, two, exactArrival.iff_spec, Father, and_assoc]

/-- All lineage derivatives are included. The three endings singled
out in 4.3.127 are distinguished from any other descendant suffix.
None indicates a base that is not a descendant formation. -/
inductive Descent where
  | «añ» | «yañ» | «iñ» | other (key : Nat)
  deriving DecidableEq

structure Lineage where
  q : Ask
  ending : Option Descent

def brand : Option Descent → List Mark
  | none => []
  | some (.other _) => [.«vuñ»]
  | some _ => [.«aṇ»]

def fromLineage (x : Lineage) :=
  give x.q (arrival x.q.input && x.ending.isSome) (brand x.ending)

def FromLineage (x : Lineage) : Prop :=
  Arrival x.q.input ∧
    (((x.ending = some .«añ» ∨ x.ending = some .«yañ» ∨ x.ending = some .«iñ») ∧
        Offer x.q .«aṇ») ∨
     ((∃ n, x.ending = some (.other n)) ∧ Offer x.q .«vuñ»))

-- coverage: 4.3.80 | exactLineage | Transfer the ownership-mark affix to arrival from a descendant formation, with aṇ for three endings and vuñ for all others.
-- reading: 4.3.80 | exactLineage | Kāśikā, Nyāsa and Tattvabodhinī use laukika gotra and transfer both 4.3.126 and 4.3.127. | Underlying descendant stem with its derivational ending, before any independent lopa or restoration. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.80.htm
theorem exactLineage : RuleExact "4.3.80" fromLineage FromLineage := by
  refine ⟨?_, ⟨⟨attempt (fromPlace "gārgya") .«aṇ», some .«yañ»⟩, rfl⟩,
    ⟨⟨attempt (fromPlace "aupagava") .«aṇ», some (.other 1)⟩, rfl⟩⟩
  intro x
  cases h : x.ending with
  | none => simp [fromLineage, h, FromLineage, give, award]
  | some e =>
    cases e <;> simp [fromLineage, h, FromLineage, brand, one, exactArrival.iff_spec]

/-- An inherited choice is the earlier technical affix of this
analysis, e.g. cha for sama and aṇ for devadatta. Iterating over
inherited candidates preserves all of them. -/
structure Prior where
  q : Ask
  prior : Mark

def additional (f : Site) :=
  arrival f && (f.cause || f.kind == .person)

def Additional (f : Site) :=
  Arrival f ∧ (f.cause = true ∨ f.kind = .person)

theorem additional_iff (f : Site) : additional f = true ↔ Additional f := by
  simp [additional, exactArrival.iff_spec, Additional]

def rupya (x : Prior) :=
  give x.q (additional x.q.input) [x.prior,.«rūpya»]

def Rupya (x : Prior) : Prop :=
  Additional x.q.input ∧ Pair x.q x.prior .«rūpya»

-- coverage: 4.3.81 | exactRupya | At a cause or human source of arrival optionally add rūpya while preserving the earlier affix.
-- reading: 4.3.81 | exactRupya | Kāśikā takes manuṣya to include a person even when not a cause, with anyatarasyām retaining the regular choice. | Earlier affix on the current derivation, principal ablative and source denotation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactRupya : RuleExact "4.3.81" rupya Rupya := by
  refine ⟨?_, ⟨⟨attempt {fromPlace "devadatta" with kind := .person} .«rūpya», .«aṇ»⟩, rfl⟩,
    ⟨⟨attempt (fromPlace "srughna") .«rūpya», .«aṇ»⟩, rfl⟩⟩
  intro x
  simp [rupya, two, additional_iff, Rupya]

def mayat (x : Prior) :=
  give x.q (additional x.q.input) [x.prior,.«rūpya»,.«mayaṭ»]

def Mayat (x : Prior) : Prop :=
  Rupya x ∨ (Additional x.q.input ∧ x.q.answer = attach x.q.input .«mayaṭ»)

-- coverage: 4.3.82 | exactMayat | Extend 4.3.81 with mayaṭ for either a cause or a human, retaining rūpya and the regular choice.
-- reading: 4.3.82 | exactMayat | Kāśikā and Nyāsa explain the separate rule as avoiding a one-to-one pairing between sources and new suffixes. | Independent denotation, principal source and earlier affix candidate. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.82.htm
theorem exactMayat : RuleExact "4.3.82" mayat Mayat := by
  refine ⟨?_, ⟨⟨attempt {fromPlace "sama" with cause := true} .«mayaṭ», .cha⟩, rfl⟩,
    ⟨⟨attempt {fromPlace "sama" with cause := true} .«ṭhak», .cha⟩, rfl⟩⟩
  intro x
  simp [mayat, three, additional_iff, Mayat, Rupya, and_or_left]

theorem mayatPreserves (x : Prior) (h : rupya x = true) : mayat x = true :=
  (exactMayat.iff_spec x).mpr (.inl ((exactRupya.iff_spec x).mp h))


/-! ## Manifestation, destination and theme -/

def manifestation := route .abl .firstAppearance
def Manifestation := InSense .abl .firstAppearance

-- coverage: 4.3.83 | exactManifestation | Open the ablative source of first manifestation, distinguished from simple arrival.
-- reading: 4.3.83 | exactManifestation | Kāśikā interprets prabhavati as first becoming perceptible and retains tataḥ. | First appearance in the intended account and case of the related nominal. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactManifestation : RuleExact "4.3.83" manifestation Manifestation := by
  exact ⟨routed .abl .firstAppearance,
    ⟨{stem := "himavat", role := .abl, sense := .firstAppearance}, rfl⟩,
    ⟨fromPlace "himavat", rfl⟩⟩

/-- Nyāsa's second interpretation takes Vidūra itself to be a name
for Mount Vālavāya. Thus the stem in this derivation is vidūra. The
town where a gem is processed is distinct. -/
def gemSource (q : Ask) :=
  give q (manifestation q.input && q.input.stem == "vidūra" &&
    q.input.kind == .mountain) [.«ñya»]

def GemSource (q : Ask) : Prop :=
  Manifestation q.input ∧ q.input.stem = "vidūra" ∧
    q.input.kind = .mountain ∧ Offer q .«ñya»

-- coverage: 4.3.84 | exactVidura | Give ñya to vidūra as the mountain name at the source of first appearance.
-- reading: 4.3.84 | exactVidura | Second Nyāsa explanation and Bālamanoramā take vidūra as a synonym for Vālavāya, distinct from the processing town. | Lexical identity and geographic denotation, plus the ablative manifestation relation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.84.htm
theorem exactVidura : RuleExact "4.3.84" gemSource GemSource := by
  refine ⟨?_, ⟨attempt {stem := "vidūra", role := .abl, sense := .firstAppearance, kind := .mountain} .«ñya», rfl⟩,
    ⟨attempt {stem := "vidūra", role := .abl, sense := .firstAppearance, kind := .otherPlace} .«ñya», rfl⟩⟩
  intro q
  simp [gemSource, one, exactManifestation.iff_spec, GemSource, and_assoc]

def destination (f : Site) :=
  route .acc .goes f && [Referent.road,.envoy].contains f.target

def Destination (f : Site) : Prop :=
  InSense .acc .goes f ∧ (f.target = .road ∨ f.target = .envoy)

-- coverage: 4.3.85 | exactDestination | Open a destination in the accusative only for a path or messenger going to it.
-- reading: 4.3.85 | exactDestination | Kāśikā includes reaching the place by a road and excludes an ordinary travelling caravan. | Accusative object, motion relationship including figurative road use, and intended referent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactDestination : RuleExact "4.3.85" destination Destination := by
  refine ⟨?_, ⟨{stem := "srughna", role := .acc, sense := .goes, target := .road}, rfl⟩,
    ⟨{stem := "srughna", role := .acc, sense := .goes, target := .caravan}, rfl⟩⟩
  intro f
  simp [destination, routed, Destination]

def gateway (f : Site) :=
  route .acc .issuesTowards f && f.target == .gate

def Gateway (f : Site) : Prop :=
  InSense .acc .issuesTowards f ∧ f.target = .gate

-- coverage: 4.3.86 | exactGateway | Open the accusative direction of outward passage for a gate construed as the subject.
-- reading: 4.3.86 | exactGateway | Kāśikā retains tad and treats the exit as acting independently in abhiniṣkramaṇa, excluding a person leaving. | Agentive exit-toward reading with destination case and denotation of the subject. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactGateway : RuleExact "4.3.86" gateway Gateway := by
  refine ⟨?_, ⟨{stem := "mathurā", role := .acc, sense := .issuesTowards, target := .gate}, rfl⟩,
    ⟨{stem := "mathurā", role := .acc, sense := .issuesTowards, target := .person}, rfl⟩⟩
  intro f
  simp [gateway, Gateway, routed]

/-- In the made-on construction `book` classifies the intended
product as a grantha of any kind. The separate discourse labels used
in 4.3.69 apply to its chapter-versus-verse question. -/
def composed (f : Site) := f.target == .book && route .acc .madeOn f

def Composed (f : Site) : Prop := InSense .acc .madeOn f ∧ f.target = .book

-- coverage: 4.3.87 | exactTheme | Open an accusative theme taken up as the subject of a composed literary work.
-- reading: 4.3.87 | exactTheme | Kāśikā assigns the accusative with respect to adhikṛtya and restricts the product to a grantha, prior to any supplementary lup. | Subject matter, product type and nominal relation, excluding non-textual products. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactTheme : RuleExact "4.3.87" composed Composed := by
  refine ⟨?_, ⟨{stem := "subhadrā", role := .acc, sense := .madeOn, target := .book}, rfl⟩,
    ⟨{stem := "subhadrā", role := .acc, sense := .madeOn, target := .building}, rfl⟩⟩
  intro f
  simp [composed, Composed, routed, and_comm]


/-! ## The nominative and genitive configuration

The profile describes the possessor independently, so that a single
profile can support the three relations with different objects. -/

def asya (f : Site) (m : Meaning) (xs : List String) :=
  route .nom m f && f.owner == .gen && xs.contains f.stem

def Belongs (f : Site) (m : Meaning) (xs : List String) : Prop :=
  InSense .nom m f ∧ f.owner = .gen ∧ f.stem ∈ xs

theorem asya_iff (f : Site) (m : Meaning) (xs : List String) :
    asya f m xs = true ↔ Belongs f m xs := by
  simp [asya, Belongs, routed, and_assoc]

def isLand (k : Entity) := [Entity.mountain,.otherPlace].contains k
def Land (k : Entity) := k = .mountain ∨ k = .otherPlace

theorem isLand_iff (k : Entity) : isLand k = true ↔ Land k := by
  simp [isLand, Land]

def residence (f : Site) :=
  isLand f.kind && asya f .residence f.person.current

def Residence (f : Site) : Prop :=
  Belongs f .residence f.person.current ∧ Land f.kind

-- coverage: 4.3.89 | exactResidence | Open the current-residence sense on a nominative place related to the genitive resident.
-- reading: 4.3.89 | exactResidence | Kāśikā on nivāsa and its contrast with abhijana takes the present dwelling place. | Current residence profile, lexical denotation, dependency and both case roles. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactResidence : RuleExact "4.3.89" residence Residence := by
  refine ⟨?_, ⟨{stem := "mathurā", role := .nom, kind := .otherPlace, sense := .residence, person := {current := ["mathurā"]}}, rfl⟩,
    ⟨{stem := "mathurā", role := .nom, kind := .otherPlace, sense := .residence, person := {ancestral := ["mathurā"]}}, rfl⟩⟩
  intro f
  simp [residence, Residence, isLand_iff, asya_iff, and_comm]

def origin (f : Site) :=
  isLand f.kind && asya f .ancestry f.person.ancestral

def Origin (f : Site) : Prop :=
  Belongs f .ancestry f.person.ancestral ∧ Land f.kind

def homeland (s : String) (k : Entity := .otherPlace) (arms : Bool := false) : Site :=
  {stem := s, role := .nom, sense := .ancestry, kind := k,
   person := {ancestral := [s], livesByArms := arms}}

-- coverage: 4.3.90 | exactHomeland | Open the same case frame for the country inhabited by one's forebears.
-- reading: 4.3.90 | exactHomeland | Kāśikā denotes the associated place rather than the relatives themselves, independently of present residence. | Ancestral residence profile, geographic reading and the two case roles. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactHomeland : RuleExact "4.3.90" origin Origin := by
  refine ⟨?_, ⟨homeland "srughna", rfl⟩, ⟨{homeland "srughna" with owner := .dat}, rfl⟩⟩
  intro f
  simp [origin, Origin, isLand_iff, asya_iff, and_comm]

def homeMark (q : Ask) (b : Bool) (m : Mark) :=
  give q (origin q.input && b) [m]

theorem homeOne (q : Ask) (b : Bool) (m : Mark) :
    homeMark q b m = true ↔ Origin q.input ∧ b = true ∧ Offer q m := by
  simp [homeMark, one, exactHomeland.iff_spec, and_assoc]

def warriors (q : Ask) :=
  homeMark q (q.input.kind == .mountain && q.input.person.livesByArms) .cha

def Warriors (q : Ask) : Prop :=
  Origin q.input ∧ q.input.kind = .mountain ∧ q.input.person.livesByArms = true ∧ Offer q .cha

-- coverage: 4.3.91 | exactWarriors | Give cha from a mountain homeland to denote people living by arms.
-- reading: 4.3.91 | exactWarriors | Kāśikā takes parvate on the source and āyudhajīvin on the people denoted, before the lexical exceptions. | Place type and livelihood, independent of the ancestral profile and case frame. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactWarriors : RuleExact "4.3.91" warriors Warriors := by
  refine ⟨?_, ⟨attempt (homeland "hṛdgola" .mountain true) .cha, rfl⟩,
    ⟨attempt (homeland "ṛkṣoda" .mountain false) .cha, rfl⟩⟩
  intro q
  simp [warriors, homeOne, Warriors, and_assoc]

def shandika : List String :=
  ["śaṇḍika","sarvasena","sarvakeśa","śaka","saṭa","raka","śaṅkha","bodha"]

def shandikaMark (q : Ask) := homeMark q (shandika.contains q.input.stem) .«ñya»

def Shandika (q : Ask) : Prop :=
  Origin q.input ∧ q.input.stem ∈ shandika ∧ Offer q .«ñya»

-- coverage: 4.3.92 | exactShandika | Give ñya to all eight Śaṇḍikādi ancestral places, independently of the weapons condition.
-- reading: 4.3.92 | exactShandika | Kāśikā, Puṣpā list, including mountain readings discussed by Nyāsa. | Normalized place key and ancestral relation with the nominative and genitive. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactShandika : RuleExact "4.3.92" shandikaMark Shandika := by
  refine ⟨?_, ⟨attempt (homeland "śaṇḍika" .mountain true) .«ñya», rfl⟩,
    ⟨attempt (homeland "śaṇḍika" .mountain true) .cha, rfl⟩⟩
  intro q
  simp [shandikaMark, homeOne, Shandika]

/-- The particular recension matters. For example, we follow its
gandhāra, madhumat and urasa in the first series. -/
def sindhu : List String :=
  ["sindhu","varṇu","gandhāra","madhumat","kamboja","kaśmīra",
   "sālva","kiṣkindhā","gabdikā","urasa","darat"]

def taxila : List String :=
  ["takṣaśilā","vatsoddharaṇa","kaumedura","kāṇḍavāraṇa","grāmaṇī",
   "sarālaka","kaṃsa","kinnara","saṃkucita","siṃhakoṣṭha","karṇakoṣṭha",
   "barbara","avasāna"]

def twoCountries (q : Ask) :=
  homeMark q (sindhu.contains q.input.stem) .«aṇ» ||
  homeMark q (taxila.contains q.input.stem) .«añ»

def TwoCountries (q : Ask) : Prop :=
  Origin q.input ∧
    ((q.input.stem ∈ sindhu ∧ Offer q .«aṇ») ∨
     (q.input.stem ∈ taxila ∧ Offer q .«añ»))

-- coverage: 4.3.93 | exactCountries | In the ancestral sense pair the eleven Sindhvādi entries with aṇ and thirteen Takṣaśilādi entries with añ.
-- reading: 4.3.93 | exactCountries | Kāśikā, Puṣpā recension, reads ādi with each series and pairs the two suffixes in order. | Normalized geographic lexemes and ancestral frame, before marker loss. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactCountries : RuleExact "4.3.93" twoCountries TwoCountries := by
  refine ⟨?_, ⟨attempt (homeland "avasāna") .«añ», rfl⟩,
    ⟨attempt (homeland "sindhu") .«añ», rfl⟩⟩
  intro q
  simp [twoCountries, homeOne, TwoCountries, and_or_left]

/-- A lookup in the zip of the two four-element sequences. -/
def fourthMark (s : String) : Option Mark :=
  match B084.fourPairs.lookup s with
  | some .«ḍhak» => some .«ḍhak»
  | some .«chaṇ» => some .«chaṇ»
  | some .«ḍhañ» => some .«ḍhañ»
  | some .yak => some .yak
  | _ => none

def four (q : Ask) :=
  match fourthMark q.input.stem with
  | none => false
  | some m => give q (origin q.input) [m]

def Four (q : Ask) : Prop :=
  Origin q.input ∧
   ((q.input.stem = "tūdī" ∧ Offer q .«ḍhak») ∨
    (q.input.stem = "śalātura" ∧ Offer q .«chaṇ») ∨
    (q.input.stem = "varmatī" ∧ Offer q .«ḍhañ») ∨
    (q.input.stem = "kūcavāra" ∧ Offer q .yak))

-- coverage: 4.3.94 | exactFour | Match the four ancestral names from Tūdī through Kūcavāra with ḍhak, chaṇ, ḍhañ and yak respectively.
-- reading: 4.3.94 | exactFour | Kāśikā reads the two four-term series by yathāsaṅkhya, following the pinned long vowels. | Normalized lexical keys and ancestral frame with both case roles. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactFour : RuleExact "4.3.94" four Four := by
  refine ⟨?_, ⟨attempt (homeland "śalātura") .«chaṇ», rfl⟩,
    ⟨attempt (homeland "śalātura") .«ḍhak», rfl⟩⟩
  intro q
  by_cases a : q.input.stem = "tūdī"
  · simp [four, Four, a, show fourthMark "tūdī" = some .«ḍhak» by rfl, one, exactHomeland.iff_spec]
  by_cases b : q.input.stem = "śalātura"
  · simp [four, Four, b, show fourthMark "śalātura" = some .«chaṇ» by rfl, one, exactHomeland.iff_spec]
  by_cases c : q.input.stem = "varmatī"
  · simp [four, Four, c, show fourthMark "varmatī" = some .«ḍhañ» by rfl, one, exactHomeland.iff_spec]
  by_cases d : q.input.stem = "kūcavāra"
  · simp [four, Four, d, show fourthMark "kūcavāra" = some .yak by rfl, one, exactHomeland.iff_spec]
  simp [four, Four, fourthMark, B084.fourPairs, List.lookup, List.zip, List.zipWith,
    a,b,c,d, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b,
    beq_eq_false_iff_ne.mpr c, beq_eq_false_iff_ne.mpr d]


/-! ## Devotion, preference and service -/

def devotion (f : Site) := asya f .devotion f.person.devotion
def Devotion (f : Site) := Belongs f .devotion f.person.devotion

def preferred (s : String) (k : Entity) : Site :=
  {stem := s, role := .nom, sense := .devotion, kind := k, person := {devotion := [s]}}

-- coverage: 4.3.95 | exactDevotion | Authorize the nominative object of preference or service linked to a genitive possessor.
-- reading: 4.3.95 | exactDevotion | Kāśikā reads bhakti as that which is served, retaining the cases but ending the ancestral condition. | Person's objects of preference or service and dependency of the nominative source. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactDevotion : RuleExact "4.3.95" devotion Devotion := by
  exact ⟨fun f => asya_iff f _ _, ⟨preferred "srughna" .otherPlace, rfl⟩,
    ⟨{preferred "srughna" .otherPlace with person := {current := ["srughna"]}}, rfl⟩⟩

def preference (q : Ask) (b : Bool) (m : Mark) :=
  give q (devotion q.input && b) [m]

theorem preference_iff (q : Ask) (b : Bool) (m : Mark) :
    preference q b m = true ↔ Devotion q.input ∧ b = true ∧ Offer q m := by
  simp [preference, one, exactDevotion.iff_spec, and_assoc]

def Insentient (k : Entity) := Land k ∨ k = .time ∨ k = .otherInanimate

def material (q : Ask) :=
  preference q (q.input.kind == .otherInanimate) .«ṭhak»

def Material (q : Ask) : Prop :=
  Devotion q.input ∧ Insentient q.input.kind ∧ ¬Land q.input.kind ∧
    q.input.kind ≠ .time ∧ Offer q .«ṭhak»

-- coverage: 4.3.96 | exactMaterial | Give ṭhak when the object of preference is insentient and denotes neither place nor time.
-- reading: 4.3.96 | exactMaterial | Kāśikā separately excludes sentient beings, places and periods from this prescription. | Denotation of the preferred object within the nominative and genitive construction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactMaterial : RuleExact "4.3.96" material Material := by
  refine ⟨?_, ⟨attempt (preferred "apūpa" .otherInanimate) .«ṭhak», rfl⟩,
    ⟨attempt (preferred "grīṣma" .time) .«ṭhak», rfl⟩⟩
  intro q
  cases h : q.input.kind <;> simp [material, Material, preference_iff, Insentient, Land, h]

def ruler (q : Ask) :=
  preference q (q.input.stem == "mahārāja") .«ṭhañ»

def Ruler (q : Ask) : Prop :=
  Devotion q.input ∧ q.input.stem = "mahārāja" ∧ Offer q .«ṭhañ»

-- coverage: 4.3.97 | exactRuler | Give the marked suffix ṭhañ after mahārāja as the object of devotion.
-- reading: 4.3.97 | exactRuler | Kāśikā distinguishes the affix required for accent from ṭhak even where their visible segments coincide. | Lexeme and devotion analysis, before accent assignment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactRuler : RuleExact "4.3.97" ruler Ruler := by
  refine ⟨?_, ⟨attempt (preferred "mahārāja" .person) .«ṭhañ», rfl⟩,
    ⟨attempt (preferred "mahārāja" .person) .«ṭhak», rfl⟩⟩
  intro q
  simp [ruler, Ruler, preference_iff]

def personal (q : Ask) :=
  preference q ((q.input.stem == "vāsudeva" && q.input.kind == .deity) ||
    q.input.stem == "arjuna") .vun

def Personal (q : Ask) : Prop :=
  Devotion q.input ∧
    ((q.input.stem = "vāsudeva" ∧ q.input.kind = .deity) ∨ q.input.stem = "arjuna") ∧
    Offer q .vun

-- coverage: 4.3.98 | exactVun | Give vun after the divine name Vāsudeva or the name Arjuna as object of devotion.
-- reading: 4.3.98 | exactVun | Kāśikā takes Vāsudeva as the particular deity name, distinct from the patronymic or warrior designation. | Lexical name keys, divine versus patronymic reading of Vāsudeva and the devotion frame. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactVun : RuleExact "4.3.98" personal Personal := by
  refine ⟨?_, ⟨attempt (preferred "vāsudeva" .deity) .vun, rfl⟩,
    ⟨attempt (preferred "vāsudeva" .person) .vun, rfl⟩⟩
  intro q
  simp [personal, preference_iff, Personal]

/-- One independently licensed territorial derivation at a time.
The two plurals are comparable forms in the same case. `q` instead
contains the ruler term of the actual paraphrase, which may be a
singular or dual. No enumeration of countries is presupposed. -/
structure Transfer where
  q : Ask
  ownsCountry : Bool
  kshatriya : Bool
  peoplePlural : String
  landPlural : String
  territory : String
  territorialMark : Mark

def transfer (x : Transfer) :=
  award x.q (devotion x.q.input && x.ownsCountry && x.kshatriya &&
    x.peoplePlural == x.landPlural)
    [.attach x.q.input.source x.territory x.territorialMark]

def Transferred (x : Transfer) : Prop :=
  Devotion x.q.input ∧ x.ownsCountry = true ∧ x.kshatriya = true ∧
    x.peoplePlural = x.landPlural ∧
    (Retain x.q ∨ x.q.answer = .attach x.q.input.source x.territory x.territorialMark)

def madra (base : String) : Transfer :=
  ⟨⟨preferred "mādra" .person, .attach 1 base .kan⟩, true, true, "madrāḥ", "madrāḥ", "madra", .kan⟩

-- coverage: 4.3.100 | exactTransfer | Transfer both territorial base and affix to devotion to ruling kṣatriyas whose plural agrees with that of their country.
-- reading: 4.3.100 | exactTransfer | Kāśikā treats bahuvacane as the locus of comparison, also applying the transfer in singular and dual. | Comparable plurals, ownership and social identity, and an independent territorial derivation under 4.2.124 and following. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactTransfer : RuleExact "4.3.100" transfer Transferred := by
  refine ⟨?_, ⟨madra "madra", rfl⟩, ⟨madra "mādra", rfl⟩⟩
  intro x
  simp [transfer, awarded, Transferred, exactDevotion.iff_spec, and_assoc]

theorem changeOfBase (x : Transfer) (h : transfer x = true) (hd : ¬Retain x.q)
    (hne : x.q.input.stem ≠ x.territory) :
    ∀ m, x.q.answer ≠ attach x.q.input m := by
  obtain ⟨_,_,_,_,out⟩ := (exactTransfer.iff_spec x).mp h
  intro m
  rw [out.resolve_left hd]
  simp [attach, Ne.symm hne]


/-! ## Promulgation and the pupil context

The extended Vedic use follows Bālamanoramā on 4.3.102:
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.102.htm
The *text* is Vedic, including Kalpa. For forms restricted by
tadviṣayatā (4.2.66 in the pinned text) we check the intended further
use, study or knowledge under 4.2.59. We perform only the inner prokta
operation. The pupil affix and its later elision under 4.2.64 are
separate, including when the inner affix itself undergoes 4.3.107.
Kāśikā expressly rules out a vākya alternative under tadviṣayatā:
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.66.htm
Consequently these steps require the affix and exclude defer. The
specific Kāśikā distinction for 4.3.105 is recorded below. -/

def expounded := route .ins .expounded
def Expounded := InSense .ins .expounded

def teacher (s : String) : Site :=
  {stem := s, role := .ins, sense := .expounded}

-- coverage: 4.3.101 | exactExpounded | Open the instrumental relation of promulgation, distinguished from authorship.
-- reading: 4.3.101 | exactExpounded | Kāśikā takes prokta as expounded, leaving composition to a later rule. | Role of the person in relation to the work and connected nominal case. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactExpounded : RuleExact "4.3.101" expounded Expounded := by
  exact ⟨routed .ins .expounded, ⟨teacher "māthura", rfl⟩,
    ⟨{teacher "māthura" with sense := .authored}, rfl⟩⟩

inductive Use where
  | studies | knows | independent | other
  deriving DecidableEq

/-- `lineage` begins with the speaker's immediate teacher.
`ancient` is traditional chronology, not a modern dating judgment.
The lexical key identifies the speaker, or joint speakers. -/
structure Teaching where
  base : Site
  genre : B084.Genre := .mantra
  nextUse : Use := .studies
  sage : Bool := false
  ancient : Bool := false
  lineage : List String := []

def speaker (t : Teaching) : B084.Speaker :=
  ⟨t.base.stem,t.sage,t.ancient,t.lineage⟩

def studying (t : Teaching) :=
  [Use.studies,.knows].contains t.nextUse

def Student (t : Teaching) := t.nextUse = .studies ∨ t.nextUse = .knows

def inVeda (t : Teaching) :=
  expounded t.base && t.genre.vedic && studying t

def Vedic (t : Teaching) : Prop :=
  Expounded t.base ∧
    (t.genre = .mantra ∨ t.genre = .brahmana ∨ t.genre = .kalpa) ∧ Student t

theorem studying_iff (t : Teaching) : studying t = true ↔ Student t := by
  simp [studying, Student]

theorem inVeda_iff (t : Teaching) : inVeda t = true ↔ Vedic t := by
  cases h : t.genre <;>
    simp [inVeda, Vedic, exactExpounded.iff_spec, studying_iff, h, B084.Genre.vedic]

structure Reading where
  info : Teaching
  answer : Action

def query (x : Reading) : Ask := ⟨x.info.base,x.answer⟩

def suggest (t : Teaching) (m : Mark) : Reading := ⟨t, attach t.base m⟩

def Bound (x : Reading) (m : Mark) : Prop :=
  x.answer = .attach x.info.base.source x.info.base.stem m

def inSchool (x : Reading) (b : Bool) (m : Mark) :=
  inVeda x.info && b && x.answer == attach x.info.base m

theorem inSchool_iff (x : Reading) (b : Bool) (m : Mark) :
    inSchool x b m = true ↔ Vedic x.info ∧ b = true ∧ Bound x m := by
  simp [inSchool, Bound, attach, inVeda_iff, and_assoc]

theorem noSchoolDeferral (t : Teaching) (order : List Nat) (b : Bool) (m : Mark) :
    inSchool ⟨t, .defer order⟩ b m = false := by
  simp [inSchool, attach]

def fourTeachers (x : Reading) :=
  inSchool x (B084.tittiri.contains x.info.base.stem) .«chaṇ»

def FourTeachers (x : Reading) : Prop :=
  Vedic x.info ∧
    (x.info.base.stem = "tittiri" ∨ x.info.base.stem = "varatantu" ∨
     x.info.base.stem = "khaṇḍika" ∨ x.info.base.stem = "ukha") ∧ Bound x .«chaṇ»

-- coverage: 4.3.102 | exactTeachers | Offer chaṇ after Tittiri, Varatantu, Khaṇḍika and Ukha for Vedic promulgation in the pupil context.
-- reading: 4.3.102 | exactTeachers | Kāśikā and Bālamanoramā carry chandas from 4.3.106 including Kalpa and require use with study or knowledge. | Teacher key, instrumental relation, genre and intended subsequent use. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.102.htm
theorem exactTeachers : RuleExact "4.3.102" fourTeachers FourTeachers := by
  refine ⟨?_, ⟨suggest {base := teacher "tittiri"} .«chaṇ», rfl⟩,
    ⟨suggest {base := teacher "tittiri", genre := .verse} .«chaṇ», rfl⟩⟩
  intro x
  simp [fourTeachers, inSchool_iff, B084.tittiri, FourTeachers]

def seers (x : Reading) :=
  inSchool x (B084.sagePair (speaker x.info)) .«ṇini»

def Seers (x : Reading) : Prop :=
  Vedic x.info ∧ x.info.sage = true ∧
    (x.info.base.stem = "kāśyapa" ∨ x.info.base.stem = "kauśika") ∧
    Bound x .«ṇini»

-- coverage: 4.3.103 | exactSeers | Give ṇini after Kāśyapa and Kauśika as seers for Vedic promulgation, including Kalpa in the pupil context.
-- reading: 4.3.103 | exactSeers | Kāśikā and Nyāsa require the seers, excluding mere lineage names, and preserve tadviṣayatā even in Kalpa. | Name, independent seer status, genre, case and further use. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.103.htm
theorem exactSeers : RuleExact "4.3.103" seers Seers := by
  refine ⟨?_, ⟨suggest {base := teacher "kāśyapa", genre := .kalpa, sage := true} .«ṇini», rfl⟩,
    ⟨suggest {base := teacher "kāśyapa", genre := .kalpa, sage := false} .«ṇini», rfl⟩⟩
  intro x
  simp [seers, inSchool_iff, B084.sagePair, speaker, Seers, and_assoc]

/-- The four and nine immediate pupils in the Puṣpā prose enumeration,
using underlying stems. A lineage is checked at its head, never by
membership in the entire transmission chain. -/
def kalapinPupils : List String := ["haridru","chagalin","tumburu","ulapa"]
def vaisampayanaPupils : List String :=
  ["ālambi","palaṅga","kamala","ṛcābha","āruṇi","tāṇḍya","śyāmāyana","kaṭha","kalāpin"]

def immediate (t : Teaching) :=
  (t.lineage.head? == some "kalāpin" && kalapinPupils.contains t.base.stem) ||
  (t.lineage.head? == some "vaiśampāyana" && vaisampayanaPupils.contains t.base.stem)

def Immediate (t : Teaching) : Prop :=
  (∃ tail, t.lineage = "kalāpin" :: tail ∧ t.base.stem ∈ kalapinPupils) ∨
  (∃ tail, t.lineage = "vaiśampāyana" :: tail ∧ t.base.stem ∈ vaisampayanaPupils)

theorem immediate_iff (t : Teaching) : immediate t = true ↔ Immediate t := by
  cases h : t.lineage <;> simp [immediate, h, Immediate]

def pupils (x : Reading) :=
  inSchool x (immediate x.info) .«ṇini»

def Pupils (x : Reading) : Prop :=
  Vedic x.info ∧ Immediate x.info ∧ Bound x .«ṇini»

-- coverage: 4.3.104 | exactPupils | Give ṇini to the four and nine direct pupils of Kalāpin and Vaiśampāyana respectively before the later exceptions.
-- reading: 4.3.104 | exactPupils | Kāśikā lists the direct pupils, excluding a pupil's pupil, in the inherited Vedic study or knowledge construction. | Canonical teacher names and the speaker's ordered lineage, case, genre and subsequent use. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactPupils : RuleExact "4.3.104" pupils Pupils := by
  refine ⟨?_, ⟨suggest {base := teacher "haridru", lineage := ["kalāpin","vaiśampāyana"]} .«ṇini», rfl⟩,
    ⟨suggest {base := teacher "khāḍāyana", lineage := ["kaṭha","vaiśampāyana"]} .«ṇini», rfl⟩⟩
  intro x
  simp [pupils, inSchool_iff, immediate_iff, Pupils]

/-- At 4.3.105 the Kāśikā and Nyāsa explicitly distinguish Kalpa
from a Brāhmaṇa for restriction to pupil usage. This prescription
has its own genre condition, outside the borrowed chandas heading. -/
def oldWork (x : Reading) :=
  let earlier := B084.earlyWork (speaker x.info) x.info.genre
  if x.info.genre == .kalpa then
    give (query x) (expounded x.info.base && earlier) [.«ṇini»]
  else inSchool x earlier .«ṇini»

def OldWork (x : Reading) : Prop :=
  Expounded x.info.base ∧ x.info.ancient = true ∧ x.info.sage = true ∧
    ((x.info.genre = .brahmana ∧ Student x.info ∧ Bound x .«ṇini») ∨
     (x.info.genre = .kalpa ∧ Offer (query x) .«ṇini»))

-- coverage: 4.3.105 | exactAncient | Give ṇini for an ancient sage's Brāhmaṇa in the pupil context or Kalpa even independently.
-- reading: 4.3.105 | exactAncient | Kāśikā and Nyāsa treat the two genres expressly, outside the general chandas condition, with tadviṣayatā for Brāhmaṇa alone here. | Traditional antiquity, sage identity, instrumental relation, genre and continuation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.105.htm
theorem exactAncient : RuleExact "4.3.105" oldWork OldWork := by
  refine ⟨?_, ⟨suggest {base := teacher "piṅga", genre := .kalpa, sage := true, ancient := true, nextUse := .independent} .«ṇini», rfl⟩,
    ⟨suggest {base := teacher "yājñavalkya", genre := .brahmana, sage := true, ancient := false} .«ṇini», rfl⟩⟩
  intro x
  cases h : x.info.genre <;>
    simp [oldWork, one, exactExpounded.iff_spec, B084.earlyWork, speaker,
      inSchool_iff, Vedic, OldWork, h, and_assoc, and_left_comm, and_comm]

theorem oldWorkDeferral :
    oldWork ⟨{base := teacher "aitareya", genre := .brahmana, sage := true, ancient := true}, .defer [1,2]⟩ = false ∧
    oldWork ⟨{base := teacher "piṅga", genre := .kalpa, sage := true, ancient := true}, .defer [1,2]⟩ = true := by decide


/-- Puṣpā list including khāḍāyana (compare khāṇḍāyana in other
editions). The single key kaṭhaśāṭha denotes joint promulgation by
Kaṭha and Śāṭha, never Kaṭha or Śāṭha alone. -/
def shaunaka : List String :=
  ["śaunaka","vājasaneya","sāṅgarava","śārṅgarava","sāṃpeya","śākheya",
   "khāḍāyana","skandha","skanda","devadattaśaṭha","rajjukaṇṭha","rajjubhāra",
   "kaṭhaśāṭha","kaśāya","talavakāra","puruṣāṃsaka","aśvapeya"]

def shaunakaMark (x : Reading) :=
  inSchool x (shaunaka.contains x.info.base.stem) .«ṇini»

def Shaunaka (x : Reading) : Prop :=
  Vedic x.info ∧ x.info.base.stem ∈ shaunaka ∧ Bound x .«ṇini»

-- coverage: 4.3.106 | exactShaunaka | Give ṇini for the seventeen Śaunakādi keys in Vedic promulgation, including Kaṭha and Śāṭha jointly.
-- reading: 4.3.106 | exactShaunaka | Kāśikā, Puṣpā recension, takes chandas on the denoted work and distinguishes joint promulgation from Kaṭha alone. | Canonical individual or joint lexical key, genre, instrumental relation and pupil context. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactShaunaka : RuleExact "4.3.106" shaunakaMark Shaunaka := by
  refine ⟨?_, ⟨suggest {base := teacher "kaṭhaśāṭha"} .«ṇini», rfl⟩,
    ⟨suggest {base := teacher "śaunaka", genre := .phonetics} .«ṇini», rfl⟩⟩
  intro x
  simp [shaunakaMark, inSchool_iff, Shaunaka]

/-- Here the prokta affix is already present on the derivational
branch. The operation is deletion, with the underlying marker preserved
for the history. The alternatives in 4.1.82 concern formation of the
derivative, not a choice about this deletion once it has been formed. -/
structure Stage where
  source : Nat
  stem : String
  underlying : Mark
  visible : Option Mark
  deriving DecidableEq

structure Deletion where
  info : Teaching
  prokta : Mark
  result : Stage

def priorStage (t : Teaching) (a : Mark) : Stage :=
  ⟨t.base.source,t.base.stem,a,some a⟩

def elide (t : Teaching) (m : Mark) : Option Stage :=
  if inVeda t && ((t.base.stem == "kaṭha" && m == .«ṇini») ||
      (t.base.stem == "caraka" && m == .«aṇ»)) then
    some {priorStage t m with visible := none}
  else none

def deleted (x : Deletion) :=
  elide x.info x.prokta == some x.result

def Deleted (x : Deletion) : Prop :=
  Vedic x.info ∧
    ((x.info.base.stem = "kaṭha" ∧ x.prokta = .«ṇini») ∨
     (x.info.base.stem = "caraka" ∧ x.prokta = .«aṇ»)) ∧
    x.result.source = x.info.base.source ∧ x.result.stem = x.info.base.stem ∧
    x.result.underlying = x.prokta ∧ x.result.visible = none

-- coverage: 4.3.107 | exactElision | Apply luk to Kaṭha's ṇini or Caraka's aṇ in the Vedic pupil construction, preserving source and history.
-- reading: 4.3.107 | exactElision | Kāśikā specifies the two prokta affixes and retains chandas, distinct from later deletion of the study affix. | Previously selected prokta marker, teacher identity, case, genre and intended continuation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactElision : RuleExact "4.3.107" deleted Deleted := by
  refine ⟨?_, ⟨⟨{base := teacher "kaṭha", lineage := ["vaiśampāyana"]}, .«ṇini», ⟨1,"kaṭha",.«ṇini»,none⟩⟩, rfl⟩,
    ⟨⟨{base := teacher "caraka"}, .«aṇ», ⟨1,"caraka",.«aṇ»,some .«aṇ»⟩⟩, rfl⟩⟩
  rintro ⟨t,m,⟨s,b,u,v⟩⟩
  have step (cond : Bool) (a c : Stage) :
      (if cond then some a else none) = some c ↔ cond = true ∧ c = a := by
    cases cond <;> simp [eq_comm]
  simp only [deleted, beq_iff_eq, elide, step]
  simp [Deleted, priorStage, inVeda_iff, and_assoc]

def kalapin (x : Reading) :=
  inSchool x (x.info.base.stem == "kalāpin") .«aṇ»

def Kalapin (x : Reading) : Prop :=
  Vedic x.info ∧ x.info.base.stem = "kalāpin" ∧ Bound x .«aṇ»

-- coverage: 4.3.108 | exactKalapin | Give aṇ after the teacher Kalāpin in Vedic promulgation under the pupil condition.
-- reading: 4.3.108 | exactKalapin | Kāśikā gives a specific exception to the direct-pupil ṇini, with chandas continued as in Bālamanoramā on 4.3.102. | Canonical teacher name, instrumental relation, genre and further use, before stem changes. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactKalapin : RuleExact "4.3.108" kalapin Kalapin := by
  refine ⟨?_, ⟨suggest {base := teacher "kalāpin", lineage := ["vaiśampāyana"]} .«aṇ», rfl⟩,
    ⟨suggest {base := teacher "kalāpin", nextUse := .independent} .«aṇ», rfl⟩⟩
  intro x
  simp [kalapin, inSchool_iff, Kalapin]

def chagalin (x : Reading) :=
  inSchool x (x.info.base.stem == "chagalin") .«ḍhinuk»

def Chagalin (x : Reading) : Prop :=
  Vedic x.info ∧ x.info.base.stem = "chagalin" ∧ Bound x .«ḍhinuk»

-- coverage: 4.3.109 | exactChagalin | Give ḍhinuk after the teacher Chagalin in Vedic promulgation under the pupil condition.
-- reading: 4.3.109 | exactChagalin | Kāśikā makes an exception to ṇini for Kalāpin's pupil, with chandas continued as in Bālamanoramā on 4.3.102. | Canonical teacher name, instrumental relation, genre and further use, before realization. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactChagalin : RuleExact "4.3.109" chagalin Chagalin := by
  refine ⟨?_, ⟨suggest {base := teacher "chagalin", lineage := ["kalāpin"]} .«ḍhinuk», rfl⟩,
    ⟨suggest {base := teacher "chagalin", lineage := ["kalāpin"]} .«ṇini», rfl⟩⟩
  intro x
  simp [chagalin, inSchool_iff, Chagalin]

/-- The two pupil exceptions change selection. Kaṭha instead still
selects ṇini and then loses its visible affix. -/
def pupilChoice (x : Reading) :=
  if x.info.base.stem == "kalāpin" then kalapin x
  else if x.info.base.stem == "chagalin" then chagalin x
  else pupils x

theorem pupilOverride (t : Teaching) :
    pupilChoice (suggest t .«ṇini») = true ↔
      Vedic t ∧ Immediate t ∧ t.base.stem ≠ "kalāpin" ∧ t.base.stem ≠ "chagalin" := by
  by_cases a : t.base.stem = "kalāpin" <;> by_cases b : t.base.stem = "chagalin" <;>
    simp [pupilChoice, suggest, a, b, exactKalapin.iff_spec, exactChagalin.iff_spec,
      exactPupils.iff_spec, Kalapin, Chagalin, Pupils, Bound, attach]

theorem kathaLoses (t : Teaching) (h : t.base.stem = "kaṭha")
    (hchoose : pupilChoice (suggest t .«ṇini») = true) :
    elide t .«ṇini» = some ⟨t.base.source,"kaṭha",.«ṇini»,none⟩ := by
  have hv := (inVeda_iff t).mpr ((pupilOverride t).mp hchoose).1
  simp [elide, priorStage, hv, h]

theorem noSchoolParaphrase (t : Teaching) (order : List Nat) :
    let x : Reading := ⟨t, .defer order⟩
    fourTeachers x = false ∧ seers x = false ∧ pupils x = false ∧
      shaunakaMark x = false ∧ kalapin x = false ∧ chagalin x = false ∧
      (t.genre = .brahmana → oldWork x = false) := by
  dsimp only
  simp [fourTeachers, seers, pupils, shaunakaMark, kalapin, chagalin, noSchoolDeferral]
  intro h
  simp [oldWork, h, noSchoolDeferral]

end Panini.Certified.RegionalSense

