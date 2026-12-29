import Panini.RuleExact
import Panini.Certified.Coordination

/-!
# Genitive compounding and exceptional member arrangements

Following the Kāśikā in the Puṣpā text, matched by sūtra text as well
as number. We use Coordination's occurrence-preserving structural
choices. A prohibition issues an explicit exclusion of the genitive
tatpuruṣa construction on these two occurrences. It has no effect on
independent derivations such as 2.1.57.

8 tests the general proposal, 10–16 the individual restrictions, 9 the
lexical restoration against 16 and 17 the obligatory special construction.
Thus the presence of a rule 16 prohibition in a derivation does not
preclude its subsequent defeat by 9 or 17. We distinguish the sūtras
from the supplementary vārttikas on individually prescribed genitives,
intrinsic qualities and comparative tara deletion.

Word keys identify lexical stems in normalized IAST. A genitive query
supplies one oriented analysis with the dependency from the first
nominal to the second. The first and second referent fields correspond
to those two operands. Token IDs can differ even under coreference.
-/
namespace Panini.Certified.CompoundLimits

open Coordination
open Batch.B023 (Vibhakti)

/-- kta source classes distinguish the actual present prescription from
past uses of the very same root. The location uses are from 3.4.76. -/
inductive Kta where
  | presentMati | presentKnowledge | presentHonour
  | siteOfIntransitive | siteOfMotion | siteOfConsumption | other
  deriving DecidableEq

/-- aka includes the derived aka of action nouns, also when subsequently
feminized. A tṛc always expresses the agent in this reading. -/
inductive Denotes where
  | agent | action | other
  deriving DecidableEq

inductive Formation where
  | trc | aka (meaning : Denotes) | kta (origin : Kta)
  | satr | sanac | tavya | tavyat | other
  deriving DecidableEq

inductive HeadSense where
  | ordinal | quality | cardinal | satisfied | spouse | other
  deriving DecidableEq

inductive Criterion where
  | kind | quality | activity
  deriving DecidableEq

/-- In a selection analysis the genitive gives the group and the
head distinguishes a part of it by kind, quality or action. The
supplied case derivation distinguishes the competing agent of 2.3.66
from a plain object genitive of 2.3.65. -/
inductive Relation where
  | group (criterion : Criterion)
  | agent | object | objectWithBothRoles | other
  deriving DecidableEq

inductive Use where
  | game | livelihood | other
  deriving DecidableEq

structure Gen where
  pair : Pair
  dependentRef : Nat := 0
  headRef : Nat := 1
  formation : Formation := .other
  sense : HeadSense := .other
  relation : Relation := .other
  use : Use := .other
  indeclinables : List Nat := []

def propose (mode : Force) (test : Gen → Bool) (q : Query Gen) :=
  let p := q.input.pair
  related p && p.x.vibhakti == some .gen && test q.input &&
    issue .tatpurusa p.ids mode q.result

def Source (g : Gen) := Supported g.pair ∧ g.pair.x.vibhakti = some .gen
def OptionOf (q : Query Gen) := Choice .tatpurusa q.input.pair.ids q.result
def Ban (q : Query Gen) := q.result = .exclude .tatpurusa q.input.pair.ids
def Required (q : Query Gen) := q.result = .join .tatpurusa q.input.pair.ids

private theorem optional (t q) :
    propose .optional t q = true ↔ Source q.input ∧ t q.input = true ∧ OptionOf q := by
  simp [propose, related_iff, optional_iff, Source, OptionOf, and_assoc]

private theorem prohibition (t q) :
    propose .prohibit t q = true ↔ Source q.input ∧ t q.input = true ∧ Ban q := by
  simp [propose, related_iff, issue, offers, Source, Ban, and_assoc]

private theorem obligatory (t q) :
    propose .obligatory t q = true ↔ Source q.input ∧ t q.input = true ∧ Required q := by
  simp [propose, related_iff, issue, offers, Source, Required, and_assoc]

private def words (x y : String) (cx : Vibhakti := .gen) (cy : Vibhakti := .nom) : Pair :=
  ⟨⟨1,x,some cx⟩, ⟨2,y,some cy⟩, [(2,1)]⟩

private def joined := Plan.join .tatpurusa [1,2]
private def blocked := Plan.exclude .tatpurusa [1,2]

def General (q : Query Gen) := Source q.input ∧ OptionOf q

-- coverage: 2.2.8 | exactGeneral | A genitive dependent and a semantically connected nominal head permit both tatpuruṣa formation and remaining separate.
-- reading: 2.2.8 | exactGeneral | Kāśikā general grant before individual restrictions, including genitives with a kṛt governor. | Two nominal case analyses, occurrence identifiers and semantic dependencies. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactGeneral : RuleExact "2.2.8" (propose .optional (fun _ => true)) General := by
  constructor
  · intro q
    simp [optional, General]
  · exact ⟨⟨{pair := words "rājan" "puruṣa"}, joined⟩, by decide⟩
  · exact ⟨⟨{pair := words "rājan" "puruṣa" .abl}, joined⟩, by decide⟩

/-- Full lexical list in the chosen edition. The bhartṛ distinction
is specified under 16 in the same commentary. -/
def yajakaKeys := ["yājaka", "pūjaka", "paricāraka", "pariṣecaka", "snātaka",
  "adhyāpaka", "utsādaka", "udvartaka", "hotṛ", "potṛ", "rathagaṇaka", "pattigaṇaka"]

def yajaka (g : Gen) := yajakaKeys.contains g.pair.y.key ||
  (g.pair.y.key == "bhartṛ" && g.sense == .spouse)

def Listed (w : String) (s : HeadSense) :=
  w = "yājaka" ∨ w = "pūjaka" ∨ w = "paricāraka" ∨ w = "pariṣecaka" ∨
  w = "snātaka" ∨ w = "adhyāpaka" ∨ w = "utsādaka" ∨ w = "udvartaka" ∨
  w = "hotṛ" ∨ w = "potṛ" ∨ w = "rathagaṇaka" ∨ w = "pattigaṇaka" ∨
  (w = "bhartṛ" ∧ s = .spouse)

def Restoration (q : Query Gen) :=
  Source q.input ∧ Listed q.input.pair.y.key q.input.sense ∧ OptionOf q

-- coverage: 2.2.9 | exactRestoration | The thirteen yājakādi entries restore optional genitive compounding, with bhartṛ restricted to husband.
-- reading: 2.2.9 | exactRestoration | Kāśikā on the lexical restoration and its qualification under 16. The supplementary quality and comparative vārttikas are separate. | Lexical keys, reading of bhartṛ, suP analyses and dependencies. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactRestoration : RuleExact "2.2.9" (propose .optional yajaka) Restoration := by
  constructor
  · intro q
    simp [optional, yajaka, yajakaKeys, Listed, Restoration, or_assoc]
  · exact ⟨⟨{pair := words "brāhmaṇa" "yājaka", formation := .aka .agent}, joined⟩, by decide⟩
  · exact ⟨⟨{pair := words "vajra" "bhartṛ", formation := .trc}, joined⟩, by decide⟩

def partitive (g : Gen) := match g.relation with
  | .group _ => true
  | _ => false

def Selection (q : Query Gen) :=
  Source q.input ∧ (∃ c, q.input.relation = .group c) ∧ Ban q

-- coverage: 2.2.10 | exactSelection | A group genitive in selection by kind, quality or action prohibits the genitive compound.
-- reading: 2.2.10 | exactSelection | Kāśikā on nirdhāraṇa as singling out a part of a group. The accompanying vārttika on individually prescribed cases is distinct. | Genitive relation and selection criterion, case analyses and dependencies. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactSelection : RuleExact "2.2.10" (propose .prohibit partitive) Selection := by
  constructor
  · intro q
    cases e : q.input.relation <;> simp [prohibition, partitive, e, Selection]
  · exact ⟨⟨{pair := words "manuṣya" "kṣatriya", relation := .group .kind}, blocked⟩, by decide⟩
  · exact ⟨⟨{pair := words "rājan" "puruṣa"}, blocked⟩, by decide⟩


/-!
Here guṇa denotes quality, including abstract quality. We separate
cardinal number following the Nyāsa on 11. As elsewhere, a vārttika
reopening a class of quality terms acts independently. In the case
of an avyaya the operative suP analysis can survive ending deletion.
The sat class consists of śatṛ and śānac. Marked tavyat is distinct
from unmarked tavya even with identical surface spelling.
-/
def restricted (g : Gen) :=
  [HeadSense.ordinal, .quality, .satisfied].contains g.sense ||
    [Formation.satr, .sanac, .tavya].contains g.formation ||
    g.indeclinables.contains g.pair.y.id || g.headRef == g.dependentRef

def Restricted (g : Gen) :=
  g.sense = .ordinal ∨ g.sense = .quality ∨ g.sense = .satisfied ∨
  g.formation = .satr ∨ g.formation = .sanac ∨ g.formation = .tavya ∨
  g.pair.y.id ∈ g.indeclinables ∨ g.headRef = g.dependentRef

def Seven (q : Query Gen) := Source q.input ∧ Restricted q.input ∧ Ban q

-- coverage: 2.2.11 | exactSeven | The genitive route is barred with an ordinal, quality, satiation term, sat, indeclinable, unmarked tavya or coreferential head.
-- reading: 2.2.11 | exactSeven | Kāśikā and Nyāsa distinguish cardinal number and tavyat and preserve other routes such as qualifier compounding. | Meaning, kṛt identity, indeclinable occurrences, referents, morphological cases and dependencies. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.11.htm
theorem exactSeven : RuleExact "2.2.11" (propose .prohibit restricted) Seven := by
  constructor
  · intro q
    simp [prohibition, restricted, Restricted, Seven, or_assoc]
  · exact ⟨⟨{pair := words "brāhmaṇa" "kartavya", formation := .tavya}, blocked⟩, by decide⟩
  · exact ⟨⟨{pair := words "brāhmaṇa" "kartavya", formation := .tavyat}, blocked⟩, by decide⟩

def withKta (origins : List Kta) (g : Gen) :=
  match g.formation with
  | .kta k => origins.contains k
  | _ => false

private theorem kta_iff (ks g) :
    withKta ks g = true ↔ ∃ k, g.formation = .kta k ∧ k ∈ ks := by
  cases h : g.formation <;> simp [withKta, h]

def esteem := withKta [.presentMati, .presentKnowledge, .presentHonour]

def Esteem (q : Query Gen) :=
  Source q.input ∧
  (q.input.formation = .kta .presentMati ∨ q.input.formation = .kta .presentKnowledge ∨
   q.input.formation = .kta .presentHonour) ∧ Ban q

-- coverage: 2.2.12 | exactEsteem | The genitive prohibition covers kta in all three specified present senses of 3.2.188.
-- reading: 2.2.12 | exactEsteem | Nyāsa on pūjā as standing for the three stated meanings, including mati and buddhi. Ordinary past kta falls outside. | Derivational source and meaning of kta, morphological cases and semantic connection. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.12.htm
theorem exactEsteem : RuleExact "2.2.12" (propose .prohibit esteem) Esteem := by
  constructor
  · intro q
    simp [prohibition, esteem, kta_iff, Esteem, and_or_left, exists_or]
  · exact ⟨⟨{pair := words "rājan" "mata", formation := .kta .presentMati}, blocked⟩, by decide⟩
  · exact ⟨⟨{pair := words "chātra" "hasita", formation := .kta .other}, blocked⟩, by decide⟩

/-- For dhrauvya and pratyavasāna we follow the Kāśikā's explicit
grammatical gloss at
<https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.76.htm>.
All three tags require actual denotation of the locus. -/
def location := withKta [.siteOfIntransitive, .siteOfMotion, .siteOfConsumption]

def Location (q : Query Gen) :=
  Source q.input ∧
  (q.input.formation = .kta .siteOfIntransitive ∨ q.input.formation = .kta .siteOfMotion ∨
   q.input.formation = .kta .siteOfConsumption) ∧ Ban q

-- coverage: 2.2.13 | exactLocation | Genitive compounding is prohibited with the kta denoting a locus under 3.4.76.
-- reading: 2.2.13 | exactLocation | Kāśikā retains kta and identifies the location readings of dhrauvya, motion and consumption verbs. | Morphological cases, dependency, kta source and semantic role of the derivative. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactLocation : RuleExact "2.2.13" (propose .prohibit location) Location := by
  constructor
  · intro q
    simp [prohibition, location, kta_iff, Location, and_or_left, exists_or]
  · exact ⟨⟨{pair := words "idam" "bhukta", formation := .kta .siteOfConsumption}, blocked⟩, by decide⟩
  · exact ⟨⟨{pair := words "idam" "bhukta", formation := .kta .other}, blocked⟩, by decide⟩

def competingObject (g : Gen) := g.relation == .objectWithBothRoles
def Competition (q : Query Gen) :=
  Source q.input ∧ q.input.relation = .objectWithBothRoles ∧ Ban q

-- coverage: 2.2.14 | exactCompetition | The object genitive in the domain of 2.3.66 blocks the genitive compound without requiring kta.
-- reading: 2.2.14 | exactCompetition | Kāśikā confines karmaṇi to ubhayaprāpti. An ordinary object genitive is insufficient. | Upstream case derivation distinguishing the two-role conflict, actual suP analyses and dependency. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactCompetition : RuleExact "2.2.14" (propose .prohibit competingObject) Competition := by
  constructor
  · intro q
    simp [prohibition, competingObject, Competition]
  · exact ⟨⟨{pair := words "go" "doha", relation := .objectWithBothRoles}, blocked⟩, by decide⟩
  · exact ⟨⟨{pair := words "go" "doha", relation := .object}, blocked⟩, by decide⟩

/-!
The first kartari describes the dependent genitive. Kāśikā states
that tṛc cannot give rise to such a genitive since it already
expresses the agent. Its mention prepares the following rule.
The second kartari describes the head. For 17 we follow the same
commentary in excluding tṛc from the two special uses.
-/
def hasAka (g : Gen) := match g.formation with
  | .aka _ => true
  | _ => false

private theorem aka_iff (g) : hasAka g = true ↔ ∃ m, g.formation = .aka m := by
  cases h : g.formation <;> simp [hasAka, h]

def agentDependent (g : Gen) := hasAka g && g.relation == .agent
def AgentDependent (q : Query Gen) :=
  Source q.input ∧ (∃ m, q.input.formation = .aka m) ∧ q.input.relation = .agent ∧ Ban q

-- coverage: 2.2.15 | exactAgentDependent | With an agent genitive the prohibition applies to aka, including derived feminine action nouns.
-- reading: 2.2.15 | exactAgentDependent | Kāśikā takes kartari of the genitive and states that tṛc is mentioned for the next rule since it precludes this agent genitive. | Genitive role, suffix identity before feminine formation, cases and dependency. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactAgentDependent : RuleExact "2.2.15"
    (propose .prohibit agentDependent) AgentDependent := by
  constructor
  · intro q
    simp [prohibition, agentDependent, aka_iff, AgentDependent, and_assoc]
  · exact ⟨⟨{pair := words "bhavat" "śāyikā", formation := .aka .action,
             relation := .agent}, blocked⟩, by decide⟩
  · exact ⟨⟨{pair := words "ikṣu" "bhakṣikā", formation := .aka .action,
             relation := .object}, blocked⟩, by decide⟩

def agentHead (g : Gen) := [Formation.trc, .aka .agent].contains g.formation
def AgentHead (q : Query Gen) :=
  Source q.input ∧ (q.input.formation = .trc ∨ q.input.formation = .aka .agent) ∧ Ban q

-- coverage: 2.2.16 | exactAgentHead | The prohibition concerns a head in agentive tṛc or agentive aka, independently of an agent reading on the dependent.
-- reading: 2.2.16 | exactAgentHead | Kāśikā on kartari qualifying the affix, prior to lexical restoration and the obligatory livelihood rule. | Role expressed by the derivative, affix class, nominal cases and dependencies. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactAgentHead : RuleExact "2.2.16" (propose .prohibit agentHead) AgentHead := by
  constructor
  · intro q
    simp [prohibition, agentHead, AgentHead]
  · exact ⟨⟨{pair := words "ap" "sraṣṭṛ", formation := .trc, relation := .object},
             blocked⟩, by decide⟩
  · exact ⟨⟨{pair := words "bhavat" "āsikā", formation := .aka .action,
             relation := .agent}, blocked⟩, by decide⟩

def specialUse (g : Gen) := hasAka g && [Use.game, .livelihood].contains g.use
def SpecialUse (q : Query Gen) :=
  Source q.input ∧ (∃ m, q.input.formation = .aka m) ∧
    (q.input.use = .game ∨ q.input.use = .livelihood) ∧ Required q

-- coverage: 2.2.17 | exactSpecialUse | Game or livelihood usage of aka requires compounding with the linked genitive, excluding the free alternative.
-- reading: 2.2.17 | exactSpecialUse | Kāśikā and Nyāsa take nityam to displace both ordinary optionality and the agentive prohibition. The Kāśikā reports no tṛc here. | Analyzed use, underlying derivative, case slots and dependence. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.17.htm
theorem exactSpecialUse : RuleExact "2.2.17"
    (propose .obligatory specialUse) SpecialUse := by
  constructor
  · intro q
    simp [obligatory, specialUse, aka_iff, SpecialUse, and_assoc]
  · exact ⟨⟨{pair := words "danta" "lekhaka", formation := .aka .agent,
             relation := .object, use := .livelihood}, joined⟩, by decide⟩
  · exact ⟨⟨{pair := words "uddālakapuṣpa" "bhañjikā", formation := .aka .action,
             relation := .object, use := .game}, .separate [1,2]⟩, by decide⟩


/-!
## The residual class, 24 and 28

For the general rule 24 we choose the Bālamanoramā reading of śeṣa.
The operands of this rule have nominative case and the same referent.
The role of the external term in the paraphrase is distinct from the
surface case of the completed compound. All six non-nominative case
relations qualify. The inventory supplies semantic relations between
the internal referent and the external one. It also records competing
classifications of the very same predication. Vārttikas extending
the domain to heterogeneous operands are independent provisions.
-/

structure Group where
  items : List (Word × Nat)
  target : Nat
  links : List (Nat × Nat × Vibhakti)
  prior : Coordination.Record := []

def Group.ids (g : Group) := g.items.map (fun a => a.1.id)

def sharedNominative (xs : List (Word × Nat)) (x : Nat) :=
  xs.all (fun a => a.1.vibhakti == some .nom && a.2 == x)

def OtherCase (g : Group) (x : Nat) :=
  ∃ c, (x, g.target, c) ∈ g.links ∧ c ≠ .nom

def externalLink (g : Group) (x : Nat) :=
  g.links.any (fun edge => edge.1 == x && edge.2.1 == g.target && edge.2.2 != .nom)

private theorem external_iff (g x) : externalLink g x = true ↔ OtherCase g x := by
  simp [externalLink, OtherCase, List.any_eq_true, Prod.exists]
  constructor
  · rintro ⟨_,_,k,h,⟨rfl,rfl⟩,hk⟩
    exact ⟨k,h,hk⟩
  · rintro ⟨k,h,hk⟩
    exact ⟨_,_,k,h,⟨rfl,rfl⟩,hk⟩

def internal (g : Group) :=
  match g.items with
  | a :: b :: rest =>
    let x := a.2
    x != g.target && sharedNominative (a :: b :: rest) x && externalLink g x
  | _ => false

def Internal (g : Group) :=
  2 ≤ g.items.length ∧
    ∃ x, x ≠ g.target ∧
      (∀ a ∈ g.items, a.1.vibhakti = some .nom ∧ a.2 = x) ∧ OtherCase g x

private theorem internal_iff (g : Group) : internal g = true ↔ Internal g := by
  match eq : g.items with
  | [] | [_] => simp [internal, Internal, eq]
  | a :: b :: rest =>
    simp only [Internal, internal, eq, List.length_cons, Nat.succ_le_succ_iff, Nat.zero_le,
      true_and, Bool.and_eq_true, bne_iff_ne, sharedNominative, List.all_eq_true,
      beq_iff_eq, external_iff]
    constructor
    · rintro ⟨⟨hne,hmem⟩,hl⟩
      exact ⟨_,hne,hmem,hl⟩
    · rintro ⟨x,hne,hmem,hl⟩
      have he := (hmem a (by simp)).2
      subst x
      exact ⟨⟨hne,hmem⟩,hl⟩

def manyToOne (q : Query Group) :=
  internal q.input && decide q.input.ids.Nodup && unused q.input.prior q.input.ids &&
    issue .bahuvrihi q.input.ids .optional q.result

def ManyToOne (q : Query Group) :=
  Internal q.input ∧ q.input.ids.Nodup ∧ Residual q.input.prior q.input.ids ∧
    Choice .bahuvrihi q.input.ids q.result

private def cows : Group :=
  ⟨[(⟨1,"citra",some .nom⟩,5),(⟨2,"go",some .nom⟩,5)],6,[(5,6,.gen)],[]⟩

-- coverage: 2.2.24 | exactExternal | Any two or more coreferential nominatives with an external non-nominative relation permit the residual bahuvrīhi or the free phrase.
-- reading: 2.2.24 | exactExternal | Bālamanoramā derives nominative and shared reference from śeṣa. All non-nominative external roles are retained, before special extensions. | Occurrence identifiers, underlying cases, internal referents, target, semantic relations and competing classifications. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm
theorem exactExternal : RuleExact "2.2.24" manyToOne ManyToOne := by
  constructor
  · intro q
    simp [manyToOne, internal_iff, unused_iff, optional_iff, ManyToOne, and_assoc]
  · exact ⟨⟨cows, .join .bahuvrihi [1,2]⟩, by decide⟩
  · exact ⟨⟨{cows with links := [(5,6,.nom)]}, .join .bahuvrihi [1,2]⟩, by decide⟩

/-- In 28, an event identifier denotes a single action at a given
time. The two columns give the event participations of the external
principal and the instrumental associate in the analyzed connection.
The Bālamanoramā reads tulyayoga as simultaneous participation.
This strict reading is distinct from the Kāśikā's further appeal
to observed usage for mere presence in words such as sakarmaka.
Saha has its underlying suP analysis before indeclinable ending loss.
Its subsequent substitution by sa is a different operation. -/
structure Company where
  principal : List Nat
  associate : List Nat
  indeclinables : List Nat

def together (p : Pair) (c : Company) :=
  p.x.key == "saha" && c.indeclinables.contains p.x.id &&
    p.y.vibhakti == some .ins && c.principal.any (c.associate.contains ·)

def Together (q : Query (Description Company)) :=
  let p := q.input.words
  let c := q.input.reading
  Contextual q.input ∧ p.x.key = "saha" ∧ p.x.id ∈ c.indeclinables ∧
    p.y.vibhakti = some .ins ∧ (∃ e ∈ c.principal, e ∈ c.associate) ∧
    Choice .bahuvrihi p.ids q.result

private def accompanying (events : List Nat) : Description Company :=
  ⟨words "saha" "putra" .nom .ins, [], ⟨[3,5],events,[1]⟩⟩

-- coverage: 2.2.28 | exactCompany | Saha and a linked instrumental form an optional residual bahuvrīhi in a shared action.
-- reading: 2.2.28 | exactCompany | Bālamanoramā's simultaneous action reading with the literal indeclinable saha. Mere presence belongs to a different usage account. | Linked suP analyses, particle identity, prior classes and event participations of the two parties. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.28.htm
theorem exactCompany : RuleExact "2.2.28" (describe together) Together := by
  constructor
  · intro q
    simp [describe_iff, together, Together, and_assoc]
  · exact ⟨⟨accompanying [5], .join .bahuvrihi [1,2]⟩, by decide⟩
  · exact ⟨⟨accompanying [6], .join .bahuvrihi [1,2]⟩, by decide⟩


/-!
## The rājadanta list

In the Puṣpā word list the first two constructions reverse the ordinary
order of the subordinate and the head. For the next seven the earlier
action comes last. See also the Nyāsa at
<https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.31.htm>.
For a coordination the inputs have no privileged order. In particular
a first position supplied by a shorter member or by a vowel-initial
member can be overridden just as the ordinary upasarjana position can.

The keys below index the conventional lexical uses in that enumeration.
They label the two constituents, including in opaque names. They are
not a proposed method of segmenting the names from their sounds.
We take the actual list of the vṛtti, retaining also the items whose
presence Nyāsa questions as redundant. The Bālamanoramā mentions
an open-class interpretation alongside that full vṛtti list. We do
not conflate other gaṇapāṭha recensions with this one.

Aluk in agrevaṇam is a separate operation. Likewise the three
realizations jāyāpatī, jampatī and dampatī have one underlying
member arrangement. The lexical inventory retains each reciprocal
pair including the three options involving artha.
-/

abbrev Keys := String × String

def subordinateEntries : List Keys :=
  [("rājan","danta"), ("agra","vana")]

def successiveEntries : List Keys :=
  [("lipta","vāsita"), ("nagna","muṣita"), ("sikta","saṃmṛṣṭa"),
   ("mṛṣṭa","luñcita"), ("avaklinna","pakva"), ("arpita","upta"), ("upta","gāḍha")]

def fixedCoordination : List Keys :=
  [("ulūkhala","musala"), ("taṇḍula","kiṇva"), ("dṛṣad","upala"),
   ("āragvāyana","bandhakī"), ("citraratha","bāhlīka"), ("āvanti","aśmaka"),
   ("śūdra","ārya"), ("snātaka","rājan"), ("viṣvaksena","arjuna"),
   ("akṣi","bhrū"), ("dāra","go"), ("vaikāri","mata"), ("gaja","vāja"),
   ("gopāladhānī","pūlāsa"), ("pūlāsaka","karaṇḍa"), ("sthūla","pūlāsa"),
   ("uśīra","bīja"), ("siñjā","stha"), ("citrā","svāti"),
   ("bhāryā","pati"), ("jāyā","pati"), ("putra","pati"), ("putra","paśu"),
   ("śiras","bīja")]

def freeCoordination : List Keys :=
  [("śabda","artha"), ("dharma","artha"), ("kāma","artha"),
   ("keśa","śmaśru"), ("sarpis","madhu"), ("ādi","anta"), ("guṇa","vṛddhi")]

inductive Connection where
  | subordinate | earlier | coordinate | other
  deriving DecidableEq

/-- For subordinate and temporal readings x is the subordinate or
the earlier member respectively. It would ordinarily come first. -/
structure Arrangement where
  x : Word
  y : Word
  connection : Connection
  order : List Nat

def entries : Connection → List Keys
  | .subordinate => subordinateEntries
  | .earlier => successiveEntries
  | .coordinate => fixedCoordination ++ freeCoordination ++ freeCoordination.map Prod.swap
  | .other => []

def align (a b : Word) (e : Keys) : List (List Nat) :=
  if (a.key, b.key) == e then [[a.id,b.id]] else []

def arrangements (q : Arrangement) :=
  (entries q.connection).flatMap (fun e =>
    align q.y q.x e ++ if q.connection == .coordinate then align q.x q.y e else [])

def rajadanta (q : Arrangement) := q.x.id != q.y.id && (arrangements q).contains q.order

def Attested (k : Keys) : Connection → Prop
  | .subordinate => k ∈ subordinateEntries
  | .earlier => k ∈ successiveEntries
  | .coordinate =>
    k ∈ fixedCoordination ∨ k ∈ freeCoordination ∨ k.swap ∈ freeCoordination
  | .other => False

def Rajadanta (q : Arrangement) :=
  q.x.id ≠ q.y.id ∧
  ((q.order = [q.y.id,q.x.id] ∧ Attested (q.y.key,q.x.key) q.connection) ∨
   (q.connection = .coordinate ∧ q.order = [q.x.id,q.y.id] ∧
      Attested (q.x.key,q.y.key) q.connection))

private theorem registered (k : Keys) (c : Connection) :
    k ∈ entries c ↔ Attested k c := by
  cases c <;> simp [entries, Attested, or_assoc]
  rcases k with ⟨x,y⟩
  simp [and_comm, and_assoc, and_left_comm]

private theorem align_iff (a b : Word) (e : Keys) (xs : List Nat) :
    xs ∈ align a b e ↔ xs = [a.id,b.id] ∧ e = (a.key,b.key) := by
  by_cases h : e = (a.key,b.key)
  · simp [align,h]
  · simp [align,h, Ne.symm h]

-- coverage: 2.2.31 | exactRajadanta | Compute the exceptional orders of the Puṣpā rājadanta list, including earlier-action postposition and the reversible coordination pairs.
-- reading: 2.2.31 | exactRajadanta | Kāśikā full vṛtti list with Nyāsa on prior action. Alternate realizations of jāyā count once at underlying order. | Conventional member keys in this recension, compound relation with its subordinate or chronological orientation, token IDs and proposed sequence. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
theorem exactRajadanta : RuleExact "2.2.31" rajadanta Rajadanta := by
  constructor
  · intro q
    simp only [rajadanta, Bool.and_eq_true, bne_iff_ne, List.contains_iff,
      arrangements, List.mem_flatMap, List.mem_append, align_iff, Rajadanta, ← registered]
    apply and_congr_right
    intro _
    by_cases h : q.connection = .coordinate
    · simp [h, align_iff, and_or_left, exists_or, and_assoc]
      simp [and_comm]
    · simp [h, align_iff, and_assoc, and_comm, and_left_comm]
  · exact ⟨⟨⟨1,"artha",some .nom⟩,⟨2,"dharma",some .nom⟩,.coordinate,[1,2]⟩,by decide⟩
  · exact ⟨⟨⟨1,"danta",some .gen⟩,⟨2,"rājan",some .nom⟩,.subordinate,[1,2]⟩,by decide⟩


theorem lexicalContrasts :
    rajadanta ⟨⟨1,"danta",some .gen⟩,⟨2,"rājan",some .nom⟩,.subordinate,[2,1]⟩ = true ∧
    rajadanta ⟨⟨1,"vāsita",some .nom⟩,⟨2,"lipta",some .nom⟩,.earlier,[2,1]⟩ = true ∧
    rajadanta ⟨⟨1,"vāsita",some .nom⟩,⟨2,"lipta",some .nom⟩,.earlier,[1,2]⟩ = false ∧
    rajadanta ⟨⟨1,"artha",some .nom⟩,⟨2,"dharma",some .nom⟩,.coordinate,[2,1]⟩ = true ∧
    rajadanta ⟨⟨1,"artha",some .nom⟩,⟨2,"dharma",some .nom⟩,.coordinate,[2,2]⟩ = false := by
  decide

/-!
## Optional niṣṭhā position

The 37 query is for the immediate pair at one application of 36.
Its first input is the member whose niṣṭhā status is being tested.
It may itself be complex. The Kāśikā calls āhitāgni an ākṛtigaṇa.
The inventory below records the cited member pairs, with vigraha
keys preceding any change to the feminine ending. Further lexical
evidence is a register of unordered pairs, independent of the
current request or of how the members are to be ordered. Membership
does not imply that either member has a niṣṭhā suffix.

We follow the explicit niṣṭhā interpretation as in Bālamanoramā.
Kāśikā also refers gaḍukaṇṭha and similar expressions to the open
class. We retain that association in the register, without extending
the sūtra's niṣṭhā directive to a non-participle on that basis.
-/

def ahitaEntries : List Keys :=
  [("āhita","agni"), ("jāta","putra"), ("jāta","danta"), ("jāta","śmaśru"),
   ("taila","pīta"), ("ghṛta","pīta"), ("ūḍha","bhāryā"), ("gata","artha"),
   ("gaḍu","kaṇṭha")]

structure Participial where
  kind : Coordination.Class
  x : Word
  y : Word
  underlyingKrt : Option String
  furtherPairs : List Keys
  order : List Nat

def recognized (q : Participial) :=
  (ahitaEntries ++ q.furtherPairs).any (fun entry =>
    entry == (q.x.key,q.y.key) || entry == (q.y.key,q.x.key))

def Registered (q : Participial) :=
  (q.x.key,q.y.key) ∈ ahitaEntries ∨ (q.y.key,q.x.key) ∈ ahitaEntries ∨
  (q.x.key,q.y.key) ∈ q.furtherPairs ∨ (q.y.key,q.x.key) ∈ q.furtherPairs

private theorem recognized_iff (q) : recognized q = true ↔ Registered q := by
  simp only [recognized, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, and_or_left,
    exists_or, exists_eq_right, List.mem_append, Registered]
  simp [or_assoc, or_left_comm, or_comm]

def flexible (q : Participial) :=
  q.kind == .bahuvrihi && q.x.id != q.y.id && recognized q &&
    q.underlyingKrt.any (["kta","ktavatu"].contains ·) &&
    [[q.x.id,q.y.id],[q.y.id,q.x.id]].contains q.order

def Flexible (q : Participial) :=
  q.kind = .bahuvrihi ∧ q.x.id ≠ q.y.id ∧ Registered q ∧
  (q.underlyingKrt = some "kta" ∨ q.underlyingKrt = some "ktavatu") ∧
  q.order.Perm [q.x.id,q.y.id]

private def drinking (order : List Nat) : Participial :=
  ⟨.bahuvrihi,⟨1,"pīta",some .nom⟩,⟨2,"ghṛta",some .nom⟩,some "kta",[],order⟩

-- coverage: 2.2.37 | exactFlexible | The niṣṭhā member in an āhitāgni bahuvrīhi may occupy either position, preserving both operand occurrences.
-- reading: 2.2.37 | exactFlexible | Bālamanoramā's optional niṣṭhā-first interpretation, with the Kāśikā's open ākṛtigaṇa. Analogical non-participial orders are separate. | Compound class, lexical keys, additional open-class pairs without orientation, original suffix identity and proposed order. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.37.htm
theorem exactFlexible : RuleExact "2.2.37" flexible Flexible := by
  constructor
  · intro q
    cases h : q.underlyingKrt <;>
      simp [flexible, recognized_iff, Flexible, h, twoOrders, and_assoc]
  · exact ⟨drinking [2,1], by decide⟩
  · exact ⟨{drinking [1,2] with kind := .tatpurusa}, by decide⟩


/-!
## Interaction of 8, 9, 16 and 17

Compose these four decisions on the same analysis, keeping the
independent restrictions 10–15 outside this comparison. An agentive
prohibition removes just the joined form. In contrast, obligatory
compounding removes the separate form even at a restored site.
-/

def reconcile (q : Query Gen) : Bool :=
  let banRequest := {q with result := .exclude .tatpurusa q.input.pair.ids}
  let compound := Plan.join .tatpurusa q.input.pair.ids
  if specialUse q.input then propose .obligatory specialUse q
  else propose .optional (fun _ => true) q &&
    (q.result != compound || !propose .prohibit agentHead banRequest ||
      propose .optional yajaka q)

theorem joined_iff (g : Gen) :
    reconcile ⟨g,.join .tatpurusa g.pair.ids⟩ = true ↔
    Source g ∧ (specialUse g = true ∨ agentHead g = false ∨
      Listed g.pair.y.key g.sense) := by
  have listed : yajaka g = true ↔ Listed g.pair.y.key g.sense := by
    simp [yajaka, yajakaKeys, Listed, or_assoc]
  have unavailable (q : Query Gen) :
      propose .prohibit agentHead q = false ↔ ¬(Source q.input ∧ agentHead q.input = true ∧ Ban q) := by
    rw [← prohibition]
    simp
  cases h : specialUse g <;> simp [reconcile, h, obligatory, optional, unavailable, Required,
    OptionOf, Ban, Choice, listed]
  by_cases s : Source g <;> simp [s]

theorem separate_iff (g : Gen) :
    reconcile ⟨g,.separate g.pair.ids⟩ = true ↔ Source g ∧ specialUse g = false := by
  cases h : specialUse g <;>
    simp [reconcile, h, obligatory, optional, Required, OptionOf, Choice]

end Panini.Certified.CompoundLimits
