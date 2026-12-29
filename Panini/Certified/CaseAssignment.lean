import Panini.RuleExact
import Panini.Batch.B024
import Panini.Batch.B063

/-!
# Local case prescriptions in the third pāda of chapter two

The units queried are *individual prescriptions*. A general rule supplies
its own case before competition with more specific prescriptions. In a rule
which expressly gives a choice we generate each allowed case, including
the retained one. A failed query says nothing about another rule's case.
We take the Kāśikā's reading of the sūtras proper. Separate additions
introduced as vārttikas are outside these local claims.

The input is grammatically analysed, with resolved identities rather
than string equality for repeated occurrences. Kāśikā 2.3.1–2 explains
the relation of the object etc. to the number whose *sup* triplet is
chosen. Accordingly a successful query has to get both the row and the
technical affix right at the externally supplied grammatical number.
The same affix can appear in different rows. This is before any
substitution or phonological realization.

The scope of anabhihite is applied to kāraka prescriptions. A lexical
association (upapada) supplies its own relation, not a second proposed
case for the verb's kāraka. See the discussion of scope on
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.1.htm .
Readings below use the numbering and the corresponding sections of
https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः .
-/

namespace Panini.Certified.CaseAssignment

open Panini.Batch
open B063 (Case Count)

structure Query (α : Type) where
  input : α
  number : Count
  row : Case
  affix : String

variable {α : Type}

/-- The operation generates all labelled affixes first. Matching just
the string would accept e.g. dative dual bhyām for the instrumental. -/
def choices (ok : Bool) (rows : List Case) (n : Count) : List (Case × String) :=
  if ok then rows.map fun c => (c, B063.sup c n) else []

def issue (q : Query α) (ok : Bool) (rows : List Case) : Bool :=
  (choices ok rows q.number).contains (q.row, q.affix)

/-- Independent check via the inverse paradigm. -/
def Reads (q : Query α) (c : Case) : Prop :=
  q.row = c ∧ (c,q.number) ∈ B063.readSup q.affix

private theorem issue_iff (q : Query α) (ok : Bool) (rows : List Case) :
    issue q ok rows = true ↔ ok = true ∧ ∃ c ∈ rows, Reads q c := by
  cases ok <;> simp [issue, choices, Reads, B063.readSupIff, eq_comm]

private theorem single (q : Query α) (ok : Bool) (c : Case) :
    issue q ok [c] = true ↔ ok = true ∧ Reads q c := by
  simp [issue_iff]

private theorem pair (q : Query α) (ok : Bool) (c d : Case) :
    issue q ok [c,d] = true ↔ ok = true ∧ (Reads q c ∨ Reads q d) := by
  simp [issue_iff]

private theorem triple (q : Query α) (ok : Bool) (c d e : Case) :
    issue q ok [c,d,e] = true ↔ ok = true ∧ (Reads q c ∨ Reads q d ∨ Reads q e) := by
  simp [issue_iff]

/-! ## The four channels of prior expression and the six kārakas

A role occurrence is individuated by predicate, nominal and technical
kāraka designation. In particular a co-referring adjective bearing a
sup ending cannot by itself discharge the same role. Unlisted channels
are represented by none. Expression records represent actual semantic
expression, not merely the presence of a suffix on the page.
-/

inductive Role where
  | agent | object | instrument | recipient | source | locus
  deriving DecidableEq, Repr

structure Slot where
  predicate : Nat
  nominal : Nat
  role : Role
  deriving DecidableEq, Repr

structure Expression where
  slot : Slot
  channel : Option B024.Exponent
  deriving DecidableEq, Repr

structure Argument where
  target : Slot
  marks : List Expression
  deriving DecidableEq, Repr

def discharge (e : Expression) : Option Slot :=
  match e.channel with
  | none | some .sup => none
  | _ => some e.slot

def pending (a : Argument) : Bool :=
  !(a.marks.filterMap discharge).contains a.target

def Unexpressed (a : Argument) : Prop :=
  ∀ m ∈ a.marks, m.slot = a.target →
    m.channel ≠ some .ting ∧ m.channel ≠ some .krt ∧
    m.channel ≠ some .taddhita ∧ m.channel ≠ some .compound

private theorem discharge_iff (m : Expression) (s : Slot) :
    discharge m ≠ some s ↔ (m.slot = s →
    m.channel ≠ some .ting ∧ m.channel ≠ some .krt ∧
    m.channel ≠ some .taddhita ∧ m.channel ≠ some .compound) := by
  cases m with
  | mk x c =>
    cases c with
    | none => simp [discharge]
    | some v => cases v <;> simp [discharge]

private def sample (r : Role) : Argument := ⟨⟨1,2,r⟩, []⟩

-- coverage: 2.3.1 | exactScope | The case condition remains open precisely in the absence of an expression of this role by one of the four enumerated means.
-- reading: 2.3.1 | exactScope | Kāśikā parisaṃkhyā for kāraka case assignment, with ordinary sup and unlisted channels outside the four. | Analysed role occurrence and arbitrary list of prior expressions with their sources. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactScope : RuleExact "2.3.1" pending Unexpressed := by
  constructor
  · intro a
    simp [pending, Unexpressed, List.mem_filterMap, discharge_iff]
  · exact ⟨⟨⟨1,2,.object⟩, [⟨⟨1,2,.object⟩, some .sup⟩, ⟨⟨1,2,.agent⟩, some .ting⟩]⟩, rfl⟩
  · exact ⟨⟨⟨1,2,.object⟩, [⟨⟨1,2,.object⟩, some .taddhita⟩]⟩, rfl⟩

def assign (roles : List Role) (row : Case) (q : Query Argument) :=
  issue q (pending q.input && roles.contains q.input.target.role) [row]

def objectSpec (q : Query Argument) : Prop :=
  Unexpressed q.input ∧ q.input.target.role = .object ∧ Reads q .acc

-- coverage: 2.3.2 | exactObject | The default for every unexpressed karman is the accusative triplet at its own grammatical number.
-- reading: 2.3.2 | exactObject | Kāśikā on the kāraka prescription before object-specific exceptions. No separate vārttika extensions. | Technical role of this argument, expression records and grammatical number. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
-- connects: Panini.Batch.B024 | Panini.Batch.B063 | exactObject | Anabhihita is computed from the channels of expression before selecting the numbered sup citation.
theorem exactObject : RuleExact "2.3.2" (assign [.object] .acc) objectSpec := by
  constructor
  · intro q
    simp [assign, single, exactScope.iff_spec, objectSpec, and_assoc]
  · exact ⟨⟨sample .object, .pl, .acc, "śas"⟩, rfl⟩
  · exact ⟨⟨sample .agent, .sg, .acc, "am"⟩, rfl⟩

def recipientSpec (q : Query Argument) : Prop :=
  Unexpressed q.input ∧ q.input.target.role = .recipient ∧ Reads q .dat

-- coverage: 2.3.13 | exactRecipient | Dative row and affix for every unexpressed sampradāna.
-- reading: 2.3.13 | exactRecipient | Kāśikā, direct kāraka prescription, without additional dative vārttikas. | The sampradāna designation ranges over all its sources in chapter one. Number and expressions are supplied. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactRecipient : RuleExact "2.3.13" (assign [.recipient] .dat) recipientSpec := by
  constructor
  · intro q
    simp [assign, single, exactScope.iff_spec, recipientSpec, and_assoc]
  · exact ⟨⟨sample .recipient, .du, .dat, "bhyām"⟩, rfl⟩
  · exact ⟨⟨sample .recipient, .du, .instr, "bhyām"⟩, rfl⟩

def meansSpec (q : Query Argument) : Prop :=
  Unexpressed q.input ∧ (q.input.target.role = .agent ∨ q.input.target.role = .instrument) ∧
    Reads q .instr

-- coverage: 2.3.18 | exactMeans | Both unexpressed kartṛ and karaṇa receive the instrumental, with all other roles excluded.
-- reading: 2.3.18 | exactMeans | Kāśikā on the two technical kārakas, before separate exceptions and supplementary uses. | Arbitrary designated participant, expression records and number. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactMeans : RuleExact "2.3.18" (assign [.agent, .instrument] .instr) meansSpec := by
  constructor
  · intro q
    simp [assign, single, exactScope.iff_spec, meansSpec, and_assoc]
  · exact ⟨⟨sample .instrument, .sg, .instr, "ṭā"⟩, rfl⟩
  · exact ⟨⟨⟨⟨1,2,.agent⟩, [⟨⟨1,2,.agent⟩, some .ting⟩]⟩, .sg, .instr, "ṭā"⟩, rfl⟩

def sourceSpec (q : Query Argument) : Prop :=
  Unexpressed q.input ∧ q.input.target.role = .source ∧ Reads q .abl

-- coverage: 2.3.28 | exactSource | Every unexpressed apādāna receives the ablative row and its numbered citation.
-- reading: 2.3.28 | exactSource | Kāśikā on the kāraka rule itself, including nonspatial apādāna. Additional vārttika uses are separate. | The complete technical apādāna class is assigned upstream, with prior expressions and number. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactSource : RuleExact "2.3.28" (assign [.source] .abl) sourceSpec := by
  constructor
  · intro q
    simp [assign, single, exactScope.iff_spec, sourceSpec, and_assoc]
  · exact ⟨⟨sample .source, .sg, .abl, "ṅasi"⟩, rfl⟩
  · exact ⟨⟨sample .source, .pl, .dat, "bhyas"⟩, rfl⟩

/-! ## Object alternatives

Each verb record concerns its own event. The ordinary inherited object
test is recomputed in every branch. Root identity is the analysed lexical
identity (hu of juhoti), with prefixes allowed. Lexical motion excludes a
verb merely implying motion. A path reached from elsewhere is a possible
destination even if it is lexically called a road. Only paths actually
traversed are indexed in the route. The supplied purpose edges are the
directed action-for-action relation of 3.3.10, not generic subordination.
-/

inductive Root where
  | hu | motion | other
  deriving DecidableEq, Repr

inductive Performance where
  | bodily | mental | other
  deriving DecidableEq, Repr

inductive Wording where
  | finite | derived | omitted
  deriving DecidableEq, Repr

inductive Register where
  | speech | chandas
  deriving DecidableEq, Repr

structure Verb where
  event : Nat
  root : Root
  mode : Performance
  wording : Wording
  deriving DecidableEq, Repr

structure Clause where
  arg : Argument
  verb : Verb
  register : Register := .speech
  traversed : List Nat := []
  purposes : List (Nat × Nat) := []

def objectOf (c : Clause) : Bool :=
  pending c.arg && c.arg.target.role == .object &&
    c.verb.event == c.arg.target.predicate

def ObjectIn (c : Clause) : Prop :=
  Unexpressed c.arg ∧ c.arg.target.role = .object ∧ c.arg.target.predicate = c.verb.event

private theorem objectOf_iff (c : Clause) : objectOf c = true ↔ ObjectIn c := by
  simp [objectOf, ObjectIn, exactScope.iff_spec, and_assoc, show c.verb.event = c.arg.target.predicate ↔ c.arg.target.predicate = c.verb.event from eq_comm]

def offering (q : Query Clause) :=
  issue q (objectOf q.input && q.input.verb.root == .hu && q.input.register == .chandas)
    [.instr, .acc]

def offeringSpec (q : Query Clause) : Prop :=
  ObjectIn q.input ∧ q.input.verb.root = .hu ∧ q.input.register = .chandas ∧
    (Reads q .instr ∨ Reads q .acc)

private def oblation : Clause :=
  {arg := sample .object, verb := ⟨1,.hu,.bodily,.finite⟩, register := .chandas}

-- coverage: 2.3.3 | exactOffering | Vedic hu permits both instrumental and accusative on the unexpressed object, never solely by virtue of the register.
-- reading: 2.3.3 | exactOffering | Kāśikā on juhoti, with ca keeping the inherited accusative. | Analysed verb identity, register, role occurrences, expression records and number. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactOffering : RuleExact "2.3.3" offering offeringSpec := by
  constructor
  · intro q
    simp [offering, pair, objectOf_iff, offeringSpec, and_assoc]
  · exact ⟨⟨oblation, .sg, .instr, "ṭā"⟩, rfl⟩
  · exact ⟨⟨{oblation with register := .speech}, .sg, .instr, "ṭā"⟩, rfl⟩

def motion (q : Query Clause) :=
  let c := q.input
  issue q (objectOf c && c.verb.root == .motion && c.verb.mode == .bodily &&
    !c.traversed.contains c.arg.target.nominal) [.acc, .dat]

def motionSpec (q : Query Clause) : Prop :=
  ObjectIn q.input ∧ q.input.verb.root = .motion ∧ q.input.verb.mode = .bodily ∧
  (∀ road ∈ q.input.traversed, road ≠ q.input.arg.target.nominal) ∧
  (Reads q .acc ∨ Reads q .dat)

private def journey : Clause :=
  {arg := sample .object, verb := ⟨1,.motion,.bodily,.derived⟩, traversed := [3,4]}

-- coverage: 2.3.12 | exactMotion | Both accusative and dative with bodily motion for the unexpressed object outside the actually traversed route, including derived predicates.
-- reading: 2.3.12 | exactMotion | Kāśikā and Nyāsa, the āsthita exclusion is semantic. Being a road as a destination is insufficient to exclude it. | Root meaning, bodily or other enactment, traversed paths by referent, event roles and prior expressions. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.12.htm
theorem exactMotion : RuleExact "2.3.12" motion motionSpec := by
  constructor
  · intro q
    simp [motion, pair, objectOf_iff, motionSpec, and_assoc]
    intros
    exact ⟨fun hn _ h he => hn (he ▸ h), fun ht h => ht _ h rfl⟩
  · exact ⟨⟨journey, .sg, .dat, "ṅe"⟩, rfl⟩
  · exact ⟨⟨{journey with traversed := [2]}, .sg, .dat, "ṅe"⟩, rfl⟩

def ellipsis (q : Query Clause) :=
  let c := q.input
  let goals := c.purposes.filterMap fun e => if e.1 = e.2 then none else some e.2
  issue q (objectOf c && c.verb.wording == .omitted && goals.contains c.verb.event) [.dat]

def ellipsisSpec (q : Query Clause) : Prop :=
  ObjectIn q.input ∧ q.input.verb.wording = .omitted ∧
    (∃ main, (main, q.input.verb.event) ∈ q.input.purposes ∧ main ≠ q.input.verb.event) ∧
    Reads q .dat

private def gathering : Clause :=
  {arg := sample .object, verb := ⟨1,.other,.bodily,.omitted⟩, purposes := [(3,1)]}

private theorem goalSearch (edges : List (Nat × Nat)) (goal : Nat) :
    (edges.filterMap fun e => if e.1 = e.2 then none else some e.2).contains goal = true ↔
      ∃ main, (main,goal) ∈ edges ∧ main ≠ goal := by
  simp [List.mem_filterMap, ite_eq_right_iff]

-- coverage: 2.3.14 | exactEllipsis | Dative alone for the unexpressed object of an omitted goal verb linked to the distinct action undertaken for it.
-- reading: 2.3.14 | exactEllipsis | Kāśikā, sthānin is the unspoken verb in the purposive construction of 3.3.10. The instrumental or an overt infinitive does not trigger this replacement. | Action-for-action graph, verbal expression status, argument occurrences, previous expressions and number. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactEllipsis : RuleExact "2.3.14" ellipsis ellipsisSpec := by
  constructor
  · intro q
    simp only [ellipsis, single, Bool.and_eq_true, objectOf_iff, beq_iff_eq,
      goalSearch, ellipsisSpec, and_assoc]
  · exact ⟨⟨gathering, .pl, .dat, "bhyas"⟩, rfl⟩
  · exact ⟨⟨{gathering with purposes := [(1,3)]}, .pl, .dat, "bhyas"⟩, rfl⟩

/-! ### The four non-substantival instrument words -/

inductive Denotation where
  | substance | property
  deriving DecidableEq, Repr

structure Instrument where
  arg : Argument
  lemma : String
  denotes : Denotation

def smallMeans (q : Query Instrument) :=
  let x := q.input
  issue q (pending x.arg && x.arg.target.role == .instrument && x.denotes == .property &&
    ["stoka","alpa","kṛcchra","katipaya"].contains x.lemma) [.instr,.abl]

def smallSpec (q : Query Instrument) : Prop :=
  Unexpressed q.input.arg ∧ q.input.arg.target.role = .instrument ∧
  q.input.denotes ≠ .substance ∧
  (q.input.lemma = "stoka" ∨ q.input.lemma = "alpa" ∨ q.input.lemma = "kṛcchra" ∨
   q.input.lemma = "katipaya") ∧ (Reads q .instr ∨ Reads q .abl)

-- coverage: 2.3.33 | exactSmallMeans | Instrumental and ablative for precisely the four non-substantival expressions when acting as unexpressed instruments.
-- reading: 2.3.33 | exactSmallMeans | Kāśikā, a mere property serves as means, unlike an adjective qualifying a substance. The ordinary instrumental remains available. | Normalized IAST lemma, property versus substantive reference, argument with expressions and grammatical number. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactSmallMeans : RuleExact "2.3.33" smallMeans smallSpec := by
  constructor
  · intro q
    have h : q.input.denotes = .property ↔ q.input.denotes ≠ .substance := by
      cases q.input.denotes <;> decide
    simp [smallMeans, pair, exactScope.iff_spec, smallSpec, h, and_assoc]
  · exact ⟨⟨⟨sample .instrument, "alpa", .property⟩, .sg, .abl, "ṅasi"⟩, rfl⟩
  · exact ⟨⟨⟨sample .instrument, "alpa", .substance⟩, .sg, .abl, "ṅasi"⟩, rfl⟩

/-! ## Constructional dependencies

A graph may contain unrelated tokens, multiple dependents of one governor,
or several different governors. An edge is a semantic dependency in
the parsed construction, never mere proximity. The nominal to be marked
is the second component. The implementation first collects all eligible
nominals. The specification requires a witnessing analysis of this very
nominal. The case and citation must follow from that rule on this edge.
-/

structure Graph (α : Type) where
  target : Nat
  links : List (α × Nat)

def linked (g : Graph α) (test : α → Bool) : Bool :=
  ((g.links.filter fun p => test p.1).map Prod.snd).contains g.target

def Related (g : Graph α) (p : α → Prop) : Prop :=
  ∃ x, (x,g.target) ∈ g.links ∧ p x

private theorem linked_iff (g : Graph α) (test : α → Bool) (p : α → Prop)
    (h : ∀ x, test x = true ↔ p x) :
    linked g test = true ↔ Related g p := by
  simp [linked, List.mem_map, Related, h]

/-- Categories and senses are supplied independently of the lemma.
For instance, an inflected form homophonous with antareṇa is not a
nipāta. A sufficiency predicate may be a non-particle such as śakta.
Lemmas are normalized IAST identities, before external sandhi. -/
inductive Category where
  | particle | otherIndeclinable | nominal | verbal | other
  deriving DecidableEq

inductive Meaning where
  | between | separation | adequate | prohibition | adornment | salutation | wellbeing | oblation | other
  deriving DecidableEq

structure Term where
  lemma : String
  category : Category
  sense : Meaning

def between (w : Term) : Bool :=
  w.category == .particle && match w.sense with
  | .between => ["antarā", "antareṇa"].contains w.lemma
  | .separation => w.lemma == "antareṇa"
  | _ => false

def betweenCase (q : Query (Graph Term)) :=
  issue q (linked q.input between) [.acc]

def betweenSpec (q : Query (Graph Term)) : Prop :=
  Related q.input (fun w => w.category = .particle ∧
    ((w.lemma = "antarā" ∧ w.sense = .between) ∨
     (w.lemma = "antareṇa" ∧ (w.sense = .between ∨ w.sense = .separation)))) ∧
    Reads q .acc

private def singly (x : α) : Graph α := ⟨2, [(x,2)]⟩

-- coverage: 2.3.4 | exactBetween | Accusative on a linked nominal with the two particles in the middle reading, also with antareṇa meaning without.
-- reading: 2.3.4 | exactBetween | Kāśikā and Nyāsa, excluding homophonous inflected forms. Only the directly associated nominal is targeted. | Parsed dependency edges with normalized lemma, word category and lexical sense, target token and number. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.4.htm
theorem exactBetween : RuleExact "2.3.4" betweenCase betweenSpec := by
  constructor
  · intro q
    rw [betweenCase, single, betweenSpec]
    apply and_congr_left
    intro _
    apply linked_iff
    intro w
    cases hs : w.sense <;> simp [between, hs]
  · exact ⟨⟨singly ⟨"antareṇa",.particle,.separation⟩, .sg, .acc, "am"⟩, rfl⟩
  · exact ⟨⟨singly ⟨"antareṇa",.nominal,.between⟩, .sg, .acc, "am"⟩, rfl⟩

/-- The five words refer to lexical uses. The spelling of a personal
name or the designation of a rite does not make it an invocation.
The meanings follow the examples in the Kāśikā and the explanation in
https://vedicreader.com/v/s/2.3.16 . An expression of capacity may
itself be a nominal such as śakta. -/
def addressing (w : Term) : Bool :=
  match w.sense with
  | .adequate => true
  | .salutation => w.lemma == "namas"
  | .wellbeing => w.lemma == "svasti"
  | .oblation =>
    [Category.particle,.otherIndeclinable].contains w.category &&
    ["svāhā","svadhā","vaṣaṭ"].contains w.lemma
  | _ => false

def addressCase (q : Query (Graph Term)) :=
  issue q (linked q.input addressing) [.dat]

def addressSpec (q : Query (Graph Term)) : Prop :=
  Related q.input (fun w =>
    w.sense = .adequate ∨ (w.sense = .salutation ∧ w.lemma = "namas") ∨
    (w.sense = .wellbeing ∧ w.lemma = "svasti") ∨
    (w.sense = .oblation ∧ (w.category = .particle ∨ w.category = .otherIndeclinable) ∧
      (w.lemma = "svāhā" ∨ w.lemma = "svadhā" ∨ w.lemma = "vaṣaṭ"))) ∧ Reads q .dat

theorem svaha_contrast :
    addressCase ⟨singly ⟨"svāhā",.particle,.oblation⟩, .sg, .dat, "ṅe"⟩ = true ∧
    addressCase ⟨singly ⟨"svāhā",.nominal,.other⟩, .sg, .dat, "ṅe"⟩ = false ∧
    addressCase ⟨singly ⟨"svāhā",.nominal,.oblation⟩, .sg, .dat, "ṅe"⟩ = false := by
  exact ⟨rfl,rfl,rfl⟩

-- coverage: 2.3.16 | exactAddress | Dative with salutation, benediction and three oblation cries and the open sufficiency sense of alam, also in blessings.
-- reading: 2.3.16 | exactAddress | Kāśikā and Nyāsa, restricting ritual cries to indeclinables and including prabhu and śakta in the adequacy sense. Prohibitive or ornamental alam does not license this dative. | Dependency graph with lexical identity and resolved meaning independent of spelling, target and number. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.16.htm
theorem exactAddress : RuleExact "2.3.16" addressCase addressSpec := by
  constructor
  · intro q
    rw [addressCase, single, addressSpec]
    apply and_congr_left
    intro _
    apply linked_iff
    intro w
    cases hs : w.sense <;> simp [addressing,hs]
  · exact ⟨⟨singly ⟨"śakta",.nominal,.adequate⟩, .sg, .dat, "ṅe"⟩, rfl⟩
  · exact ⟨⟨singly ⟨"alam",.particle,.prohibition⟩, .sg, .dat, "ṅe"⟩, rfl⟩

def separative (w : Term) : Bool :=
  [Category.particle,.otherIndeclinable].contains w.category && w.sense == .separation &&
    ["pṛthak","vinā","nānā"].contains w.lemma

def separationCase (q : Query (Graph Term)) :=
  issue q (linked q.input separative) [.instr,.abl,.acc]

def separationSpec (q : Query (Graph Term)) : Prop :=
  Related q.input (fun w => (w.category = .particle ∨ w.category = .otherIndeclinable) ∧
    w.sense = .separation ∧
    (w.lemma = "pṛthak" ∨ w.lemma = "vinā" ∨ w.lemma = "nānā")) ∧
    (Reads q .instr ∨ Reads q .abl ∨ Reads q .acc)

-- coverage: 2.3.32 | exactSeparation | Three choices on a dependent of pṛthak, vinā or nānā in the separative use, excluding synonyms.
-- reading: 2.3.32 | exactSeparation | Kāśikā with yogavibhāga for accusative alongside instrumental and ablative. Nyāsa on the lexical restriction. | Normalized indeclinable and separation reading, dependency graph, target and number. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.32.htm
theorem exactSeparation : RuleExact "2.3.32" separationCase separationSpec := by
  constructor
  · intro q
    rw [separationCase, triple, separationSpec]
    apply and_congr_left
    intro _
    apply linked_iff
    intro w
    simp [separative, and_assoc]
  · exact ⟨⟨singly ⟨"vinā",.particle,.separation⟩, .sg, .acc, "am"⟩, rfl⟩
  · exact ⟨⟨singly ⟨"hiruk",.particle,.separation⟩, .sg, .abl, "ṅasi"⟩, rfl⟩

/-- Record the suffix's technical identity independently of the string
heard after marker deletion or inflection. -/
structure Derivative where
  base : String
  suffix : Option String

def nearSide (q : Query (Graph Derivative)) :=
  issue q (linked q.input fun d => d.suffix == some "enap") [.acc,.gen]

def nearSideSpec (q : Query (Graph Derivative)) : Prop :=
  (∃ base, (⟨base, some "enap"⟩,q.input.target) ∈ q.input.links) ∧
    (Reads q .acc ∨ Reads q .gen)

-- coverage: 2.3.31 | exactEnap | Both accusative and genitive on the dependent of any actual enap derivative.
-- reading: 2.3.31 | exactEnap | Kāśikā and Nyāsa with yogavibhāga preserving the genitive of 2.3.30. Mere surface ena does not count. | Upstream derivational history including technical suffix identity, dependency edges and nominal number. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.31.htm
theorem exactEnap : RuleExact "2.3.31" nearSide nearSideSpec := by
  constructor
  · intro q
    rw [nearSide, pair, nearSideSpec]
    apply and_congr_left
    intro _
    rw [linked_iff _ _ (fun d => d.suffix = some "enap") (by intro d; simp)]
    constructor
    · rintro ⟨⟨b,a⟩, h, he⟩
      change a = some "enap" at he
      exact ⟨b, he ▸ h⟩
    · rintro ⟨b,h⟩
      exact ⟨⟨b,_⟩, h, rfl⟩
  · exact ⟨⟨singly ⟨"dakṣiṇa",some "enap"⟩, .sg, .gen, "ṅas"⟩, rfl⟩
  · exact ⟨⟨singly ⟨"uttara",some "atasuc"⟩, .sg, .acc, "am"⟩, rfl⟩

/-- The primary participant is the one whose relation to the action,
quality or entity is verbally predicated. The secondary relation is
understood through companionship. The lemma may be absent. -/
inductive Association where
  | accompaniment (overt : Option String) (principal : Nat)
  | coordination | other

def companionCase (q : Query (Graph Association)) :=
  issue q (linked q.input fun
    | .accompaniment _ p => p != q.input.target
    | _ => false) [.instr]

def companionSpec (q : Query (Graph Association)) : Prop :=
  (∃ word p, (.accompaniment word p, q.input.target) ∈ q.input.links ∧
    p ≠ q.input.target) ∧ Reads q .instr

-- coverage: 2.3.19 | exactCompanion | Instrumental for the nonprincipal participant of companionship, with saha, its synonyms or no overt word.
-- reading: 2.3.19 | exactCompanion | Kāśikā and Nyāsa, including implicit accompaniment, distinct from coordination. No restriction to action predicates. | Analysed association edges with identity of the directly predicated participant, target and number. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.19.htm
theorem exactCompanion : RuleExact "2.3.19" companionCase companionSpec := by
  constructor
  · intro q
    rw [companionCase, single, companionSpec]
    apply and_congr_left
    intro _
    simp only [linked, List.contains_iff, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨⟨a,x⟩, ⟨h, hs⟩, he⟩
      change x = q.input.target at he
      subst x
      cases a with
      | accompaniment word p => exact ⟨word, p, h, by simpa using hs⟩
      | _ => contradiction
    · rintro ⟨w,p,h,hn⟩
      exact ⟨(.accompaniment w p, _), ⟨h, by simpa using hn⟩, rfl⟩
  · exact ⟨⟨singly (.accompaniment none 1), .sg, .instr, "ṭā"⟩, rfl⟩
  · exact ⟨⟨singly (.accompaniment (some "saha") 2), .sg, .instr, "ṭā"⟩, rfl⟩

/-! ## Span, accomplishment and interval

The denotation is a finite semantic analysis, not a sampling of dates
or places. Regions partition the entire span, with each incidence edge
meaning that the indicated relation holds *throughout* that region.
Intervals can have any duration or length. Boundaries, irrelevant
regions and repeated facts have no effect on coverage. A single missing
region defeats atyantasaṃyoga, even when the duration name is the same.

For apavarga the two facts are that the action terminates within the
span and that its intended result is attained at completion. Mere
cessation without learning the passage is the traditional control.
2.3.5 is certified at its own step. Applying 2.3.6 overrides that
baseline on successful completion, as shown by resolvedExtent.
-/

inductive Axis where
  | time | distance | other
  deriving DecidableEq

inductive Subject where
  | action (id : Nat)
  | quality (id : Nat)
  | entity (id : Nat)
  deriving DecidableEq

structure Span where
  axis : Axis
  regions : List Nat
  subject : Subject
  incidence : List (Subject × Nat)
  terminated : List Nat
  results : List Nat

def covers (s : Span) :=
  s.axis != .other && !s.regions.isEmpty &&
    s.regions.all fun r => s.incidence.contains (s.subject,r)

def CoversAll (s : Span) : Prop :=
  (s.axis = .time ∨ s.axis = .distance) ∧ s.regions ≠ [] ∧
    ∀ r ∈ s.regions, (s.subject,r) ∈ s.incidence

private theorem axis_iff (a : Axis) : a ≠ .other ↔ a = .time ∨ a = .distance := by
  cases a <;> decide

private theorem covers_iff (s : Span) : covers s = true ↔ CoversAll s := by
  simp [covers, CoversAll, axis_iff, and_assoc]

def completed (s : Span) :=
  match s.subject with
  | .action a => s.terminated.contains a && s.results.contains a
  | _ => false

def Accomplished (s : Span) : Prop :=
  ∃ a, s.subject = .action a ∧ a ∈ s.terminated ∧ a ∈ s.results

private theorem completed_iff (s : Span) : completed s = true ↔ Accomplished s := by
  cases h : s.subject <;> simp [completed, Accomplished, h]

def extent (q : Query Span) := issue q (covers q.input) [.acc]
def extentSpec (q : Query Span) : Prop := CoversAll q.input ∧ Reads q .acc

def attainment (q : Query Span) := issue q (covers q.input && completed q.input) [.instr]
def attainmentSpec (q : Query Span) : Prop :=
  CoversAll q.input ∧ Accomplished q.input ∧ Reads q .instr

private def study : Span :=
  ⟨.time, [1,2], .action 8, [(.action 8,2),(.action 8,1)], [8], [8]⟩

-- coverage: 2.3.5 | exactExtent | Default accusative for a time or path measure related throughout to the same action, quality or substance.
-- reading: 2.3.5 | exactExtent | Kāśikā, the extent rule prior to the apavarga override. Partial relations are insufficient. | Complete semantic partition with region incidence by subject, measured dimension and grammatical number. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactExtent : RuleExact "2.3.5" extent extentSpec := by
  constructor
  · intro q
    rw [extent, single, covers_iff, extentSpec]
  · exact ⟨⟨{study with results := []}, .sg, .acc, "am"⟩, rfl⟩
  · exact ⟨⟨{study with regions := [1,2,3]}, .sg, .acc, "am"⟩, rfl⟩

-- coverage: 2.3.6 | exactAttainment | Instrumental replaces the extent accusative on completion of the very same action with its result attained.
-- reading: 2.3.6 | exactAttainment | Kāśikā, retaining both kālādhvanor and atyantasaṃyoge. Mere cessation does not suffice. | Complete span analysis and action indices for termination and the intended result at completion, plus number. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactAttainment : RuleExact "2.3.6" attainment attainmentSpec := by
  constructor
  · intro q
    simp [attainment, single, attainmentSpec, covers_iff, completed_iff, and_assoc]
  · exact ⟨⟨study, .sg, .instr, "ṭā"⟩, rfl⟩
  · exact ⟨⟨{study with results := [9]}, .sg, .instr, "ṭā"⟩, rfl⟩

def settle (q : Query Span) :=
  if completed q.input then attainment q else extent q

theorem resolvedExtent (q : Query Span) :
    settle q = true ↔ CoversAll q.input ∧
      ((Accomplished q.input ∧ Reads q .instr) ∨
        (¬ Accomplished q.input ∧ Reads q .acc)) := by
  cases he : completed q.input <;>
    simp [settle, he, exactExtent.iff_spec, exactAttainment.iff_spec, extentSpec,
      attainmentSpec, ← completed_iff]

/-- Endpoints bound the measured interval. They can be distinct
kāraka occurrences of the very same participant, even as the same
kind of kāraka at two different actions (Nyāsa on 2.3.7). -/
inductive Boundary where
  | participant (k : Slot)
  | other (id : Nat)
  deriving DecidableEq

structure Interval where
  axis : Axis
  left : Boundary
  right : Boundary

def endpoint : Boundary → Bool
  | .participant _ => true
  | _ => false

def intervalCase (q : Query Interval) :=
  let i := q.input
  issue q (i.axis != .other && endpoint i.left && endpoint i.right && i.left != i.right)
    [.loc,.abl]

def intervalSpec (q : Query Interval) : Prop :=
  (q.input.axis = .time ∨ q.input.axis = .distance) ∧
  (∃ k l, q.input.left = .participant k ∧ q.input.right = .participant l ∧ k ≠ l) ∧
  (Reads q .loc ∨ Reads q .abl)

-- coverage: 2.3.7 | exactInterval | Both locative and ablative on the time or distance interval between distinct kāraka occurrences. No pairing by axis.
-- reading: 2.3.7 | exactInterval | Kāśikā and Nyāsa, differentiating two powers of the same agent. The complete extent condition has ceased. | Semantic endpoints of the measured interval with predicate, nominal and role identities, axis and grammatical number. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.7.htm
theorem exactInterval : RuleExact "2.3.7" intervalCase intervalSpec := by
  constructor
  · intro q
    cases hl : q.input.left <;> cases hr : q.input.right <;>
      simp [intervalCase, pair, intervalSpec, endpoint, hl, hr, axis_iff, and_assoc]
  · exact ⟨⟨⟨.time, .participant ⟨1,2,.agent⟩, .participant ⟨3,2,.agent⟩⟩,
      .sg, .abl, "ṅasi"⟩, rfl⟩
  · exact ⟨⟨⟨.distance, .participant ⟨1,2,.agent⟩, .other 3⟩,
      .sg, .loc, "ṅi"⟩, rfl⟩

/-! ## The distance expression itself and the locus

The Kāśikā on 35 states prātipadikārthe vidhānam and carries
asattvavacana forward. We follow that reading, keeping the bare
non-substantival use distinct from agreement with an entity such as
panthāḥ. This is a semantic class including all synonyms, not the two
lexemes dūra and antika. The reference noun of 34 is a different case
position. The two branches of 36 license a locative on the unexpressed
adhikaraṇa, and add it to the options for the bare distance word.
-/

inductive Scale where
  | far | near | other
  deriving DecidableEq

inductive NominalUse where
  | argument (a : Argument)
  | bare (meaning : Denotation)
  | modifier
  | other

structure Nominal where
  scale : Scale
  useAs : NominalUse

def degree (x : Nominal) : Bool :=
  match x.useAs with
  | .bare .property => x.scale != .other
  | _ => false

def Distance (x : Nominal) : Prop :=
  (x.scale = .far ∨ x.scale = .near) ∧ x.useAs = .bare .property

private theorem degree_iff (x : Nominal) : degree x = true ↔ Distance x := by
  cases hs : x.scale <;> cases hu : x.useAs with
  | bare d => cases d <;> simp [degree, Distance, hs, hu]
  | _ => simp [degree, Distance, hs, hu]

def distanceCase (q : Query Nominal) :=
  issue q (degree q.input) [.acc,.instr,.abl]

def distanceSpec (q : Query Nominal) : Prop :=
  Distance q.input ∧ (Reads q .acc ∨ Reads q .instr ∨ Reads q .abl)

-- coverage: 2.3.35 | exactDistance | Accusative, instrumental and ablative on the bare non-substantival expression of remoteness or proximity.
-- reading: 2.3.35 | exactDistance | Kāśikā on prātipadikārtha and carried asattvavacana, before the locative addition. Excludes agreement with a substance. | Meaning of the distance expression independently of lemma, syntactic use, denotation and grammatical number. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.35.htm
theorem exactDistance : RuleExact "2.3.35" distanceCase distanceSpec := by
  constructor
  · intro q
    rw [distanceCase, triple, degree_iff, distanceSpec]
  · exact ⟨⟨⟨.near,.bare .property⟩, .sg, .instr, "ṭā"⟩, rfl⟩
  · exact ⟨⟨⟨.far,.modifier⟩, .sg, .acc, "am"⟩, rfl⟩

def locus (x : Nominal) : Bool :=
  match x.useAs with
  | .argument a => pending a && a.target.role == .locus
  | _ => false

def Locus (x : Nominal) : Prop :=
  ∃ a, x.useAs = .argument a ∧ Unexpressed a ∧ a.target.role = .locus

private theorem locus_iff (x : Nominal) : locus x = true ↔ Locus x := by
  cases hu : x.useAs <;> simp [locus, Locus, hu, exactScope.iff_spec]

def locative (q : Query Nominal) :=
  issue q (locus q.input || degree q.input) [.loc]

def locativeSpec (q : Query Nominal) : Prop :=
  (Locus q.input ∨ Distance q.input) ∧ Reads q .loc

-- coverage: 2.3.36 | exactLocative | Locative on any unexpressed adhikaraṇa and, through ca, also on the non-substantival distance expression.
-- reading: 2.3.36 | exactLocative | Kāśikā, both branches of the sūtra. The second adds locative to 35, with the four-case result proved separately. No additional vārttikas. | Role including prior expression records or the bare nominal analysis, resolved sense and grammatical number. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.36.htm
-- connects: Panini.Batch.B024 | Panini.Batch.B063 | exactLocative | The expression inventory is applied only to the kāraka branch before constructing the locative sup affix.
theorem exactLocative : RuleExact "2.3.36" locative locativeSpec := by
  constructor
  · intro q
    simp [locative, single, locativeSpec, locus_iff, degree_iff]
  · exact ⟨⟨⟨.other,.argument (sample .locus)⟩, .du, .loc, "os"⟩, rfl⟩
  · exact ⟨⟨⟨.near,.argument (sample .source)⟩, .du, .loc, "os"⟩, rfl⟩

theorem fourDistanceCases (q : Query Nominal) (h : Distance q.input) :
    (distanceCase q || locative q) = true ↔
      Reads q .acc ∨ Reads q .instr ∨ Reads q .abl ∨ Reads q .loc := by
  simp [exactDistance.iff_spec, exactLocative.iff_spec, distanceSpec, locativeSpec, h, or_assoc]

/-! ## Action as a sign of a second action

The subject of the rule is the bearer of the indicating action. Its
identity can be recovered from an understood predicate as well as an
overt one. A bearer may be the agent or the patient, as in the cows
being milked. No constraint is imposed that the action recur. A supplied
indication is directional. Co-occurrence is insufficient. The Nyāsa on
37 requires the indicating action to be established. Disregard in 38
is directed at that bearer by the participant in the indicated event.
-/

inductive Referent where
  | action (id : Nat)
  | entity (id : Nat)
  deriving DecidableEq

structure Indication where
  target : Nat
  sign : Referent
  indicated : Referent
  knownActions : List Nat
  bearers : List (Nat × Nat)
  disregards : List (Nat × Nat)

def actionPair (x : Indication) : Option (Nat × Nat) :=
  match x.sign, x.indicated with
  | .action a, .action b =>
    if a == b || !x.knownActions.contains a then none
    else if x.bearers.contains (a,x.target) then some (a,b) else none
  | _, _ => none

def Indicates (x : Indication) (a b : Nat) : Prop :=
  x.sign = .action a ∧ x.indicated = .action b ∧ a ≠ b ∧
    a ∈ x.knownActions ∧ (a,x.target) ∈ x.bearers

private theorem actionPair_iff (x : Indication) (a b : Nat) :
    actionPair x = some (a,b) ↔ Indicates x a b := by
  cases h : x.sign <;> cases k : x.indicated <;>
    simp [actionPair, Indicates, h, k]
  constructor
  · rintro ⟨⟨hne,hk⟩,hb,rfl,rfl⟩
    exact ⟨rfl,rfl,hne,hk,hb⟩
  · rintro ⟨rfl,rfl,hne,hk,hb⟩
    exact ⟨⟨hne,hk⟩,hb,rfl,rfl⟩

def timeSign (q : Query Indication) :=
  issue q (actionPair q.input).isSome [.loc]

def timeSignSpec (q : Query Indication) : Prop :=
  (∃ a b, Indicates q.input a b) ∧ Reads q .loc

private def milking : Indication :=
  ⟨7, .action 1, .action 2, [1], [(1,7)], []⟩

-- coverage: 2.3.37 | exactTimeSign | Locative for the bearer of a known action indicating a distinct action. Neither endpoint may instead denote an entity.
-- reading: 2.3.37 | exactTimeSign | Kāśikā and Nyāsa, prasiddha includes an understood action, no repetition required. Case on the bearer, prior to agreement. | Directed indication relation, known actions, bearer links, queried nominal and grammatical number. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.37.htm
theorem exactTimeSign : RuleExact "2.3.37" timeSign timeSignSpec := by
  constructor
  · intro q
    simp [timeSign, single, timeSignSpec, Option.isSome_iff_exists,
      Prod.exists, actionPair_iff]
  · exact ⟨⟨milking, .pl, .loc, "sup"⟩, rfl⟩
  · exact ⟨⟨{milking with knownActions := [2]}, .pl, .loc, "sup"⟩, rfl⟩

def disregard (q : Query Indication) :=
  issue q ((actionPair q.input).any fun p =>
    q.input.disregards.contains (p.2,q.input.target)) [.gen,.loc]

def disregardSpec (q : Query Indication) : Prop :=
  (∃ a b, Indicates q.input a b ∧ (b,q.input.target) ∈ q.input.disregards) ∧
    (Reads q .gen ∨ Reads q .loc)

-- coverage: 2.3.38 | exactDisregard | Disregard directed at the indicating action's bearer adds genitive while retaining locative.
-- reading: 2.3.38 | exactDisregard | Kāśikā, with Bālamanoramā on the target of anādara. All action-indication constraints remain in force. | Directed indication, known actions, bearer links, event-to-person disregard edges, target and number. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.38.htm
theorem exactDisregard : RuleExact "2.3.38" disregard disregardSpec := by
  constructor
  · intro q
    rw [disregard, pair, disregardSpec]
    simp only [← actionPair_iff]
    cases actionPair q.input with
    | none => simp
    | some p => cases p; simp [and_assoc]
  · exact ⟨⟨⟨3,.action 1,.action 2,[1],[(1,3)],[(2,3)]⟩, .sg, .gen, "ṅas"⟩, rfl⟩
  · exact ⟨⟨⟨3,.action 1,.action 2,[1],[(1,3)],[(2,4)]⟩, .sg, .gen, "ṅas"⟩, rfl⟩

end Panini.Certified.CaseAssignment
