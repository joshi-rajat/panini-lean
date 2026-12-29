import Panini.RuleExact
import Panini.Certified.CaseAssignment
import Panini.Batch.B025

/-!
# Nominal dependencies and genitives

Each case event selects the grammatical row and its actual technical
sup at the number of the dependent. As in CaseAssignment the executable
generates labelled endings. The specification reads back the proposed
ending and independently finds the construction licensing the row.
Alternatives are sets of such events. Failure concerns this ground alone.

The default reading is that of the Kāśikā on the numbered sūtra proper.
Supplementary proposals are indicated where relevant. Where the
Padamañjarī resolves a scope question the corresponding section is
identified. In particular grammatical roles, lexical identities, current
senses, the intended syntactic dependencies, and the derivational source
of an affix are upstream evidence. No string parser is assumed.
-/

namespace Panini.Certified.Genitives

open Panini.Batch
open B063 (Case Count)
open Panini.Certified.CaseAssignment (Query choices issue Reads Graph linked Related
  Role Argument Slot Expression Unexpressed pending exactScope)

variable {α : Type}

private theorem issue_iff (q : Query α) (ok : Bool) (rows : List Case) :
    issue q ok rows = true ↔ ok = true ∧ ∃ c ∈ rows, Reads q c := by
  cases ok <;> simp [issue, choices, Reads, B063.readSupIff, eq_comm]

private theorem single (q : Query α) (b : Bool) (x : Case) :
    issue q b [x] = true ↔ b = true ∧ Reads q x := by
  simp [issue_iff]

private theorem pair (q : Query α) (b : Bool) (x y : Case) :
    issue q b [x,y] = true ↔ b = true ∧ (Reads q x ∨ Reads q y) := by
  simp [issue_iff]

private theorem findLink (g : Graph α) (test : α → Bool) (p : α → Prop)
    (h : ∀ x, test x = true ↔ p x) : linked g test = true ↔ Related g p := by
  simp [linked, List.mem_map, Related, h]

private def edge (x : α) : Graph α := ⟨2, [(x,2)]⟩

/-! ## Linked words

Every edge connects a specific governor to its dependent, identified by
token. Several edges can share a token. These are upapada constructions
in their own right. The dependents are not being marked as direct roles
of some other predicate. Lemmas here are Devanagari lexical identities.
-/

def ownership (q : Query (Graph String)) :=
  issue q (linked q.input B025.relations.contains) [.gen, .loc]

def seven (s : String) : Prop :=
  s = "स्वामिन्" ∨ s = "ईश्वर" ∨ s = "अधिपति" ∨ s = "दायाद" ∨
  s = "साक्षिन्" ∨ s = "प्रतिभू" ∨ s = "प्रसूत"

def ownershipSpec (q : Query (Graph String)) :=
  Related q.input seven ∧ (Reads q .gen ∨ Reads q .loc)

-- coverage: 2.3.39 | exactOwnership | All seven governors license the genitive and locative of their own dependent.
-- reading: 2.3.39 | exactOwnership | Kāśikā carries both cases without the preceding condition of disregard. | Lexical identities on dependency edges, focused nominal and grammatical number. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
-- connects: Panini.Batch.B025 | Panini.Batch.B063 | exactOwnership | The full governor list drives the two rows of the sup paradigm.
theorem exactOwnership : RuleExact "2.3.39" ownership ownershipSpec := by
  constructor
  · intro q
    rw [ownership, pair, findLink _ _ seven]
    · rfl
    · intro x
      simp [B025.relations, seven]
  · exact ⟨⟨edge "प्रतिभू", .pl, .loc, "sup"⟩, by decide⟩
  · exact ⟨⟨⟨1, [("प्रतिभू",2)]⟩, .pl, .gen, "ām"⟩, by decide⟩

/-- Distinct lexemes include otherwise homophonous words. In particular
āyukta here means employed and kuśala skilled. Prasita is the one from
the binding root with pra, in the sense of constant attachment. -/
inductive Adjective where
  | ayukta | kusala | sadhu | nipuna | prasita | utsuka | other
  deriving DecidableEq

structure Link where
  head : Adjective
  concentrated : Bool
  honour : Bool
  particles : List String

private def simpleLink (a : Adjective) : Link := ⟨a, false, false, []⟩

def engagement (x : Link) :=
  [Adjective.ayukta, .kusala].contains x.head && x.concentrated

def engaged (q : Query (Graph Link)) :=
  issue q (linked q.input engagement) [.gen, .loc]

def engagedSpec (q : Query (Graph Link)) :=
  Related q.input (fun x => (x.head = .ayukta ∨ x.head = .kusala) ∧ x.concentrated = true) ∧
    (Reads q .gen ∨ Reads q .loc)

-- coverage: 2.3.40 | exactEngaged | Āyukta and kuśala give the same two rows only in dedicated application.
-- reading: 2.3.40 | exactEngaged | Kāśikā takes āsevā as tātparya, excluding ordinary physical attachment. | Governor lexeme and intended concentration on the linked activity. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactEngaged : RuleExact "2.3.40" engaged engagedSpec := by
  constructor
  · intro q
    simp [engaged, pair, engagedSpec, Related, linked, List.mem_map, engagement]
  · exact ⟨⟨edge ⟨.kusala,true,false,[]⟩, .sg, .gen, "ṅas"⟩, by decide⟩
  · exact ⟨⟨edge (simpleLink .ayukta), .sg, .loc, "ṅi"⟩, by decide⟩

def praise (x : Link) :=
  [Adjective.sadhu, .nipuna].contains x.head && x.honour && !x.particles.contains "प्रति"

def esteem (q : Query (Graph Link)) := issue q (linked q.input praise) [.loc]

def esteemSpec (q : Query (Graph Link)) :=
  Related q.input (fun x => (x.head = .sadhu ∨ x.head = .nipuna) ∧ x.honour = true ∧
    "प्रति" ∉ x.particles) ∧ Reads q .loc

-- coverage: 2.3.43 | exactEsteem | Only praise with sādhu or nipuṇa without prati supplies this locative.
-- reading: 2.3.43 | exactEsteem | Kāśikā on the sūtra, before the additional proposal to exclude pari and anu. | Lexical governor, praise versus factual assertion and all particles in the same construction. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactEsteem : RuleExact "2.3.43" esteem esteemSpec := by
  constructor
  · intro q
    rw [esteem, single, esteemSpec]
    apply and_congr_left'
    apply findLink
    intro x
    simp [praise, and_assoc]
  · exact ⟨⟨edge ⟨.sadhu,false,true,[]⟩, .sg, .loc, "ṅi"⟩, by decide⟩
  · exact ⟨⟨edge ⟨.sadhu,false,true,["प्रति"]⟩, .sg, .loc, "ṅi"⟩, by decide⟩

def eagerness (q : Query (Graph Link)) :=
  issue q (linked q.input fun x => [Adjective.prasita, .utsuka].contains x.head) [.instr, .loc]

def eagernessSpec (q : Query (Graph Link)) :=
  Related q.input (fun x => x.head = .prasita ∨ x.head = .utsuka) ∧
    (Reads q .instr ∨ Reads q .loc)

-- coverage: 2.3.44 | exactEagerness | The object of constant attachment with prasita or eagerness with utsuka can receive either instrumental or locative.
-- reading: 2.3.44 | exactEagerness | Kāśikā retains the locative by ca and introduces instrumental without carrying praise. | Lexical identity including the attachment sense of prasita, and dependent links. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactEagerness : RuleExact "2.3.44" eagerness eagernessSpec := by
  constructor
  · intro q
    simp [eagerness, pair, eagernessSpec, linked, Related, List.mem_map]
  · exact ⟨⟨edge (simpleLink .utsuka), .pl, .instr, "bhis"⟩, by decide⟩
  · exact ⟨⟨edge (simpleLink .prasita), .pl, .gen, "ām"⟩, by decide⟩

/-! ## The standard of comparison

The input gives the categories as the speaker construes them. Their
atoms are symbolic identities (which can themselves stand for classes).
The same distinction can thus single out a subcategory inside a larger
class or contrast two entirely separate sides. The basis must actually
distinguish the selected side. The Padamañjarī's example of a name
shows why class, quality and action do not exhaust the possible bases.
-/

inductive Basis where
  | kind | quality | action | name | further (id : Nat)
  deriving DecidableEq

structure Comparison where
  picked : List Nat
  standard : List Nat
  distinction : Option Basis

def internalComparison (q : Query Comparison) :=
  let x := q.input
  issue q (x.distinction.isSome && !x.picked.isEmpty &&
    x.picked.all x.standard.contains && x.standard.any fun a => !x.picked.contains a)
    [.gen,.loc]

def internalSpec (q : Query Comparison) :=
  (∃ d, q.input.distinction = some d) ∧ (∃ i, i ∈ q.input.picked) ∧
  (∀ i ∈ q.input.picked, i ∈ q.input.standard) ∧
  (∃ j ∈ q.input.standard, j ∉ q.input.picked) ∧ (Reads q .gen ∨ Reads q .loc)

private theorem inhabitedList (xs : List Nat) : xs ≠ [] ↔ ∃ i, i ∈ xs := by
  cases xs <;> simp

-- coverage: 2.3.41 | exactInternal | The larger class receives either genitive or locative when a proper part is singled out.
-- reading: 2.3.41 | exactInternal | Padamañjarī's nonexclusive list of criteria, with wholly separate comparison reserved for 2.3.42. | The compared categories in the speaker's analysis and any distinguishing property, including naming. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactInternal : RuleExact "2.3.41" internalComparison internalSpec := by
  constructor
  · intro q
    simp [internalComparison, internalSpec, pair, Option.isSome_iff_exists, and_assoc,
      List.isEmpty_iff, inhabitedList]
  · exact ⟨⟨⟨[2], [1,2,3], some .name⟩, .pl, .gen, "ām"⟩, by decide⟩
  · exact ⟨⟨⟨[2,1], [1,2], some .kind⟩, .pl, .loc, "sup"⟩, by decide⟩

def externalComparison (q : Query Comparison) :=
  let x := q.input
  issue q (x.distinction.isSome && !x.picked.isEmpty && !x.standard.isEmpty &&
    !x.picked.any x.standard.contains) [.abl]

def externalSpec (q : Query Comparison) :=
  (∃ d, q.input.distinction = some d) ∧ (∃ i, i ∈ q.input.picked) ∧
  (∃ j, j ∈ q.input.standard) ∧
  (∀ i ∈ q.input.picked, i ∉ q.input.standard) ∧ Reads q .abl

-- coverage: 2.3.42 | exactExternal | The standard of a comparison of wholly separate groups receives the ablative alone.
-- reading: 2.3.42 | exactExternal | Padamañjarī takes vibhakta to require complete separation in the respect intended. | Symbolic categories of the two sides and distinguishing basis of the comparison. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactExternal : RuleExact "2.3.42" externalComparison externalSpec := by
  constructor
  · intro q
    simp [externalComparison, externalSpec, single, Option.isSome_iff_exists, and_assoc,
      List.isEmpty_iff, inhabitedList]
  · exact ⟨⟨⟨[2], [1,3], some .quality⟩, .pl, .abl, "bhyas"⟩, by decide⟩
  · exact ⟨⟨⟨[2], [1,2,3], some .quality⟩, .pl, .abl, "bhyas"⟩, by decide⟩

theorem disjointComparisons (a b : Query Comparison) (e : a.input = b.input)
    (ha : internalComparison a = true) : externalComparison b = false := by
  obtain ⟨_, ⟨i, hi⟩, sub, _⟩ := (exactInternal.iff_spec a).mp ha
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨_, _, _, apart, _⟩ := (exactExternal.iff_spec b).mp h
  rw [← e] at apart
  exact apart i hi (sub i hi)

/-- The derivation field records the immediate affix on the name.
The grammatical number of the resulting nominal is supplied separately. -/
inductive Treatment where
  | overt | luk | slu | lup
  deriving DecidableEq

structure Star where
  lunarMansion : Bool
  formation : Option Treatment
  role : Argument

def lunar (q : Query Star) :=
  let s := q.input
  issue q (s.lunarMansion && s.formation == some .lup && pending s.role &&
    s.role.target.role == .locus) [.instr, .loc]

def lunarSpec (q : Query Star) :=
  q.input.lunarMansion = true ∧ q.input.formation = some .lup ∧
    Unexpressed q.input.role ∧ q.input.role.target.role = .locus ∧
    (Reads q .instr ∨ Reads q .loc)

private def arg (r : Role) : Argument := ⟨⟨1,2,r⟩, []⟩

-- coverage: 2.3.45 | exactLunar | An asterism name with lup in an unexpressed locus role can take instrumental or locative.
-- reading: 2.3.45 | exactLunar | Kāśikā retains adhikaraṇa, excluding an ordinary identification of the day with the asterism. | Nakṣatra class, derivation including the precise elision, prior role expression and grammatical number. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactLunar : RuleExact "2.3.45" lunar lunarSpec := by
  constructor
  · intro q
    simp [lunar, pair, lunarSpec, exactScope.iff_spec, and_assoc]
  · exact ⟨⟨⟨true,some .lup,arg .locus⟩, .pl, .instr, "bhis"⟩, by decide⟩
  · exact ⟨⟨⟨true,none,arg .locus⟩, .pl, .instr, "bhis"⟩, by decide⟩

/-! ## Address and the two names for its morphology

An appeal directed to a nominal seeks to turn the attention of its
referent towards the speaker. A mere mention or a statement about the
hearer does not suffice. The graph records the discourse act on each
nominal. It does not record which rule first selected its case.
Consequently even a first case independently available on a participle
is recognized in address (Padamañjarī 2.3.48).
-/

inductive Act where
  | call | mention | describe | other
  deriving DecidableEq

def address (q : Query (Graph Act)) :=
  issue q (linked q.input (· == .call)) [.nom]

def Addressee (g : Graph Act) : Prop := (.call,g.target) ∈ g.links

def addressed (q : Query (Graph Act)) : Prop := Addressee q.input ∧ Reads q .nom

-- coverage: 2.3.47 | exactAddressCase | Calling a referent licenses the first case at all three numbers.
-- reading: 2.3.47 | exactAddressCase | Kāśikā takes sambodhana to mean directing the hearer's attention to the speaker. | Discourse acts on nominal tokens, focused occurrence and grammatical number. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactAddressCase : RuleExact "2.3.47" address addressed := by
  constructor
  · intro q
    simp [address, single, addressed, linked, Addressee, List.mem_map]
  · exact ⟨⟨edge .call, .du, .nom, "au"⟩, by decide⟩
  · exact ⟨⟨edge .mention, .du, .nom, "au"⟩, by decide⟩

inductive Span where
  | word | stem | ending
  deriving DecidableEq

structure Focus where
  inflection : Query (Graph Act)
  part : Span

/-- Produce the two designations together. A word is indexed by its
inflected token and the ending by its position in that same token. -/
inductive Name where
  | amantrita | sambuddhi
  deriving DecidableEq

def names (q : Query (Graph Act)) : List (Name × Span) :=
  if address q then
    (.amantrita,.word) :: (if q.number = .sg then [(.sambuddhi,.ending)] else [])
  else []

def named (n : Name) (q : Focus) := (names q.inflection).contains (n,q.part)

def calledWord (q : Focus) : Prop :=
  q.part = .word ∧ Addressee q.inflection.input ∧ Reads q.inflection .nom

def calledSuffix (q : Focus) : Prop :=
  q.part = .ending ∧ Addressee q.inflection.input ∧ q.inflection.number = .sg ∧
    Reads q.inflection .nom

-- coverage: 2.3.48 | exactCalledWord | The whole form ending in the first case in address receives the name āmantrita.
-- reading: 2.3.48 | exactCalledWord | Padamañjarī takes the ending by tadanta here, including forms with independent grounds for first case. | Inflected nominal with discourse act, number and proposed designation span. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactCalledWord : RuleExact "2.3.48" (named .amantrita) calledWord := by
  constructor
  · intro q
    by_cases n : q.inflection.number = .sg <;>
      simp [named, names, n, calledWord, exactAddressCase.iff_spec, addressed, and_comm]
  · exact ⟨⟨⟨edge .call, .pl, .nom, "jas"⟩, .word⟩, by decide⟩
  · exact ⟨⟨⟨edge .call, .sg, .nom, "su"⟩, .ending⟩, by decide⟩

-- coverage: 2.3.49 | exactCalledSuffix | Only the singular first-case ending in address receives the name sambuddhi.
-- reading: 2.3.49 | exactCalledSuffix | Padamañjarī takes ekavacana to single out the suffix itself. | Inflected nominal, addressee, grammatical number and proposed designation span. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactCalledSuffix : RuleExact "2.3.49" (named .sambuddhi) calledSuffix := by
  constructor
  · intro q
    by_cases n : q.inflection.number = .sg <;>
      simp [named, names, n, calledSuffix, exactAddressCase.iff_spec, addressed, and_comm]
  · exact ⟨⟨⟨edge .call, .sg, .nom, "su"⟩, .ending⟩, by decide⟩
  · exact ⟨⟨⟨edge .call, .du, .nom, "au"⟩, .ending⟩, by decide⟩

/-! ## A relation to an underlying participant

For 2.3.51–57 the intended relation (śeṣa) and the participant in the
background event are distinct data. For example the mother can be
the object of remembering under both construals. Only the relational
one licenses the specific genitive here. This is the *individual*
genitive prescription. The Padamañjarī on 2.3.52 explicitly relates its
force to retaining the case instead of losing it in a compound. We
therefore query an overt syntactic case slot and reject an incorporated
analysis. The technical sup need not survive unchanged phonologically.

Each frame describes the predicate of the argument slot. Root codes
denote the relevant lexical entries, preserving affiliation through
derivative forms such as jvarayati. The root and its current meaning
are analysed separately. 'Other' covers every unlisted identity and is
still eligible for a rule stated by sense. Cognition means the sense
of vid 'know'. A false apprehension, for instance, is outside that
sense (Nyāsa on 2.3.51).
-/

inductive Root where
  | jna | day | is | kr | jvar | nath
  | jasInjury | jasStrike | jasRelease | han | natCuradi | krath | pis
  | vyavahr | pan | div | other
  deriving DecidableEq

inductive Sense where
  | cognition | undertaking | misapprehension | memory
  | impartQuality (existing : Bool) | pain | blessing | harm
  | wagering | trade | counting | praise | other
  deriving DecidableEq

inductive Agent where
  | stateOrEvent | entity | none
  deriving DecidableEq

inductive Register where
  | ordinary | mantra | brahmana
  deriving DecidableEq

structure Frame where
  root : Root
  sense : Sense
  argument : Argument
  relational : Bool
  incorporated : Bool := false
  agent : Agent := .none
  preverbs : List String := []
  radicalVowel : Option Char := none
  text : Register := .ordinary

def special (role : Role) (filter : Frame → Bool) (q : Query Frame) : Bool :=
  let f := q.input
  issue q (pending f.argument && f.argument.target.role == role &&
    f.relational && !f.incorporated && filter f) [.gen]

def Specific (role : Role) (q : Query Frame) : Prop :=
  Unexpressed q.input.argument ∧ q.input.argument.target.role = role ∧
  q.input.relational = true ∧ q.input.incorporated = false ∧ Reads q .gen

private theorem special_iff (r : Role) (test : Frame → Bool) (q : Query Frame) :
    special r test q = true ↔ Specific r q ∧ test q.input = true := by
  simp [special, single, Specific, exactScope.iff_spec, and_assoc, and_left_comm, and_comm]

def knowledge (f : Frame) := f.root == .jna && f.sense != .cognition

def knowledgeSpec (q : Query Frame) :=
  Specific .instrument q ∧ q.input.root = .jna ∧ q.input.sense ≠ .cognition

private def exampleVerb (r : Root) (s : Sense) (role : Role := .object) : Frame :=
  {root := r, sense := s, argument := arg role, relational := true}

-- coverage: 2.3.51 | exactKnowledge | An instrument related to jñā outside the sense of vid 'know' receives the specific genitive.
-- reading: 2.3.51 | exactKnowledge | Nyāsa excludes cognition and counts misapprehension as nonknowledge, with śeṣa retained as in the Bālamanoramā. | Root and sense, participant, prior expression, construal and incorporation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.51.htm
theorem exactKnowledge : RuleExact "2.3.51" (special .instrument knowledge) knowledgeSpec := by
  constructor
  · intro q
    simp [special_iff, knowledge, knowledgeSpec]
  · exact ⟨⟨exampleVerb .jna .undertaking .instrument, .sg, .gen, "ṅas"⟩, by decide⟩
  · exact ⟨⟨exampleVerb .jna .cognition .instrument, .sg, .gen, "ṅas"⟩, by decide⟩

def memory (f : Frame) :=
  f.sense == .memory || [Root.day, .is].contains f.root

def memorySpec (q : Query Frame) :=
  Specific .object q ∧ (q.input.sense = .memory ∨ q.input.root = .day ∨ q.input.root = .is)

-- coverage: 2.3.52 | exactMemory | Every verb of remembering and the lexical roots day and īś license the relational object genitive.
-- reading: 2.3.52 | exactMemory | Kāśikā interprets adhīgartha semantically, naming day and īś individually and retaining śeṣa. | Lexical root, current sense and participant analysis including prior expression and relational construal. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactMemory : RuleExact "2.3.52" (special .object memory) memorySpec := by
  constructor
  · intro q
    simp [special_iff, memory, memorySpec]
  · exact ⟨⟨exampleVerb .other .memory, .sg, .gen, "ṅas"⟩, by decide⟩
  · exact ⟨⟨{exampleVerb .other .memory with relational := false}, .sg, .gen, "ṅas"⟩,
      by decide⟩

def improvement (f : Frame) : Bool :=
  match f.sense with
  | .impartQuality existed => existed && f.root == .kr
  | _ => false

def improvementSpec (q : Query Frame) :=
  Specific .object q ∧ q.input.root = .kr ∧ q.input.sense = .impartQuality true

-- coverage: 2.3.53 | exactImprovement | Kṛ imparting a new quality to an existing object licenses its relational genitive.
-- reading: 2.3.53 | exactImprovement | Kāśikā defines pratiyatna by adding a quality to something already there, excluding ordinary creation. | Root, event meaning and prior existence of the object, with role and construal. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactImprovement : RuleExact "2.3.53" (special .object improvement) improvementSpec := by
  constructor
  · intro q
    rw [special_iff, improvementSpec]
    apply and_congr_right'
    cases h : q.input.sense <;> simp [improvement, h, and_comm]
  · exact ⟨⟨exampleVerb .kr (.impartQuality true), .sg, .gen, "ṅas"⟩, by decide⟩
  · exact ⟨⟨exampleVerb .kr (.impartQuality false), .sg, .gen, "ṅas"⟩, by decide⟩

def ailment (f : Frame) :=
  f.root != .jvar && f.agent == .stateOrEvent && f.sense == .pain

def ailmentSpec (q : Query Frame) :=
  Specific .object q ∧ q.input.sense = .pain ∧
    q.input.agent = .stateOrEvent ∧ q.input.root ≠ .jvar

-- coverage: 2.3.54 | exactAilment | Pain verbs other than jvar with a state or event as agent license the relational object genitive.
-- reading: 2.3.54 | exactAilment | Kāśikā takes bhāvavacana as bhāvakartṛka. Only the sūtra exclusion is used, before the proposal adding santāpi. | Pain sense, underlying root and semantic type of agent, with role and construal. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactAilment : RuleExact "2.3.54" (special .object ailment) ailmentSpec := by
  constructor
  · intro q
    simp [special_iff, ailment, ailmentSpec, and_assoc, and_left_comm, and_comm]
  · exact ⟨⟨{exampleVerb .other .pain with agent := .stateOrEvent}, .sg, .gen, "ṅas"⟩,
      by decide⟩
  · exact ⟨⟨{exampleVerb .jvar .pain with agent := .stateOrEvent}, .sg, .gen, "ṅas"⟩,
      by decide⟩

def wish (f : Frame) := f.root == .nath && f.sense == .blessing

def wishSpec (q : Query Frame) :=
  Specific .object q ∧ q.input.root = .nath ∧ q.input.sense = .blessing

-- coverage: 2.3.55 | exactWish | The relational object of nāth in the āśis sense receives the specific genitive.
-- reading: 2.3.55 | exactWish | Kāśikā restricts the prescription to wishing or blessing, excluding the other senses of nāth. | Lexical nāth, intended sense, prior role expression and relational construal. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactWish : RuleExact "2.3.55" (special .object wish) wishSpec := by
  constructor
  · intro q
    simp [special_iff, wish, wishSpec]
  · exact ⟨⟨exampleVerb .nath .blessing, .sg, .gen, "ṅas"⟩, by decide⟩
  · exact ⟨⟨exampleVerb .nath .other, .sg, .gen, "ṅas"⟩, by decide⟩

/-! The Nyāsa on 2.3.56 explains why the modified citation of three
roots matters. In the reduplicated aorists ajījasat, anīnaṭat and
acikrathat the shortened root does not qualify. The vowel belongs to
the radical, excluding any reduplication. Preverbs are the unsandhied
members of the governing verbal unit, e.g. pra + ni in praṇihanti.
The two curādi jas entries are kept distinct from divādi jas.
-/

def injury (f : Frame) : Bool :=
  f.sense == .harm &&
    (([Root.jasInjury,.jasStrike,.natCuradi,.krath].contains f.root &&
      f.radicalVowel == some 'ā') || f.root == .pis ||
      (f.root == .han && [["ni"],["pra"],["ni","pra"],["pra","ni"]].contains f.preverbs))

def injurySpec (q : Query Frame) :=
  let f := q.input
  Specific .object q ∧ f.sense = .harm ∧
    (((f.root = .jasInjury ∨ f.root = .jasStrike ∨ f.root = .natCuradi ∨ f.root = .krath) ∧
       f.radicalVowel = some 'ā') ∨ f.root = .pis ∨
     (f.root = .han ∧ (f.preverbs = ["ni"] ∨ f.preverbs = ["pra"] ∨
       f.preverbs = ["ni","pra"] ∨ f.preverbs = ["pra","ni"])))

-- coverage: 2.3.56 | exactInjury | Relational genitive of the object of the five injurious predicates, testing root length and the four han constructions.
-- reading: 2.3.56 | exactInjury | Nyāsa on the modified root citations, including the short-vowel exclusions in caṅ and both orders of ni and pra. | Analysed root and class, actual radical vowel, preverb sequence, injury sense and participant construal. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.56.htm
theorem exactInjury : RuleExact "2.3.56" (special .object injury) injurySpec := by
  constructor
  · intro q
    simp [special_iff, injury, injurySpec, or_assoc]
  · exact ⟨⟨{exampleVerb .han .harm with preverbs := ["pra","ni"]}, .sg, .gen, "ṅas"⟩,
      by decide⟩
  · exact ⟨⟨{exampleVerb .krath .harm with radicalVowel := some 'a'}, .sg, .gen, "ṅas"⟩,
      by decide⟩

/-- Wagering and trade denote the shared senses of staking or taking
through play and transacting at an agreed price. The lexical identity
vyavahṛ includes vi + ava. Bare hṛ has another identity. -/
def transaction (s : Sense) := [Sense.wagering, .trade].contains s

def dealing (f : Frame) :=
  [Root.vyavahr, .pan].contains f.root && transaction f.sense

def dealingSpec (q : Query Frame) :=
  Specific .object q ∧ (q.input.root = .vyavahr ∨ q.input.root = .pan) ∧
    (q.input.sense = .wagering ∨ q.input.sense = .trade)

-- coverage: 2.3.57 | exactDealing | Vyavahṛ and paṇ in their shared wagering or commercial senses license the specific relational object genitive.
-- reading: 2.3.57 | exactDealing | Kāśikā takes samartha as synonymous, excluding counting and praising. | Identity of the verbal lexeme, sense in context, prior role expression and construal. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactDealing : RuleExact "2.3.57" (special .object dealing) dealingSpec := by
  constructor
  · intro q
    simp [special_iff, dealing, dealingSpec, transaction]
  · exact ⟨⟨exampleVerb .vyavahr .trade, .sg, .gen, "ṅas"⟩, by decide⟩
  · exact ⟨⟨exampleVerb .pan .praise, .sg, .gen, "ṅas"⟩, by decide⟩

/-! ## Div

The Padamañjarī breaks the inheritance of śeṣa at 2.3.58. Here the
construction is an object of div as such. A mere relation to the event
is outside that construction. The basic genitive is stated first,
then the preverb option, then the rule for Brāhmaṇa. We distinguish the
last rule's own contribution on unprefixed div from the availability
of accusative by the option on prefixed div, as in Kāśikā 2.3.60.
The local option precedes any fixed reading of individual Vedic texts.
-/

def divObject (f : Frame) :=
  pending f.argument && f.argument.target.role == .object &&
    !f.relational && f.root == .div && transaction f.sense

def DivObject (f : Frame) :=
  Unexpressed f.argument ∧ f.argument.target.role = .object ∧
  f.relational = false ∧ f.root = .div ∧ (f.sense = .wagering ∨ f.sense = .trade)

private theorem div_iff (f : Frame) : divObject f = true ↔ DivObject f := by
  simp [divObject, DivObject, exactScope.iff_spec, transaction, and_assoc]

def stake (q : Query Frame) := issue q (divObject q.input) [.gen]

def stakeSpec (q : Query Frame) := DivObject q.input ∧ Reads q .gen

private def gaming : Frame := {exampleVerb .div .wagering with relational := false}

-- coverage: 2.3.58 | exactStake | Div in the shared transactional senses assigns the object genitive before the two following qualifications.
-- reading: 2.3.58 | exactStake | Padamañjarī breaks śeṣa inheritance here. The object itself is construed as a kāraka. | Root, current verbal sense, object analysis and prior expression. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactStake : RuleExact "2.3.58" stake stakeSpec := by
  constructor
  · intro q
    rw [stake, single, div_iff, stakeSpec]
  · exact ⟨⟨gaming, .sg, .gen, "ṅas"⟩, by decide⟩
  · exact ⟨⟨{gaming with sense := .praise}, .sg, .gen, "ṅas"⟩, by decide⟩

def prefixed (q : Query Frame) :=
  issue q (divObject q.input && !q.input.preverbs.isEmpty) [.gen, .acc]

def prefixedSpec (q : Query Frame) :=
  DivObject q.input ∧ (∃ p, p ∈ q.input.preverbs) ∧ (Reads q .gen ∨ Reads q .acc)

-- coverage: 2.3.59 | exactPrefixed | Any preverb on transactional div opens the object accusative alongside genitive.
-- reading: 2.3.59 | exactPrefixed | Kāśikā on the option carrying forward the sense restriction of 2.3.58 before Vedic distribution. | Object and predicate analysis with the full sequence of attached upasargas. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactPrefixed : RuleExact "2.3.59" prefixed prefixedSpec := by
  constructor
  · intro q
    cases h : q.input.preverbs <;>
      simp [prefixed, prefixedSpec, pair, div_iff, h]
  · exact ⟨⟨{gaming with preverbs := ["prati"]}, .sg, .acc, "am"⟩, by decide⟩
  · exact ⟨⟨gaming, .sg, .acc, "am"⟩, by decide⟩

def brahmana (q : Query Frame) :=
  issue q (divObject q.input && q.input.preverbs.isEmpty && q.input.text == .brahmana) [.acc]

def brahmanaSpec (q : Query Frame) :=
  DivObject q.input ∧ q.input.preverbs = [] ∧ q.input.text = .brahmana ∧ Reads q .acc

-- coverage: 2.3.60 | exactBrahmana | Unprefixed transactional div in Brāhmaṇa takes the object accusative in place of genitive.
-- reading: 2.3.60 | exactBrahmana | Kāśikā assigns this provision to the unprefixed verb, explaining the prefixed accusative by the preceding option. | Predicate, kāraka and preverb analysis, Vedic text type distinguishing Brāhmaṇa from mantra. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactBrahmana : RuleExact "2.3.60" brahmana brahmanaSpec := by
  constructor
  · intro q
    simp [brahmana, brahmanaSpec, single, div_iff, and_assoc]
  · exact ⟨⟨{gaming with text := .brahmana}, .sg, .acc, "am"⟩, by decide⟩
  · exact ⟨⟨{gaming with text := .mantra}, .sg, .acc, "am"⟩, by decide⟩

/-! ## Counting performances

An overt expression bearing a repetition-count affix must be connected
to this event. The lexical class is semantic, including kṛtvasuc, suc
and any other exponent of the same sense. A count recoverable only
from context is different from an overt expression.
-/

inductive CountSource where
  | implicit | bound (repeatedAction : Bool) | other
  deriving DecidableEq

structure Frequency where
  event : Frame
  temporal : Bool
  modifiers : List (CountSource × Nat)

def frequency (q : Query Frequency) :=
  let x := q.input
  let f := x.event
  issue q (pending f.argument && f.argument.target.role == .locus &&
    f.relational && !f.incorporated && x.temporal &&
    linked ⟨f.argument.target.predicate, x.modifiers⟩ (· == .bound true)) [.gen]

def frequencySpec (q : Query Frequency) :=
  let x := q.input
  let f := x.event
  Unexpressed f.argument ∧ f.argument.target.role = .locus ∧
    f.relational = true ∧ f.incorporated = false ∧ x.temporal = true ∧
    (.bound true, f.argument.target.predicate) ∈ x.modifiers ∧ Reads q .gen

-- coverage: 2.3.64 | exactFrequency | An explicitly counted repetition licenses a specific genitive of the related time locus.
-- reading: 2.3.64 | exactFrequency | Kāśikā and Bālamanoramā restore śeṣa here and drop the Vedic restriction. The repetition affix must actually be used. | Event links of frequency expressions, their affix meanings and overt use, temporal identity and construal of the role. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.64.htm
theorem exactFrequency : RuleExact "2.3.64" frequency frequencySpec := by
  constructor
  · intro q
    simp [frequency, frequencySpec, linked, single, List.mem_map, exactScope.iff_spec, and_assoc]
  · exact ⟨⟨⟨exampleVerb .other .other .locus,true,[(.bound true,1)]⟩,
      .sg, .gen, "ṅas"⟩, by decide⟩
  · exact ⟨⟨⟨exampleVerb .other .other .locus,true,[(.implicit,1),(.bound true,3)]⟩,
      .sg, .gen, "ṅas"⟩, by decide⟩

/-! ## Kṛt and competition between participants

The governing head is indexed by the argument's predicate. The frame
also records the other dependents of the sentence. A single expression
inventory is used for every slot. A kṛt affix may itself have expressed
one of the roles. The data describe the effective governing derivative,
so a taddhita over a kṛdanta does not count as kṛt by ancestry.

We distinguish the output of 2.3.65 itself, the genitives surviving
2.3.66 on that path, and two independent restorations through the
niṣṭhā ban. We take the sūtra of 2.3.66 without supplementary proposals
for feminine affixes. The restriction is on 2.3.65 alone. In particular
both agent and object can receive genitives under 2.3.68.
-/

inductive Suffix where
  | kta | aka | inAffix | other
  deriving DecidableEq

inductive Domain where
  | present | future | debt | necessity | other
  deriving DecidableEq

structure Krt where
  suffix : Suffix
  source : Domain
  denotesLocus : Bool
  deriving DecidableEq

structure Dependents where
  governing : Option Krt
  argument : Argument
  others : List Slot

def available (d : Dependents) :=
  d.governing.isSome && pending d.argument &&
    [Role.agent, .object].contains d.argument.target.role

def Participant (d : Dependents) : Prop :=
  Unexpressed d.argument ∧
    (d.argument.target.role = .agent ∨ d.argument.target.role = .object)

def Available (d : Dependents) : Prop :=
  (∃ k, d.governing = some k) ∧ Participant d

private theorem available_iff (d : Dependents) : available d = true ↔ Available d := by
  simp [available, Available, Participant, exactScope.iff_spec, Option.isSome_iff_exists, and_assoc]

def krt (q : Query Dependents) := issue q (available q.input) [.gen]

def krtSpec (q : Query Dependents) := Available q.input ∧ Reads q .gen

private def noun (r : Role) (k : Krt := ⟨.other,.other,false⟩) : Dependents :=
  ⟨some k,arg r,[]⟩

-- coverage: 2.3.65 | exactKrt | An unexpressed agent or object dependent on kṛt receives the initial genitive.
-- reading: 2.3.65 | exactKrt | Kāśikā ends śeṣa here. This is the prescription before restrictions, including both objects of a ditransitive on the first reading at 2.3.68. | Effective derivational head and identified kāraka occurrences with their prior means of expression. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactKrt : RuleExact "2.3.65" krt krtSpec := by
  constructor
  · intro q
    rw [krt, single, available_iff, krtSpec]
  · exact ⟨⟨noun .agent, .sg, .gen, "ṅas"⟩, by decide⟩
  · exact ⟨⟨{noun .object with governing := none}, .sg, .gen, "ṅas"⟩, by decide⟩

def competing (d : Dependents) :=
  (d.others.filter fun s => s.role == .object && pending ⟨s,d.argument.marks⟩).map
    Slot.predicate

def priority (q : Query Dependents) :=
  let d := q.input
  krt q && !(d.argument.target.role == .agent &&
    (competing d).contains d.argument.target.predicate)

def prioritySpec (q : Query Dependents) :=
  let d := q.input
  krtSpec q ∧
    ((∃ s ∈ d.others, s.role = .object ∧ Unexpressed ⟨s,d.argument.marks⟩ ∧
      s.predicate = d.argument.target.predicate) → d.argument.target.role = .object)

private theorem competing_iff (d : Dependents) :
    d.argument.target.predicate ∈ competing d ↔
      ∃ s ∈ d.others, s.role = .object ∧ Unexpressed ⟨s,d.argument.marks⟩ ∧
        s.predicate = d.argument.target.predicate := by
  simp [competing, List.mem_map, exactScope.iff_spec, and_assoc]

-- coverage: 2.3.66 | exactPriority | Resolve the initial kṛt genitives in favour of the object when both roles qualify under the same head.
-- reading: 2.3.66 | exactPriority | Kāśikā's bahuvrīhi reading restricts 2.3.65 alone. Genitives under distinct derivatives do not compete. | All co-occurring dependents, predicate identities, expression records and the selected head. | https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
theorem exactPriority : RuleExact "2.3.66" priority prioritySpec := by
  constructor
  · intro q
    simp only [priority, prioritySpec, Bool.and_eq_true, Bool.not_eq_true',
      exactKrt.iff_spec, ← competing_iff]
    apply and_congr_right
    intro h
    rcases h.1.2.2 with a | a <;> simp [a]
  · exact ⟨⟨{noun .agent with others := [⟨3,4,.object⟩]}, .sg, .gen, "ṅas"⟩, by decide⟩
  · exact ⟨⟨{noun .agent with others := [⟨1,4,.object⟩]}, .sg, .gen, "ṅas"⟩, by decide⟩

/-! The source field describes the operative prescription, independently
of the time inferred from the rest of the utterance. A past participle
read in a present situation therefore need not have a present source.
For the other restoration it is the meaning of this kta, rather than
merely the possibilities of its root, that determines the result.
-/

def dependent (test : Krt → Bool) (q : Query Dependents) :=
  krt q && q.input.governing.any test

def Given (q : Query Dependents) (p : Krt → Prop) :=
  (∃ k, q.input.governing = some k ∧ p k) ∧ Participant q.input ∧ Reads q .gen

private theorem dependent_iff (test : Krt → Bool) (q : Query Dependents) :
    dependent test q = true ↔ Given q (fun k => test k = true) := by
  cases h : q.input.governing <;>
    simp [dependent, exactKrt.iff_spec, Given, krtSpec, Available, h, and_comm]

def present (k : Krt) := k.suffix == .kta && k.source == .present

def presentSpec (q : Query Dependents) :=
  Given q (fun k => k.suffix = .kta ∧ k.source = .present)

-- coverage: 2.3.67 | exactPresent | Kta prescribed in the present restores the participant genitive despite the niṣṭhā ban.
-- reading: 2.3.67 | exactPresent | Nyāsa's lexical-time analysis, distinguishing present kta from a present inference about past kta and excluding a role already expressed. | Source prescription of the current derivative and its analysed unexpressed participants. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.67.htm
theorem exactPresent : RuleExact "2.3.67" (dependent present) presentSpec := by
  constructor
  · intro q
    simp [dependent_iff, presentSpec, Given, present]
  · exact ⟨⟨noun .agent ⟨.kta,.present,false⟩, .pl, .gen, "ām"⟩, by decide⟩
  · exact ⟨⟨noun .agent ⟨.kta,.other,false⟩, .pl, .gen, "ām"⟩, by decide⟩

def place (k : Krt) := k.suffix == .kta && k.denotesLocus

def placeSpec (q : Query Dependents) :=
  Given q (fun k => k.suffix = .kta ∧ k.denotesLocus = true)

-- coverage: 2.3.68 | exactPlace | Locus-denoting kta restores genitive independently for every unexpressed agent and object.
-- reading: 2.3.68 | exactPlace | Nyāsa requires actual locus meaning and expressly permits both roles together despite 2.3.66. | Current derivative, its denotation and all prior role expressions. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.68.htm
theorem exactPlace : RuleExact "2.3.68" (dependent place) placeSpec := by
  constructor
  · intro q
    simp [dependent_iff, placeSpec, Given, place]
  · exact ⟨⟨noun .agent ⟨.kta,.other,true⟩, .pl, .gen, "ām"⟩, by decide⟩
  · exact ⟨⟨noun .object ⟨.kta,.other,false⟩, .sg, .gen, "ṅas"⟩, by decide⟩

/-- The example of a place of eating has both dependents. The initial
priority path alone would lose the agent. -/
theorem bothWithPlace :
    let a := Query.mk {noun .agent ⟨.kta,.other,true⟩ with others := [⟨1,3,.object⟩]}
      .pl .gen "ām"
    let o := Query.mk (Dependents.mk a.input.governing ⟨⟨1,3,.object⟩,[]⟩ [⟨1,2,.agent⟩])
      .sg .gen "ṅas"
    priority a = false ∧ dependent place a = true ∧ dependent place o = true := by decide

/-- The prohibition operates on proposed genitives of 2.3.65. It
removes precisely those labelled proposals, leaving the other cases
to the rules that prescribe them. Aka and in are the technical affix
classes, including in from both the future and debt prescriptions. -/
def bars (k : Krt) :=
  match k.source with
  | .future => [Suffix.aka, .inAffix].contains k.suffix
  | .debt => k.suffix == Suffix.inAffix
  | _ => false

def afterBan (q : Query Dependents) :=
  (choices (available q.input) [.gen] q.number).filter fun _ => !q.input.governing.any bars

def cancelled (q : Query Dependents) :=
  krt q && !(afterBan q).contains (q.row, q.affix)

def banSpec (q : Query Dependents) :=
  Given q (fun k =>
    (k.suffix = .aka ∧ k.source = .future) ∨
    (k.suffix = .inAffix ∧ (k.source = .future ∨ k.source = .debt)))

private theorem cancelled_iff (q : Query Dependents) :
    cancelled q = true ↔ dependent bars q = true := by
  cases h : q.input.governing.any bars <;>
    simp [cancelled, afterBan, dependent, krt, issue, h]

-- coverage: 2.3.70 | exactBan | Remove the proposed kṛt genitive for aka prescribed under futurity and in prescribed for futurity or debt.
-- reading: 2.3.70 | exactBan | Kāśikā and Nyāsa distinguish the future prescription from mere future reference and debt from necessity. | Affix class and prescriptive source of the head, role, prior expressions and proposed case cell. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.70.htm
theorem exactBan : RuleExact "2.3.70" cancelled banSpec := by
  constructor
  · intro q
    rw [cancelled_iff, dependent_iff, banSpec]
    cases h : q.input.governing with
    | none => simp [Given,h]
    | some k => cases s : k.source <;> simp [Given,h,bars,s]
  · exact ⟨⟨noun .object ⟨.inAffix,.debt,false⟩, .sg, .gen, "ṅas"⟩, by decide⟩
  · exact ⟨⟨noun .object ⟨.inAffix,.necessity,false⟩, .sg, .gen, "ṅas"⟩, by decide⟩

end Panini.Certified.Genitives
