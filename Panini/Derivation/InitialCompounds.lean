import Panini.Grammar.Compound
import Panini.Grammar.VowelJunction
import Panini.Batch.B007
import Panini.Batch.B022
import Panini.Batch.B028
import Panini.Batch.B024

/-!
# Productive and lexical avyayībhāvas in 2.1.10–20

A closed vocabulary instantiates the B019 tests. We check a candidate
nominal row, direct dependency, sense and lexical analysis, retaining
the alternatives separately. The models start from analysed inputs.
In the game, a bit is a change from a prior uniform win. In the landmark
sample we select the accusative construction. In the group sample we
take an underlying first-case pair. We test the partner's case, leaving
the number column to the supplied reading except in the game and
numeral groups. Dvi takes dual and sapta plural. In the game
we also check singular for akṣa, śalākā and eka, dual for dvi, plural
for tri and catur. The game restriction follows the Nyāsa on 2.1.10.

The joined path distinguishes two internal sup losses from the fate
of one external candidate. We show citation spellings for a nominative
singular probe. This tests the affix operation without assigning a
nominative syntactic role to an adverb. The free alternative retains
the two lexical tokens for paraphrase, without ordering or inflecting a
sentence. Only the genitive tatpuruṣa alternative gets a separate neuter
singular spelling. No accent, external sandhi, competing semantic readings,
additional lexical choices or general river-name analysis. The two
river stems here are regularized as gaṅgā and yamunā throughout.
The pāṭaliputra boundary sample permits either stipulated meaning of
āṅ. The cited rain example illustrates the exclusive one.

Numbering is B019's. Sanskrit Documents combines the two parts of
2.1.11–12 on one page. The succeeding page numbers there are lower by one.
* Kāśikā on the five-stick game through the two anu constructions
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.10.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.11.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.12.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.13.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.14.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.15.htm
* Whole expressions, the three site readings and river aggregates
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.16.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.17.htm
  https://sanskritvidya.com/hi/panini/2/1/19
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.19.htm
* External affix alternatives, including the river and numeral conditions
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.83.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.84.htm
-/
namespace Panini.Derivation.InitialCompounds

open Panini.Batch Panini.Grammar

inductive Stick where
  | aksa | salaka | one | two | three | four
  deriving DecidableEq, Repr

def Stick.term : Stick → B019.GamingTerm
  | .aksa => .aksa | .salaka => .salaka
  | .one => .numeral 1 | .two => .numeral 2
  | .three => .numeral 3 | .four => .numeral 4

def Stick.text : Stick → String
  | .aksa => "akṣa" | .salaka => "śalākā" | .one => "eka"
  | .two => "dvi" | .three => "tri" | .four => "catur"

inductive Exclusion where
  | apa | pari
  deriving DecidableEq, Repr

inductive Face where
  | abhi | prati
  deriving DecidableEq, Repr

inductive River where
  | ganga | yamuna
  deriving DecidableEq, Repr

def River.body : River → String
  | .ganga => "gaṅg" | .yamuna => "yamun"

def River.numeral : River → String
  | .ganga => "sapta" | .yamuna => "dvi"

def River.countForm : River → B018.Vacana
  | .ganga => .bahu | .yamuna => .dvi

def siteBase : B019.Site → String
  | .bank => "pāra" | .middle => "madhya"

def siteE : B019.Site → String
  | .bank => "pāre" | .middle => "madhye"

inductive Route where
  | play (w : Stick)
  | exclude (p : Exclusion)
  | limit (edge : B019.Boundary)
  | face (p : Face)
  | near
  | along (r : River)
  | site (s : B019.Site)
  | teachers
  | rivers (r : River)
  deriving DecidableEq, Repr

/-- These tests are independent of the vocabulary and the ending tags.
For the numeral examples the caller must mean succession or collective
grouping, not merely a cardinal description. -/
structure Reading where
  cast : List Bool := []
  landmark : Bool := true
  numeral : Bool := true
  group : B019.Sense := .description
  deriving DecidableEq, Repr

structure Terms where
  rule : Nat
  first : String
  body : String
  last : B007.Vowel
  deriving DecidableEq, Repr

def Route.terms : Route → Terms
  | .play w => ⟨10, w.text, "par", .i⟩
  | .exclude .apa => ⟨12, "apa", "van", .a⟩
  | .exclude .pari => ⟨12, "pari", "van", .a⟩
  | .limit _ => ⟨13, "ā", "pāṭaliputr", .a⟩
  | .face .abhi => ⟨14, "abhi", "agn", .i⟩
  | .face .prati => ⟨14, "prati", "agn", .i⟩
  | .near => ⟨15, "anu", "van", .a⟩
  | .along r => ⟨16, "anu", r.body, .longA⟩
  | .site s => ⟨18, siteBase s, "gaṅg", .longA⟩
  | .teachers => ⟨19, "dvi", "mun", .i⟩
  | .rivers r => ⟨20, r.numeral, r.body, .longA⟩

def Terms.second (m : Terms) : String := m.body ++ m.last.text

def Stick.number : Stick → B018.Vacana
  | .aksa | .salaka | .one => .eka
  | .two => .dvi
  | .three | .four => .bahu

def tag (i : B018.Sup) : B019.CaseTag :=
  match Compound.caseOf (B018.caseAt i) with
  | .acc => .acc | .ins => .instr | .abl => .abl | .gen => .gen | _ => .other

def oriented (p : B017.Particle) (particle : B019.Particle)
    (relation : B019.Relation) (m : Bool) (i : B018.Sup) : List B019.Form :=
  if tag i = .acc ∧ .kp (some .accusative) ∈ B017.analyses p (.reference .landmark) none
    then B019.oriented particle relation m else []

def ablative (p : B024.Particle) (s : B024.Sense) (part : B019.Particle)
    (limit : B019.Boundary) (i : B018.Sup) : List B019.Form :=
  if .abl ∈ B024.govern (.particle p s) 0 0 then B019.ablation part (tag i) limit else []

/-- The two arguments to govern denote the same, already-linked
dependent. Actual token relatedness is checked separately below. -/
def options (r : Route) (a : Reading) (i : B018.Sup) : List B019.Form :=
  match r with
  | .play w => if B018.numberAt i.val = w.number then B019.game w.term (tag i) .pari a.cast else []
  | .exclude .apa => ablative .apa .exclusion .apa .neither i
  | .exclude .pari => ablative .pari .exclusion .pari .neither i
  | .limit b => ablative .ang .limit .ang b i
  | .face .abhi => oriented .abhi .abhi .facing a.landmark i
  | .face .prati => oriented .prati .prati .facing a.landmark i
  | .near => oriented .anu .anu .near a.landmark i
  | .along _ => oriented .anu .anu .along a.landmark i
  | .site s => (B019.siteForms s "गङ्गा" (tag i)).map Prod.fst
  | .teachers =>
    if B018.caseAt i = 0 ∧ B018.numberAt i.val = .dvi then
      B019.grouping a.numeral .teacher a.group else []
  | .rivers q =>
    if B018.caseAt i = 0 ∧ B018.numberAt i.val = q.countForm ∧ a.group = .aggregate then
      B019.grouping a.numeral .river a.group else []

def ordinary : List B019.Form := [.joined .avyayibhava, .phrase]

-- coverage: 2.1.10 | play_iff | Only the instrumental admits the selected term naming the nonuniform deviation from the previous win, with no optional phrase.
-- connects: Panini.Batch.B019 | Panini.Grammar.Compound | play_iff | Read the actual case of the first member before applying the five-stick calculation.
theorem play_iff (w : Stick) (a : Reading) (i : B018.Sup) :
    options (.play w) a i =
      if B018.numberAt i.val = w.number ∧ tag i = .instr ∧ a.cast.length = 5 ∧ 0 < (a.cast.count true) ∧
          a.cast.count true < 5 ∧ w.term.count = a.cast.count true
      then [.joined .avyayibhava] else [] := by
  by_cases h : B018.numberAt i.val = w.number <;> simp [options, B019.game, h]

-- coverage: 2.1.12 | exclusion | The exclusion readings of apa and pari require a fifth-case partner and retain the phrase.
-- coverage: 2.1.13 | exclusion | The same fifth-case partner with āṅ admits inclusive and exclusive limits only.
-- connects: Panini.Batch.B024 | Panini.Batch.B019 | exclusion | The independently predicted ablative is checked against the member's sup before the optional proposal.
theorem exclusion (p : Exclusion) (b : B019.Boundary) (a : Reading) (i : B018.Sup) :
    options (.exclude p) a i = (if tag i = .abl then ordinary else []) ∧
    options (.limit b) a i = (if tag i = .abl ∧ b ≠ .neither then ordinary else []) := by
  cases p <;> cases b <;> simp only [options, ablative, B019.ablation] <;>
    cases tag i <;> decide

-- coverage: 2.1.14 | landmark | Only the landmark reading of the two selected facing particles enters this accusative construction.
-- coverage: 2.1.15 | landmark | The optional near-forest analysis requires landmark status.
-- coverage: 2.1.16 | landmark | The length reading with anu uses a landmark river and is licensed separately from proximity.
-- connects: Panini.Batch.B017 | Panini.Batch.B019 | landmark | The same accusative prediction supports three different semantic routes with separate lexical pairs.
theorem landmark (p : Face) (r : River) (a : Reading) (i : B018.Sup) :
    let result := if tag i = .acc ∧ a.landmark = true then ordinary else []
    options (.face p) a i = result ∧ options .near a i = result ∧
      options (.along r) a i = result := by
  cases p <;> simp only [options, oriented] <;> cases tag i <;> cases a.landmark <;> decide

-- coverage: 2.1.19 | numeral | The sampled pair of teachers must stand in instructional succession under the numeral reading.
-- coverage: 2.1.20 | numeral | The two sampled numeral and river pairs require the aggregate sense, excluding mere descriptions.
theorem numeral (r : River) (a : Reading) (i : B018.Sup) :
    options .teachers a i =
      (if B018.caseAt i = 0 ∧ B018.numberAt i.val = .dvi ∧
          a.numeral = true ∧ a.group = .succession then ordinary else []) ∧
    options (.rivers r) a i =
      (if B018.caseAt i = 0 ∧ B018.numberAt i.val = r.countForm ∧
          a.numeral = true ∧ a.group = .aggregate then ordinary else []) := by
  by_cases h : B018.caseAt i = 0 <;> simp only [options, h] <;>
    cases a.group <;> cases a.numeral <;> simp [B019.grouping, B019.options, ordinary]


/-- The other position has a formal first-case sup. In the numeral
examples we copy the number of the partner. -/
def members (r : Route) (l j : Nat) (i : B018.Sup) : B018.Compound :=
  let k := B018.selectSup 0 (if r.terms.rule = 19 ∨ r.terms.rule = 20 then
      B018.numberAt i.val else .eka)
  ⟨⟨l, r.terms.first, .sup (if r.terms.rule = 10 then i else k)⟩,
   ⟨j, r.terms.second, .sup (if r.terms.rule = 10 then k else i)⟩,
   r.terms.rule, .avyayibhava⟩

def Link (g : B018.Dependencies) (l j : Nat) : Prop :=
  l ≠ j ∧ ((l,j) ∈ g ∨ (j,l) ∈ g)

instance (g : B018.Dependencies) (l j : Nat) : Decidable (Link g l j) := by
  unfold Link
  infer_instance

/-- Screen a possible binary proposal. The labels here only apply to
the adverbial branch. We use the same dependency gate for its alternatives. -/
def proposal (g : B018.Dependencies) (l j : Nat) (r : Route) (i : B018.Sup) :=
  let c := members r l j i
  B018.underHeadings g c.first c.second c.rule

-- coverage: 2.1.1 | screens | Both directions of a direct edge suffice, but coincident tokens always fail.
-- coverage: 2.1.5 | screens | All the sampled productive proposals receive the avyayībhāva heading, before their specific restrictions.
theorem screens (g : B018.Dependencies) (l j : Nat) (r : Route) (i : B018.Sup) :
    proposal g l j r i = if Link g l j then some (members r l j i) else none := by
  have bounds : 10 ≤ r.terms.rule ∧ r.terms.rule ≤ 20 := by
    unfold Route.terms
    split <;> simp
  have h₁ : 3 < r.terms.rule ∧ r.terms.rule ≤ 72 := by omega
  have h₂ : 5 < r.terms.rule ∧ r.terms.rule < 22 := by omega
  simp [proposal, members, B018.underHeadings, B018.nominalRowSup, h₁, h₂,
    B018.linked, Link]

-- coverage: 2.4.71 | strip | The internal sup positions disappear on the proposed adverbial branch regardless of the partner's original row.
-- connects: Panini.Batch.B018 | Panini.Grammar.Compound | strip | The two different partner positions in 2.1.10 and 2.1.12–20 both preserve lexical order under internal luk.
theorem strip (l j : Nat) (r : Route) (i : B018.Sup) :
    Compound.prepare (members r l j i) = some [r.terms.first, r.terms.second] := by
  apply (Compound.prepare_iff _ _).mpr
  exact ⟨rfl, ⟨_,rfl⟩, ⟨_,rfl⟩, rfl⟩

/-- The special e is restricted to the avyayībhāva branch, as in
Kāśikā 2.1.18. We supply catuṣ- before pari as a lexical boundary
allomorph. The two facing constructions perform the internal i+a
junction on the residual member strings, leaving final i for later. -/
def joinedBody (r : Route) (left : String) : List String :=
  match r with
  | .site s => [siteE s ++ r.terms.body]
  | .play .four => ["catuṣ" ++ r.terms.body]
  | .face _ =>
    (VowelJunction.primary .internal .i .a).map fun z =>
      z.surface (String.mk left.toList.dropLast) (String.mk r.terms.body.toList.tail)
  | _ => [left ++ r.terms.body]

def asGender : B028.Gender → B007.Gender
  | .masc => .masculine | .fem => .feminine | .neuter => .neuter

def stems (r : Route) (left : String) (head : B028.Head) : List String :=
  (joinedBody r left).flatMap fun body =>
    (B028.genders .avyayibhava head).map fun g =>
      B007.realize (.compound .simple .simple) (asGender g) false .none ""
        (.bare body r.terms.last)

-- coverage: 2.4.18 | stems_eq | Avyayībhāva gender overrides lexical head gender in every route.
-- coverage: 1.2.47 | stems_eq | A bare oral vowel final is shortened under neuter stem status, in particular ā of the river names.
-- connects: Panini.Batch.B028 | Panini.Batch.B007 | stems_eq | Neuter agreement feeds shortening even with arbitrary lexical head gender.
theorem stems_eq (r : Route) (left : String) (head : B028.Head) :
    stems r left head = (joinedBody r left).map (· ++ r.terms.last.short.text) := by
  unfold stems
  induction joinedBody r left with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons]
    rw [ih]
    simp [B028.genders, asGender, B007.realize, B007.resolveFinal,
      B007.isStem, B007.FinalMember.body, B007.FinalMember.vowel]


/-- Both B128 gender tags give the same short a + am junction. We use
this gender-independent contact and supply am for a neuter nominative
in the genitive compound. We do not reinterpret either tag as neuter. -/
def addAm (stem : String) : String := String.mk (stem.toList.dropLast ++ ['a','m'])

-- coverage: 6.1.107 | contact | Ordinary short a before am in the sample agrees with retaining the stem vowel for both gender tags.
theorem contact (s : String) (g : B128.Gender) :
    (B128.nominal .a .short .am g .ordinary).map
      (fun suffix => String.mk (s.toList.dropLast ++ suffix)) = [addAm s] := by
  cases g <;> rfl

inductive Output where
  | adverb (stem : String) (outside : B031.Action) (word : String)
  | dependent (stem word : String)
  | free (left right : String)
  | fixed (word : String)
  deriving DecidableEq, Repr

/-- In this probe the specific semantic subtype of the adverb is
immaterial, unlike in the locative. -/
def cite (s : String) (k : B031.CompoundKind) : List Output :=
  (B031.external (.avyayibhava s k) (.sup .nom .sg)).filterMap fun a =>
    match a with
    | .luk => some (.adverb s a s)
    | .replaceAm => some (.adverb s a (addAm s))
    | _ => none

-- coverage: 2.4.82 | cite_eq | Non-a-final adverbial compounds lose the separate external nominative probe.
-- coverage: 2.4.83 | cite_eq | A final short a selects am instead of external loss for this probe.
theorem cite_eq (s : String) (k : B031.CompoundKind) :
    cite s k = if s.toList.getLast? = some 'a' then [.adverb s .replaceAm (addAm s)]
               else [.adverb s .luk s] := by
  simp only [cite, B031.external]
  split <;> rfl

/-- Take the lexical head's gender where it is meaningful. The value
for pari is a dummy since the adverbial formation overrides it. -/
def Route.head : Route → B028.Head
  | .along _ | .site _ | .rivers _ => .other .fem
  | .face _ | .teachers => .other .masc
  | _ => .other .neuter

/-- The two simple genitive dependents are assumed to have distinct
referents. We retain the free alternative once, on the outer branch.
See B022.ordinary_genitive. -/
def genitive (dep head : String) : List Output :=
  (B022.readings (B022.basic dep 1) (B022.basic head 2) .possession).filterMap fun p =>
    p.map fun pair => .dependent (pair.1 ++ pair.2) (addAm (pair.1 ++ pair.2))

/-- A representative B031 kind suffices by cite_eq. Loss of the
internal endings is only performed by prepare on the adverbial path.
The genitive operation instead acts directly on the ordered bases. -/
def realize (c : B018.Compound) (r : Route) : B019.Form → List Output
  | .joined .avyayibhava =>
    (Compound.prepare c).toList.flatMap fun parts =>
      match parts with
      | [x,y] => if y = r.terms.second then
          (stems r x r.head).flatMap (cite · .proximity) else []
      | _ => []
  | .joined .tatpurusa => genitive c.second.stem c.first.stem
  | .phrase => [.free c.first.stem c.second.stem]
  | .joined .dvigu => []

def derive (g : B018.Dependencies) (l j : Nat) (r : Route) (a : Reading)
    (i : B018.Sup) : List Output :=
  (proposal g l j r i).toList.flatMap fun c => (options r a i).flatMap (realize c r)

def spell (r : Route) : B019.Form → List Output
  | .joined .avyayibhava => (stems r r.terms.first r.head).flatMap (cite · .proximity)
  | .joined .tatpurusa => genitive r.terms.second r.terms.first
  | .phrase => [.free r.terms.first r.terms.second]
  | .joined .dvigu => []

theorem prepared (r : Route) (l j : Nat) (i : B018.Sup) :
    realize (members r l j i) r = spell r := by
  funext f
  cases f with
  | phrase => rfl
  | joined k =>
    cases k with
    | avyayibhava => simp [realize, strip, spell]
    | _ => rfl

-- connects: Panini.Grammar.Compound | Panini.Batch.B019 | exact_result | Each licensed option is realized in order on the linked pair, with member sup loss confined to the joined route.
theorem exact_result (g : B018.Dependencies) (l j : Nat) (r : Route) (a : Reading)
    (i : B018.Sup) :
    derive g l j r a i =
      if Link g l j then (options r a i).flatMap (spell r) else [] := by
  unfold derive
  rw [screens]
  split <;> simp [prepared]

/-- Lexicalized time expressions are one-token inputs already in
their cited spelling. Do not send them through the binary process. -/
def lexical (xs : List String) : List Output :=
  (B019.timeExpression xs).filterMap fun f =>
    if f = .joined .avyayibhava then xs.head?.map Output.fixed else none

-- coverage: 2.1.17 | lexical_iff | Only a complete listed time expression passes, without division or an extra ending.
theorem lexical_iff (xs : List String) (o : Output) :
    o ∈ lexical xs ↔ ∃ s ∈ B019.timeWords, xs = [s] ∧ o = .fixed s := by
  match xs with
  | [] | _ :: _ :: _ => simp [lexical, B019.timeExpression]
  | [s] =>
    by_cases h : s ∈ B019.timeWords <;>
      simp [lexical, B019.timeExpression, h, and_left_comm, and_assoc]


def full : List B019.Form := [.joined .avyayibhava, .joined .tatpurusa, .phrase]

def offered (r : Route) : List B019.Form :=
  if r.terms.rule = 10 then [.joined .avyayibhava]
  else if r.terms.rule = 18 then full else ordinary

theorem site_options (s : B019.Site) (a : Reading) (i : B018.Sup) :
    options (.site s) a i = if tag i = .gen then full else [] := by
  simp only [options, B019.siteForms]
  split <;> rfl

theorem shape (r : Route) (a : Reading) (i : B018.Sup) :
    options r a i = [] ∨ options r a i = offered r := by
  cases r with
  | play w =>
    rw [play_iff]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  | exclude p =>
    rw [(exclusion p .neither a i).1]
    cases p <;> split <;> first | exact Or.inl rfl | exact Or.inr rfl
  | limit b =>
    rw [(exclusion .apa b a i).2]
    split <;> first | exact Or.inl rfl | exact Or.inr rfl
  | face p =>
    rw [(landmark p .ganga a i).1]
    cases p <;> split <;> first | exact Or.inl rfl | exact Or.inr rfl
  | near =>
    rw [(landmark .abhi .ganga a i).2.1]
    split <;> first | exact Or.inl rfl | exact Or.inr rfl
  | along q =>
    rw [(landmark .abhi q a i).2.2]
    split <;> first | exact Or.inl rfl | exact Or.inr rfl
  | site s =>
    rw [site_options]
    split <;> first | exact Or.inl rfl | exact Or.inr rfl
  | teachers =>
    rw [(numeral .ganga a i).1]
    split <;> first | exact Or.inl rfl | exact Or.inr rfl
  | rivers q =>
    rw [(numeral q a i).2]
    split <;> first | exact Or.inl rfl | exact Or.inr rfl

def asForm : Output → B019.Form
  | .adverb .. | .fixed .. => .joined .avyayibhava
  | .dependent .. => .joined .tatpurusa
  | .free .. => .phrase

/-- This includes all six gaming terms, both directional particles
and both replacements of the first member in 2.1.18. -/
theorem preserve_offered (r : Route) :
    ((offered r).flatMap (spell r)).map asForm = offered r := by
  cases r with
  | play w => cases w <;> decide
  | exclude p => cases p <;> decide
  | limit b => cases b <;> decide
  | face p => cases p <;> decide
  | near | teachers => decide
  | along q | rivers q => cases q <;> decide
  | site s => cases s <;> decide

-- connects: Panini.Batch.B019 | Panini.Batch.B031 | recover | External processing and spelling preserve all and only the licensed alternatives, in order, on every linked pair.
theorem recover (g : B018.Dependencies) (l j : Nat) (r : Route) (a : Reading)
    (i : B018.Sup) :
    (derive g l j r a i).map asForm = if Link g l j then options r a i else [] := by
  rw [exact_result]
  split
  · rcases shape r a i with h|h
    · rw [h]
      rfl
    · rw [h, preserve_offered]
  · rfl

-- coverage: 2.1.11 | phrase_exact | Every successful productive route after the optionality heading retains a phrase. Gaming has none and the whole time expressions are outside this binary domain.
theorem phrase_exact (g : B018.Dependencies) (l j : Nat) (r : Route) (a : Reading)
    (i : B018.Sup) :
    .phrase ∈ (derive g l j r a i).map asForm ↔
      Link g l j ∧ options r a i ≠ [] ∧ r.terms.rule ≠ 10 := by
  rw [recover]
  by_cases h : Link g l j
  · rcases shape r a i with he|he
    · simp [he]
    · by_cases h₁ : r.terms.rule = 10 <;> by_cases h₂ : r.terms.rule = 18 <;>
        simp [h, he, offered, h₁, h₂, ordinary, full]
  · simp [h]


/-! ## Exact outcomes at the special branches -/

/-- A partial transcription on just the five relevant lexical items.
Test ordered lists from B019 independently of the output spellings. -/
def roman : String → Option String
  | "पारे" => some "pāre"
  | "मध्ये" => some "madhye"
  | "पार" => some "pāra"
  | "मध्य" => some "madhya"
  | "गङ्गा" => some "gaṅgā"
  | _ => none

theorem site_orders (s : B019.Site) (c : B019.CaseTag) :
    (B019.siteForms s "गङ्गा" c).map (fun p => (p.1, p.2.mapM roman)) =
      if c = .gen then
        [(.joined .avyayibhava, some [siteE s, "gaṅgā"]),
         (.joined .tatpurusa, some ["gaṅgā", siteBase s]),
         (.phrase, some [siteBase s, "gaṅgā"])]
      else [] := by
  cases s <;> cases c <;> decide

def siteSpellings (s : B019.Site) : List Output :=
  [.adverb (siteE s ++ "gaṅga") .replaceAm (siteE s ++ "gaṅgam"),
   .dependent ("gaṅgā" ++ siteBase s) ("gaṅgā" ++ siteBase s ++ "m"),
   .free (siteBase s) "gaṅgā"]

-- coverage: 2.1.18 | sites | Only the genitive gives both orders of compounding, e confined to the adverb and the unchanged bases retained for paraphrase.
-- coverage: 2.2.8 | sites | Ordinary possessive analysis of the river and its distinct bank or middle gives the reversed compound.
-- connects: Panini.Batch.B019 | Panini.Batch.B022 | sites | The exceptional three-way choice uses the ordinary genitive-first operation on the dependent branch alone.
-- connects: Panini.Batch.B007 | Panini.Batch.B031 | sites | The river ends in short a only when final in the neuter adverbial compound and then triggers am.
theorem sites (g : B018.Dependencies) (l j : Nat) (s : B019.Site) (a : Reading)
    (i : B018.Sup) :
    derive g l j (.site s) a i =
      if Link g l j ∧ tag i = .gen then siteSpellings s else [] := by
  rw [exact_result, site_options]
  by_cases h : Link g l j <;> by_cases hi : tag i = .gen <;> simp only [h, hi,
      true_and, false_and, if_true, if_false] <;> cases s <;> decide

/-- The outside ablative is a useful contrast to the nominative
probe. The special e remains in the inside member, so its presence
does not entail that the outside ending was a locative. We stop at
the action on that ending, before any further ablative morphology. -/
theorem site_external (s : B019.Site) (n : B031.Num) :
    let r : Route := .site s
    let forms := stems r r.terms.first r.head
    forms.flatMap (fun z => B031.external (.avyayibhava z .river) (.sup .abl n)) =
      [.keep] ∧
    forms.flatMap (fun z => B031.external (.avyayibhava z .river) (.sup .nom n)) =
      [.replaceAm] ∧
    B031.external (.avyayibhava (siteE s ++ "gaṅgā") .river) (.sup .nom n) = [.luk] := by
  cases s <;> cases n <;> decide

def facing (p : Face) : List Output :=
  match p with
  | .abhi => [.adverb "abhyagni" .luk "abhyagni", .free "abhi" "agni"]
  | .prati => [.adverb "pratyagni" .luk "pratyagni", .free "prati" "agni"]

-- coverage: 6.1.77 | face_words | Internal i before a yields the glide in both selected adverbial compounds.
-- connects: Panini.Batch.B019 | Panini.Grammar.VowelJunction | face_words | The oriented landmark triggers two precise i+a contacts while the free analyses retain the source tokens.
theorem face_words (g : B018.Dependencies) (l j : Nat) (p : Face)
    (a : Reading) (i : B018.Sup) :
    derive g l j (.face p) a i =
      if Link g l j ∧ tag i = .acc ∧ a.landmark = true then facing p else [] := by
  rw [exact_result, (landmark p .ganga a i).1]
  by_cases h : Link g l j <;> by_cases hi : tag i = .acc ∧ a.landmark = true <;>
    simp only [h, hi, true_and, false_and, if_true, if_false] <;> cases p <;> decide

def sample (r : Route) (a : Reading) (row : Fin 7) (v : B018.Vacana := .eka) :=
  derive [(1,2)] 1 2 r a (B018.selectSup row v)

theorem pari_contrast :
    let one : Reading := { cast := [true,false,false,false,false] }
    let four : Reading := { cast := [true,true,false,true,true] }
    sample (.play .aksa) one 2 = [.adverb "akṣapari" .luk "akṣapari"] ∧
    sample (.play .aksa) one 2 .dvi = [] ∧
    sample (.play .salaka) one 2 .bahu = [] ∧
    sample (.play .four) four 2 .bahu = [.adverb "catuṣpari" .luk "catuṣpari"] ∧
    sample (.play .three) four 2 .bahu = [] ∧
    sample (.play .aksa) one 4 = [] ∧
    sample (.exclude .pari) one 2 = [] ∧
    sample (.exclude .pari) one 4 =
      [.adverb "parivana" .replaceAm "parivanam", .free "pari" "vana"] := by decide

theorem spatial :
    sample (.exclude .apa) {} 4 =
      [.adverb "apavana" .replaceAm "apavanam", .free "apa" "vana"] ∧
    sample (.limit .exclusive) {} 4 =
      [.adverb "āpāṭaliputra" .replaceAm "āpāṭaliputram", .free "ā" "pāṭaliputra"] ∧
    sample (.limit .neither) {} 4 = [] ∧
    sample .near {} 1 = [.adverb "anuvana" .replaceAm "anuvanam", .free "anu" "vana"] ∧
    sample (.along .ganga) {} 1 =
      [.adverb "anugaṅga" .replaceAm "anugaṅgam", .free "anu" "gaṅgā"] ∧
    sample (.along .yamuna) { landmark := false } 1 = [] ∧
    sample (.site .middle) {} 5 =
      [.adverb "madhyegaṅga" .replaceAm "madhyegaṅgam",
       .dependent "gaṅgāmadhya" "gaṅgāmadhyam", .free "madhya" "gaṅgā"] ∧
    sample (.site .middle) {} 1 = [] := by decide

theorem grouping_contrast :
    let succession : Reading := { group := .succession }
    let aggregate : Reading := { group := .aggregate }
    sample .teachers succession 0 .dvi =
      [.adverb "dvimuni" .luk "dvimuni", .free "dvi" "muni"] ∧
    sample .teachers aggregate 0 .dvi = [] ∧
    sample (.rivers .yamuna) succession 0 .dvi = [] ∧
    sample (.rivers .yamuna) aggregate 0 .dvi =
      [.adverb "dviyamuna" .replaceAm "dviyamunam", .free "dvi" "yamunā"] ∧
    sample (.rivers .ganga) aggregate 0 .bahu =
      [.adverb "saptagaṅga" .replaceAm "saptagaṅgam", .free "sapta" "gaṅgā"] ∧
    sample (.rivers .ganga) aggregate 0 .dvi = [] ∧
    sample (.rivers .ganga) { group := .external true } 0 .bahu = [] := by decide

theorem outside_domain :
    lexical ["खलेयवम्"] = [.fixed "खलेयवम्"] ∧ lexical ["खले", "यवम्"] = [] ∧
    derive [(1,1)] 1 1 (.site .bank) {} (B018.selectSup 5 .eka) = [] ∧
    derive [(1,2),(2,3)] 1 3 (.site .bank) {} (B018.selectSup 5 .eka) = [] ∧
    derive [(3,1)] 1 3 (.site .bank) {} (B018.selectSup 5 .eka) =
      [.adverb "pāregaṅga" .replaceAm "pāregaṅgam",
       .dependent "gaṅgāpāra" "gaṅgāpāram", .free "pāra" "gaṅgā"] := by decide

end Panini.Derivation.InitialCompounds
