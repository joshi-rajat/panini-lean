import Panini.RuleExact
import Panini.Batch.B018
import Panini.Batch.B019

/-!
# Word-level conditions and the compound headings

Numbering and scope follow the pinned text and the Puṣpā recension of
the Kāśikā: https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
The Sanskrit Documents pages count vibhāṣā and apaparibahir... together,
so their later page numbers in 2.1 are one lower. References below
identify the relevant lemma where numbering differs.

Each question concerns a single instruction. A heading assigns a label
or supplies an alternative to an independently described event. It
never licenses a compound simply because of a position in the text.
Conversely, a successful formation retains its two source occurrences,
with their nominal endings still present. Ordering exceptions, sup
elision, sandhi and exterior inflection operate separately.
-/
namespace Panini.Certified.CompoundScope

open Batch
open B018 (Word Sup)

private def accepts {α : Type} [DecidableEq α] (xs : List α) (x : α) :=
  xs.contains x

private theorem accepts_iff {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    accepts xs x = true ↔ x ∈ xs := by simp [accepts]

/-! ## Sāmarthya

The first analysis in the Kāśikā asks whether the proposed expression
can convey the interpretation of its vigraha. We take as input the
semantic analyses of the expression and an independently interpreted
paraphrase. An atom names a predicate, an occurrence of an event or
object, an argument role and its referent. Indices can also reference
embedded predications. Distinct event indices preserve multiplicity.
Order of listing and repeated reporting of one fact are immaterial.
The check concerns this restriction alone. For phoneme operations
(e.g. yaṇ at a sentence boundary) 2.1.1 imposes no restriction.
-/

structure Fact where
  predicateId : Nat
  occurrence : Nat
  role : Nat
  referent : Nat
  deriving DecidableEq, Repr

inductive Level where
  | word | sound | other
  deriving DecidableEq

structure MeaningTest where
  level : Level
  paraphrase : List Fact
  readings : List (List Fact)

def compatible (q : MeaningTest) :=
  q.level != .word || q.readings.any fun facts =>
    q.paraphrase.all facts.contains && facts.all q.paraphrase.contains

def preserves (q : MeaningTest) : Prop :=
  q.level = .word → ∃ r ∈ q.readings, ∀ f, f ∈ r ↔ f ∈ q.paraphrase

-- coverage: 2.1.1 | exactMeaning | A word-level prescription passes the sāmarthya condition exactly when a reading conveys the paraphrase, with phoneme operations unaffected.
-- reading: 2.1.1 | exactMeaning | Kāśikā's first interpretation as capacity to express the meaning of the vigraha | Operation level, labeled semantic facts of the independent paraphrase and the available interpretations | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactMeaning : RuleExact "2.1.1" compatible preserves := by
  let f : Fact := ⟨1,1,2,3⟩
  let g : Fact := ⟨2,2,3,4⟩
  refine ⟨?_, ⟨⟨.word,[f,g],[[g,f]]⟩,by decide +revert⟩,
    ⟨⟨.word,[f,g],[[f],[g]]⟩,by decide +revert⟩⟩
  intro q
  cases h : q.level <;>
    simp [compatible, preserves, h, List.any_eq_true, List.all_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨r,hr,toR,toP⟩
    exact ⟨r,hr,fun a => ⟨toP a,toR a⟩⟩
  · rintro ⟨r,hr,he⟩
    exact ⟨r,hr,(fun f => (he f).mpr),(fun f => (he f).mp)⟩

/-! ## A dependent before a vocative

The queried domain is a contiguous span of the utterance. The last
dependent immediately precedes the vocative. Any earlier dependents
claimed as part of this domain must qualify that same referent. The
Kāśikā's two supplements include such a nonadjacent co-referential
modifier and exclude indeclinables. The input assigns semantic unit,
referent and ground of application independently for each word.
The output adds just a single accent domain over original occurrences,
leaving the words visible to operations depending on their own identity
(vat). No sibilant or nasal assimilation follows from this grouping.
See Nyāsa at https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.2.htm .
-/

structure Term where
  word : Word
  unitId : Nat
  referent : Nat
  ground : Nat
  indeclinable : Bool := false
  deriving DecidableEq, Repr

def nominal (x : Term) := (B018.nominalRow x.word).isSome

def Subanta (x : Term) : Prop := ∃ i, x.word.ending = .sup i

private theorem nominal_iff (x : Term) : nominal x = true ↔ Subanta x :=
  B018.nominalRowExists _

def row (x : Term) (r : Fin 7) := B018.nominalRow x.word == some r

def HasCase (x : Term) (r : Fin 7) : Prop :=
  ∃ i, x.word.ending = .sup i ∧ 3 * r.val ≤ i.val ∧ i.val < 3 * r.val + 3

private theorem row_iff (x : Term) (r : Fin 7) : row x r = true ↔ HasCase x r := by
  rcases x with ⟨⟨n,s,a⟩,u,j,k,b⟩
  cases a with
  | sup i =>
    simp [row, HasCase, B018.nominalRowSup, B018.caseAt]
    rw [Fin.ext_iff]
    change i.val / 3 = r.val ↔ _
    omega
  | _ => simp [row, HasCase, B018.nominalRow, B018.classify]

inductive Effect where | accent | other
  deriving DecidableEq

structure Address where
  prior : List Term
  dependent : Term
  next : Term
  addressed : Bool
  operation : Effect
  /-- The proposed domain and the word whose accent rule governs it. -/
  proposed : List Word × Word

def inflecting (x : Term) := nominal x && !x.indeclinable

def extendAccent (q : Address) : Option (List Word × Word) :=
  if q.operation == .accent && q.addressed && row q.next 0 &&
      q.dependent.unitId == q.next.unitId && inflecting q.dependent &&
      q.prior.all (fun t => inflecting t && t.unitId == q.dependent.unitId &&
        t.referent == q.dependent.referent && t.ground != q.dependent.ground) then
    some ((q.prior ++ [q.dependent,q.next]).map Term.word, q.next.word)
  else none

def accentRun (q : Address) := extendAccent q == some q.proposed

def Governs (q : Address) : Prop :=
  q.operation = .accent ∧ q.addressed ∧ HasCase q.next 0 ∧
  q.dependent.unitId = q.next.unitId ∧ Subanta q.dependent ∧
  q.dependent.indeclinable = false ∧
  (∀ t ∈ q.prior, Subanta t ∧ t.indeclinable = false ∧
    t.unitId = q.dependent.unitId ∧ t.referent = q.dependent.referent ∧
    t.ground ≠ q.dependent.ground) ∧
  q.proposed = (q.prior.map Term.word ++ [q.dependent.word,q.next.word], q.next.word)

private def item (i : Nat) (s : String) (slot : Sup) : Term :=
  ⟨⟨i,s,.sup slot⟩,1,i,i,false⟩

private def king : Address :=
  let m := item 1 "madra" 17
  let k := item 2 "rājan" 0
  ⟨[],m,k,true,.accent,[m.word,k.word],k.word⟩

-- coverage: 2.1.2 | exactAddress | A dependent subanta joins a following vocative for accent only, including co-referential modifiers and excluding indeclinables.
-- reading: 2.1.2 | exactAddress | Kāśikā with both supplements on the shared accent domain and the continuing separate identities of its words | Contiguous distinct tokens in utterance order, semantic units, referents and grounds, underlying affixes, address and operation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactAddress : RuleExact "2.1.2" accentRun Governs := by
  refine ⟨?_,⟨king,by decide⟩,⟨{king with operation := .other},by decide⟩⟩
  intro q
  simp [accentRun, extendAccent, Governs, inflecting, nominal_iff, row_iff,
    List.all_eq_true, and_assoc, eq_comm (a := q.proposed)]


/-! ## Headings governing the construction

An origin is the place of a particular instruction in the two pādas.
The indices count from zero inside each pāda. A proposal below is an
independently interpreted construction event, with its members in the
order of the proposed rule application. Labeling a proposal neither
initiates a combination nor treats a mere order instruction or
prohibition as a new combination. The samāsa label is cumulative.
The more specific headings carry the ordinary semantic priority of
their first and last members respectively, subject to their individual
exceptions (e.g. secondary resemblance under 2.1.6 and the additional
dvigu designation). The optionality at 2.1.11 is the inherited default
before nityam, conventional names and any other local restrictions.
See also the scope through 2.2.29 indicated in the padaccheda at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.11.htm .
-/

inductive Position where
  | one (index : Fin 72)
  | two (index : Fin 38)
  | outside
  deriving DecidableEq, Repr

def rank : Position → Nat
  | .one i => i.val + 1
  | .two i => 72 + (i.val + 1)
  | .outside => 0

inductive Head where
  | samasa | avyayibhava | tatpurusa | other (name : String)
  deriving DecidableEq, Repr

inductive Event where
  | combine (members : List Word)
  | order | prohibit | other
  deriving DecidableEq, Repr

structure Attribution where
  source : Position
  event : Event
  prior : List Head
  result : List Word × List Head

/-- The common interpreter annotates the complete constituent, without
deleting a coexisting designation. The interval is open at both ends. -/
def annotate (lo hi : Nat) (h : Head) (q : Attribution) : Bool :=
  let k := rank q.source
  match q.event with
  | .combine ws =>
    decide (lo < k ∧ k < hi) && q.result == (ws,q.prior ++ [h])
  | _ => false

def Assigned (h : Head) (q : Attribution) : Prop :=
  q.event = .combine q.result.1 ∧
  q.result.2.reverse = h :: q.prior.reverse

private theorem assigned_iff (lo hi : Nat) (h : Head) (q : Attribution) :
    annotate lo hi h q = true ↔ (lo < rank q.source ∧ rank q.source < hi) ∧ Assigned h q := by
  rcases q with ⟨p,e,s,ws,ls⟩
  have hr : ls.reverse = h :: s.reverse ↔ ls = s ++ [h] := by
    constructor
    · intro he
      simpa using congrArg List.reverse he
    · rintro rfl
      simp
  cases e <;> simp [annotate, Assigned, hr, and_assoc, eq_comm (a := ws)]

def generalScope (q : Attribution) : Prop :=
  ((∃ i, q.source = .one i ∧ 4 ≤ i.val + 1) ∨
   (∃ i, q.source = .two i ∧ i.val + 1 < 38)) ∧ Assigned .samasa q

def avyayaScope (q : Attribution) : Prop :=
  (∃ i, q.source = .one i ∧ 6 ≤ i.val + 1 ∧ i.val + 1 ≤ 21) ∧ Assigned .avyayibhava q

def tatScope (q : Attribution) : Prop :=
  ((∃ i, q.source = .one i ∧ 23 ≤ i.val + 1) ∨
   (∃ i, q.source = .two i ∧ i.val + 1 ≤ 22)) ∧ Assigned .tatpurusa q

private def labelling (p : Position) (h : Head) : Attribution :=
  let ws := if h == .avyayibhava then [(item 1 "yathā" 0).word, (item 2 "vṛddha" 0).word]
    else [(item 1 "kaṣṭa" 3).word, (item 2 "śrita" 0).word]
  ⟨p,.combine ws,[],ws,[h]⟩

-- coverage: 2.1.3 | exactGeneral | Assign samāsa cumulatively to a proposed formation after the heading and before kaḍārāḥ in the next pāda.
-- reading: 2.1.3 | exactGeneral | Kāśikā on prāk allowing coexistence of labels, up to but excluding 2.2.38 | Origin and kind of the operation, full constituent list, prior designations and proposed annotated result | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactGeneral : RuleExact "2.1.3" (annotate 3 110 .samasa) generalScope := by
  let x := labelling (.one 23) .samasa
  refine ⟨?_, ⟨{x with prior := [.tatpurusa],result := (x.result.1,[.tatpurusa,.samasa])},
    by decide +revert⟩, ⟨labelling (.two 37) .samasa,by decide⟩⟩
  intro q
  rw [assigned_iff, generalScope]
  apply and_congr_left
  intro _
  cases hp : q.source <;> simp [rank] <;> omega

-- coverage: 2.1.5 | exactAvyaya | Annotate each following formation through 2.1.21 as an avyayībhāva while retaining any earlier designation.
-- reading: 2.1.5 | exactAvyaya | Kāśikā's specific heading superseded by tatpuruṣa at 2.1.22 | Proposed formation and occupied span of words, origin, existing labels and output | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactAvyaya : RuleExact "2.1.5" (annotate 5 22 .avyayibhava) avyayaScope := by
  refine ⟨?_, ⟨labelling (.one 6) .avyayibhava, by decide⟩,
    ⟨labelling (.one 23) .avyayibhava, by decide⟩⟩
  intro q
  rw [assigned_iff, avyayaScope]
  apply and_congr_left
  intro _
  cases hp : q.source <;> simp [rank] <;> omega

-- coverage: 2.1.22 | exactTat | Add the tatpuruṣa label through the last formation before śeṣo bahuvrīhiḥ in 2.2, preserving other labels.
-- reading: 2.1.22 | exactTat | Kāśikā explicitly sets the endpoint before 2.2.23 and includes the subsequent dvigu provision | Formation origin and event, members, coexisting designations and proposed annotation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactTat : RuleExact "2.1.22" (annotate 22 95 .tatpurusa) tatScope := by
  refine ⟨?_, ⟨labelling (.one 23) .tatpurusa,by decide⟩,
    ⟨labelling (.two 22) .tatpurusa,by decide⟩⟩
  intro q
  rw [assigned_iff, tatScope]
  apply and_congr_left
  intro _
  cases hp : q.source <;> simp [rank] <;> omega

inductive Outcome where
  | compound (designation : Head) (members : List Word)
  | independent (members : List Word)
  deriving DecidableEq, Repr

structure Choice where
  source : Position
  event : Event
  label : Head
  proposed : Outcome

def choices (q : Choice) : List Outcome :=
  match q.event with
  | .combine ws =>
    if 11 < rank q.source ∧ rank q.source ≤ 101
      then [.compound q.label ws,.independent ws] else []
  | _ => []

def choiceRun (q : Choice) := accepts (choices q) q.proposed

def choiceSpec (q : Choice) : Prop :=
  ((∃ i, q.source = .one i ∧ 12 ≤ i.val + 1) ∨
   (∃ i, q.source = .two i ∧ i.val + 1 ≤ 29)) ∧
  ∃ ms, q.event = .combine ms ∧
    (q.proposed = .independent ms ∨ q.proposed = .compound q.label ms)

-- coverage: 2.1.11 | exactChoice | The inherited vibhāṣā instruction supplies a phrase as well as the proposed compound for subsequent formations through 2.2.29.
-- reading: 2.1.11 | exactChoice | Kāśikā's governing option considered before separate compulsory or other specialized provisions | Origin, operation, ordered members, construction label and proposed outcome at the default stage | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.11.htm
theorem exactChoice : RuleExact "2.1.11" choiceRun choiceSpec := by
  let ws := (labelling (.one 23) .tatpurusa).result.1
  refine ⟨?_, ⟨⟨.one 23,.combine ws,.tatpurusa,.independent ws⟩,by decide +revert⟩,
    ⟨⟨.two 29,.order,.tatpurusa,.independent ws⟩,by decide +revert⟩⟩
  intro q
  have bound : (11 < rank q.source ∧ rank q.source ≤ 101) ↔
      ((∃ i, q.source = .one i ∧ 12 ≤ i.val + 1) ∨
       (∃ i, q.source = .two i ∧ i.val + 1 ≤ 29)) := by
    cases q.source <;> simp [rank] <;> omega
  rw [choiceSpec, ← bound]
  cases h : q.event <;> simp [choiceRun, choices, accepts_iff, h, or_comm]


/-! ## Combining two nominal supports

Use the ordinary, undivided sup supā construction as given in
Varadarāja's Laghu-Siddhāntakaumudī on 2.1.4. It tests the nominal
format of a proposed pair and supplies the joint and separate readings.
The interpretation splitting off saha to handle certain Vedic verbal
combinations is a different reading. The nominal option is a general
instruction before individual rules require a compound, supply its
particular designation or change the order. The units of meaning are
independently analyzed groupings, i.e. the second, sambandha reading
of the Kāśikā on 2.1.1. Here the two terms are already the nominated
arguments of the particular rule, independent of sentence order.
-/

structure Pair where
  x : Term
  y : Term
  deriving DecidableEq, Repr

def Pair.members (p : Pair) := [p.x.word,p.y.word]

def together (p : Pair) :=
  p.x.word.token != p.y.word.token && p.x.unitId == p.y.unitId &&
  nominal p.x && nominal p.y

def Related (p : Pair) : Prop :=
  p.x.word.token ≠ p.y.word.token ∧ (∃ u, p.x.unitId = u ∧ p.y.unitId = u) ∧
  Subanta p.x ∧ Subanta p.y

private theorem related_iff (p : Pair) : together p = true ↔ Related p := by
  simp [together, Related, nominal_iff, and_assoc, eq_comm (a := p.x.unitId)]

def join (p : Pair) (k : Head) (optional : Bool) :=
  if together p then
    .compound k p.members :: (if optional then [.independent p.members] else [])
  else ([] : List Outcome)

def Joins (p : Pair) (k : Head) (optional : Bool) (out : Outcome) : Prop :=
  Related p ∧ (out = .compound k [p.x.word,p.y.word] ∨
    optional = true ∧ out = .independent [p.x.word,p.y.word])

private theorem joint_iff (p : Pair) (k : Head) (optional : Bool) (out : Outcome) :
    accepts (join p k optional) out = true ↔ Joins p k optional out := by
  cases optional <;> simp [join, Joins, accepts_iff, related_iff, Pair.members]

structure Formation where
  terms : Pair
  out : Outcome

def general (q : Formation) := accepts (join q.terms .samasa true) q.out

def togetherSpec (q : Formation) :=
  Related q.terms ∧
    (q.out = .independent q.terms.members ∨ q.out = .compound .samasa q.terms.members)

private def hardship : Pair := ⟨item 1 "kaṣṭa" 3,item 2 "śrita" 0⟩

-- coverage: 2.1.4 | exactNominals | Two related sup-ending occurrences can be combined as a single unit or kept separate under the general pair instruction.
-- reading: 2.1.4 | exactNominals | Laghu-Siddhāntakaumudī's undivided optional sup supā formula at the general stage, before special prescriptions | Nominated pair, distinct word occurrences, semantic groupings, full affix indices and proposed output | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.4.htm
theorem exactNominals : RuleExact "2.1.4" general togetherSpec := by
  let bad := {hardship with y := {hardship.y with unitId := 2}}
  refine ⟨?_, ⟨⟨hardship,.compound .samasa hardship.members⟩,by decide⟩,
    ⟨⟨bad,.compound .samasa bad.members⟩,by decide +revert⟩⟩
  intro q
  simp [general, joint_iff, Joins, togetherSpec, Pair.members, or_comm]

/-! ## The sixteen senses of the initial avyaya

The senses are of the first word *in the construction*. Case assignment
in each underlying paraphrase is prior to this operation. Thus for
vibhakti the relevant relation is the locative and for samīpa the
genitive marks the thing whose vicinity is meant. The first member
normally has semantic priority. The separate mention of resemblance
extends it to secondary status, but yathā itself is excluded in that
sense by 2.1.7. For the distinction between a thing absent, a state
past and a use inappropriate at present, and the four senses of yathā,
see Nyāsa on the text beginning avyayaṃ vibhakti...:
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.4.htm .
-/

inductive Use where
  | locativeRelation | proximity | excessProsperity | absenceOfProsperity
  | absenceOfThing | elapsed | untimelyUse | manifestationOfWord
  | behind | fitness | distributive | withinLimit | succession
  | simultaneous | likeness | fittingState | entirety | chosenEndpoint
  | other
  deriving DecidableEq, Repr

structure Adverb where
  form : Formation
  sense : Use
  firstPrincipal : Bool

private def selects (q : Adverb) :=
  match q.sense with
  | .other => false
  | .likeness => q.form.terms.x.word.stem != "yathā"
  | _ => q.firstPrincipal

def adverbRun (q : Adverb) :=
  q.form.terms.x.indeclinable && selects q &&
    accepts (join q.form.terms .avyayibhava false) q.form.out

def yathaMeaning (s : Use) : Prop :=
  s = .fitness ∨ s = .distributive ∨ s = .withinLimit ∨ s = .likeness

def mainMeaning (s : Use) : Prop :=
  s = .locativeRelation ∨ s = .proximity ∨ s = .excessProsperity ∨
  s = .absenceOfProsperity ∨ s = .absenceOfThing ∨ s = .elapsed ∨
  s = .untimelyUse ∨ s = .manifestationOfWord ∨ s = .behind ∨
  yathaMeaning s ∨ s = .succession ∨ s = .simultaneous ∨ s = .likeness ∨
  s = .fittingState ∨ s = .entirety ∨ s = .chosenEndpoint

def adverbSpec (q : Adverb) : Prop :=
  q.form.terms.x.indeclinable ∧
  ((q.firstPrincipal ∧ mainMeaning q.sense) ∨ q.sense = .likeness) ∧
  (q.sense = .likeness → q.form.terms.x.word.stem ≠ "yathā") ∧
  Related q.form.terms ∧ q.form.out = .compound .avyayibhava q.form.terms.members

private def likeness (s : String) : Adverb :=
  let p : Pair := ⟨{item 1 s 0 with indeclinable := true},item 2 "kikhī" 6⟩
  ⟨⟨p,.compound .avyayibhava p.members⟩,.likeness,false⟩

-- coverage: 2.1.6 | exactSenses | Form an avyayībhāva in all sixteen listed senses, including subordinate resemblance and applying the yathā restriction of 2.1.7.
-- reading: 2.1.6 | exactSenses | Kāśikā and Nyāsa on prima facie first-member priority and the separate mention of resemblance | Two case-analyzed supports, indeclinable identity, semantic unit, contextual sense and semantic priority | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactSenses : RuleExact "2.1.6" adverbRun adverbSpec := by
  refine ⟨?_,⟨likeness "saha",by decide⟩,⟨likeness "yathā",by decide⟩⟩
  intro q
  cases h : q.sense <;>
    simp [adverbRun, adverbSpec, mainMeaning, yathaMeaning, selects,
      joint_iff, Joins, Pair.members, h, and_assoc]


/-! ## The five-piece game

The reference orientation is the common side of a winning cast. If all
five now disagree they also win. The term counts only departures from
that reference. The two piece names must be instrumental singular.
With an explicit number the ordinary number of the instrumental is
determined by how many pieces fell differently. See the Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.10.htm .
-/

inductive Game where | dice | sticks | other
  deriving DecidableEq

structure Cast where
  form : Formation
  play : Game
  reference : Bool
  faces : List Bool
  /-- Presence and value of a cardinal reading of the first word. -/
  cardinal : Option Nat

private def misses (q : Cast) := q.faces.map (fun f => f != q.reference)

private def piece (q : Cast) : B019.GamingTerm :=
  match q.cardinal with
  | some n => .numeral n
  | none =>
    if q.play == .dice && q.form.terms.x.word.stem == "akṣa" then .aksa
    else if q.play == .sticks && q.form.terms.x.word.stem == "śalākā" then .salaka
    else .other

private def instrSlot (n : Nat) : Sup :=
  if n == 1 then 6 else if n == 2 then 7 else 8

def gaming (q : Cast) :=
  let p := q.form.terms
  q.play != .other &&
  p.x.word.ending == .sup (instrSlot (piece q).count) &&
  p.y.word.stem == "pari" && p.y.indeclinable &&
  (B019.game (piece q) .instr .pari (misses q)).contains (.joined .avyayibhava) &&
  accepts (join p .avyayibhava false) q.form.out

def gamingLexeme (q : Cast) (n : Nat) : Prop :=
  (q.cardinal = some n ∧ q.play ≠ .other) ∨
  (q.cardinal = none ∧ n = 1 ∧
    ((q.play = .dice ∧ q.form.terms.x.word.stem = "akṣa") ∨
     (q.play = .sticks ∧ q.form.terms.x.word.stem = "śalākā")))

def gamingSpec (q : Cast) : Prop :=
  let n := q.faces.count (!q.reference)
  q.play ≠ .other ∧ q.form.terms.x.word.ending = .sup (instrSlot n) ∧
  q.form.terms.y.word.stem = "pari" ∧ q.form.terms.y.indeclinable ∧
  q.faces.length = 5 ∧ 0 < n ∧ n < 5 ∧ gamingLexeme q n ∧
  Related q.form.terms ∧ q.form.out = .compound .avyayibhava q.form.terms.members

private theorem departures (q : Cast) :
    (misses q).count true = q.faces.count (!q.reference) := by
  unfold misses
  induction q.faces with
  | nil => rfl
  | cons a t ih =>
    cases a <;> cases he : q.reference <;> simp [List.count_cons, he] at ih ⊢ <;> omega

private theorem term_count (q : Cast) (n : Nat) (hne : q.play ≠ .other) (hp : 0 < n) :
    (piece q).count = n ↔ gamingLexeme q n := by
  cases h : q.cardinal with
  | some m => simp [piece, gamingLexeme, h, B019.GamingTerm.count, hne]
  | none =>
    cases hg : q.play <;>
      simp [piece, gamingLexeme, h, hg] at hne ⊢ <;>
      split <;> simp_all [B019.GamingTerm.count, Ne.symm (Nat.ne_of_gt hp), eq_comm (a := n)]

private def play (faces : List Bool) : Cast :=
  let p : Pair := ⟨item 1 "dvi" 7, {item 2 "pari" 0 with indeclinable := true}⟩
  ⟨⟨p,.compound .avyayibhava p.members⟩,.sticks,false,faces,some 2⟩

-- coverage: 2.1.10 | exactGaming | In pañcikā form an avyayībhāva with pari for one to four deviations, using instrumental akṣa, śalākā or the numeral counting the deviations.
-- reading: 2.1.10 | exactGaming | Kāśikā and Nyāsa on the winning orientations, separate piece names in singular and the upper bound of four | Two supports, numeral reading, kind of play, reference side of a win and actual cast | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactGaming : RuleExact "2.1.10" gaming gamingSpec := by
  refine ⟨?_,⟨play [true,false,true,false,false],by decide⟩,
    ⟨play [true,true,true,true,true],by decide⟩⟩
  intro q
  simp only [gaming, gamingSpec, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    List.contains_iff_mem, B019.gaming_iff, departures, joint_iff, Joins]
  have len : (misses q).length = q.faces.length := List.length_map _
  rw [len]
  simp only [and_assoc, true_and, Bool.false_eq_true, false_and, or_false, Pair.members]
  constructor
  · rintro ⟨hg,hc,hy,hi,hl,hp,hu,hn,hr,ho⟩
    rw [hn] at hc hp hu
    exact ⟨hg,hc,hy,hi,hl,hp,hu,(term_count q _ hg hp).mp hn,hr,ho⟩
  · rintro ⟨hg,hc,hy,hi,hl,hp,hu,hw,hr,ho⟩
    have hn := (term_count q _ hg hp).mpr hw
    rw [hn]
    exact ⟨hg,hc,hy,hi,hl,hp,hu,rfl,hr,ho⟩


/-! ## Case compounds

The right-hand citation identifies the whole positive prātipadika
as used in this construction, abstracting from gender inflection.
For instance a longer item ending in śrita is not the entry śrita.
For 2.1.24 take Varadarāja's seven-base stipulation. The additional
gami-gāmyādi proposal made by a separate upasaṅkhyāna in the Kāśikā
is outside this reading. For 2.1.36 include the separate artha proviso:
it forces formation and requires the gender of the word qualified.
See the text beginning dvitīyā at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.23.htm
and that beginning caturthī at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.35.htm .
-/

def dependent (q : Formation) :=
  row q.terms.x 1 &&
    ["śrita","atīta","patita","gata","atyasta","prāpta","āpanna"].contains q.terms.y.word.stem &&
    accepts (join q.terms .tatpurusa true) q.out

def accSpec (q : Formation) : Prop :=
  let head := q.terms.y.word.stem
  HasCase q.terms.x 1 ∧
    (head = "śrita" ∨ head = "atīta" ∨ head = "patita" ∨ head = "gata" ∨
     head = "atyasta" ∨ head = "prāpta" ∨ head = "āpanna") ∧ Related q.terms ∧
    (q.out = .independent q.terms.members ∨ q.out = .compound .tatpurusa q.terms.members)

-- coverage: 2.1.24 | exactAccusative | An accusative may form a tatpuruṣa with the seven specified complete bases or remain separate.
-- reading: 2.1.24 | exactAccusative | Laghu-Siddhāntakaumudī's śritādi-prakṛtika reading of dvitīyā, excluding longer stems and keeping the gami supplement separate | Two supports with actual nominal endings and semantic grouping, whole head citation and proposed result | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.23.htm
theorem exactAccusative : RuleExact "2.1.24" dependent accSpec := by
  let b := {hardship with y := item 2 "paramaśrita" 0}
  refine ⟨?_,⟨⟨hardship,.compound .tatpurusa hardship.members⟩,by decide⟩,
    ⟨⟨b,.compound .tatpurusa b.members⟩,by decide +revert⟩⟩
  intro q
  simp [dependent, accSpec, List.contains_iff_mem, row_iff, joint_iff, Joins,
    and_assoc, Pair.members]
  exact fun _ _ _ => or_comm

inductive Gender where
  | masculine | feminine | neuter
  deriving DecidableEq, Repr

inductive Link where
  | materialFor | implementFor | destination | other
  deriving DecidableEq, Repr

structure Purpose where
  pair : Pair
  /-- Relation of the head to what is named in the dative. In
  materialFor the former is to become the latter as its product. -/
  relation : Link
  /-- Agreement controller for artha, including one understood in context. -/
  qualifiedGender : Gender
  out : Outcome
  /-- Only the special agreement instruction of this rule is recorded. -/
  agreement : Option Gender

def purpose (q : Purpose) : List (Outcome × Option Gender) :=
  let y := q.pair.y.word.stem
  if row q.pair.x 3 then
    if y == "artha" then
      (join q.pair .tatpurusa false).map (fun r => (r,some q.qualifiedGender))
    else if ["bali","hita","sukha","rakṣita"].contains y || q.relation == .materialFor
      then (join q.pair .tatpurusa true).map (fun r => (r,none))
    else []
  else []

def purposeRun (q : Purpose) := accepts (purpose q) (q.out,q.agreement)

def dativeSpec (q : Purpose) : Prop :=
  let y := q.pair.y.word.stem
  HasCase q.pair.x 3 ∧
    ((y = "artha" ∧ Joins q.pair .tatpurusa false q.out ∧ q.agreement = some q.qualifiedGender) ∨
     (y ≠ "artha" ∧ (q.relation = .materialFor ∨ y = "bali" ∨ y = "hita" ∨
       y = "sukha" ∨ y = "rakṣita") ∧ Joins q.pair .tatpurusa true q.out ∧
       q.agreement = none))

private def benefit : Pair := ⟨item 1 "brāhmaṇa" 9,item 2 "artha" 0⟩

-- coverage: 2.1.36 | exactDative | Compound the dative with the material of the intended product or with artha, bali, hita, sukha or rakṣita, forcing agreement and formation for artha.
-- reading: 2.1.36 | exactDative | Kāśikā restricts tadartha to material becoming a product, with the artha supplement interpreted as agreement by the Laghu-Siddhāntakaumudī | Nominal pair and cases, material or other relation, gender of the qualified item, proposed formation and agreement | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.35.htm
theorem exactDative : RuleExact "2.1.36" purposeRun dativeSpec := by
  let x : Purpose := ⟨benefit,.other,.feminine,.compound .tatpurusa benefit.members,some .feminine⟩
  refine ⟨?_, ⟨x,by decide +revert⟩, ⟨{x with agreement := some .masculine},by decide +revert⟩⟩
  intro q
  have aux (b : Bool) (g : Option Gender) :
      (q.out,q.agreement) ∈ (join q.pair .tatpurusa b).map (fun a => (a,g)) ↔
      Joins q.pair .tatpurusa b q.out ∧ q.agreement = g := by
    rw [← joint_iff, accepts_iff, List.mem_map]
    constructor
    · rintro ⟨_,hm,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨hm,rfl⟩
    · rintro ⟨hm,rfl⟩
      exact ⟨_,hm,rfl⟩
  by_cases h : q.pair.y.word.stem = "artha" <;>
    simp [purposeRun, purpose, dativeSpec, accepts_iff, h, row_iff, List.contains_iff_mem,
      -List.mem_map, aux, and_assoc]
  exact fun _ => by rw [or_comm]; simp


/-! ## Whole expressions

Nyāsa on tiṣṭhadgu (page 2.1.16) explicitly treats the lexical
formation as prior to the designation. The forms are cited in the
lexicon's conventional spelling. For the first series retain final m
where the gaṇa cites a neuter nominative. We use āyātī as printed in
the Puṣpā text rather than the shorter āyatī of Sanskrit Documents.
The time readings are external to the literal constituents. The
non-temporal readings have first-member priority, e.g. equality of
infantry as opposed to a description of the infantry. The reciprocal
ic entry is productive and is therefore recognized by its formation,
not by an enumeration of examples. The suffix is that of 5.4.127.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.16.htm

For pātresamita use prātipadika keys. The open group's
additional lexical evidence is supplied as further entries, over which
the theorem is universal. The published part is included explicitly,
using kūpacūrṇaka as in Sanskrit Documents and udarakrimi as in the
Puṣpā text. The two compound lists operate on entire entries, not
substrings within them. In both rules ca prohibits embedding the
result in another compound. The annotation records this restriction.
See Nyāsa and Bālamanoramā on pātresamitādayaḥ
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.47.htm .
-/

def times := ["tiṣṭhadgu","vahadgu","āyātīgavam","khaleyavam","khalebusam",
  "lūnayavam","lūyamānayavam","pūtayavam","pūyamānayavam",
  "saṃhṛtayavam","saṃhriyamāṇayavam","saṃhṛtabusam","saṃhriyamāṇabusam"]

def firstReadings := ["samabhūmi","samapadāti","suṣamam","viṣamam","niṣṣamam",
  "duṣṣamam","aparasamam","āyātīsamam","prāhṇam","praratham","pramṛgam",
  "pradakṣiṇam","aparadakṣiṇam","saṃprati","asaṃprati","pāpasamam","puṇyasamam"]

def reproaches := ["pātresamita","pātrebahula","udumbaramaśaka","udarakrimi",
  "kūpakacchapa","kūpacūrṇaka","avaṭakacchapa","kūpamaṇḍūka","kumbhamaṇḍūka",
  "udapānamaṇḍūka","nagarakāka","nagaravāyasa","mātaripuruṣa","piṇḍīśūra",
  "pitariśūra","geheśūra","gehenardin","gehekṣveḍin","gehevijitin","gehevyāḍa",
  "gehemehin","gehedāhin","gehedṛpta","gehedhṛṣṭa","garbhetṛpta","ākhanikabaka",
  "goṣṭheśūra","goṣṭhevijitin","goṣṭhekṣveḍin","goṣṭhepaṭu","goṣṭhepaṇḍita",
  "goṣṭhepragalbha","karṇeṭiṭṭibha","karṇeṭiriṭirā","karṇecuracurā"]

inductive Focus where
  | time | firstMeaning | reciprocal | other
  deriving DecidableEq, Repr

structure Annotation where
  token : Nat
  key : String
  label : Head
  furtherCompounding : Bool
  deriving DecidableEq, Repr

structure Lexical where
  token : Nat
  key : String
  focus : Focus
  finalAffix : Option String := none
  disparaging : Bool := false
  /-- Further independent lexical entries of the open pātresamitādi class. -/
  additional : List String := []
  proposed : Annotation

def freeze (q : Lexical) (h : Head) : Annotation :=
  ⟨q.token,q.key,h,false⟩

def fixedAs (h : Head) (q : Lexical) : Prop :=
  q.proposed.label = h ∧ q.proposed.furtherCompounding = false ∧
  q.proposed.key = q.key ∧ q.proposed.token = q.token

private theorem freeze_iff (q : Lexical) (h : Head) :
    (q.proposed == freeze q h) = true ↔ fixedAs h q := by
  rcases q with ⟨i,w,s,a,d,l,⟨j,v,k,f⟩⟩
  simp [freeze, fixedAs, and_assoc, and_left_comm, and_comm]

def standingCows (q : Lexical) :=
  let applies := match q.focus with
    | .time => times.contains q.key
    | .firstMeaning => firstReadings.contains q.key
    | .reciprocal => q.finalAffix == some "ic"
    | .other => false
  applies && q.proposed == freeze q .avyayibhava

def standingSpec (q : Lexical) : Prop :=
  ((q.key ∈ times ∧ q.focus = .time) ∨
   (q.key ∈ firstReadings ∧ q.focus = .firstMeaning) ∨
   (q.finalAffix = some "ic" ∧ q.focus = .reciprocal)) ∧
  fixedAs .avyayibhava q

private def cattle : Lexical := {
  token := 1, key := "tiṣṭhadgu", focus := .time
  proposed := ⟨1,"tiṣṭhadgu",.avyayibhava,false⟩ }

-- coverage: 2.1.17 | exactStanding | The whole tiṣṭhadgu series, including reciprocal ic formations, receives the avyayībhāva designation and is closed to further compounding.
-- reading: 2.1.17 | exactStanding | Puṣpā Kāśikā's lexical series with Nyāsa's whole-form, temporal and first-member readings and the ic gaṇasūtra | Conventional citation, focus of the interpretation, final affix provenance and proposed annotation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactStanding : RuleExact "2.1.17" standingCows standingSpec := by
  refine ⟨?_,⟨cattle,by decide⟩,
    ⟨{cattle with proposed := {cattle.proposed with furtherCompounding := true}},by decide⟩⟩
  intro q
  rw [standingSpec, ← freeze_iff]
  cases h : q.focus <;>
    simp [standingCows, h, List.contains_iff_mem]

def bowl (q : Lexical) :=
  let entries := reproaches ++ q.additional
  let assignments := if q.disparaging then
    (entries.filter (· == q.key)).map fun k => Annotation.mk q.token k .tatpurusa false
    else []
  accepts assignments q.proposed

def bowlSpec (q : Lexical) : Prop :=
  q.disparaging ∧ (q.key ∈ reproaches ∨ q.key ∈ q.additional) ∧ fixedAs .tatpurusa q

private def atBowl : Lexical := {
  token := 2, key := "pātresamita", focus := .other, disparaging := true
  proposed := ⟨2,"pātresamita",.tatpurusa,false⟩ }

-- coverage: 2.1.48 | exactBowl | Whole pātresamitādi expressions in a derogatory sense are tatpuruṣas with no further compounding.
-- reading: 2.1.48 | exactBowl | Kāśikā's open gaṇa includes the listed forms and further lexical entries, with kṣepa and restrictive ca | Whole lexical identity, additional ākṛtigaṇa evidence, intended disparagement and proposed annotation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
theorem exactBowl : RuleExact "2.1.48" bowl bowlSpec := by
  refine ⟨?_,⟨atBowl,by decide⟩,
    ⟨{atBowl with disparaging := false},by decide⟩⟩
  intro q
  rw [bowlSpec, ← freeze_iff]
  simp [bowl, accepts_iff, List.mem_filter, freeze, eq_comm (a := q.proposed),
    and_assoc, -List.filter_append]

  intro _
  constructor
  · rintro ⟨k,h,rfl,he⟩
    exact ⟨h,he⟩
  · rintro ⟨h,he⟩
    exact ⟨_,h,rfl,he⟩


/-! ## Which member comes first?

For 2.1.58 we use the optional same-referent formulation printed by
AVG-Sanskrit ad loc. Its special contribution relative to 2.1.57
is the prior placement of the cited term. The input supplies the two
terms as proposed modifier and qualified word, in either surface order.
Common reference requires distinct grounds of predication as at 2.1.49.
The nine citations include the lexemes with their gender suffixes.
This is the prātipadikagrahaṇe liṅgaviśiṣṭasyāpi grahaṇam principle,
see https://ashtadhyayi.com/paribhashendushekhar/72 . In particular
AVG uses aparā su with bhāryā su here. Aparā is retained in the
compound at this step. Sup elision and the masculine-like form of
the first member (6.3.42) belong to later steps.

The two inputs distinguish the actual word stem before its nominal
ending from the lexical citation before any feminine extension.
The latter comes from the modifier's derivation, as with apara plus
ṭāp (https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm).
An arbitrary final long vowel does not establish such a derivation.
This reads the general order prescription on its own terms. The
Bālamanoramā additionally discusses conventional restrictions via
bahulam (action words and ekavīra) on the page for pūrvāpara... at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.57.htm .
It is not a decision here about final idiomatic use under 2.1.57.
-/

inductive Direction where
  | forward | backward | unrelated
  deriving DecidableEq

/-- The modifier's immediate derivational history, independent of
linear order. The base of a strī suffix is the complete lexeme,
not a final substring of a longer compound. -/
inductive ModifierSource where
  | bare
  | feminine (base : String)
  deriving DecidableEq

def citationOf (x : Term) : ModifierSource → String
  | .bare => x.word.stem
  | .feminine base => base

structure Attribute where
  terms : Pair
  /-- Which term qualifies the other in this reading. -/
  modifies : Direction
  out : Outcome
  origin : ModifierSource := .bare

def priorWords := ["pūrva","apara","prathama","carama","jaghanya","samāna",
  "madhya","madhyama","vīra"]

def orderBy (p : Pair) (origin : ModifierSource := .bare) : List Outcome :=
  if priorWords.contains (citationOf p.x origin) && p.x.referent == p.y.referent &&
      p.x.ground != p.y.ground then join p .tatpurusa true else []

def placeFirst (q : Attribute) : Bool :=
  match q.modifies with
  | .forward => accepts (orderBy q.terms q.origin) q.out
  | .backward => accepts (orderBy ⟨q.terms.y,q.terms.x⟩ q.origin) q.out
  | .unrelated => false

def listed (w : String) : Prop :=
  w = "pūrva" ∨ w = "apara" ∨ w = "prathama" ∨ w = "carama" ∨
   w = "jaghanya" ∨ w = "samāna" ∨ w = "madhya" ∨ w = "madhyama" ∨ w = "vīra"

def priorSpec (x y : Term) (o : Outcome) (origin : ModifierSource := .bare) : Prop :=
  ((origin = .bare ∧ listed x.word.stem) ∨
    ∃ b, origin = .feminine b ∧ listed b) ∧
  (∃ ref, x.referent = ref ∧ y.referent = ref) ∧ x.ground ≠ y.ground ∧
  Related ⟨x,y⟩ ∧
    (o = .compound .tatpurusa [x.word,y.word] ∨ o = .independent [x.word,y.word])

def precedence (q : Attribute) : Prop :=
  (q.modifies = .forward ∧ priorSpec q.terms.x q.terms.y q.out q.origin) ∨
  (q.modifies = .backward ∧ priorSpec q.terms.y q.terms.x q.out q.origin)

private theorem order_iff (p : Pair) (o : Outcome) (src : ModifierSource) :
    accepts (orderBy p src) o = true ↔ priorSpec p.x p.y o src := by
  have actual := joint_iff p .tatpurusa true o
  rw [accepts_iff] at actual
  cases src <;> simp [accepts_iff, orderBy, actual, priorSpec, Joins, priorWords,
    citationOf, listed, List.contains_iff_mem, and_assoc, eq_comm (a := p.x.referent)]

-- coverage: 2.1.58 | exactPrior | The nine modifiers including their feminine forms take first position in the optional tatpuruṣa with a co-referential nominal, from either input order.
-- reading: 2.1.58 | exactPrior | AVG-Sanskrit's optional pūrvādi rule and its prior-placement interpretation before separate bahulam judgments or later puṃvadbhāva | Modifier relation and pre-gender lexical history, actual nominal supports, sense group, referents and grounds, proposed output | https://avg-sanskrit.org/documents/%E0%A4%B8%E0%A5%82%E0%A4%A4%E0%A5%8D%E0%A4%B0-%E0%A4%B8%E0%A5%82%E0%A4%9A%E0%A4%BF%E0%A4%83-part-v/
theorem exactPrior : RuleExact "2.1.58" placeFirst precedence := by
  let p := item 1 "pūrva" 0
  let g := {item 2 "vaiyākaraṇa" 0 with referent := 1}
  refine ⟨?_, ⟨⟨⟨g,p⟩,.backward,.compound .tatpurusa [p.word,g.word],.bare⟩,by decide +revert⟩,
    ⟨⟨⟨g,p⟩,.backward,.compound .tatpurusa [g.word,p.word],.bare⟩,by decide +revert⟩⟩
  intro q
  cases h : q.modifies <;> simp [placeFirst, precedence, h, order_iff]

/-- The feminine ending survives in both outcomes. Applying 6.3.42 at
this stage would incorrectly replace the actual first support. -/
theorem aparaBharya :
    let a := item 1 "aparā" 0
    let b := {item 2 "bhāryā" 0 with referent := 1}
    let result := Outcome.compound .tatpurusa [a.word,b.word]
    let early := Outcome.compound .tatpurusa [(item 1 "apara" 0).word,b.word]
    placeFirst ⟨⟨a,b⟩,.forward,result,.feminine "apara"⟩ = true ∧
    placeFirst ⟨⟨b,a⟩,.backward,.independent [a.word,b.word],.feminine "apara"⟩ = true ∧
    placeFirst ⟨⟨a,b⟩,.forward,early,.feminine "apara"⟩ = false ∧
    placeFirst ⟨⟨a,b⟩,.forward,result,.bare⟩ = false := by decide

end Panini.Certified.CompoundScope
