import Panini.RuleExact
import Panini.Batch.B004
import Panini.Batch.B007
import Panini.Batch.B015
import Panini.Batch.B063
import Panini.Batch.B075
import Panini.Batch.B076

/-! # Usage, retention and the argument of abhini-viś

Readings are local and explicitly differentiated from alternatives
in the tradition. In particular the survivor is determined before
later inflection and a semantic condition on a kāraka rule is taken
from a particular published interpretation. -/

namespace Panini.Certified.UsageLimits

open Batch


/-! ## 1.2.72

Use Kāśikā's obligatory single survivor with its rule for competition
within tyadādi. Nyāsa explicitly reads "later" in the order of the
gaṇapāṭha. See Kāśikā on 1.1.27 for the order including bhavatu before
kim, and Nyāsa on 1.1.74 for loss of tyadādi status in subordinate use.
The order here matters. B004's membership list alone would place the
honorific last. Its u is an indicatory sound, distinguishing bhavat
from the participle. Citation forms use B004's SLP1.

The members of this joint expression may have different senses, forms
and genders, including neuters. Slots are the prospective case and
number for the whole intended reference, supplied for each occurrence.
The result is a singleton list of lexical survivors with that slot.
This neither drops the other referents nor sets the survivor's gender.
The later discussion of mixed-gender realization, and the Bhāṣya's
alternative allowing an earlier pronoun, are separate from this
reading of the selection operation.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.27.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.74.htm
* https://sanskritvidya.com/panini/1/2/72
-/

open B004 (Citation bare honorific)
open B063 (Case Count)

def recitation : List Citation :=
  ["tyad", "tad", "yad", "etad", "idam", "adas", "eka", "dvi", "yuzmad",
    "asmad"].map bare ++ [honorific, bare "kim"]

theorem recitation_inventory : recitation.Perm B004.tyadadi := by
  exact List.Perm.append_left
    (["tyad", "tad", "yad", "etad", "idam", "adas", "eka", "dvi", "yuzmad",
      "asmad"].map bare) (List.Perm.swap _ _ [])

inductive Use where
  | main | subordinate | distinctHomonym
  deriving DecidableEq

structure Member where
  occurrence : Nat
  citation : Citation
  usage : Use
  slot : Case × Count
  deriving DecidableEq

inductive Intent where
  | joint | separate
  deriving DecidableEq

structure Mention where
  intent : Intent
  first : Member
  second : Member
  others : List Member
  result : List Member

def Mention.members (q : Mention) := q.first :: q.second :: q.others

def present (xs : List Member) (w : Citation) :=
  xs.any (fun x => x.usage == .main && x.citation == w)

/-- Scan the recitation from the end, then collect singleton survivors
at that rank. Ties between identical lexical items need no new order. -/
def rankWinner (xs : List Member) :=
  recitation.reverse.find? (present xs)

def survivors (xs : List Member) : List (List Member) :=
  let picked := rankWinner xs
  (xs.filter fun x => x.usage == .main && picked == some x.citation).map fun x => [x]

def choose (q : Mention) : Bool :=
  q.intent == .joint && q.members.all (fun x => x.slot == q.first.slot) &&
    (survivors q.members).contains q.result

def Unbeaten (xs : List Member) (w : Citation) : Prop :=
  ∃ earlier later, recitation = earlier ++ w :: later ∧
    ∀ y ∈ xs, y.usage = .main → y.citation ∉ later

def survivorSpec (q : Mention) : Prop :=
  q.intent = .joint ∧ (∀ x ∈ q.members, ∀ y ∈ q.members, x.slot = y.slot) ∧
    ∃ x ∈ q.members, x.usage = .main ∧ Unbeaten q.members x.citation ∧ q.result = [x]

theorem winner_iff (xs : List Member) (x : Member) (xmem : x ∈ xs) (main : x.usage = .main) :
    rankWinner xs = some x.citation ↔ Unbeaten xs x.citation := by
  rw [rankWinner, List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨_, l, r, e, hn⟩
    refine ⟨r.reverse, l.reverse, ?_, ?_⟩
    · rw [← List.reverse_reverse recitation, e]
      simp
    · intro y ym hy there
      have absent := hn y.citation (List.mem_reverse.mp there)
      have yes : present xs y.citation = true :=
        List.any_eq_true.mpr ⟨y, ym, by simp [hy]⟩
      simp [yes] at absent
  · rintro ⟨l, r, e, hn⟩
    refine ⟨List.any_eq_true.mpr ⟨x,xmem,by simp [main]⟩, r.reverse, l.reverse, ?_, ?_⟩
    · simp [e]
    · intro w hw
      simp only [Bool.not_eq_true', Bool.eq_false_iff, present]
      intro found
      obtain ⟨y,ym,hy⟩ := List.any_eq_true.mp found
      simp only [Bool.and_eq_true, beq_iff_eq] at hy
      exact hn y ym hy.1 (by rw [hy.2]; exact List.mem_reverse.mp hw)

theorem survivor_iff (xs ys : List Member) :
    ys ∈ survivors xs ↔ ∃ x ∈ xs, x.usage = .main ∧ Unbeaten xs x.citation ∧ ys = [x] := by
  simp only [survivors, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨x,⟨xm,m,e⟩,rfl⟩
    exact ⟨x,xm,m,(winner_iff xs x xm m).mp e,rfl⟩
  · rintro ⟨x,xm,m,e,rfl⟩
    exact ⟨x,⟨xm,m,(winner_iff xs x xm m).mpr e⟩,rfl⟩

private def dual (i : Nat) (x : String) : Member := ⟨i,bare x,.main,.nom,.du⟩

-- coverage: 1.2.72 | exactTyadadi | In a joint expression sharing one inflectional slot retain just a member of the last represented tyadādi rank
-- reading: 1.2.72 | exactTyadadi | Kāśikā with Nyāsa on gaṇapāṭha order for competing pronouns, selecting before gender realization | Occurrences with lexical citations, subordinate or homonymous uses distinguished, joint intent and prospective case-number slots | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.72.htm
theorem exactTyadadi : RuleExact "1.2.72" choose survivorSpec := by
  refine ⟨?_, ⟨⟨.joint,dual 0 "yad",dual 1 "tad",[],[dual 0 "yad"]⟩, rfl⟩,
    ⟨⟨.joint,dual 0 "yad",dual 1 "tad",[],[dual 1 "tad"]⟩, rfl⟩⟩
  intro q
  simp only [choose, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, survivor_iff, and_assoc, survivorSpec]
  apply and_congr_right'
  apply and_congr_left'
  constructor
  · exact fun h x hx y hy => (h x hx).trans (h y hy).symm
  · exact fun h x hx => h x hx q.first (by simp [Mention.members])


/-! ## 1.4.47

This is specifically the semantic interpretation in Noriyuki Kudo,
*A Study on Sanskrit Syntax (4)*, §§25.0–25.2, pp. 78–81. Kudo
restricts promotion to praveśana (entry), separating āgraha
(intentness). The Kāśikā supplies examples of both results and calls
the variation conditioned, without spelling out that test. It would
be misleading to claim the test for all commentators. In particular,
the Bālamanoramā interprets sanmārgam abhiniviśate as intentness
with an accusative. Kudo's explicit reading of siddhaiva differs
from reading the object as already available by a different rule.

The locus is computed via the event's agent or object as in 1.4.45.
We ask for the one designation immediately after applying this local
contrast to that locus, before independent grounds such as 1.4.49.
Failure to promote under this rule cannot preclude another analysis.
The preverb list is nearest first, with the two innermost items tested
as a unit. Any more external material is irrelevant at this juncture.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.47.htm
* https://sanskritvidya.com/panini/1/4/47
-/

open B015 (Scene Role)

inductive Root where
  | vish | other
  deriving DecidableEq

inductive Action where
  | entering | intentness | designation | other
  deriving DecidableEq

structure Locus where
  event : Scene
  candidate : Nat
  root : Root
  preverbs : List String
  meaning : Action
  labels : List Role

def designations (q : Locus) : Option (List Role) :=
  if q.root == .vish && B015.shift .vishSpatial (q.preverbs.take 2).reverse &&
    B015.supports q.event q.candidate then
    some [if q.meaning == .entering then .karman else .adhikarana]
  else none

def assess (q : Locus) : Bool := designations q == some q.labels

def Support (s : Scene) (z : Nat) : Prop :=
  ∃ y, (y,z) ∈ s.locations ∧
    ((y ∈ s.participants ∧ ∀ head, (head,y) ∉ s.controls) ∨ y ∈ s.objects)

theorem supports_iff (s : Scene) (z : Nat) :
    B015.supports s z = true ↔ Support s z := by
  simp [B015.supports, List.any_eq_true, Prod.exists, B015.independent_agent, Support]
  constructor
  · rintro ⟨y,b,h,rfl,p⟩
    exact ⟨y,h,p⟩
  · rintro ⟨y,h,p⟩
    exact ⟨y,z,h,rfl,p⟩

theorem ordered_iff (ps : List String) :
    B015.shift .vishSpatial (ps.take 2).reverse = true ↔
      ∃ outer, ps = "ni" :: "abhi" :: outer := by
  cases ps with
  | nil => simp [B015.shift]
  | cons p ps =>
    cases ps <;> simp [B015.shift, and_comm]

def designationReading (q : Locus) : Prop :=
  q.root = .vish ∧ (∃ outer, q.preverbs = "ni" :: "abhi" :: outer) ∧
    Support q.event q.candidate ∧
    ((q.meaning = .entering ∧ q.labels = [.karman]) ∨
     (q.meaning ≠ .entering ∧ q.labels = [.adhikarana]))

private def village : Scene := ⟨[0,1],[(0,1)],[],[(0,1)]⟩

-- coverage: 1.4.47 | exactEntry | For the locus of abhini-viś replace adhikaraṇa by karman in the entry sense alone
-- reading: 1.4.47 | exactEntry | N. Kudo, A Study on Sanskrit Syntax (4), §§25.0–25.2 on the conditioned option, excluding intentness from promotion | Event participants, dependencies, object and location facts, lexical root, preverbs nearest first and contextual sense | https://nagoya.repo.nii.ac.jp/record/17138/files/3_SAMBHASA-20.pdf#page=17
theorem exactEntry : RuleExact "1.4.47" assess designationReading := by
  refine ⟨?_,
    ⟨⟨village,1,.vish,["ni","abhi"],.entering,[.karman]⟩, rfl⟩,
    ⟨⟨village,1,.vish,["ni","abhi"],.intentness,[.karman]⟩, rfl⟩⟩
  intro q
  by_cases h : q.meaning = .entering <;> simp [h, assess, designations, designationReading, ordered_iff,
    supports_iff, and_assoc] <;> intros <;> exact eq_comm

theorem no_free_choice (q q' : Locus) (s : q.event = q'.event)
    (c : q.candidate = q'.candidate) (r : q.root = q'.root)
    (ps : q.preverbs = q'.preverbs) (m : q.meaning = q'.meaning)
    (x : assess q) (y : assess q') : q.labels = q'.labels := by
  have e : designations q = designations q' := by simp [designations,s,c,r,ps,m]
  simp only [assess, beq_iff_eq] at x y
  exact Option.some.inj (x.symm.trans (e.trans y))


/-! ## 1.2.53

Kāśikā reads tad as the earlier teachers' yuktavad prescription.
Nyāsa explains the authority of a conventional name in terms of its
own gender and number irrespective of those of its denotatum. Even a
single drop of water can be spoken of by the feminine plural āpaḥ.

The question is which *account* of the name's agreement is authorized
by this rebuttal. An isolated pair of values would not distinguish
lexical agreement from a transfer that happened to agree. The test
therefore supplies a replacement policy for the same locus where
a prior analysis proposed lup. The mention of lup identifies the
proposal being reconsidered. It is not a condition for using the
name in speech. The next rebuttal considers the lup proposal itself.

Each registration pairs a conventional name in a particular use
with independently established lexical features. Multiple entries
are possible. Restrict the register to the intended community and
convention. An arbitrary common noun need not occur in it.
-/

open B007 (Features Loss LupGroup Modifier)

structure Designation where
  sound : String
  denotation : Nat
  deriving DecidableEq

abbrev Register := List (Designation × Features)

inductive Policy where
  | lexical (value : Features)
  | byReferent
  | transfer (group : LupGroup)
  deriving DecidableEq

def evaluate (p : Policy) (basis referent : Features) : Features :=
  match p with
  | .lexical f => f
  | .byReferent => referent
  | .transfer g => B007.agree .taddhitaLup basis referent g

structure Agreement where
  register : Register
  name : Designation
  earlierLoss : Loss
  replacement : Policy

def reanalyse (register : Register) (n : Designation) (earlier : Loss) : List Policy :=
  if earlier == .taddhitaLup then
    (register.filter fun e => e.1 == n).map fun e => .lexical e.2
  else []

def acceptPolicy (q : Agreement) : Bool :=
  (reanalyse q.register q.name q.earlierLoss).contains q.replacement

/-- Vary both putative controllers. No particular value of either is
privileged. This compares all three versions of transfer in B007 and
the rival account based solely on the denotatum. -/
def conventional (q : Agreement) : Prop :=
  q.earlierLoss = .taddhitaLup ∧ ∃ f, (q.name,f) ∈ q.register ∧
    ∀ basis referent, evaluate q.replacement basis referent = f

private def men : Features := ⟨.masculine,.plural⟩
private def river : Features := ⟨.feminine,.singular⟩

theorem independent_iff (p : Policy) (f : Features) :
    (∀ b d, evaluate p b d = f) ↔ p = .lexical f := by
  constructor
  · intro h
    have equal := (h men men).trans (h river river).symm
    cases p with
    | lexical g => exact congrArg Policy.lexical (h men men)
    | byReferent => contradiction
    | transfer g => cases g <;> contradiction
  · rintro rfl _ _
    rfl

private def pancala : Designation := ⟨"pañcāla",0⟩

-- coverage: 1.2.53 | exactInherent | Replace proposed yuktavad transfer for a conventional name by its own gender and number independent of both putative controllers
-- reading: 1.2.53 | exactInherent | Kāśikā and Nyāsa on rejecting the earlier prescription because names have inherent agreement, at the head before ordinary qualifier agreement | Register of names and lexical usage, sense identity, earlier elision analysis and proposed replacement policy | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.53.htm
theorem exactInherent : RuleExact "1.2.53" acceptPolicy conventional := by
  refine ⟨?_, ⟨⟨[(pancala,men)],pancala,.taddhitaLup,.lexical men⟩, rfl⟩,
    ⟨⟨[(pancala,men)],pancala,.taddhitaLup,.transfer .regular⟩, rfl⟩⟩
  intro q
  by_cases h : q.earlierLoss = .taddhitaLup
  · simp only [acceptPolicy, reanalyse, h, beq_self_eq_true, ↓reduceIte,
      List.contains_iff_mem, List.mem_map, List.mem_filter, beq_iff_eq,
      conventional, true_and, independent_iff]
    constructor
    · rintro ⟨⟨n,f⟩,⟨e,hn⟩,he⟩
      change n = q.name at hn
      exact ⟨f,hn ▸ e,he.symm⟩
    · rintro ⟨f,e,he⟩
      exact ⟨(q.name,f),⟨e,rfl⟩,he.symm⟩
  · simp [acceptPolicy, reanalyse, h, conventional]

/-- The replacement persists through arbitrary subsequent qualifier
paths, even when a class noun supplies a different controller. -/
theorem stableAgreement (q : Agreement) (h : acceptPolicy q) :
    ∃ f, (q.name,f) ∈ q.register ∧ ∀ b d (path : List Modifier),
      B007.follow (evaluate q.replacement b d) path = B007.follow f path := by
  obtain ⟨_,f,mem,e⟩ := (exactInherent.iff_spec q).mp h
  exact ⟨f,mem,fun b d path => congrArg (fun g => B007.follow g path) (e b d)⟩


/-! ## 1.2.54

Kāśikā identifies the lup prescriptions under discussion as janapade
lup and varaṇādibhyaś ca, numbered 4.2.81–82 in the pinned text.
Tattvabodhinī explicitly cites those two rules. Nyāsa distinguishes
other names for which a taddhita supplies an audible difference.
Here the nominal stem is available directly with the same sounds.
The full proposed derivation, including both suffix and elision,
is replaced by lexical naming. There is no silent suffixed analysis
left in the resulting history.

We are revising a proposed cāturarthika derivation for a place.
B075.Fact distinguishes all four relations with their respective
bases, including residence and proximity in the familiar examples.
Varaṇādi is an open class supplied by the lexical analysis. The
conveyed list records every motivating connection communicated by
*this designation in this sense*. Nyāsa's direct designation does
not depend on any such motivation. The absence of the one suggested
by the old derivation would be insufficient. A different motivation
would also make the name relational. Ambient facts about the place
and interpretations of homonyms are separate from this list.
Sound fields are stem realizations at the same stage, including any
relevant accent. An overt difference prevents this reanalysis.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
-/

open B075 (Fact)
open B076 (Site)

inductive History where
  | direct (heard : String)
  | derived (heard : String) (relation : Fact) (suffix : String) (loss : Loss)
  deriving DecidableEq

structure Place where
  register : Register
  name : Designation
  kind : Site
  varanadi : Bool
  conveyed : List Fact
  before : History
  result : History × Policy

def reconsider (q : Place) : List (History × Policy) :=
  match q.before with
  | .direct _ => []
  | .derived heard _ _ loss =>
    if (q.kind == .janapada || q.varanadi) && heard == q.name.sound &&
        q.conveyed.isEmpty then
      (reanalyse q.register q.name loss).map fun p => (.direct heard, p)
    else []

def omitLup (q : Place) : Bool := (reconsider q).contains q.result

def Unmotivated (links : List Fact) : Prop :=
  ∀ b, .present b ∉ links ∧ .madeBy b ∉ links ∧ .homeOf b ∉ links ∧ .near b ∉ links

theorem unmotivated_iff (links : List Fact) : links.isEmpty = true ↔ Unmotivated links := by
  cases links with
  | nil => simp [Unmotivated]
  | cons f fs =>
    constructor
    · intro h
      contradiction
    · intro none
      cases f with
      | present b => exact ((none b).1 (by simp)).elim
      | madeBy b => exact ((none b).2.1 (by simp)).elim
      | homeOf b => exact ((none b).2.2.1 (by simp)).elim
      | near b => exact ((none b).2.2.2 (by simp)).elim

def directNaming (q : Place) : Prop :=
  (q.kind = .janapada ∨ q.varanadi) ∧
  Unmotivated q.conveyed ∧
  (∃ f suffix, q.before = .derived q.name.sound f suffix .taddhitaLup) ∧
  ∃ features, (q.name,features) ∈ q.register ∧
    q.result = (.direct q.name.sound, .lexical features)

private def residence : Fact := .homeOf (.plain "paYcAla".toList)
private def district : Place :=
  ⟨[(pancala,men)],pancala,.janapada,false,[],
    .derived "pañcāla" residence "aṇ" .taddhitaLup, (.direct "pañcāla",.lexical men)⟩

theorem policies_iff (r : Register) (n : Designation) (e : Loss) (p : Policy) :
    p ∈ reanalyse r n e ↔ e = .taddhitaLup ∧ ∃ f, (n,f) ∈ r ∧ p = .lexical f := by
  have h := exactInherent.iff_spec ⟨r,n,e,p⟩
  simpa only [acceptPolicy, List.contains_iff_mem, conventional, independent_iff] using h

-- coverage: 1.2.54 | exactDispense | Discard the proposed taddhita and its lup together for a directly established place name with no motivating link of any of the four kinds and no audible difference
-- reading: 1.2.54 | exactDispense | Kāśikā and Tattvabodhinī on janapada and varaṇādi, with Nyāsa on both the absence of communicated motivation and the absence of a sound contrast | Proposed cāturarthika history, place classification, open varaṇādi membership, stem realizations, lexical register and semantic content | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.54.htm
theorem exactDispense : RuleExact "1.2.54" omitLup directNaming := by
  refine ⟨?_, ⟨district,rfl⟩,
    ⟨{district with result := (district.before, .lexical men)},rfl⟩⟩
  intro q
  cases h : q.before with
  | direct w => simp [omitLup, reconsider, h, directNaming]
  | derived w r a e =>
    simp only [omitLup, List.contains_iff_mem, reconsider, h, directNaming,
      History.derived.injEq]
    split
    · rename_i guard
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, unmotivated_iff] at guard
      obtain ⟨⟨place,hw⟩, notConveyed⟩ := guard
      subst w
      simp only [List.mem_map, policies_iff]
      constructor
      · rintro ⟨p,⟨loss,f,mem,rfl⟩,out⟩
        exact ⟨place,notConveyed,⟨r,a,trivial,rfl,rfl,loss⟩,f,mem,out.symm⟩
      · rintro ⟨_,_,⟨_,_,_,_,_,loss⟩,f,mem,out⟩
        exact ⟨.lexical f,⟨loss,f,mem,rfl⟩,out.symm⟩
    · rename_i blocked
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨place,none,⟨_,_,hw,_,_,_⟩,_⟩
      apply blocked
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, unmotivated_iff]
      exact ⟨⟨place,hw⟩,none⟩

/-- Any motivating link prevents the direct account, independently of
the relation suggested in the earlier analysis. -/
theorem any_link_blocks (q : Place) {f : Fact} (h : f ∈ q.conveyed) :
    reconsider q = [] := by
  have e : q.conveyed.isEmpty = false := by
    cases p : q.conveyed with
    | nil => simp [p] at h
    | cons x xs => rfl
  cases old : q.before <;> simp [reconsider,old,e]

theorem conveyed_blocks (q : Place) {heard suffix : String} {f : Fact} {loss : Loss}
    (_e : q.before = .derived heard f suffix loss) (h : f ∈ q.conveyed) :
    reconsider q = [] := any_link_blocks q h

/-- The old proposal for Pañcāla invokes residence. Either of these
other readings suffices to prevent replacing it with a direct name. -/
example : omitLup {district with conveyed := [.madeBy (.plain "paYcAla".toList)]} = false ∧
    omitLup {district with conveyed := [.present (.plain "paYcAla".toList)]} = false := by
  exact ⟨rfl,rfl⟩


/-! ## 1.2.55

A necessary connection predicts non-use when it is absent. A use
of the same name for the same place without that connection refutes
the relational account and leaves the conventional account available.
Separate this absence in the world from non-expression in 1.2.54.

A situation contains complete information about the relevant links
for the places under discussion. Attestations are positive evidence
only. Silence in the record is never counted as non-use. Eligibility
for designation is an arbitrary predicate on situations and names,
with no finite bound on possible predicates or future situations.
Rejection concerns the proposed necessary relation. The converse
does not infer that the relation is necessary from lack of a recorded
counterexample. -/

abbrev Situation := List (Nat × Fact)

structure Attestation where
  situation : Situation
  names : List Designation

structure Challenge where
  name : Designation
  relation : Fact
  history : List Attestation

def contradicts (q : Challenge) : Bool :=
  q.history.any fun a =>
    a.names.contains q.name &&
      !a.situation.contains (q.name.denotation,q.relation)

abbrev Usage := Situation → Designation → Prop

def accommodates (records : List Attestation) (u : Usage) : Prop :=
  ∀ a ∈ records, ∀ n ∈ a.names, u a.situation n

/-- The conditional prediction of adarśanam in this argument is
non-usage, distinct from affix elision. -/
def predictsNonUse (n : Designation) (r : Fact) (u : Usage) : Prop :=
  ∀ s, (n.denotation,r) ∉ s → ¬u s n

def defeatsNecessity (q : Challenge) : Prop :=
  ¬∃ u : Usage, accommodates q.history u ∧ predictsNonUse q.name q.relation u

theorem witness_iff (q : Challenge) : contradicts q = true ↔
    ∃ a ∈ q.history, q.name ∈ a.names ∧ (q.name.denotation,q.relation) ∉ a.situation := by
  simp [contradicts, List.any_eq_true]

def compatible (n : Designation) (r : Fact) : Usage :=
  fun s n' => n' = n → (n.denotation,r) ∈ s

/-- This usage is the largest extension compatible with a necessary
connection. It imposes no condition on homonyms naming other places. -/
theorem largest (n : Designation) (r : Fact) (u : Usage) :
    predictsNonUse n r u ↔ ∀ s w, u s w → compatible n r s w := by
  constructor
  · intro h s w used same
    subst w
    exact Decidable.byContradiction (fun missing => h s missing used)
  · intro h s missing used
    exact missing (h s n used rfl)

-- coverage: 1.2.55 | exactNonUse | A recorded use without the postulated connection refutes exactly the accounts requiring non-use in its absence
-- reading: 1.2.55 | exactNonUse | Kāśikā and Nyāsa on non-use as the counterfactual prediction of a necessary motivating relation | Candidate name and referent, hypothesized relation, positive attestations with complete situation facts for that relation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.55.htm
theorem exactNonUse : RuleExact "1.2.55" contradicts defeatsNecessity := by
  refine ⟨?_,
    ⟨⟨pancala,residence,[⟨[(0,residence)],[pancala]⟩,⟨[],[pancala]⟩]⟩,rfl⟩,
    ⟨⟨pancala,residence,[⟨[(0,residence)],[pancala]⟩,⟨[],[]⟩]⟩,rfl⟩⟩
  intro q
  rw [witness_iff]
  constructor
  · rintro ⟨a,ha,attested,missing⟩ ⟨u,hu,prediction⟩
    exact prediction a.situation missing (hu a ha q.name attested)
  · intro refuted
    by_cases witness : contradicts q = true
    · exact (witness_iff q).mp witness
    exfalso
    apply refuted
    refine ⟨compatible q.name q.relation, ?_, (largest _ _ _).mpr (fun _ _ h => h)⟩
    intro a ha n hn same
    subst n
    exact Decidable.byContradiction (fun missing =>
      witness ((witness_iff q).mpr ⟨a,ha,hn,missing⟩))

/-- Any recorded designation remains usable without a relational
precondition. This supplies the contrasting convention-only account
even when the proposed relational account is impossible. -/
def byConvention (records : List Attestation) : Usage :=
  fun _ n => ∃ a ∈ records, n ∈ a.names

theorem persistence (records : List Attestation) :
    accommodates records (byConvention records) ∧
    ∀ s t n, byConvention records s n ↔ byConvention records t n := by
  exact ⟨fun a h _ hn => ⟨a,h,hn⟩, fun _ _ _ => Iff.rfl⟩


/-! ## 1.2.56–57

Kāśikā's aśiṣyam retracts *teaching* a semantic convention. Nyāsa
at 1.2.56 stresses the variety of meaning contributions, including
derivatives retaining the base sense. Consequently these instructions
cannot be used to assign every compound the denotation of its head
or every derivative that of its suffix. At 1.2.57 tulya carries over
the same reason. The immediate topics are time and semantic
subordination. The illustrative analogies to further prescriptions
do not make these a ban on technical definitions of upasarjana.

Here a proposed interpretation can require several judgments. Each
judgment specifies both the matter at issue and a candidate reading
in context. Its truth may be supported by ordinary understanding or
claimed as a grammatical stipulation. The operation revises the
evidence required for those judgments. For the matters in the text,
only ordinary understanding is authoritative. No stipulated meaning
can veto a reading supported by usage or supply a missing warrant.
All unrelated requirements are preserved, even in a mixed derivation.

The reference test quantifies over *all* interpretations of the two
sources. It neither presumes that a speaker's understanding follows
a proposed definition nor requires a disagreement in actual speech.
For instance understanding rājapuruṣa as the king's man and aupagava
as Upagu's descendant may very well agree with a proposed gloss.
Whether speakers accept any particular reading, where their day
begins and who is subordinate in their village are empirical matters.
The rules concern the authority for those answers.
-/

inductive Matter where
  /-- Proposed semantic contribution of a compound's principal member
  together with its dependents. -/
  | compoundMeaning (head : String) (dependents : List String)
  /-- Proposed interpretation through a base and its affix. -/
  | affixedMeaning (basis suffix : String)
  | timeSense (expression : String)
  | relativeStatus (participant whole : String)
  | technicalDesignation (term : String)
  | other (issue : String)
  deriving DecidableEq

/-- Context and reading are arbitrary semantic identifiers, e.g.
different possible responses to a request to bring someone. -/
structure Judgment where
  topic : Matter
  context : Nat
  reading : Nat
  deriving DecidableEq

structure Requirements where
  ordinary : List Judgment
  stipulated : List Judgment

structure Revision where
  before : Requirements
  after : Requirements

inductive Argument where
  | composition | extension
  deriving DecidableEq

def concerns : Argument → Matter → Bool
  | .composition, .compoundMeaning .. | .composition, .affixedMeaning .. => true
  | .extension, .timeSense .. | .extension, .relativeStatus .. => true
  | _, _ => false

def revise (a : Argument) (r : Requirements) : Requirements :=
  let relevant := fun j : Judgment => concerns a j.topic
  ⟨r.ordinary ++ r.stipulated.filter relevant,
   r.stipulated.filter (fun j => !relevant j)⟩

/-- Lists express conjunctions. Their order and duplicates have no
significance. We check both inclusions without bounding list size. -/
def same (xs ys : List Judgment) : Bool :=
  xs.all ys.contains && ys.all xs.contains

def checkRevision (a : Argument) (q : Revision) : Bool :=
  let r := revise a q.before
  q.before.stipulated.any (fun j => concerns a j.topic) &&
    same r.ordinary q.after.ordinary && same r.stipulated q.after.stipulated

abbrev Evidence := Judgment → Prop

def sufficient (r : Requirements) (usage teaching : Evidence) : Prop :=
  (∀ j ∈ r.ordinary, usage j) ∧ (∀ j ∈ r.stipulated, teaching j)

def usageAlone (topic : Matter → Prop) (q : Revision) : Prop :=
  (∃ j ∈ q.before.stipulated, topic j.topic) ∧
  ∀ usage teaching : Evidence, sufficient q.after usage teaching ↔
    (∀ j ∈ q.before.ordinary, usage j) ∧
    (∀ j ∈ q.before.stipulated, topic j.topic → usage j) ∧
    (∀ j ∈ q.before.stipulated, ¬topic j.topic → teaching j)

theorem same_iff (xs ys : List Judgment) :
    same xs ys = true ↔ (∀ j ∈ xs, j ∈ ys) ∧ (∀ j ∈ ys, j ∈ xs) := by
  simp [same, List.all_eq_true]

theorem semantic_equivalence (r s : Requirements) :
    (same r.ordinary s.ordinary && same r.stipulated s.stipulated) = true ↔
      ∀ u g, sufficient s u g ↔ sufficient r u g := by
  rw [Bool.and_eq_true, same_iff, same_iff]
  constructor
  · rintro ⟨⟨us,su⟩,⟨gs,sg⟩⟩ u g
    exact ⟨fun h => ⟨fun j m => h.1 j (us j m),fun j m => h.2 j (gs j m)⟩,
      fun h => ⟨fun j m => h.1 j (su j m),fun j m => h.2 j (sg j m)⟩⟩
  · intro h
    have hs := (h (· ∈ s.ordinary) (· ∈ s.stipulated)).mp
      ⟨fun _ m => m, fun _ m => m⟩
    have hr := (h (· ∈ r.ordinary) (· ∈ r.stipulated)).mpr
      ⟨fun _ m => m, fun _ m => m⟩
    exact ⟨⟨hs.1,hr.1⟩,⟨hs.2,hr.2⟩⟩

theorem revision_iff (a : Argument) (topic : Matter → Prop)
    (h : ∀ t, concerns a t = true ↔ topic t) (q : Revision) :
    checkRevision a q = true ↔ usageAlone topic q := by
  unfold checkRevision usageAlone
  rw [Bool.and_assoc, Bool.and_eq_true, List.any_eq_true, semantic_equivalence]
  simp only [h]
  apply and_congr_right'
  apply forall_congr'
  intro u
  apply forall_congr'
  intro g
  apply iff_congr Iff.rfl
  simp [sufficient, revise, List.forall_mem_append, List.forall_mem_filter,
    h, Bool.eq_false_iff, and_assoc, or_imp, forall_and]

def semanticComposition (m : Matter) : Prop :=
  (∃ h ds, m = .compoundMeaning h ds) ∨ (∃ b a, m = .affixedMeaning b a)

def ordinaryTimeOrStatus (m : Matter) : Prop :=
  (∃ e, m = .timeSense e) ∨ (∃ x y, m = .relativeStatus x y)

private def kingsMan : Judgment := ⟨.compoundMeaning "puruṣa" ["rājan"],0,1⟩
private def descendant : Judgment := ⟨.affixedMeaning "upagu" "aṇ",1,2⟩
private def today : Judgment := ⟨.timeSense "adya",2,3⟩
private def subordinate : Judgment := ⟨.relativeStatus "vayam" "grāma",3,4⟩
private def technical : Judgment := ⟨.technicalDesignation "upasarjana",4,5⟩

-- coverage: 1.2.56 | exactOrdinaryMeaning | Withdraw grammatical stipulations about meaning through compound heads or base-affix composition and take ordinary usage alone as authority
-- reading: 1.2.56 | exactOrdinaryMeaning | Kāśikā and Nyāsa on aśiṣyam as rejection of the earlier semantic prescriptions, leaving different kinds of meaning contribution possible | Arbitrary candidate interpretations in context and their proposed requirements of usage and grammatical instruction | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.56.htm
theorem exactOrdinaryMeaning : RuleExact "1.2.56" (checkRevision .composition)
    (usageAlone semanticComposition) := by
  refine ⟨revision_iff _ _ ?_,
    ⟨⟨⟨[],[kingsMan,descendant]⟩,⟨[descendant,kingsMan],[]⟩⟩,rfl⟩,
    ⟨⟨⟨[],[kingsMan,descendant]⟩,⟨[kingsMan],[descendant]⟩⟩,rfl⟩⟩
  intro t
  cases t <;> simp [concerns,semanticComposition]

-- coverage: 1.2.57 | exactOrdinaryTime | Extend the same withdrawal to the meaning of temporal expressions and ordinary subordination while preserving technical definitions
-- reading: 1.2.57 | exactOrdinaryTime | Kāśikā and Nyāsa on tulya carrying the previous warrant, restricted to the two expressly named topics | Candidate interpretations in context, semantic and technical senses distinguished and proposed requirements of usage and instruction | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.57.htm
theorem exactOrdinaryTime : RuleExact "1.2.57" (checkRevision .extension)
    (usageAlone ordinaryTimeOrStatus) := by
  refine ⟨revision_iff _ _ ?_,
    ⟨⟨⟨[],[today,subordinate,technical]⟩,⟨[today,subordinate],[technical]⟩⟩,rfl⟩,
    ⟨⟨⟨[],[today,subordinate,technical]⟩,⟨[today,subordinate,technical],[]⟩⟩,rfl⟩⟩
  intro t
  cases t <;> simp [concerns,ordinaryTimeOrStatus]


/-- In every proposed revision that satisfies the reference test, a
targeted stipulation really disappears. Adding an appeal to usage
while keeping the old prerequisite cannot meet the test. -/
theorem withdrawn {t : Matter → Prop} {q : Revision} (h : usageAlone t q)
    {j : Judgment} (old : j ∈ q.before.stipulated) (focus : t j.topic) :
    j ∈ q.after.ordinary ∧ j ∉ q.after.stipulated := by
  constructor
  · have necessary := (h.2 (· ∈ q.after.ordinary) (· ∈ q.after.stipulated)).mp
      ⟨fun _ m => m, fun _ m => m⟩
    exact necessary.2.1 j old focus
  · have enough := (h.2 (fun _ => True) (fun x => ¬ t x.topic)).mpr
      ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ hn => hn⟩
    intro stillRequired
    exact enough.2 j stillRequired focus

/-- The two extensions can be applied to a mixed set of interpretations.
The technical sense survives both withdrawals. -/
example :
    let old : Requirements :=
      ⟨[],[kingsMan,today,technical,descendant,subordinate]⟩
    let middle := revise .composition old
    let final := revise .extension middle
    final.ordinary = [kingsMan,descendant,today,subordinate] ∧
      final.stipulated = [technical] := by
  exact ⟨rfl,rfl⟩

end Panini.Certified.UsageLimits
