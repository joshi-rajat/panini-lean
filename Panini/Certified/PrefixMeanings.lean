import Panini.RuleExact

/-!
# Nominal bases and the meanings of their extensions

The output is the **operation on the current base**. An insertion
retains the entire base and appends the named taddhita with its markers.
The exceptional paired edit for eka replaces the base first. The
alternative `plain` uses the unextended expression (possibly a phrase).
An empty list denies this particular rule any contribution.

Reading: Jayāditya's Kāśikā, fifth book, fourth pāda
(https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/). Its discussion at 5.4.7 lists the
obligatory groups including 6, 9 and 11 up to but excluding 21. See
also 5.4.10 on the force of the intervening rule and 5.4.23 and 39 on
the continuing option of 4.1.82. These choices matter independently of
the later phonetic realizations of the suffixes.

Lexical keys are identities of entries, never tests of printed suffixes.
The rest categories take in every entry outside the named distinctions.
An analysis supplies the sense of the base and the requested sense as
identifiers in the same space. Their equality, not equality of gender
or number, is tested in the svārtha rules (cf. 5.4.14).
-/
namespace Panini.Certified.PrefixMeanings

inductive Suffix where
  | kan | kha | cha | amuLong | amuShort | thak | aNy | aN
  | krtvasuc | suc | dha | mayat | nya | yat | tal | ka | tikan | other
  deriving DecidableEq, Repr

inductive Edit where
  | append (affix : Suffix)
  | plain
  | sakrtSuc
  deriving DecidableEq, Repr

private def offer (xs : List Edit) (e : Edit) : Bool := xs.contains e

private theorem offer_iff (xs : List Edit) (e : Edit) :
    offer xs e = true ↔ e ∈ xs := by simp [offer]

inductive Entry where
  | brhati | asadaksa | asitangu | alamkarman | alampurusa
  | anugadin | visarin | ananta | avasatha | itiHa | bhesaja
  | atithi | deva | avi | lohita | kala | vac | karman | osadhi | mrd | other
  deriving DecidableEq, Repr

/-- Relevant readings of the analyzed base. In particular `classItself`
is jāti reference, as opposed to the individual exemplifying it.
Speech transmission is analyzed separately from these lexical senses. -/
inductive Meaning where
  | covering | direction | classBearer | classItself | equivalentRank | location
  | fish | tradition | jewel | colour | other
  deriving DecidableEq, Repr

inductive Last where
  | adhi | jati | sthana | devata | other
  deriving DecidableEq, Repr

inductive Structure where
  | tatpurusa | bahuvrihi | other
  deriving DecidableEq, Repr

/-- The ending can be a final lexical member, a root or a suffix.
The analysis distinguishes identities across homophonous formations.
The class `member` includes any last lexical constituent under a supplied
analysis, with a separate compound structure where relevant. -/
inductive Origin where
  | member (w : Last) (kind : Structure)
  | anc
  | nac
  | inun
  | other
  deriving DecidableEq, Repr

structure Nominal where
  word : Entry
  sense : Meaning
  output : Edit
  origin : Origin := .other
  sourceId : Nat := 0
  resultId : Nat := 0
  feminine : Bool := false
  deriving Repr

def self (q : Nominal) : Prop := q.resultId = q.sourceId

private def derive (choices : Nominal → List Edit) (q : Nominal) : Bool :=
  if q.sourceId == q.resultId then offer (choices q) q.output else false

private theorem derive_iff (f : Nominal → List Edit) (q : Nominal) :
    derive f q = true ↔ self q ∧ q.output ∈ f q := by
  simp [derive, self, offer_iff, @eq_comm Nat q.resultId q.sourceId]

/-- Lexical selection for obligatory and optional one-suffix rules.
A named lexical match cannot be made by a longer expression merely
ending in the same sound sequence. -/
private def lexical (words : List Entry) (s : Suffix) (optional : Bool)
    (q : Nominal) : List Edit :=
  if words.contains q.word then
    if optional then [.append s, .plain] else [.append s]
  else []

private def bare (w : Entry) (e : Edit) : Nominal :=
  {word := w, sense := .other, output := e}

def covering := derive fun q =>
  if q.sense == .covering then lexical [.brhati] .kan false q else []

def coveringSpec (q : Nominal) : Prop :=
  self q ∧ q.word = .brhati ∧ q.sense = .covering ∧ q.output = .append .kan

-- coverage: 5.4.6 | exactCover | Obligatory svārtha kan for bṛhatī in the covering sense alone.
-- reading: 5.4.6 | exactCover | Kāśikā stops the preceding prohibition, excludes the meter and specifies obligation at 5.4.7 | Lexical identity, referential sense and intended meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactCover : RuleExact "5.4.6" covering coveringSpec := by
  constructor
  · intro q
    simp [covering, derive_iff, lexical, coveringSpec, and_left_comm, and_assoc, and_comm]
  · exact ⟨{bare .brhati (.append .kan) with sense := .covering}, by decide⟩
  · exact ⟨bare .brhati (.append .kan), by decide⟩

/-- The four named compounds are the analyses of aṣaḍakṣa (the
bahuvrīhi), āśitaṅgu (with mum), alaṃkarman and alaṃpuruṣa.
The productive adhi class is the tatpuruṣa with final adhi. -/
def fixedKha := derive fun q =>
  match q.origin with
  | .member .adhi .tatpurusa => [.append .kha]
  | _ => lexical [.asadaksa, .asitangu, .alamkarman, .alampurusa] .kha false q

def fixedSpec (q : Nominal) : Prop :=
  self q ∧ (q.word = .asadaksa ∨ q.word = .asitangu ∨ q.word = .alamkarman ∨
    q.word = .alampurusa ∨ q.origin = .member .adhi .tatpurusa) ∧
    q.output = .append .kha

-- coverage: 5.4.7 | exactFixedKha | Obligatory kha with the four named bases and with the productive class ending in adhi.
-- reading: 5.4.7 | exactFixedKha | Kāśikā reads adhi as the last member of the tatpuruṣa and takes kha as compulsory here | Whole-entry identity, compound analysis and sense identities | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactFixedKha : RuleExact "5.4.7" fixedKha fixedSpec := by
  constructor
  · intro q
    rw [fixedKha, derive_iff, fixedSpec]
    split
    · simp_all
    · simp_all [lexical, or_assoc]
  · exact ⟨{bare .other (.append .kha) with origin := .member .adhi .tatpurusa}, by decide⟩
  · exact ⟨bare .asadaksa .plain, by decide⟩

def variableKha := derive fun q =>
  if q.origin == .anc then
    if q.feminine && q.sense == .direction then [] else [.plain, .append .kha]
  else []

def ancSpec (q : Nominal) : Prop :=
  self q ∧ q.origin = .anc ∧ (q.sense = .direction → q.feminine = false) ∧
    (q.output = .append .kha ∨ q.output = .plain)

-- coverage: 5.4.8 | exactAnc | Optional svārtha kha for añc-final bases excluding exactly the feminine directional use.
-- reading: 5.4.8 | exactAnc | Kāśikā keeps both non-directional feminines and non-feminine direction expressions | Final derivational root, direction sense, feminine use and intended meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactAnc : RuleExact "5.4.8" variableKha ancSpec := by
  constructor
  · intro q
    by_cases h : q.sense = .direction <;>
      simp [variableKha, derive_iff, ancSpec, h, or_comm]
  · exact ⟨{bare .other .plain with origin := .anc, feminine := true}, by decide⟩
  · exact ⟨{bare .other (.append .kha) with
      origin := .anc, sense := .direction, feminine := true}, by decide⟩

private def finalMember : Origin → Option Last
  | .member w _ => some w
  | _ => none

private theorem member_iff (o : Origin) (w : Last) :
    finalMember o = some w ↔ ∃ k, o = .member w k := by
  cases o <;> simp [finalMember]

def bearer := derive fun q =>
  if finalMember q.origin == some .jati && q.sense == .classBearer
  then [.append .cha] else []

def bearerSpec (q : Nominal) : Prop :=
  self q ∧ (∃ k, q.origin = .member .jati k) ∧
    q.sense = .classBearer ∧ q.output = .append .cha

-- coverage: 5.4.9 | exactBearer | Obligatory cha on jāti-final bases denoting the bearer of the class.
-- reading: 5.4.9 | exactBearer | Kāśikā construes bandhu as an individual manifesting that class, with obligation between the two options | Final member analysis, reference to bearer or class and meaning identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactBearer : RuleExact "5.4.9" bearer bearerSpec := by
  constructor
  · intro q
    simp [bearer, derive_iff, bearerSpec, member_iff, and_assoc]
  · exact ⟨{bare .other (.append .cha) with
      origin := .member .jati .other, sense := .classBearer}, by decide⟩
  · exact ⟨{bare .other (.append .cha) with
      origin := .member .jati .other, sense := .classItself}, by decide⟩

def peer := derive fun q =>
  if q.sense == .equivalentRank && q.origin == .member .sthana .bahuvrihi
  then [.plain, .append .cha] else []

def peerSpec (q : Nominal) : Prop :=
  self q ∧ q.origin = .member .sthana .bahuvrihi ∧ q.sense = .equivalentRank ∧
    (q.output = .append .cha ∨ q.output = .plain)

-- coverage: 5.4.10 | exactPeer | Optional cha when the sthāna-final bahuvrīhi expresses equivalence of position.
-- reading: 5.4.10 | exactPeer | Kāśikā takes sasthāna as tulya and excludes the ordinary location tatpuruṣa | Compound structure, final lexical member, comparison sense and meaning identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactPeer : RuleExact "5.4.10" peer peerSpec := by
  constructor
  · intro q
    simp [peer, derive_iff, peerSpec, and_assoc, and_left_comm, and_comm, or_comm]
  · exact ⟨{bare .other .plain with
      origin := .member .sthana .bahuvrihi, sense := .equivalentRank}, by decide⟩
  · exact ⟨{bare .other (.append .cha) with
      origin := .member .sthana .tatpurusa, sense := .location}, by decide⟩

/-! ## Degree expressions
These are properties of the base *before* tarap or tamap.
One base can have several properties. The compared feature can be
transferred to a substance, in which case neither rule applies. -/

inductive Feature where
  | kim | endsE | tin | indeclinable | other
  deriving DecidableEq, Repr

inductive DegreeEnd where
  | tarap | tamap | other
  deriving DecidableEq, Repr

inductive Comparison where
  | action | quality | substance | other
  deriving DecidableEq, Repr

structure Degree where
  base : Nominal
  features : List Feature
  ending : DegreeEnd
  comparison : Comparison
  vedic : Bool

private def degreeSteps (vedicExtension : Bool) (q : Degree) : List Edit :=
  if q.ending != .other &&
      q.features.any (fun f => f != .other) &&
      [Comparison.action, .quality].contains q.comparison then
    if vedicExtension then
      if q.vedic then [.append .amuShort, .append .amuLong] else []
    else [.append .amuLong]
  else []

def compareRun (extend : Bool) (q : Degree) : Bool :=
  derive (fun _ => degreeSteps extend q) q.base

def degreeDomain (q : Degree) : Prop :=
  self q.base ∧ (q.ending = .tarap ∨ q.ending = .tamap) ∧
    (.kim ∈ q.features ∨ .endsE ∈ q.features ∨ .tin ∈ q.features ∨
     .indeclinable ∈ q.features) ∧
    (q.comparison = .action ∨ q.comparison = .quality)

private theorem fourBases (fs : List Feature) :
    fs.any (fun f => f != .other) = true ↔
    (.kim ∈ fs ∨ .endsE ∈ fs ∨ .tin ∈ fs ∨ .indeclinable ∈ fs) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨f,h,t⟩
    cases f <;> simp_all
  · rintro (h | h | h | h) <;> exact ⟨_,h,rfl⟩

private theorem comparison_iff (b : Bool) (q : Degree) :
    compareRun b q = true ↔ degreeDomain q ∧
    q.base.output ∈ (if b then
        if q.vedic then [.append .amuShort, .append .amuLong] else []
      else [.append .amuLong]) := by
  have he : (q.ending != .other) = true ↔
      q.ending = .tarap ∨ q.ending = .tamap := by cases q.ending <;> decide
  simp only [compareRun, derive_iff, degreeDomain, degreeSteps, Bool.and_eq_true,
    he, fourBases, List.contains_iff_mem]
  simp [and_assoc]

def longSpec (q : Degree) : Prop :=
  degreeDomain q ∧ q.base.output = .append .amuLong

-- coverage: 5.4.11 | exactLong | Append āmu to a qualifying gha-final action or quality comparison, excluding substance comparisons.
-- reading: 5.4.11 | exactLong | Kāśikā on the four underlying classes, with gha as tarap or tamap under 1.1.22, before 5.4.12 | Features before gha, current final suffix, locus of degree and sense identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactLong : RuleExact "5.4.11" (compareRun false) longSpec := by
  constructor
  · intro q
    simp [comparison_iff, longSpec]
  · exact ⟨⟨bare .other (.append .amuLong), [.tin], .tarap, .action, false⟩, by decide⟩
  · exact ⟨⟨bare .other (.append .amuLong), [.tin], .tarap, .substance, false⟩, by decide⟩

def vedicSpec (q : Degree) : Prop :=
  degreeDomain q ∧ q.vedic ∧
    (q.base.output = .append .amuShort ∨ q.base.output = .append .amuLong)

-- coverage: 5.4.12 | exactVedic | Both short amu and long āmu on the same gha expressions in Vedic.
-- reading: 5.4.12 | exactVedic | Kāśikā reads ca as retaining the longer formation alongside the new short ending | Register, properties of the base before gha, final affix, comparison and sense identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactVedic : RuleExact "5.4.12" (compareRun true) vedicSpec := by
  constructor
  · intro q
    simp [comparison_iff, vedicSpec]
  · exact ⟨⟨bare .other (.append .amuShort), [.indeclinable], .tarap, .quality, true⟩, by decide⟩
  · exact ⟨⟨bare .other (.append .amuShort), [.indeclinable], .tarap, .quality, false⟩, by decide⟩

/-! ## Word identity and productive kṛt endings -/

def follower := derive (lexical [.anugadin] .thak false)

def followerSpec (q : Nominal) : Prop :=
  q.word = .anugadin ∧ self q ∧ q.output = .append .thak

-- coverage: 5.4.13 | exactFollower | Svārtha ṭhak is obligatory after the lexical anugādin.
-- reading: 5.4.13 | exactFollower | Kāśikā takes anugādin as the entry meaning one who repeats after another, within the obligatory group | Lexical analysis and source and target sense identities | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactFollower : RuleExact "5.4.13" follower followerSpec := by
  constructor
  · intro q
    simp [follower, derive_iff, lexical, followerSpec, and_left_comm]
  · exact ⟨bare .anugadin (.append .thak), by decide⟩
  · exact ⟨bare .anugadin .plain, by decide⟩

private def fromKrt (a : Origin) (q : Nominal) : List Edit :=
  if q.origin == a then
    match a with
    | .nac => if q.feminine then [.append .aNy] else []
    | .inun => [.append .aN]
    | _ => []
  else []

def nac := derive (fromKrt .nac)
def inun := derive (fromKrt .inun)

def nacSpec (q : Nominal) : Prop :=
  self q ∧ q.origin = .nac ∧ q.feminine ∧ q.output = .append .aNy

-- coverage: 5.4.14 | exactNac | Obligatory añ after ṇac for a feminine result, with meaning preserved.
-- reading: 5.4.14 | exactNac | Kāśikā takes feminine as an explicit restriction on the new formation even with a feminine input under 3.3.43 | Actual ṇac derivation, intended gender and sense identities | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactNac : RuleExact "5.4.14" nac nacSpec := by
  constructor
  · intro q
    simp [nac, derive_iff, fromKrt, nacSpec]
  · exact ⟨{bare .other (.append .aNy) with origin := .nac, feminine := true}, by decide⟩
  · exact ⟨{bare .other (.append .aNy) with origin := .nac}, by decide⟩

def inunSpec (q : Nominal) : Prop :=
  self q ∧ q.origin = .inun ∧ q.output = .append .aN

-- coverage: 5.4.15 | exactInun | Obligatory svārtha aṇ after inuṇ, without a feminine condition.
-- reading: 5.4.15 | exactInun | Kāśikā on inuṇ of 3.3.44 and aṇ as distinct from añ | Actual final kṛt identity and sense identities | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactInun : RuleExact "5.4.15" inun inunSpec := by
  constructor
  · intro q
    simp [inun, derive_iff, fromKrt, inunSpec]
  · exact ⟨{bare .other (.append .aN) with origin := .inun}, by decide⟩
  · exact ⟨{bare .other (.append .aNy) with origin := .inun}, by decide⟩

def fish := derive fun q =>
  if q.sense == .fish then lexical [.visarin] .aN false q else []

def fishSpec (q : Nominal) : Prop :=
  self q ∧ q.word = .visarin ∧ q.sense = .fish ∧ q.output = .append .aN

-- coverage: 5.4.16 | exactFish | Obligatory aṇ after visārin denoting a fish.
-- reading: 5.4.16 | exactFish | Kāśikā carries forward aṇ, dropping the inuṇ condition, and excludes application to a person | Lexical identity and referential sense, with meaning preserved | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactFish : RuleExact "5.4.16" fish fishSpec := by
  constructor
  · intro q
    simp [fish, derive_iff, fishSpec, lexical, and_left_comm, and_assoc, and_comm]
  · exact ⟨{bare .visarin (.append .aN) with sense := .fish}, by decide⟩
  · exact ⟨bare .visarin (.append .aN), by decide⟩

/-! ## Counting occurrences of an action

A list is a sequence of occurrence tokens, *not* a set. Each token
records its agent and kind. A repeated pair in two positions is two
occurrences with the same analysis. The numeral's denotation is supplied
by the numerical reading upstream. For bahu its lower threshold is
contextual and is not reinterpreted as a fixed integer. A count preserves
its adverbial sense across the edit. An enumeration of nouns for actions
(e.g. pañca pākāḥ) is a different construction. -/

inductive Numeral where
  | eka | dvi | tri | catur | bahu | otherSankhya | nonNumeral
  deriving DecidableEq, Repr

structure Count where
  word : Numeral
  /-- Numerical reading for bahu or another contextual or unlisted
  numeral. The four named cardinals determine their own value. -/
  value : Nat
  events : List (Nat × Nat)
  adverbial : Bool
  nearInTime : Bool
  output : Edit

private def amount (q : Count) : Nat :=
  match q.word with
  | .eka => 1
  | .dvi => 2
  | .tri => 3
  | .catur => 4
  | _ => q.value

private def repeated (q : Count) : Bool :=
  q.adverbial && q.word != .nonNumeral && q.events.length == amount q &&
    match q.events with
    | x :: y :: rest => (y :: rest).all (· == x)
    | _ => false

def agrees (q : Count) : Prop :=
  (q.word = .eka → q.events.length = 1) ∧
  (q.word = .dvi → q.events.length = 2) ∧
  (q.word = .tri → q.events.length = 3) ∧
  (q.word = .catur → q.events.length = 4) ∧
  (q.word = .bahu ∨ q.word = .otherSankhya → q.events.length = q.value)

def repeatedSpec (q : Count) : Prop :=
  q.adverbial ∧ q.word ≠ .nonNumeral ∧ agrees q ∧ 2 ≤ q.events.length ∧
    ∃ agent kind, ∀ e ∈ q.events, e = (agent, kind)

private theorem common (es : List (Nat × Nat)) :
    (match es with
    | x :: y :: rest => (y :: rest).all (· == x)
    | _ => false) = true ↔
    2 ≤ es.length ∧ ∃ a k, ∀ e ∈ es, e = (a,k) := by
  match es with
  | [] | [_] => simp
  | (a,k) :: y :: rest =>
    simp only [List.all_eq_true, beq_iff_eq, List.length_cons]
    constructor
    · exact fun h => ⟨by omega, a, k, fun e he => (List.mem_cons.mp he).elim id (h e)⟩
    · rintro ⟨_, b, l, h⟩ e he
      exact (h _ (List.mem_cons_of_mem _ he)).trans (h _ List.mem_cons_self).symm

private theorem repeat_iff (q : Count) : repeated q = true ↔ repeatedSpec q := by
  simp only [repeated, repeatedSpec, Bool.and_eq_true, common, bne_iff_ne, beq_iff_eq]
  cases h : q.word <;> simp [agrees, amount, h, and_assoc]

def generalCount (q : Count) : Bool :=
  offer (if repeated q then [.append .krtvasuc] else []) q.output

def generalSpec (q : Count) : Prop :=
  repeatedSpec q ∧ q.output = .append .krtvasuc

-- coverage: 5.4.17 | exactCount | General kṛtvasuc for a numeral counting repeated occurrences of one kind of action by one agent.
-- reading: 5.4.17 | exactCount | Kāśikā includes direct and genitive counting but excludes nominal enumeration, before the following special rules | Numeral analysis and contextual value, adverbial function, agent and kind of each occurrence | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactCount : RuleExact "5.4.17" generalCount generalSpec := by
  constructor
  · intro q
    simp [generalCount, offer_iff, generalSpec, repeat_iff]
  · exact ⟨⟨.otherSankhya, 5, List.replicate 5 (3,7), true, false, .append .krtvasuc⟩, by decide⟩
  · exact ⟨⟨.bahu, 2, [(1,2),(3,2)], true, true, .append .krtvasuc⟩, by decide⟩

def smallCount (q : Count) : Bool :=
  if [Numeral.dvi, .tri, .catur].contains q.word
  then offer (if repeated q then [.append .suc] else []) q.output else false

def smallSpec (q : Count) : Prop :=
  repeatedSpec q ∧ (q.word = .dvi ∨ q.word = .tri ∨ q.word = .catur) ∧
    q.output = .append .suc

-- coverage: 5.4.18 | exactSmall | Replace the general kṛtvasuc choice by suc after dvi, tri or catur under the same repetition conditions.
-- reading: 5.4.18 | exactSmall | Kāśikā treats the three named numerals as an exception, not all expressions denoting the same numbers | Numerical identity, event sequence, agent and kind, adverbial use | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactSmall : RuleExact "5.4.18" smallCount smallSpec := by
  constructor
  · intro q
    simp [smallCount, offer_iff, repeat_iff, smallSpec, and_assoc, and_left_comm, and_comm]
  · exact ⟨⟨.dvi, 2, [(1,1),(1,1)], true, false, .append .suc⟩, by decide⟩
  · exact ⟨⟨.tri, 3, [(1,1),(1,1),(1,2)], true, false, .append .suc⟩, by decide⟩

def onceCount (q : Count) : Bool :=
  if q.word == .eka && q.adverbial && q.events.length == 1
  then offer [.sakrtSuc] q.output else false

def onceSpec (q : Count) : Prop :=
  q.word = .eka ∧ q.adverbial ∧ (∃ e, q.events = [e]) ∧ q.output = .sakrtSuc

-- coverage: 5.4.19 | exactOnce | For adverbial eka counting one occurrence, substitute sakṛt for eka and append suc in a single edit.
-- reading: 5.4.19 | exactOnce | Kāśikā dispenses with repetition, excludes ekaḥ pākaḥ and retains suc alongside the replacement | Numeral identity, occurrence sequence and adverbial function | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactOnce : RuleExact "5.4.19" onceCount onceSpec := by
  constructor
  · intro q
    simp [onceCount, onceSpec, offer_iff, List.length_eq_one_iff, and_assoc]
  · exact ⟨⟨.eka, 1, [(1,2)], true, false, .sakrtSuc⟩, by decide⟩
  · exact ⟨⟨.eka, 1, [(1,2)], false, false, .sakrtSuc⟩, by decide⟩

def nearCount (q : Count) : Bool :=
  if repeated q && q.nearInTime && q.word == .bahu
  then offer [.append .dha, .append .krtvasuc] q.output else false

def nearSpec (q : Count) : Prop :=
  repeatedSpec q ∧ q.word = .bahu ∧ q.nearInTime ∧
    (q.output = .append .krtvasuc ∨ q.output = .append .dha)

-- coverage: 5.4.20 | exactNear | Both dhā and kṛtvasuc with bahu for closely spaced repetitions, leaving remote occurrences to the default.
-- reading: 5.4.20 | exactNear | Kāśikā applies temporal proximity to occurrences and takes the alternative to be kṛtvasuc | Numeral and its reading, occurrence roles and kind, adverbial use and temporal spacing | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactNear : RuleExact "5.4.20" nearCount nearSpec := by
  constructor
  · intro q
    simp [nearCount, nearSpec, repeat_iff, offer_iff, and_assoc, and_left_comm, and_comm, or_comm]
  · exact ⟨⟨.bahu, 5, List.replicate 5 (1,7), true, true, .append .dha⟩, by decide⟩
  · exact ⟨⟨.bahu, 5, List.replicate 5 (1,7), true, false, .append .dha⟩, by decide⟩

/-! ## Nominative and dative relations

The two readings of 5.4.21 differ in the denotation of the derivative.
One describes the abundant item itself and the other a host characterized
by the abundance. For purpose the result denotes something intended for
the referent of the dative. Each relation links particular referents in
the analysis, so an unrelated abundance or purpose cannot suffice. -/

inductive CaseRole where
  | nominative | dative | other
  deriving DecidableEq, Repr

inductive Fact where
  | abundant (item : Nat)
  | abundantIn (item host : Nat)
  | forUseOf (thing beneficiary : Nat)
  | other
  deriving DecidableEq, Repr

structure Context where
  base : Nominal
  role : CaseRole
  facts : List Fact

private def optional (s : Suffix) : List Edit := [.append s, .plain]

def plenty (q : Context) : Bool :=
  let x := q.base.sourceId
  let y := q.base.resultId
  if q.role == .nominative &&
      q.facts.any (fun
        | .abundant i => x == i && i == y
        | .abundantIn i j => x == i && y == j
        | _ => false)
  then offer (optional .mayat) q.base.output else false

def plentySpec (q : Context) : Prop :=
  q.role = .nominative ∧
  ((self q.base ∧ .abundant q.base.sourceId ∈ q.facts) ∨
    .abundantIn q.base.sourceId q.base.resultId ∈ q.facts) ∧
  (q.base.output = .append .mayat ∨ q.base.output = .plain)

-- coverage: 5.4.21 | exactPlenty | Optional mayaṭ on a nominative base for an item present in abundance or the host in which it is abundant.
-- reading: 5.4.21 | exactPlenty | Kāśikā explicitly accepts both the svārtha and the locative interpretation, prior to 5.4.22 | Semantically connected case, intended referent and item or host facts | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactPlenty : RuleExact "5.4.21" plenty plentySpec := by
  constructor
  · intro q
    simp [plenty, List.any_eq_true, offer_iff, optional, plentySpec, self, and_assoc]
    intro _ _
    constructor
    · rintro ⟨f, h, t⟩
      cases f with
      | abundant i =>
        simp at t
        exact .inl ⟨(t.1.trans t.2).symm, t.1.symm ▸ h⟩
      | abundantIn i j =>
        simp at t
        exact .inr (by rw [t.1, t.2]; exact h)
      | _ => contradiction
    · rintro (⟨he,h⟩ | h)
      · exact ⟨_, h, by simp [he]⟩
      · exact ⟨_, h, by simp⟩
  · exact ⟨⟨{bare .other (.append .mayat) with resultId := 1},
      .nominative, [.abundantIn 0 1]⟩, by decide⟩
  · exact ⟨⟨{bare .other (.append .mayat) with resultId := 1},
      .nominative, [.abundant 0]⟩, by decide⟩

/-- iti ha is the particle group in its transmission-of-tradition use. -/
def fourWords := derive fun q =>
  if q.word == .itiHa then
    if q.sense == .tradition then optional .nya else []
  else lexical [.ananta, .avasatha, .bhesaja] .nya true q

def fourWordsSpec (q : Nominal) : Prop :=
  self q ∧ (q.word = .ananta ∨ q.word = .avasatha ∨
    (q.word = .itiHa ∧ q.sense = .tradition) ∨ q.word = .bhesaja) ∧
    (q.output = .append .nya ∨ q.output = .plain)

-- coverage: 5.4.23 | exactFour | Optional svārtha ñya after ananta, āvasatha, the traditional iti ha group or bheṣaja.
-- reading: 5.4.23 | exactFour | Kāśikā describes four independent bases and expressly restores the general option without requiring abundance | Lexical or particle-group identity, use of iti ha and sense identities | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactFour : RuleExact "5.4.23" fourWords fourWordsSpec := by
  constructor
  · intro q
    cases h : q.word <;>
      simp [fourWords, derive_iff, fourWordsSpec, optional, lexical, h]
  · exact ⟨{bare .itiHa (.append .nya) with sense := .tradition}, by decide⟩
  · exact ⟨bare .itiHa (.append .nya), by decide⟩

inductive Beneficiary where
  | deity | guest

private def purposeSteps (b : Beneficiary) (q : Context) : List Edit :=
  if q.role == .dative &&
      q.facts.contains (.forUseOf q.base.resultId q.base.sourceId) then
    match b with
    | .deity => if finalMember q.base.origin == some .devata then optional .yat else []
    | .guest => lexical [.atithi] .nya true q.base
  else []

def purpose (b : Beneficiary) (q : Context) : Bool :=
  offer (purposeSteps b q) q.base.output

def isFor (q : Context) : Prop :=
  q.role = .dative ∧ .forUseOf q.base.resultId q.base.sourceId ∈ q.facts

def deitySpec (q : Context) : Prop :=
  isFor q ∧ (∃ k, q.base.origin = .member .devata k) ∧
    (q.base.output = .append .yat ∨ q.base.output = .plain)

-- coverage: 5.4.24 | exactDeity | Optional yat for what is intended for the referent of a devatā-final dative.
-- reading: 5.4.24 | exactDeity | Kāśikā construes the entire devatā-final prātipadika as a dative in the purpose relation | Final lexical member, case role, referents and directed purpose relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactDeity : RuleExact "5.4.24" (purpose .deity) deitySpec := by
  constructor
  · intro q
    simp [purpose, offer_iff, purposeSteps, optional, deitySpec, member_iff, isFor]
  · exact ⟨⟨{bare .other (.append .yat) with
      origin := .member .devata .tatpurusa, resultId := 7},
      .dative, [.forUseOf 7 0]⟩, by decide⟩
  · exact ⟨⟨{bare .other (.append .yat) with
      origin := .member .devata .tatpurusa, resultId := 7},
      .dative, [.forUseOf 0 7]⟩, by decide⟩

def guestSpec (q : Context) : Prop :=
  isFor q ∧ q.base.word = .atithi ∧
    (q.base.output = .append .nya ∨ q.base.output = .plain)

-- coverage: 5.4.26 | exactGuest | Optional ñya for something meant for a guest named by dative atithi.
-- reading: 5.4.26 | exactGuest | Kāśikā continues the purpose relation and changes both the lexical condition and the suffix | Dative case role, atithi identity, referents and intended use | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactGuest : RuleExact "5.4.26" (purpose .guest) guestSpec := by
  constructor
  · intro q
    simp [purpose, offer_iff, purposeSteps, lexical, guestSpec, isFor]
  · exact ⟨⟨{bare .atithi (.append .nya) with resultId := 7},
      .dative, [.forUseOf 7 0]⟩, by decide⟩
  · exact ⟨⟨{bare .atithi (.append .yat) with resultId := 7},
      .dative, [.forUseOf 7 0]⟩, by decide⟩

/-! ## Return to svārtha -/
private theorem optionalEntry (w : Entry) (s : Suffix) (q : Nominal) :
    derive (lexical [w] s true) q = true ↔
    self q ∧ q.word = w ∧ (q.output = .append s ∨ q.output = .plain) := by
  simp [derive_iff, lexical]

def deva := derive (lexical [.deva] .tal true)
def devaSpec (q : Nominal) : Prop :=
  self q ∧ q.word = .deva ∧ (q.output = .append .tal ∨ q.output = .plain)

-- coverage: 5.4.27 | exactDeva | Optional svārtha tal for deva, no dative restriction.
-- reading: 5.4.27 | exactDeva | Kāśikā ends tādarthya and illustrates identity of reference despite the change of gender in devatā | Lexical identity and intended meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactDeva : RuleExact "5.4.27" deva devaSpec := by
  exact ⟨optionalEntry .deva .tal, ⟨bare .deva (.append .tal), by decide⟩,
    ⟨{bare .deva (.append .tal) with resultId := 1}, by decide⟩⟩

def avi := derive (lexical [.avi] .ka true)
def aviSpec (q : Nominal) : Prop :=
  self q ∧ q.word = .avi ∧ (q.output = .append .ka ∨ q.output = .plain)

-- coverage: 5.4.28 | exactAvi | Optional svārtha ka after avi, distinct from kan.
-- reading: 5.4.28 | exactAvi | Kāśikā treats avika as referring to the same avi, before the kan group | Whole lexical entry, sense identities and proposed marked suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactAvi : RuleExact "5.4.28" avi aviSpec := by
  exact ⟨optionalEntry .avi .ka, ⟨bare .avi (.append .ka), by decide⟩,
    ⟨bare .avi (.append .kan), by decide⟩⟩

/-! ## A jewel, a passing colour, or the result of dyeing

A colour is temporary if it can cease while its bearer persists.
Dyeing with lac etc. need not produce such a colour (Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.32.htm).
Consequently these properties are independent. The feminine alternants
mentioned in the supplementary discussion at 5.4.31–32 concern realization
of the base. Either feminine history has the same kan option here. -/

inductive ColourRule where
  | jewel | transient | dyed | black

structure Colour where
  base : Nominal
  temporary : Bool
  dyed : Bool

def colourRun (r : ColourRule) (q : Colour) : Bool :=
  let condition := match r with
    | .jewel => q.base.sense == .jewel
    | .transient => q.base.sense == .colour && q.temporary
    | .dyed => q.base.sense == .colour && q.dyed
    | .black => q.base.sense == .colour && (q.temporary || q.dyed)
  let source := match r with
    | .black => Entry.kala
    | _ => Entry.lohita
  condition && derive (lexical [source] .kan true) q.base

def colourChoice (q : Colour) (w : Entry) : Prop :=
  self q.base ∧ q.base.word = w ∧
    (q.base.output = .append .kan ∨ q.base.output = .plain)

def jewelSpec (q : Colour) : Prop := colourChoice q .lohita ∧ q.base.sense = .jewel

-- coverage: 5.4.30 | exactJewel | Optional kan for lohita denoting a jewel, without requiring a temporary hue or dyeing.
-- reading: 5.4.30 | exactJewel | Kāśikā distinguishes the jewel sense from the independent colour grounds below | Lexical identity, use and intended meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactJewel : RuleExact "5.4.30" (colourRun .jewel) jewelSpec := by
  constructor
  · intro q
    simp [colourRun, optionalEntry, jewelSpec, colourChoice, and_comm]
  · exact ⟨⟨{bare .lohita (.append .kan) with sense := .jewel}, false, false⟩, by decide⟩
  · exact ⟨⟨{bare .kala (.append .kan) with sense := .jewel}, false, false⟩, by decide⟩

def transientSpec (q : Colour) : Prop :=
  colourChoice q .lohita ∧ q.base.sense = .colour ∧ q.temporary

-- coverage: 5.4.31 | exactTransient | Optional kan for lohita naming a temporary colour.
-- reading: 5.4.31 | exactTransient | Kāśikā distinguishes passing colour from inherent colour, testing the suffix option independently of feminine realization | Whole base, colour sense, persistence relative to its bearer and meaning identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactTransient : RuleExact "5.4.31" (colourRun .transient) transientSpec := by
  constructor
  · intro q
    simp [colourRun, optionalEntry, transientSpec, colourChoice, and_comm]
  · exact ⟨⟨{bare .lohita (.append .kan) with sense := .colour}, true, false⟩, by decide⟩
  · exact ⟨⟨{bare .lohita (.append .kan) with sense := .colour}, false, false⟩, by decide⟩

def dyedSpec (q : Colour) : Prop :=
  colourChoice q .lohita ∧ q.base.sense = .colour ∧ q.dyed

-- coverage: 5.4.32 | exactDyed | Optional kan for the lohita colour of a dyed object, even if permanent.
-- reading: 5.4.32 | exactDyed | Kāśikā with Nyāsa recognizes dyeing as an independent ground, before feminine realization | Word identity, colour use, origin in dyeing and meaning identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactDyed : RuleExact "5.4.32" (colourRun .dyed) dyedSpec := by
  constructor
  · intro q
    simp [colourRun, optionalEntry, dyedSpec, colourChoice, and_comm]
  · exact ⟨⟨{bare .lohita (.append .kan) with sense := .colour}, false, true⟩, by decide⟩
  · exact ⟨⟨{bare .lohita (.append .kan) with sense := .colour}, true, false⟩, by decide⟩

def blackSpec (q : Colour) : Prop :=
  colourChoice q .kala ∧ q.base.sense = .colour ∧ (q.temporary ∨ q.dyed)

-- coverage: 5.4.33 | exactBlack | Optional kan for kāla with either a passing colour or a dye-produced colour, without extending the jewel rule.
-- reading: 5.4.33 | exactBlack | Kāśikā carries both of the preceding colour grounds disjunctively | Lexical identity, sense, duration and origin of colour, intended meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactBlack : RuleExact "5.4.33" (colourRun .black) blackSpec := by
  constructor
  · intro q
    simp [colourRun, optionalEntry, blackSpec, colourChoice, and_comm]
  · exact ⟨⟨{bare .kala (.append .kan) with sense := .colour}, false, true⟩, by decide⟩
  · exact ⟨⟨{bare .kala (.append .kan) with sense := .jewel}, false, false⟩, by decide⟩

/-- Reinstantiating the two earlier grounds on kāla gives exactly
the combined rule. -/
theorem twoGrounds (q : Colour) (h : q.base.word = .kala) :
    let red := {q with base := {q.base with word := .lohita}}
    colourRun .black q = true ↔
      colourRun .transient red = true ∨ colourRun .dyed red = true := by
  simp [exactBlack.iff_spec, exactTransient.iff_spec, exactDyed.iff_spec,
    blackSpec, transientSpec, dyedSpec, colourChoice, self, h, and_or_left]

/-! ## A reported message and an act performed on hearing it

Each report links an utterance to a list of earlier utterances.
Speaker identity is distinct from content identity. A compliance edge
records which utterance an action implements after hearing it. The
action must be linked to the very utterance that qualifies as a report,
not merely be performed in a setting where there was a report.
5.4.36 concerns the word karman itself, as emphasized in Nyāsa
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.36.htm .
The separate Vedic supplements discussed under the heading of aṇ
are outside this lexical rule. -/

structure Report where
  utterance : Nat
  speaker : Nat
  content : Nat
  earlier : List (Nat × Nat)
  deriving DecidableEq, Repr

structure Scene where
  base : Nominal
  reports : List Report
  compliance : List (Nat × Nat)

def relayed (r : Report) : Bool :=
  r.earlier.any fun p => p.1 != r.speaker && p.2 == r.content

def prior (r : Report) : Prop :=
  ∃ x, x ≠ r.speaker ∧ (x, r.content) ∈ r.earlier

private theorem relayed_iff (r : Report) : relayed r = true ↔ prior r := by
  rw [relayed, List.any_eq_true, prior]
  constructor
  · rintro ⟨⟨x,y⟩,h,t⟩
    simp at t
    exact ⟨x,t.1,t.2 ▸ h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨_,h,by simp [hx]⟩

private def related (q : Scene) : List Nat :=
  (q.reports.filter relayed).map Report.utterance

private theorem related_iff (q : Scene) (i : Nat) :
    i ∈ related q ↔ ∃ r ∈ q.reports, prior r ∧ r.utterance = i := by
  simp [related, relayed_iff, and_assoc]

def speech (q : Scene) : Bool :=
  (related q).contains q.base.sourceId &&
    derive (lexical [.vac] .thak true) q.base

def speechSpec (q : Scene) : Prop :=
  self q.base ∧ q.base.word = .vac ∧
    (∃ r ∈ q.reports, prior r ∧ r.utterance = q.base.sourceId) ∧
    (q.base.output = .append .thak ∨ q.base.output = .plain)

-- coverage: 5.4.35 | exactSpeech | Optional ṭhak on vāc denoting a message whose content was previously uttered by another.
-- reading: 5.4.35 | exactSpeech | Kāśikā takes vyāhṛtārthā to mean reported speech and rules out mere description of a voice | Lexical and sense identities, utterance token, speakers and prior contents | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactSpeech : RuleExact "5.4.35" speech speechSpec := by
  constructor
  · intro q
    simp [speech, optionalEntry, related_iff, speechSpec, and_assoc, and_left_comm, and_comm]
  · exact ⟨⟨bare .vac (.append .thak), [⟨0,1,7,[(2,7)]⟩], []⟩, by decide⟩
  · exact ⟨⟨bare .vac (.append .thak), [⟨0,1,7,[(1,7)]⟩], []⟩, by decide⟩

def compliance (q : Scene) : Bool :=
  (related q).any (fun i => q.compliance.contains (q.base.sourceId, i)) &&
    derive (lexical [.karman] .aN true) q.base

def complianceSpec (q : Scene) : Prop :=
  (∃ r ∈ q.reports, prior r ∧ (q.base.sourceId, r.utterance) ∈ q.compliance) ∧
    self q.base ∧ q.base.word = .karman ∧
    (q.base.output = .append .aN ∨ q.base.output = .plain)

-- coverage: 5.4.36 | exactCompliance | Optional aṇ on karman for an action carried out in conformity with the message of 5.4.35.
-- reading: 5.4.36 | exactCompliance | Kāśikā with Nyāsa requires the lexical word for the act and the link to a relayed utterance | Word and sense identities, speech history and which utterance the action implements | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactCompliance : RuleExact "5.4.36" compliance complianceSpec := by
  constructor
  · intro q
    simp [compliance, complianceSpec, optionalEntry, List.any_eq_true, related_iff,
      and_assoc, exists_and_right, exists_and_left]
    intro _ _ _
    constructor
    · rintro ⟨_, ⟨r,h,p,rfl⟩, c⟩
      exact ⟨r,h,p,c⟩
    · rintro ⟨r,h,p,c⟩
      exact ⟨_,⟨r,h,p,rfl⟩,c⟩
  · exact ⟨⟨bare .karman (.append .aN), [⟨3,1,7,[(2,7)]⟩], [(0,3)]⟩, by decide⟩
  · exact ⟨⟨bare .karman (.append .aN), [⟨3,1,7,[(2,7)]⟩], [(0,4)]⟩, by decide⟩

def herb := derive fun q =>
  if q.sense == .classItself then [] else lexical [.osadhi] .aN true q

def herbSpec (q : Nominal) : Prop :=
  self q ∧ q.word = .osadhi ∧ q.sense ≠ .classItself ∧
    (q.output = .append .aN ∨ q.output = .plain)

-- coverage: 5.4.37 | exactHerb | Optional aṇ after oṣadhi outside the jāti reading, retaining all non-kind uses.
-- reading: 5.4.37 | exactHerb | Kāśikā contrasts a preparation with plants as a botanical kind and carries forward aṇ alone | Lexical identity, kind versus non-kind use and meaning identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactHerb : RuleExact "5.4.37" herb herbSpec := by
  constructor
  · intro q
    simp [herb, derive_iff, herbSpec, lexical, and_assoc, and_left_comm, and_comm]
  · exact ⟨bare .osadhi (.append .aN), by decide⟩
  · exact ⟨{bare .osadhi (.append .aN) with sense := .classItself}, by decide⟩

def clay := derive (lexical [.mrd] .tikan true)
def claySpec (q : Nominal) : Prop :=
  self q ∧ q.word = .mrd ∧ (q.output = .append .tikan ∨ q.output = .plain)

-- coverage: 5.4.39 | exactClay | Optional svārtha tikan on mṛd.
-- reading: 5.4.39 | exactClay | Kāśikā expressly continues the option for the mṛttikā formation, independently of the following praise rule | Whole nominal entry and identity of meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactClay : RuleExact "5.4.39" clay claySpec := by
  exact ⟨optionalEntry .mrd .tikan, ⟨bare .mrd (.append .tikan), by decide⟩,
    ⟨bare .mrd (.append .kan), by decide⟩⟩

end Panini.Certified.PrefixMeanings
