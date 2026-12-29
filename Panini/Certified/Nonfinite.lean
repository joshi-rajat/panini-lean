import Panini.RuleExact

/-!
# Vedic citations, ktvā and ṇamul

Sources for the readings, with the numbering of tools/sutras.tsv

* [Kāśikā, III.4](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/)
* [Padamañjarī, III.4](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः)

The queried operation is selection of a marked suffix after a dhātu.
The upstream input is a verbal base and an analysis of its use. In
particular, each companion is an actual upapada of the queried
construction. Root keys distinguish entries,
including the causatives explicitly singled out by the commentators.
Other bases have arbitrary identities. A prefix sequence is unbounded.
Selection precedes marker deletion, stem adjustments, compounding and
phonology (e.g. ktvā may subsequently yield lyap). For nipātana the
specified word itself is checked as well, without external sandhi or tone.

Following Kāśikā 3.4.9 and Padamañjarī 3.4.26, tumartha is bhāva,
the action as such. It extends to the ktvā and ṇamul group. Kṛtya
from 14 is a different use, covering bhāva and karman in that reading.
Each clause decides its own contribution. Independent suffixes licensed
by vā asarūpa and subsequent choices have their own rules.
-/
namespace Panini.Certified.Nonfinite

inductive Root where
  | ya | ruh | vyath | drsh | khya | cakshing
  | stha | inGo | krny | vad | car | hu | tam | jan | srp | trd
  | vidKnow | vidFind | vidConsider | jiv | meng | purCaus | knuCaus | kash | pish | han | grah | vrtCaus | push
  | other (index : Nat)
  deriving DecidableEq

inductive Suffix where
  | kai | ishyai | ke | esh | namul | kamul | tosun | kasun | ktva | nic | khamuny
  | other (index : Nat)
  deriving DecidableEq

inductive Meaning where
  | action | krtyaAction | krtyaObject | other
  deriving DecidableEq

structure Citation where
  vedic : Bool
  sense : Meaning
  pre : List String
  root : Root
  affix : Suffix
  word : String
  deriving DecidableEq

def lexical (q : Citation) (opts : List Meaning)
    (patterns : List (List String × Root × Suffix × String)) :=
  q.vedic && opts.contains q.sense &&
  patterns.contains (q.pre,q.root,q.affix,q.word)

def Spells (q : Citation) (pre : List String) (r : Root) (a : Suffix) (w : String) :=
  q.root = r ∧ q.pre = pre ∧ q.word = w ∧ q.affix = a

private theorem spelling (q : Citation) (ps : List String) (r : Root) (a : Suffix)
    (w : String) :
    (q.pre,q.root,q.affix,q.word) = (ps,r,a,w) ↔ Spells q ps r a w := by
  simp [Spells,and_assoc,and_left_comm,and_comm]

def three (q : Citation) :=
  lexical q [.action] [(["pra"],.ya,.kai,"prayai"),([],.ruh,.ishyai,"rohiṣyai"),
    (["nañ"],.vyath,.ishyai,"avyathiṣyai")]

def ThreeSpec (q : Citation) :=
  q.vedic = true ∧ q.sense = .action ∧
  (Spells q ["pra"] .ya .kai "prayai" ∨ Spells q [] .ruh .ishyai "rohiṣyai" ∨
    Spells q ["nañ"] .vyath .ishyai "avyathiṣyai")

private def prayai : Citation := ⟨true,.action,["pra"],.ya,.kai,"prayai"⟩

-- coverage: 3.4.10 | exactThree | Check all three Vedic infinitival citations, their source bases, prefix analyses, suffixes and resulting words.
-- reading: 3.4.10 | exactThree | Kāśikā nipātana with pra plus yā taking kai, ruh and negated vyath taking iṣyai. | Register, intended function, whole prefix sequence including nañ, lexical root and proposed suffix and word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactThree : RuleExact "3.4.10" three ThreeSpec := by
  refine ⟨?_,⟨prayai,by decide⟩,⟨{prayai with pre := []},by decide⟩⟩
  intro q
  simp only [three,lexical,Bool.and_eq_true,List.contains_iff_mem,List.mem_cons,
    List.not_mem_nil,or_false,spelling,ThreeSpec,and_assoc]

/- Both derivations of vikhye in the Nyāsa are represented. -/
def sight (q : Citation) :=
  lexical q [.action] [([],.drsh,.ke,"dṛśe"),
    (["vi"],.cakshing,.ke,"vikhye"),(["vi"],.khya,.ke,"vikhye")]

def SightSpec (q : Citation) :=
  q.vedic = true ∧ q.sense = .action ∧ q.affix = .ke ∧
  ((q.root = .drsh ∧ q.pre = [] ∧ q.word = "dṛśe") ∨
    ((q.root = .cakshing ∨ q.root = .khya) ∧ q.pre = ["vi"] ∧ q.word = "vikhye"))

private def vikhye : Citation := ⟨true,.action,["vi"],.cakshing,.ke,"vikhye"⟩

-- coverage: 3.4.11 | exactSight | Check Vedic dṛśe and vikhye with ke, accepting both lexical sources of vi plus the second base.
-- reading: 3.4.11 | exactSight | Kāśikā with the Nyāsa alternatives cakṣiṅ and khyā for vikhye. | Vedic provenance, infinitival use, lexical root, full prefix sequence, marked affix and citation word. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.11.htm
theorem exactSight : RuleExact "3.4.11" sight SightSpec := by
  refine ⟨?_,⟨vikhye,by decide⟩,⟨{vikhye with vedic := false},by decide⟩⟩
  intro q
  simp only [sight,lexical,Bool.and_eq_true,List.contains_iff_mem,List.mem_cons,
    List.not_mem_nil,or_false,spelling,SightSpec,Spells]
  by_cases h : q.affix = .ke <;> simp [h,or_and_right,and_assoc]

def ava (q : Citation) :=
  lexical q [.krtyaAction,.krtyaObject] [(["ava"],.cakshing,.esh,"avacakṣe")]

def AvaSpec (q : Citation) :=
  q.vedic = true ∧ (q.sense = .krtyaAction ∨ q.sense = .krtyaObject) ∧
  Spells q ["ava"] .cakshing .esh "avacakṣe"

private def avacakse : Citation := ⟨true,.krtyaObject,["ava"],.cakshing,.esh,"avacakṣe"⟩

-- coverage: 3.4.15 | exactAva | Derive the fixed Vedic avacakṣe with eś from ava plus cakṣiṅ in kṛtya use.
-- reading: 3.4.15 | exactAva | Kāśikā carrying kṛtyārtha from 14 and Padamañjarī on eś retaining cakṣ. | Register, action or object reading of kṛtya, lexical base, preverb chain and proposed citation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactAva : RuleExact "3.4.15" ava AvaSpec := by
  refine ⟨?_,⟨avacakse,by decide⟩,⟨{avacakse with sense := .action},by decide⟩⟩
  intro q
  simp only [ava,lexical,Bool.and_eq_true,List.contains_iff_mem,List.mem_cons,
    List.not_mem_nil,or_false,spelling,AvaSpec,and_assoc]

/-!
## Suffix introduction

The result of a grant is a whole marked formation preserving its
preverbs. For 32 we display both the radical pūr and the separate
causative affix so that the ū operation has a definite target.
`defer` leaves the original verbal expression to ordinary rules.
`block` records the actual formation prohibited at 23.
-/
inductive Part where
  | pre (s : String)
  | base (r : Root)
  | radical (letters : List Char)
  | affix (a : Suffix)
  deriving DecidableEq

inductive Result where
  | build (form : List Part)
  | defer
  | block (form : List Part)
  deriving DecidableEq

structure Input where
  pre : List String := []
  root : Root
  sense : Meaning := .action
  out : Result
  deriving DecidableEq

def baseParts (r : Root) : List Part :=
  if r == .purCaus then [.radical ['p','ū','r'],.affix .nic] else [.base r]

def attach (i : Input) (a : Suffix) :=
  i.pre.map Part.pre ++ baseParts i.root ++ [.affix a]

def Form (i : Input) (a : Suffix) (word : List Part) :=
  word = i.pre.map Part.pre ++ (baseParts i.root ++ [Part.affix a])

def Takes (i : Input) (a : Suffix) :=
  ∃ word, i.out = .build word ∧ Form i a word

def grant (i : Input) (xs : List Suffix) :=
  i.sense == .action && xs.any (fun a => i.out == .build (attach i a))

def optional (i : Input) (xs : List Suffix) :=
  grant i xs || (i.sense == .action && i.out == .defer)

theorem grant_iff (i : Input) (as : List Suffix) :
    grant i as = true ↔ i.sense = .action ∧ ∃ a ∈ as, Takes i a := by
  simp [grant,attach,Form,Takes,List.any_eq_true,List.append_assoc]

theorem optional_iff (i : Input) (as : List Suffix) :
    optional i as = true ↔
      i.sense = .action ∧ ((∃ a ∈ as, Takes i a) ∨ i.out = .defer) := by
  simp only [optional, Bool.or_eq_true, grant_iff, Bool.and_eq_true, beq_iff_eq,and_or_left]

private def propose (r : Root) (a : Suffix) (ps : List String := []) : Input :=
  {root := r,pre := ps,out := .build (ps.map Part.pre ++ baseParts r ++ [.affix a])}


/-!
## Vedic contexts

12 and 13 use different kinds of upapada. In particular īśvara is
the word itself, whereas śak is the accompanying verbal root. The
checked alternatives are the respective local marked suffixes. ṇamul
and kamul stay distinct even if their visible material converges.
At 16–17 the qualifying action serves as a landmark for another
action (e.g. the limit in a purā construction). The action of the
indexed root must itself be the source of this relation.
-/
inductive Companion where
  | shaknoti
  | noun (lemma : String)
  | other
  deriving DecidableEq

structure Veda where
  i : Input
  vedic : Bool
  companion : Companion := .other
  event : Nat := 0
  principal : Nat := 1
  landmarks : List (Nat × Nat) := []

def ability (v : Veda) :=
  v.vedic && v.companion == .shaknoti && grant v.i [.namul,.kamul]

def AbilitySpec (v : Veda) :=
  v.vedic = true ∧ v.companion = .shaknoti ∧ v.i.sense = .action ∧
    (Takes v.i .namul ∨ Takes v.i .kamul)

private def vibhaj : Veda :=
  {i := propose (.other 1) .namul ["vi"],vedic := true,companion := .shaknoti}

-- coverage: 3.4.12 | exactAbility | Affix ṇamul or kamul to the Vedic infinitival base with verbal śak as companion.
-- reading: 3.4.12 | exactAbility | Kāśikā on the two distinct marked suffixes before their grade and accent effects. | Register, verbal base, action meaning and the upapada analysis identifying śak as śaknoti. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactAbility : RuleExact "3.4.12" ability AbilitySpec := by
  refine ⟨?_,⟨vibhaj,by decide⟩,⟨{vibhaj with companion := .noun "śak"},by decide⟩⟩
  intro v
  simp [ability,AbilitySpec,grant_iff,or_and_right,exists_or,and_assoc]

def lord (v : Veda) :=
  v.vedic && v.companion == .noun "īśvara" && grant v.i [.tosun,.kasun]

def LordSpec (v : Veda) :=
  v.vedic = true ∧ v.companion = .noun "īśvara" ∧ v.i.sense = .action ∧
    (Takes v.i .tosun ∨ Takes v.i .kasun)

private def abhicara : Veda :=
  {i := propose .car .tosun ["abhi"],vedic := true,companion := .noun "īśvara"}

-- coverage: 3.4.13 | exactLord | Affix tosun or kasun in the Vedic action reading with the word īśvara.
-- reading: 3.4.13 | exactLord | Kāśikā carrying tumartha and chandas but replacing the verbal upapada with the specified word. | Verbal base, action reading, register, companion lexical identity and proposed marked formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactLord : RuleExact "3.4.13" lord LordSpec := by
  refine ⟨?_,⟨abhicara,by decide⟩,⟨{abhicara with vedic := false},by decide⟩⟩
  intro v
  simp [lord,LordSpec,grant_iff,or_and_right,exists_or,and_assoc]

def mark (v : Veda) (roots : List Root) (a : Suffix) :=
  v.vedic && roots.contains v.i.root &&
  v.landmarks.any (fun p => p.1 == v.event && p.2 == v.principal) && grant v.i [a]

def Marks (v : Veda) (a : Suffix) :=
  v.vedic = true ∧ (v.event,v.principal) ∈ v.landmarks ∧
  v.i.sense = .action ∧ Takes v.i a

theorem mark_iff (v : Veda) (roots : List Root) (a : Suffix) :
    mark v roots a = true ↔ v.i.root ∈ roots ∧ Marks v a := by
  have h : v.landmarks.any (fun p => p.1 == v.event && p.2 == v.principal) = true ↔
      (v.event,v.principal) ∈ v.landmarks := by
    simp [List.any_eq_true,Prod.exists]
  simp only [mark,Marks,Bool.and_eq_true,h,List.contains_iff_mem,grant_iff]
  simp [and_assoc,and_left_comm,and_comm]

def eight := [Root.stha,.inGo,.krny,.vad,.car,.hu,.tam,.jan]

def LimitSpec (v : Veda) :=
  (v.i.root = .stha ∨ v.i.root = .inGo ∨ v.i.root = .krny ∨ v.i.root = .vad ∨
    v.i.root = .car ∨ v.i.root = .hu ∨ v.i.root = .tam ∨ v.i.root = .jan) ∧
  Marks v .tosun

private def samstha : Veda :=
  {i := propose .stha .tosun ["sam"],vedic := true,landmarks := [(0,1)]}

-- coverage: 3.4.16 | exactLimit | Affix tosun to sthā, iṇ, kṛñ, vad, car, hu, tam or jan when that action marks another in a Vedic context.
-- reading: 3.4.16 | exactLimit | Kāśikā restoring tumartha and taking bhāvalakṣaṇa as a qualification of the base meaning. | Register, lexically resolved root, prefixes, action IDs, directed landmark relations and suffix function. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactLimit : RuleExact "3.4.16" (fun v => mark v eight .tosun) LimitSpec := by
  refine ⟨?_,⟨samstha,by decide⟩,⟨{samstha with landmarks := [(1,0)]},by decide⟩⟩
  intro v
  simp [LimitSpec,mark_iff,eight]

def TwoSpec (v : Veda) :=
  (v.i.root = .srp ∨ v.i.root = .trd) ∧ Marks v .kasun

private def visrp : Veda := {samstha with i := propose .srp .kasun ["vi"]}

-- coverage: 3.4.17 | exactTwo | Affix kasun to sṛp or tṛd under the inherited Vedic landmark conditions.
-- reading: 3.4.17 | exactTwo | Kāśikā keeping bhāvalakṣaṇa and tumartha while changing both the root list and suffix. | Register, root, preverbs, action reading, directional event links and proposed formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactTwo : RuleExact "3.4.17" (fun v => mark v [.srp,.trd] .kasun) TwoSpec := by
  refine ⟨?_,⟨visrp,by decide⟩,⟨{visrp with i := propose .srp .tosun ["vi"]},by decide⟩⟩
  intro v
  simp [TwoSpec,mark_iff]

/-!
## Distinct environments for ktvā

18 and 19 follow the Kāśikā's optional readings of the regional
attributions. On declining the special operation one may use the
ordinary construction, e.g. a different action might then take ktvā
under 21. We model that branch by defer. For 19 māṅ is the citation
of meṅ with ā, distinct from māṅ 'measure'. Neither 19 nor 20
requires the named root to refer to an earlier action.
-/
inductive Force where | prohibition | exchange | other
  deriving DecidableEq

structure Setting where
  i : Input
  upapada : String
  use : Force

def forbid (s : Setting) :=
  ["alam","khalu"].contains s.upapada && s.use == .prohibition && optional s.i [.ktva]

def EitherKtva (i : Input) :=
  i.sense = .action ∧ (Takes i .ktva ∨ i.out = .defer)

def ForbidSpec (s : Setting) :=
  (s.upapada = "alam" ∨ s.upapada = "khalu") ∧ s.use = .prohibition ∧ EitherKtva s.i

private def alam : Setting := ⟨propose .krny .ktva,"alam",.prohibition⟩

-- coverage: 3.4.18 | exactForbid | Allow ktvā or deferral after a root with prohibitive alam or khalu.
-- reading: 3.4.18 | exactForbid | Kāśikā taking prācām to indicate an option, without the Vedic restriction of 17. | The companion word and its sense, arbitrary base and proposed action formation or deferral. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactForbid : RuleExact "3.4.18" forbid ForbidSpec := by
  refine ⟨?_,⟨alam,by decide⟩,⟨{alam with use := .other},by decide⟩⟩
  intro s
  simp [forbid,ForbidSpec,EitherKtva,optional_iff,and_assoc]

def exchange (s : Setting) :=
  s.i.root == .meng && s.use == .exchange && optional s.i [.ktva]

def ExchangeSpec (s : Setting) :=
  s.i.root = .meng ∧ s.use = .exchange ∧ EitherKtva s.i

private def apamitya : Setting := ⟨propose .meng .ktva ["apa"],"",.exchange⟩

-- coverage: 3.4.19 | exactExchange | Offer ktvā on meṅ in reciprocal exchange or defer to the ordinary construction.
-- reading: 3.4.19 | exactExchange | Kāśikā and Padamañjarī on māṅ as transformed meṅ with the northern option before lyap. | Underlying root entry and use, preverbs, action reading and proposed outcome. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactExchange : RuleExact "3.4.19" exchange ExchangeSpec := by
  refine ⟨?_,⟨apamitya,by decide⟩,⟨{apamitya with i := propose (.other 2) .ktva},by decide⟩⟩
  intro s
  simp [exchange,ExchangeSpec,EitherKtva,optional_iff,and_assoc]

/-- The two ranks are positions along the shared spatial path, as
in the mountain and river example. The optional pair is supplied only
for a locative characterization by reference to a landmark. -/
structure Location where
  i : Input
  siteAndLandmark : Option (Nat × Nat)

def spatial (s : Location) :=
  s.siteAndLandmark.any (fun p => p.1 != p.2) && grant s.i [.ktva]

def SpatialSpec (s : Location) :=
  (∃ x y, s.siteAndLandmark = some (x,y) ∧ (x < y ∨ y < x)) ∧
  s.i.sense = .action ∧ Takes s.i .ktva

private def mountain : Location := ⟨propose (.other 3) .ktva ["pra"],some (1,2)⟩

-- coverage: 3.4.20 | exactSpatial | Affix ktvā in locating the nearer item by the farther or conversely the farther by the nearer.
-- reading: 3.4.20 | exactSpatial | Kāśikā and Padamañjarī on relative spatial position without any temporal priority requirement. | Analyzed spatial description with optional ranked site and landmark on the same path, base and proposed action formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactSpatial : RuleExact "3.4.20" spatial SpatialSpec := by
  refine ⟨?_,⟨mountain,by decide⟩,⟨{mountain with siteAndLandmark := some (2,2)},by decide⟩⟩
  intro s
  cases h : s.siteAndLandmark with
  | none => simp [spatial,h,SpatialSpec]
  | some p =>
    rcases p with ⟨x,y⟩
    have ne : x ≠ y ↔ x < y ∨ y < x := by omega
    simp [spatial,h,SpatialSpec,grant_iff,ne,and_assoc]


/-!
## Relative time (21–24)

The two actions are a modifier and the principal act it qualifies.
There may be arbitrarily many such modifiers, with no order test
between them. Phase ranks are the time order of the actions in the
intended description, never the order of words. This is the temporal
reading of 21, prior to the separately reported supplement for
non-prior actions. Agent IDs denote participants, independent of
grammatical voice.

We follow the Padamañjarī at 21 and 24. If words already say that
this action precedes the principal one, the temporal relation is
expressed. A different comparison, with *other participants*, can
license 24. The spatial agre in prabhor agre is excluded. On this
reading iteration retains 22 even with those adverbs, so 24 cannot
supply a free finite alternative to an iterative 22. For 23 the veto
operates on proposals from 21 and 22, including ktvā without iteration.
-/
inductive Scope where
  | actionOrder | participantOrder | space | other
  deriving DecidableEq

structure Sequence where
  i : Input
  agent : Nat
  mainAgent : Nat
  time : Nat
  mainTime : Nat
  upapadas : List (String × Scope) := []
  recurrent : Bool := false
  unfilled : List Nat := []

def prior (s : Sequence) :=
  s.agent == s.mainAgent && decide (s.time < s.mainTime) &&
  !(s.upapadas.any (fun m => m.2 == .actionOrder))

def Prior (s : Sequence) :=
  s.agent = s.mainAgent ∧ s.time < s.mainTime ∧
    ∀ m ∈ s.upapadas, m.2 ≠ .actionOrder

theorem prior_iff (s : Sequence) : prior s = true ↔ Prior s := by
  simp [prior,Prior,List.any_eq_true,and_assoc]

def earlier (s : Sequence) := prior s && grant s.i [.ktva]
def EarlierSpec (s : Sequence) :=
  Prior s ∧ s.i.sense = .action ∧ Takes s.i .ktva

private def eaten : Sequence :=
  {i := propose (.other 4) .ktva,agent := 1,mainAgent := 1,time := 1,mainTime := 2}

-- coverage: 3.4.21 | exactEarlier | Affix ktvā to an earlier qualifying action of the same agent before the separate veto at 23.
-- reading: 3.4.21 | exactEarlier | Kāśikā temporal reading with Padamañjarī excluding priority already verbally expressed. Additional modifiers do not disqualify the pair. | Principal and modifier phase ranks and agent IDs, upapada scopes, action interpretation, verbal base and complete result. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactEarlier : RuleExact "3.4.21" earlier EarlierSpec := by
  refine ⟨?_,⟨eaten,by decide⟩,⟨{eaten with mainAgent := 2},by decide⟩⟩
  intro s
  simp [earlier,EarlierSpec,prior_iff,grant_iff]

def repeated (s : Sequence) := prior s && s.recurrent && grant s.i [.namul,.ktva]

def RepeatedSpec (s : Sequence) :=
  Prior s ∧ s.recurrent = true ∧ s.i.sense = .action ∧
    (Takes s.i .namul ∨ Takes s.i .ktva)

private def eating : Sequence :=
  {eaten with i := propose (.other 4) .namul,recurrent := true}

-- coverage: 3.4.22 | exactRepeated | Affix ṇamul or ktvā to a recurrent earlier action of the same agent before the separate doubling operation.
-- reading: 3.4.22 | exactRepeated | Kāśikā interpreting ca cumulatively and assigning doubling to the distinct rule on repetition. No deferral in this clause. | Iterative reading of the modifier, phase order, agent identity, expressed relations and suffix chain. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactRepeated : RuleExact "3.4.22" repeated RepeatedSpec := by
  refine ⟨?_,⟨eating,by decide⟩,⟨{eating with recurrent := false},by decide⟩⟩
  intro s
  simp [repeated,RepeatedSpec,prior_iff,grant_iff,or_and_right,exists_or,and_assoc]

/-- Reconstruct the positive proposal from the very word under veto. -/
def proposal (s : Sequence) (xs : List Part) :=
  {s with i := {s.i with out := .build xs}}

def veto (s : Sequence) :=
  s.upapadas.any (fun p => p.1 == "yad") && s.unfilled.isEmpty &&
    match s.i.out with
    | .block xs => earlier (proposal s xs) || repeated (proposal s xs)
    | _ => false

def Blocks (i : Input) (a : Suffix) :=
  ∃ xs, i.out = .block xs ∧ Form i a xs

def VetoSpec (s : Sequence) :=
  (∃ p ∈ s.upapadas, p.1 = "yad") ∧ s.unfilled = [] ∧
  Prior s ∧ s.i.sense = .action ∧
    (Blocks s.i .ktva ∨ (s.recurrent = true ∧ Blocks s.i .namul))

private def independentYad : Sequence :=
  {eaten with
    upapadas := [("yad",.other)],
    i := {eaten.i with out := .block (attach eaten.i .ktva)}}

-- coverage: 3.4.23 | exactVeto | Block the actual ktvā proposal or iterative ṇamul proposal in a self-contained yad construction.
-- reading: 3.4.23 | exactVeto | Kāśikā and Padamañjarī applying the veto to both 21 and 22 but only when no further complement is awaited. | Yad as upapada, outstanding clause dependencies, complete earlier-action analysis and proposed word to suppress. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactVeto : RuleExact "3.4.23" veto VetoSpec := by
  refine ⟨?_,⟨independentYad,by decide⟩,
    ⟨{independentYad with unfilled := [1]},by decide⟩⟩
  intro s
  cases h : s.i.out <;>
    simp [veto,h,VetoSpec,Blocks,exactEarlier.iff_spec,exactRepeated.iff_spec,
      EarlierSpec,RepeatedSpec,proposal,Prior,Takes,Form,and_assoc,List.any_eq_true]
  by_cases r : s.recurrent = true <;> simp [r,and_or_left,or_assoc,or_left_comm,or_comm]

def first (s : Sequence) :=
  prior s && !s.recurrent &&
  ["agre","prathama","pūrva"].any (fun w => s.upapadas.contains (w,.participantOrder)) &&
  optional s.i [.ktva,.namul]

def FirstSpec (s : Sequence) :=
  Prior s ∧ s.recurrent = false ∧
  (("agre",Scope.participantOrder) ∈ s.upapadas ∨
   ("prathama",Scope.participantOrder) ∈ s.upapadas ∨
   ("pūrva",Scope.participantOrder) ∈ s.upapadas) ∧ s.i.sense = .action ∧
  (Takes s.i .ktva ∨ Takes s.i .namul ∨ s.i.out = .defer)

private def agre : Sequence :=
  {eaten with upapadas := [("agre",.participantOrder)],i := {eaten.i with out := .defer}}

-- coverage: 3.4.24 | exactFirst | Allow ktvā, ṇamul or ordinary deferral with temporal agre, prathama or pūrva in the participant comparison.
-- reading: 3.4.24 | exactFirst | Padamañjarī participant priority and precedence of 22 in iterative overlaps. Kāśikā permits finite alternatives by vibhāṣā. | Upapada keys and scopes, aspect, agent and phase ranks, action base and proposed outcome. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactFirst : RuleExact "3.4.24" first FirstSpec := by
  refine ⟨?_,⟨agre,by decide⟩,
    ⟨{agre with upapadas := [("agre",.space)]},by decide⟩⟩
  intro s
  simp [first,FirstSpec,prior_iff,optional_iff,exists_or,or_and_right,and_assoc,or_assoc]

theorem iteration_excludes_deferral (s : Sequence) (h : repeated s = true) :
    first s = false := by
  have hr := (exactRepeated.iff_spec s).mp h
  simp [first,hr.2.1]


inductive Role where | object | instrument | agent | other
  deriving DecidableEq

/-!
## Invective and making palatable

For 25–26 we retain the two-action condition in the pinned anuvṛtti.
The [explicit reading of 25](https://www.sanskritam.world/vyakaranam/sutraani/3/4/25)
agrees with this. Kṛ in 25 is uttering the abusive term. In
coraṃkāram the object is the word, and there is no making someone
a thief. The operation here introduces khamuñ with its markers.
The distinct mum rule is downstream.
-/
inductive DoSense where | utter | produce | other
  deriving DecidableEq

inductive SpeechUse where | invective | praise | other
  deriving DecidableEq

structure Speech where
  s : Sequence
  role : Role
  verbSense : DoSense
  use : SpeechUse

def doPrior (s : Sequence) (a : Suffix) :=
  s.i.root == .krny && s.agent == s.mainAgent &&
    decide (s.time < s.mainTime) && grant s.i [a]

def DoPrior (s : Sequence) (a : Suffix) :=
  s.agent = s.mainAgent ∧ s.time < s.mainTime ∧ s.i.root = .krny ∧
    s.i.sense = .action ∧ Takes s.i a

theorem doPrior_iff (s : Sequence) (a : Suffix) :
    doPrior s a = true ↔ DoPrior s a := by
  simp [doPrior,DoPrior,grant_iff,and_assoc,and_left_comm,and_comm]

def abuse (u : Speech) :=
  u.role == .object && u.verbSense == .utter && u.use == .invective &&
    doPrior u.s .khamuny

def AbuseSpec (u : Speech) :=
  u.role = .object ∧ u.verbSense = .utter ∧ u.use = .invective ∧ DoPrior u.s .khamuny

private def cora : Speech :=
  ⟨{eaten with i := propose .krny .khamuny},.object,.utter,.invective⟩

-- coverage: 3.4.25 | exactAbuse | Affix khamuñ to kṛñ when uttering the object word as part of an invective by the same agent.
-- reading: 3.4.25 | exactAbuse | Same-agent earlier action as in the pinned anuvṛtti and Sanskritam World, with Padamañjarī taking kṛ as utterance. | Action and agent analyses, object role of the expression, verb meaning, speech use and proposed formation. | https://www.sanskritam.world/vyakaranam/sutraani/3/4/25
theorem exactAbuse : RuleExact "3.4.25" abuse AbuseSpec := by
  refine ⟨?_,⟨cora,by decide⟩,⟨{cora with verbSense := .produce},by decide⟩⟩
  intro u
  simp [abuse,AbuseSpec,doPrior_iff,and_assoc]

/-!
The m-final first member at 26 is a nipātana for every word used
in the sense of svādu, including sampanna and lavaṇa in this use.
The source is the lexical stem before any feminine ī or cvi-related
lengthening. These operations do not feed the special m-final form.
This is the analysis in [the Nyāsa](https://sanskritvidya.com/panini/3/4/26).
The additional ktvā possibility mentioned by Kāśikā comes from the
independent vā asarūpa provision. It does not impose this m operation.
-/
inductive Quality where | palatable | colour | size | other
  deriving DecidableEq

structure Taste where
  s : Sequence
  meaning : Quality
  stem : List Char
  firstMember : List Char

def taste (q : Taste) :=
  q.meaning == .palatable && q.firstMember == q.stem ++ ['m'] &&
    doPrior q.s .namul

def TasteSpec (q : Taste) :=
  q.meaning = .palatable ∧ q.firstMember.reverse = 'm' :: q.stem.reverse ∧
    DoPrior q.s .namul

private def svadu : Taste :=
  ⟨{eaten with i := propose .krny .namul},.palatable,"svādu".toList,"svādum".toList⟩

-- coverage: 3.4.26 | exactTaste | Affix ṇamul to the earlier kṛñ action of the same agent and make the palatability-denoting member m-final.
-- reading: 3.4.26 | exactTaste | Kāśikā and Nyāsa semantic extension of svādu and m-final nipātana bypassing feminine ī and cvi lengthening. | Lexical first-member stem before those changes, meaning in use, agent and phase ranks, proposed first member and verbal formation. | https://sanskritvidya.com/panini/3/4/26
theorem exactTaste : RuleExact "3.4.26" taste TasteSpec := by
  refine ⟨?_,⟨svadu,by decide⟩,⟨{svadu with firstMember := "svādūm".toList},by decide⟩⟩
  intro q
  have h : q.firstMember.reverse = 'm' :: q.stem.reverse ↔ q.firstMember = q.stem ++ ['m'] := by
    constructor
    · intro e
      simpa using congrArg List.reverse e
    · intro e
      simp [e]
  simp [taste,TasteSpec,h,doPrior_iff,and_assoc]

/-!
## Omissible kṛ, and exhaustive reference

A semantic analysis gives content IDs for the full use and (when
possible) its counterpart without kṛ. The comparison concerns the meaning
conveyed by each formulation. Contrast
the independently meaningful making or changing of something in
anyathā kṛtvā śiro ... . At 28 resentment belongs to the answerer.

For 29 the quantifier denotes the *intended scope* of the object,
rather than an empirical survey of the objects. Padamañjarī even
allows rhetorical overstatement. Its glosses of vid identify three
transitive entries, excluding the intransitive existential root.
-/
inductive Act where | question | answer | other
  deriving DecidableEq

structure Manner where
  i : Input
  word : String
  content : Nat
  withoutDo : Option Nat
  act : Act := .other
  resentful : Bool := false

def redundant (m : Manner) (ws : List String) :=
  m.i.root == .krny && ws.contains m.word &&
  m.withoutDo.any (fun id => id == m.content) && grant m.i [.namul]

def Redundant (m : Manner) :=
  m.i.root = .krny ∧ m.withoutDo = some m.content ∧ m.i.sense = .action ∧
    Takes m.i .namul

theorem redundant_iff (m : Manner) (ws : List String) :
    redundant m ws = true ↔ m.word ∈ ws ∧ Redundant m := by
  cases h : m.withoutDo <;>
    simp [redundant,Redundant,h,grant_iff,and_assoc,and_left_comm,and_comm]

def adverbs := ["anyathā","evam","katham","ittham"]

def MannerSpec (m : Manner) :=
  (m.word = "anyathā" ∨ m.word = "evam" ∨ m.word = "katham" ∨ m.word = "ittham") ∧
  Redundant m

private def anyatha : Manner :=
  {i := propose .krny .namul,word := "anyathā",content := 1,withoutDo := some 1}

-- coverage: 3.4.27 | exactManner | Affix ṇamul to kṛñ with anyathā, evam, katham or ittham if omitting kṛ preserves the meaning.
-- reading: 3.4.27 | exactManner | Kāśikā and Padamañjarī interpreting siddhāprayoga by sameness of the understood content. | Companion, root, full and reduced semantic readings if available, function and candidate formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactManner : RuleExact "3.4.27" (fun m => redundant m adverbs) MannerSpec := by
  refine ⟨?_,⟨anyatha,by decide⟩,⟨{anyatha with withoutDo := some 2},by decide⟩⟩
  intro m
  simp [redundant_iff,adverbs,MannerSpec]

def reply (m : Manner) :=
  m.act == .answer && m.resentful && redundant m ["yathā","tathā"]

def ReplySpec (m : Manner) :=
  m.act = .answer ∧ m.resentful = true ∧ (m.word = "yathā" ∨ m.word = "tathā") ∧
  Redundant m

private def yatha : Manner := {anyatha with word := "yathā",act := .answer,resentful := true}

-- coverage: 3.4.28 | exactReply | Affix ṇamul to semantically omissible kṛñ with yathā or tathā in a resentful reply.
-- reading: 3.4.28 | exactReply | Padamañjarī on the displeasure of the speaker answering a question, retaining siddhāprayoga. | Companion, verb, speech act and attitude, full and reduced readings, function and proposed formation. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactReply : RuleExact "3.4.28" reply ReplySpec := by
  refine ⟨?_,⟨yatha,by decide⟩,⟨{yatha with act := .question},by decide⟩⟩
  intro m
  simp [reply,ReplySpec,redundant_iff,and_assoc]

inductive Quantifier where | all | some | individual | other
  deriving DecidableEq

structure Extent where
  i : Input
  role : Role
  quantifier : Quantifier
  companion : String

/-!
The [Bālamanoramā on 3350](https://sa.wikisource.org/wiki/सिद्धान्तकौमुदी_(बालमनोरमा_उत्तर-४))
explicitly resumes samānakartṛkayoḥ pūrvakāle at 29. The gloss at
3348 had set it aside for omissible kṛ. Here it is the same participant
who first sees and then chooses, or who first knows, obtains or
considers and then performs the principal action. Time ranks refer
to actions as at 21. At 3351 the commentary drops the anteriority
condition again, as the duration of living can coincide with studying.
The two clauses share the object analysis in Extent. Only 29 tests
the additional agent and time information recorded below.
-/
structure Survey extends Extent where
  agent : Nat
  mainAgent : Nat
  time : Nat
  mainTime : Nat

def exhaustive (e : Survey) :=
  e.role == .object && e.quantifier == .all && e.agent == e.mainAgent &&
  decide (e.time + 1 ≤ e.mainTime) &&
  [Root.drsh,.vidKnow,.vidFind,.vidConsider].contains e.i.root && grant e.i [.namul]

def ExhaustiveSpec (e : Survey) :=
  e.role = .object ∧ e.quantifier = .all ∧ e.agent = e.mainAgent ∧ e.time < e.mainTime ∧
  (e.i.root = .drsh ∨ e.i.root = .vidKnow ∨ e.i.root = .vidFind ∨ e.i.root = .vidConsider) ∧
  e.i.sense = .action ∧ Takes e.i .namul

private def kanya : Survey :=
  ⟨⟨propose .drsh .namul,.object,.all,"kanyā"⟩,1,1,2,3⟩

-- coverage: 3.4.29 | exactExhaustive | Affix ṇamul for exhaustive reference to the object of dṛś or transitive vid in an earlier action by the same agent.
-- reading: 3.4.29 | exactExhaustive | Bālamanoramā 3350 restores common agent and anteriority, with Padamañjarī on intended totality and the three transitive senses of vid. | Verbal entry, object role, quantifier, agent IDs and temporal ranks of both actions, function and proposed formation. | https://sa.wikisource.org/wiki/सिद्धान्तकौमुदी_(बालमनोरमा_उत्तर-४)
theorem exactExhaustive : RuleExact "3.4.29" exhaustive ExhaustiveSpec := by
  refine ⟨?_,⟨kanya,by decide⟩,⟨{kanya with quantifier := .individual},by decide⟩⟩
  intro e
  have h : e.time + 1 ≤ e.mainTime ↔ e.time < e.mainTime := by omega
  simp [exhaustive,ExhaustiveSpec,grant_iff,and_assoc,h]

/-- Kanyādarśaṃ varayati. Holding the words fixed, both a new chooser
and a choice simultaneous with or preceding the sighting fail. -/
theorem sightThenChoice :
    exhaustive kanya = true ∧
    exhaustive {kanya with mainAgent := 2} = false ∧
    exhaustive {kanya with mainTime := 2} = false ∧
    exhaustive {kanya with mainTime := 1} = false := by decide

/-- Brāhmaṇavedaṃ bhojayati, for each transitive vid gloss.
An instrument in place of the object fails even on the same timeline. -/
private def brahmana (r : Root) : Survey :=
  ⟨⟨propose r .namul,.object,.all,"brāhmaṇa"⟩,4,4,0,5⟩

theorem vidThenFeeding :
    exhaustive (brahmana .vidKnow) = true ∧
    exhaustive (brahmana .vidFind) = true ∧
    exhaustive (brahmana .vidConsider) = true ∧
    exhaustive {brahmana .vidKnow with role := .instrument} = false := by decide

/-!
## Yāvat and extent

For 30 the Bālamanoramā (on Siddhāntakaumudī 3351) treats even
the extent of time with intransitive jīv as karman. Temporal priority
of the two events would be inappropriate there. Padamañjarī takes
vinda specifically as vid in the sense of obtaining. A quantified
extent need not be distributive as in 29.

* [Bālamanoramā](https://sa.wikisource.org/wiki/सिद्धान्तकौमुदी_(बालमनोरमा_उत्तर-४))
* [Nyāsa on 30](https://sanskritvidya.com/panini/3/4/30)
-/
def extent (e : Extent) :=
  e.role == .object && e.companion == "yāvat" &&
    [Root.vidFind,.jiv].contains e.i.root && grant e.i [.namul]

def ExtentSpec (e : Extent) :=
  e.role = .object ∧ e.companion = "yāvat" ∧
  (e.i.root = .vidFind ∨ e.i.root = .jiv) ∧ e.i.sense = .action ∧ Takes e.i .namul

private def yavaj : Extent := ⟨propose .jiv .namul,.object,.other,"yāvat"⟩

-- coverage: 3.4.30 | exactExtent | Affix ṇamul for yāvat with vid in the sense of obtaining or with jīv, including the temporal object.
-- reading: 3.4.30 | exactExtent | Kāśikā lexical yāvat, Padamañjarī on vinda and Bālamanoramā on temporal karman without anteriority. | Resolved root, upapada and its role including temporal extent, action reading and marked candidate. | https://sa.wikisource.org/wiki/सिद्धान्तकौमुदी_(बालमनोरमा_उत्तर-४)
theorem exactExtent : RuleExact "3.4.30" extent ExtentSpec := by
  refine ⟨?_,⟨yavaj,by decide⟩,⟨{yavaj with i := propose .vidKnow .namul},by decide⟩⟩
  intro e
  simp [extent,ExtentSpec,grant_iff,and_assoc]

/-!
## Object and instrument with ṇamul

31–33 do not require that the qualifying action was completed earlier.
Compare the [Padamañjarī](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः) gloss
'while filling' for udarapūraṃ bhuṅkte. In 32 and 33 the rainfall
measure is conveyed by the whole expression. Neither the presence
of rain alone nor the noun's denotation alone establishes that reading.
The upapada spelling stays visible on the output side so that even
a long ū in mūṣikābila is protected in the deletion branch.

`purCaus` is pūrayati. `knuCaus` is the ṇijanta of the entry knūyī
cited by Kāśikā at 33. `vrtCaus` is the causative vartayati.
The semantic classes are senses in use, so for instance any word
meaning a garment qualifies at 33. By contrast the cases at 31 and
34–36 refer to precise lexical entries.
-/
inductive Denotation where
  | garment | moistener | hand | self | possession | kin | wealth | other
  deriving DecidableEq

inductive Measure where
  | rainfall | length | other
  deriving DecidableEq

structure Partner where
  i : Input
  role : Role
  lemma : String
  word : String
  after : String
  senses : List Denotation := []
  measure : Option Measure := none

def controlled (q : Partner) (r : Role) :=
  q.role == r && q.word == q.after && grant q.i [.namul]

def Controlled (q : Partner) (r : Role) :=
  q.role = r ∧ q.after = q.word ∧ q.i.sense = .action ∧ Takes q.i .namul

theorem controlled_iff (q : Partner) (r : Role) :
    controlled q r = true ↔ Controlled q r := by
  simp [controlled,Controlled,grant_iff,and_assoc,eq_comm (a := q.word) (b := q.after)]

def filling (q : Partner) :=
  q.i.root == .purCaus && ["carman","udara"].contains q.lemma && controlled q .object

def FillingSpec (q : Partner) :=
  q.i.root = .purCaus ∧ (q.lemma = "carman" ∨ q.lemma = "udara") ∧ Controlled q .object

private def belly : Partner :=
  {i := propose .purCaus .namul,role := .object,lemma := "udara",word := "udara",after := "udara"}

-- coverage: 3.4.31 | exactFilling | Affix ṇamul to the causative pūrayati with carman or udara as object.
-- reading: 3.4.31 | exactFilling | Kāśikā and Padamañjarī requiring transitive pūrayati with a lexical object, without imposing previous completion. | Root and causative analysis, upapada lemma and role, companion spelling and proposed formation. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactFilling : RuleExact "3.4.31" filling FillingSpec := by
  refine ⟨?_,⟨belly,by decide⟩,⟨{belly with role := .instrument},by decide⟩⟩
  intro q
  simp [filling,FillingSpec,controlled_iff,and_assoc]

/-- A second candidate word is computed by erasing the ū only in the
radical. Both alternatives introduce the same marked suffix. -/
def dropLongU : Part → Part
  | .radical letters => .radical (letters.erase 'ū')
  | p => p

def rain (q : Partner) :=
  let full := attach q.i .namul
  q.i.root == .purCaus && q.role == .object && q.measure == some .rainfall &&
  q.i.sense == .action && q.word == q.after &&
  [full,full.map dropLongU].any (fun word => q.i.out == .build word)

def RainSpec (q : Partner) :=
  q.i.root = .purCaus ∧ q.role = .object ∧ q.measure = some .rainfall ∧
  q.i.sense = .action ∧ q.after = q.word ∧
  ∃ letters, (letters = ['p','ū','r'] ∨ letters = ['p','r']) ∧
    q.i.out = .build (q.i.pre.map Part.pre ++
      [.radical letters,.affix .nic,.affix .namul])

private def mouse : Partner :=
  {i := {root := .purCaus,out := .build [.radical ['p','r'],.affix .nic,.affix .namul]},
   role := .object,lemma := "mūṣikābila",word := "mūṣikābila",after := "mūṣikābila",
   measure := some .rainfall}

private theorem retain (ps : List String) :
    (ps.map Part.pre).map dropLongU = ps.map Part.pre := by
  induction ps <;> simp_all [dropLongU]

-- coverage: 3.4.32 | exactRain | Affix ṇamul to object-governed pūrayati in measuring rain, optionally deleting just the ū of pūr.
-- reading: 3.4.32 | exactRain | Kāśikā reading anyatarasyām on ū deletion and asya restricting its target to pūrayati. | Causative root, upapada role and spelling, measure conveyed by the expression, proposed stem and suffix chain. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactRain : RuleExact "3.4.32" rain RainSpec := by
  refine ⟨?_,⟨mouse,by decide⟩,⟨{mouse with after := "mṣikābila"},by decide⟩⟩
  intro q
  by_cases hr : q.i.root = .purCaus
  · simp only [rain,RainSpec,hr,attach,baseParts,List.map_append,retain]
    simp [dropLongU,List.append_assoc,or_and_right,exists_or,and_assoc,eq_comm (a := q.word) (b := q.after)]
  · simp [rain,RainSpec,hr]

def garment (q : Partner) :=
  q.i.root == .knuCaus && q.measure == some .rainfall &&
  q.senses.contains .garment && controlled q .object

def GarmentSpec (q : Partner) :=
  q.i.root = .knuCaus ∧ q.measure = some .rainfall ∧
  Denotation.garment ∈ q.senses ∧ Controlled q .object

private def cloth : Partner :=
  {i := propose .knuCaus .namul,role := .object,lemma := "vastra",word := "vastra",
   after := "vastra",senses := [.garment],measure := some .rainfall}

-- coverage: 3.4.33 | exactGarment | Affix ṇamul to the causative knopayati for a rainfall measure with any garment-denoting object.
-- reading: 3.4.33 | exactGarment | Kāśikā and Padamañjarī taking cela by meaning and continuing the whole-expression rain measure from 32. | Derived verbal identity, role and meaning of the upapada, measurement reading and proposed chain. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactGarment : RuleExact "3.4.33" garment GarmentSpec := by
  refine ⟨?_,⟨cloth,by decide⟩,⟨{cloth with measure := none},by decide⟩⟩
  intro q
  simp [garment,GarmentSpec,controlled_iff,and_assoc]


/-!
## Kaṣ and following roots

We check these clauses in conjunction with the shared construction
of 3.4.46, without claiming a separate certification of that rule.
Kāśikā there requires the same verb to accompany the formation.
Padamañjarī at 34 and 37 identifies the specific and general
descriptions of one activity, with the same agent and no imposed
relative chronology. This distinguishes the injury branch of 37 from
the different-activity use of 48. The same-root check is lexical and
imposes no identity of tense or adjacency in the utterance.

The second element of the lexical address identifies the specific
entry even within a root family. In particular `push` covers puṣ
including puṣṇāti and puṣyati (see [3.4.40](https://sanskritvidya.com/panini/3/4/40)).
The sense list records applicable senses in context, including more
specific instances of the named classes. For instance a cow as one's
possession can exemplify sva. The word alone cannot establish that role.
-/
structure Echo where
  q : Partner
  entry : Nat
  main : Option (Root × Nat)
  agent : Nat
  mainAgent : Nat
  event : Nat
  mainEvent : Nat

def linked (e : Echo) (role : Role) :=
  e.main.any (fun p => p.1 == e.q.i.root && p.2 == e.entry) &&
  (e.agent,e.event) == (e.mainAgent,e.mainEvent) && controlled e.q role

def Linked (e : Echo) (role : Role) :=
  e.main = some (e.q.i.root,e.entry) ∧ e.agent = e.mainAgent ∧
  e.event = e.mainEvent ∧ Controlled e.q role

theorem linked_iff (e : Echo) (role : Role) :
    linked e role = true ↔ Linked e role := by
  cases h : e.main with
  | none => simp [linked,Linked,h]
  | some pair =>
    rcases pair with ⟨r,n⟩
    simp [linked,Linked,h,controlled_iff,and_assoc]

private def qualify (r : Root) (role : Role) (w : String)
    (ss : List Denotation := []) : Echo :=
  {q := {i := propose r .namul,role,lemma := w,word := w,after := w,senses := ss},
   entry := 0,main := some (r,0),agent := 1,mainAgent := 1,event := 2,mainEvent := 2}

def uproot (e : Echo) :=
  e.q.i.root == .kash && ["nimūla","samūla"].contains e.q.lemma && linked e .object

def UprootSpec (e : Echo) :=
  e.q.i.root = .kash ∧ (e.q.lemma = "nimūla" ∨ e.q.lemma = "samūla") ∧ Linked e .object

private def nimula := qualify .kash .object "nimūla"

-- coverage: 3.4.34 | exactUproot | Affix ṇamul to kaṣ with nimūla or samūla as object and the matching verbal use.
-- reading: 3.4.34 | exactUproot | Kāśikā and Padamañjarī on the start of the 46 group, with shared agent and no temporal priority. | Companion lemma and role, event and agent links, lexical addresses of both verbs and proposed formation. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactUproot : RuleExact "3.4.34" uproot UprootSpec := by
  refine ⟨?_,⟨nimula,by decide⟩,⟨{nimula with main := none},by decide⟩⟩
  intro e
  simp [uproot,UprootSpec,linked_iff,and_assoc]

def grindDry (e : Echo) :=
  e.q.i.root == .pish && ["śuṣka","cūrṇa","rūkṣa"].contains e.q.lemma &&
    linked e .object

def GrindSpec (e : Echo) :=
  e.q.i.root = .pish ∧
  (e.q.lemma = "śuṣka" ∨ e.q.lemma = "cūrṇa" ∨ e.q.lemma = "rūkṣa") ∧
  Linked e .object

private def curna := qualify .pish .object "cūrṇa"

-- coverage: 3.4.35 | exactGrind | Affix ṇamul to piṣ with any of śuṣka, cūrṇa and rūkṣa as object, with the matching verb.
-- reading: 3.4.35 | exactGrind | Kāśikā retaining karman for all three entries within the shared construction of 46. | Lexical upapada and role, verbal addresses, action and agent references and proposed marked word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactGrind : RuleExact "3.4.35" grindDry GrindSpec := by
  refine ⟨?_,⟨curna,by decide⟩,⟨qualify .pish .instrument "cūrṇa",by decide⟩⟩
  intro e
  simp [grindDry,GrindSpec,linked_iff,and_assoc]

/-- Yathāsaṃkhya pairs matching positions. Here jīva denotes the
living object taken alive, as in the Padamañjarī. -/
def matchObjects (e : Echo) :=
  let words := ["samūla","akṛta","jīva"]
  let roots := [Root.han,.krny,.grah]
  (words.zip roots).contains (e.q.lemma,e.q.i.root) && linked e .object

def MatchSpec (e : Echo) :=
  ((e.q.lemma = "samūla" ∧ e.q.i.root = .han) ∨
   (e.q.lemma = "akṛta" ∧ e.q.i.root = .krny) ∨
   (e.q.lemma = "jīva" ∧ e.q.i.root = .grah)) ∧ Linked e .object

-- coverage: 3.4.36 | exactMatch | Affix ṇamul for precisely samūla with han, akṛta with kṛñ and jīva with grah in the object construction.
-- reading: 3.4.36 | exactMatch | Kāśikā yathāsaṃkhya pairing of the two triples with karman and the matching use of 46. | Contextually identified lexical entries, role, agent and event IDs, accompanying verb and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactMatch : RuleExact "3.4.36" matchObjects MatchSpec := by
  refine ⟨?_,⟨qualify .grah .object "jīva",by decide⟩,
    ⟨qualify .han .object "jīva",by decide⟩⟩
  intro e
  simp [matchObjects,MatchSpec,linked_iff,List.zip]

def strike (e : Echo) := e.q.i.root == .han && linked e .instrument

def StrikeSpec (e : Echo) :=
  e.q.i.root = .han ∧ Linked e .instrument

private def sword := qualify .han .instrument "asi"

-- coverage: 3.4.37 | exactStrike | Affix ṇamul to han with any instrument and matching verbal use, including injurious striking.
-- reading: 3.4.37 | exactStrike | Kāśikā prior priority for han with Padamañjarī excluding the distinct-activity relation at 48. | Instrument role, lexically identified dhātus, agent and event references and proposed marked word. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः
theorem exactStrike : RuleExact "3.4.37" strike StrikeSpec := by
  refine ⟨?_,⟨sword,by decide⟩,⟨{sword with mainEvent := 3},by decide⟩⟩
  intro e
  simp [strike,StrikeSpec,linked_iff]

def instrument (e : Echo) (rs : List Root) (classes : List Denotation) :=
  rs.contains e.q.i.root && classes.any e.q.senses.contains && linked e .instrument

theorem instrument_iff (e : Echo) (rs : List Root) (classes : List Denotation) :
    instrument e rs classes = true ↔
    e.q.i.root ∈ rs ∧ (∃ d ∈ classes, d ∈ e.q.senses) ∧ Linked e .instrument := by
  simp [instrument,linked_iff,List.any_eq_true,and_assoc]

def MoistenSpec (e : Echo) :=
  e.q.i.root = .pish ∧ Denotation.moistener ∈ e.q.senses ∧ Linked e .instrument

private def oil := qualify .pish .instrument "taila" [.moistener]

-- coverage: 3.4.38 | exactMoisten | Affix ṇamul to piṣ for an instrument used to moisten, including water and oil.
-- reading: 3.4.38 | exactMoisten | Kāśikā taking snehana by instrumental function, distinct from the piṣ object list at 35, with 46. | Instrument meaning and role, lexeme references, actor and event identity and proposed formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactMoisten : RuleExact "3.4.38" (fun e => instrument e [.pish] [.moistener]) MoistenSpec := by
  refine ⟨?_,⟨oil,by decide⟩,⟨curna,by decide⟩⟩
  intro e
  simp [instrument_iff,MoistenSpec]

def HandSpec (e : Echo) :=
  (e.q.i.root = .vrtCaus ∨ e.q.i.root = .grah) ∧
  Denotation.hand ∈ e.q.senses ∧ Linked e .instrument

private def hand := qualify .vrtCaus .instrument "kara" [.hand]

-- coverage: 3.4.39 | exactHand | Affix ṇamul with a hand-denoting instrument to causative vartayati or grah.
-- reading: 3.4.39 | exactHand | Kāśikā and Padamañjarī taking hasta by meaning and varti as ṇijanta in the shared construction of 46. | Instrument and sense, derived root identity, matching lexical, agent and event references, candidate suffix chain. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactHand : RuleExact "3.4.39" (fun e => instrument e [.vrtCaus,.grah] [.hand]) HandSpec := by
  refine ⟨?_,⟨hand,by decide⟩,
    ⟨qualify (.other 8) .instrument "kara" [.hand],by decide⟩⟩
  intro e
  simp [instrument_iff,HandSpec]

def own := [Denotation.self,.possession,.kin,.wealth]

def OwnSpec (e : Echo) :=
  e.q.i.root = .push ∧
  (Denotation.self ∈ e.q.senses ∨ Denotation.possession ∈ e.q.senses ∨
   Denotation.kin ∈ e.q.senses ∨ Denotation.wealth ∈ e.q.senses) ∧
  Linked e .instrument

private def cow := qualify .push .instrument "go" [.possession]

-- coverage: 3.4.40 | exactOwn | Affix ṇamul to puṣ with an instrument denoting self, belongings, kin or wealth.
-- reading: 3.4.40 | exactOwn | Kāśikā semantic extension of sva to all four classes with the verbal correspondence of 46. | Contextual senses and role of the companion, lexical entries, event and actor links and proposed formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactOwn : RuleExact "3.4.40" (fun e => instrument e [.push] own) OwnSpec := by
  refine ⟨?_,⟨cow,by decide⟩,⟨qualify .push .instrument "go" [.other],by decide⟩⟩
  intro e
  simp [instrument_iff,OwnSpec,own,exists_or,or_and_right]

theorem distinct_pish_roles (e : Echo) (h : grindDry e = true) :
    instrument e [.pish] [.moistener] = false := by
  have object := ((exactGrind.iff_spec e).mp h).2.2.2.2.2.1
  simp [instrument,linked,controlled,object]



end Panini.Certified.Nonfinite

