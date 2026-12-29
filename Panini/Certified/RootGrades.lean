import Panini.RuleExact
import Panini.Batch.B173
import Panini.Batch.B174
import Panini.Batch.B175

/-!
# Aṅga operations in the third quarter of chapter 7

The Kāśikā is read by text and by number. The parallel chapter edition is
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
The analyses below are local. A negative result means the *queried rule*
does not license this operation. It says nothing about other possible
rules at that boundary. A prohibition tests retention at the site of the
prohibited operation. An optional prescription admits both alternatives
within its domain.

Spellings are segmented SLP1 (G gh, W ṭh, Y ñ, R ṇ, S ś, z ṣ, f ṛ, F ṝ,
x ḷ, O au). Upstream analysis supplies lexical identities including the
sense of a homonymous root, the immediately attached affix and its markers,
and the current visible segments. Markers have been stripped from the
visible strings. A root name names the lexical item even when a vowel has
already changed. Preverbs and preceding compound members are external to
the root. A slot output replaces just that slot, leaving its frame intact.
These are segmental operations before further junction, accent or inflection.
-/
namespace Panini.Certified.RootGrades

open Batch
abbrev Text := List Char

/-! ## 7.3.51. Affix-initial ṭh

The two special endings are the actual uṇādi affixes, not arbitrary
homophones. The unaugmented sūtra is used here, without the separate
proposal to add dos. The final of the base is read before deletion
conditioned by the ordinary ik substitute.
-/

inductive Ending where
  | isAffix | usAffix | other (last : Char)
  deriving DecidableEq

structure Tha where
  base : Ending
  affix : Text
  result : Text

private def shortK : Ending → Bool
  | .other x => (B173.kEndings.contains (some x)) || x == 'X'
  | _ => true

def thaRun (q : Tha) : Bool :=
  shortK q.base && q.affix.head? == some 'W' && q.result == 'k' :: q.affix.tail

def SubstituteK (q : Tha) : Prop :=
  (q.base = .isAffix ∨ q.base = .usAffix ∨
    ∃ x, q.base = .other x ∧
      (x = 'u' ∨ x = 'U' ∨ x = 'f' ∨ x = 'F' ∨ x = 'x' ∨ x = 't' ∨ x = 'X')) ∧
    ∃ rest, q.affix = 'W' :: rest ∧ q.result = 'k' :: rest

-- coverage: 7.3.51 | exactTha | Replace initial ṭh by k preserving the rest of the affix after is or us as affixes, a vowel of uk or t.
-- reading: 7.3.51 | exactTha | Kāśikā and Nyāsa with the two specifically prescribed endings and savarṇas of uk, without the supplement on dos. | Predeletion ending analysis, SLP1 including hypothetical X for long vocalic l, affix and replacement. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.51.htm
theorem exactTha : RuleExact "7.3.51" thaRun SubstituteK := by
  refine ⟨?_, ⟨⟨.isAffix, ['W','a'], ['k','a']⟩, rfl⟩,
    ⟨⟨.other 's', ['W','a'], ['k','a']⟩, rfl⟩⟩
  rintro ⟨b, a, o⟩
  cases b <;> cases a <;> simp [thaRun, shortK, SubstituteK, B173.kEndings, or_assoc, and_assoc]

/-! ## 7.3.52 and 7.3.59–69. Final palatals

The ghit class includes ghañ. Both c and j can change under either
trigger. Separate queries for 7.3.52 and its restrictions let us distinguish
two independent reasons for retaining a consonant. We follow the sūtra
reading rather than the alternative generalization from niṣṭhā.
-/

inductive Suffix where
  | ghan | otherGhit | nyat | ka | other
  deriving DecidableEq

def Suffix.ghit : Suffix → Bool
  | .ghan | .otherGhit => true
  | _ => false

def Suffix.cause (s : Suffix) := s.ghit || s == .nyat

def Trigger (s : Suffix) := s = .ghan ∨ s = .otherGhit ∨ s = .nyat

theorem cause_iff (s : Suffix) : s.cause = true ↔ Trigger s := by
  cases s <;> simp [Suffix.cause, Suffix.ghit, Trigger]

structure Edge where
  body : Text
  last : Char
  suffix : Suffix
  result : Text

def Edge.root (e : Edge) := e.body ++ [e.last]

def palatal (e : Edge) := ['c','j'].contains e.last

def velarRun (e : Edge) :=
  e.suffix.cause && palatal e && e.result == e.body ++ [B173.velar e.last]

def Velar (e : Edge) :=
  Trigger e.suffix ∧
    ((e.last = 'c' ∧ e.result = e.body ++ ['k']) ∨
     (e.last = 'j' ∧ e.result = e.body ++ ['g']))

-- coverage: 7.3.52 | exactVelar | Both c to k and j to g at the right edge of an aṅga before either a ghit affix or ṇyat, retaining its body.
-- reading: 7.3.52 | exactVelar | Kāśikā and Nyāsa reject pairwise alignment of the two targets and the two triggers, before separate prohibitions. | Visible body and last sound, following suffix class and proposed new aṅga. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.52.htm
theorem exactVelar : RuleExact "7.3.52" velarRun Velar := by
  refine ⟨?_, ⟨⟨['p','a'], 'c', .nyat, ['p','a','k']⟩, rfl⟩,
    ⟨⟨['p','a'], 'c', .other, ['p','a','k']⟩, rfl⟩⟩
  intro e
  by_cases hc : e.last = 'c' <;> by_cases hj : e.last = 'j' <;>
    simp_all [velarRun, Velar, palatal, cause_iff, B173.velar]


/-! ## 7.3.54–58. At the head of a root

Here the local window begins immediately after any reduplicant and
ends at any convenient point past the initial. The n test in 54 uses
literal adjacency to h. In contrast the ñ and ṇ tests inspect the
markers of the affix directly attached to han, allowing intervening
root material. An outer derivative's markers do not go in that list.

The cause belongs to the reduplicant actually preceding the site.
We distinguish simple, causative and further derived bases. The
Kāśikā interprets the explicit exclusion of caṅ in 56 to include
hi + ṇic under other causes, e.g. the desiderative of the causative.
A ji from the samprasāraṇa of jyā is not the lexical ji.
-/

inductive Head where
  | han | hiMotion | jiConquer | ciCollect | fromJya | other (c : Char)
  deriving DecidableEq

def Head.sound : Head → Char
  | .han | .hiMotion => 'h'
  | .jiConquer | .fromJya => 'j'
  | .ciCollect => 'c'
  | .other c => c

inductive Cause where
  | san | lit | cang | other
  deriving DecidableEq

inductive Repetition where
  | none | own (cause : Cause) | causative (cause : Cause) | outer (cause : Cause)
  deriving DecidableEq

structure Initial where
  root : Head
  copy : Repetition
  rest : Text
  directMarkers : Text
  result : Text

private def atHead (q : Initial) (target : Head) (context : Bool) (optional := false) :=
  q.root == target && context &&
    (q.result == B173.velar q.root.sound :: q.rest ||
      optional && q.result == q.root.sound :: q.rest)

private theorem atHead_iff (q : Initial) (r : Head) (b opt : Bool) :
    atHead q r b opt = true ↔ q.root = r ∧ b = true ∧
      (q.result = B173.velar r.sound :: q.rest ∨ opt = true ∧ q.result = r.sound :: q.rest) := by
  by_cases h : q.root = r <;> simp [atHead, h, and_assoc]

def hanRun (q : Initial) :=
  atHead q .han (q.directMarkers.any (fun c => c == 'Y' || c == 'R') ||
    q.rest.head? == some 'n')

def Han (q : Initial) :=
  q.root = .han ∧ ('Y' ∈ q.directMarkers ∨ 'R' ∈ q.directMarkers ∨
    ∃ xs, q.rest = 'n' :: xs) ∧ q.result = 'G' :: q.rest

-- coverage: 7.3.54 | exactHan | Replace h of han by gh for either direct affix marker ñ or ṇ, or for immediately following n.
-- reading: 7.3.54 | exactHan | Kāśikā distinguishes attachment to the root from audible adjacency to h after loss of the vowel. | Root identity, live marker list on its own affix, right context and proposed replacement window. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.54.htm
theorem exactHan : RuleExact "7.3.54" hanRun Han := by
  refine ⟨?_, ⟨⟨.han, .none, ['n','a'], [], ['G','n','a']⟩, rfl⟩,
    ⟨⟨.han, .none, ['a','n'], [], ['G','a','n']⟩, rfl⟩⟩
  intro q
  cases h : q.rest <;>
    simp [hanRun, atHead_iff, Han, Head.sound, B173.velar, List.any_eq_true,
      exists_or, and_or_left, or_assoc, h]

def copiedHanRun (q : Initial) :=
  atHead q .han (match q.copy with | .own _ => true | _ => false)

def CopiedHan (q : Initial) :=
  q.root = .han ∧ (∃ c, q.copy = .own c) ∧ q.result = 'G' :: q.rest

-- coverage: 7.3.55 | exactCopiedHan | Replace h of han by gh after the reduplicant of han itself, independently of marker or adjacency to n.
-- reading: 7.3.55 | exactCopiedHan | Kāśikā excludes a copy belonging to a further derivative, as in jihananīyiṣati. | Lexical root, source of the preceding reduplicant and proposed realization of the window. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.55.htm
theorem exactCopiedHan : RuleExact "7.3.55" copiedHanRun CopiedHan := by
  refine ⟨?_, ⟨⟨.han, .own .san, ['A'], [], ['G','A']⟩, rfl⟩,
    ⟨⟨.han, .outer .san, ['a'], [], ['G','a']⟩, rfl⟩⟩
  intro q
  cases h : q.copy <;> simp [copiedHanRun, atHead_iff, CopiedHan, h, Head.sound, B173.velar]

def hiRun (q : Initial) :=
  atHead q .hiMotion (match q.copy with
    | .own c | .causative c => c != .cang
    | _ => false)

def Hi (q : Initial) :=
  q.root = .hiMotion ∧
    (∃ c, c ≠ .cang ∧ (q.copy = .own c ∨ q.copy = .causative c)) ∧
    q.result = 'G' :: q.rest

-- coverage: 7.3.56 | exactHi | Replace h of hi by gh after reduplication outside caṅ, including causative hi with a different cause.
-- reading: 7.3.56 | exactHi | Kāśikā takes the explicit caṅ exclusion as evidence for including the ṇic extension in the other cases. | Lexical hi of hinoti, preceding copy with derivational source, context and proposed window. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.56.htm
theorem exactHi : RuleExact "7.3.56" hiRun Hi := by
  refine ⟨?_, ⟨⟨.hiMotion, .causative .san, ['A'], [], ['G','A']⟩, rfl⟩,
    ⟨⟨.hiMotion, .causative .cang, ['a'], [], ['G','a']⟩, rfl⟩⟩
  intro q
  cases h : q.copy <;> simp [hiRun, atHead_iff, Hi, h, Head.sound, B173.velar]

private def sanLit : Repetition → Bool
  | .own .san | .own .lit => true
  | _ => false

private theorem sanLit_iff (r : Repetition) :
    sanLit r = true ↔ r = .own .san ∨ r = .own .lit := by
  cases r with
  | own c => cases c <;> decide
  | _ => simp [sanLit]

def jiRun (q : Initial) := atHead q .jiConquer (sanLit q.copy)

def Ji (q : Initial) :=
  q.root = .jiConquer ∧ (q.copy = .own .san ∨ q.copy = .own .lit) ∧
    q.result = 'g' :: q.rest

-- coverage: 7.3.57 | exactJi | Replace the j of lexical ji by g after its reduplicant under san or liṭ.
-- reading: 7.3.57 | exactJi | Kāśikā excludes a derived ji from jyā and reduplication under other causes. | Lexical source of the initial, cause and ownership of the copy and proposed segment window. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactJi : RuleExact "7.3.57" jiRun Ji := by
  refine ⟨?_, ⟨⟨.jiConquer, .own .lit, ['A'], [], ['g','A']⟩, rfl⟩,
    ⟨⟨.fromJya, .own .lit, ['i'], [], ['g','i']⟩, rfl⟩⟩
  intro q
  simp [jiRun, atHead_iff, Ji, sanLit_iff, Head.sound, B173.velar]

def ciRun (q : Initial) := atHead q .ciCollect (sanLit q.copy) true

def Ci (q : Initial) :=
  q.root = .ciCollect ∧ (q.copy = .own .san ∨ q.copy = .own .lit) ∧
    (q.result = 'k' :: q.rest ∨ q.result = 'c' :: q.rest)

-- coverage: 7.3.58 | exactCi | Permit both k and retained c in ci after its reduplicant under san or liṭ.
-- reading: 7.3.58 | exactCi | Kāśikā applies the carried san and liṭ conditions to cinoti with both branches of vibhāṣā. | Root identity, ownership and cause of reduplication and proposed segment window. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.58.htm
theorem exactCi : RuleExact "7.3.58" ciRun Ci := by
  refine ⟨?_, ⟨⟨.ciCollect, .own .san, ['I'], [], ['k','I']⟩, rfl⟩,
    ⟨⟨.ciCollect, .own .other, ['I'], [], ['k','I']⟩, rfl⟩⟩
  intro q
  simp [ciRun, atHead_iff, Ci, sanLit_iff, Head.sound, B173.velar]


/-! ## Prohibitions with arbitrary left context -/

private def keep (e : Edge) (test : Bool) :=
  e.suffix.cause && test && palatal e && e.result == e.root

private def Retained (e : Edge) :=
  (e.last = 'c' ∨ e.last = 'j') ∧ e.result = e.body ++ [e.last]

private theorem keep_iff (e : Edge) (test : Bool) :
    keep e test = true ↔ Trigger e.suffix ∧ test = true ∧ Retained e := by
  simp [keep, cause_iff, Retained, palatal, Edge.root, and_assoc]

def initialKuRun (e : Edge) :=
  keep e (B173.velarSeries.contains e.root.head?)

def InitialKu (e : Edge) :=
  Trigger e.suffix ∧
    (∃ c cs, e.root = c :: cs ∧
      (c = 'k' ∨ c = 'K' ∨ c = 'g' ∨ c = 'G' ∨ c = 'N')) ∧ Retained e

-- coverage: 7.3.59 | exactInitialKu | Block final c or j velarization of any root beginning with a member of the velar series before ghit or ṇyat.
-- reading: 7.3.59 | exactInitialKu | Kāśikā on the sūtra formulation, all five initial stops including the nasal, regardless of preceding preverbs. | Root body excluding prefixes, final, following affix and proposed retained root. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.59.htm
theorem exactInitialKu : RuleExact "7.3.59" initialKuRun InitialKu := by
  refine ⟨?_, ⟨⟨['k','U'], 'j', .ghan, ['k','U','j']⟩, rfl⟩,
    ⟨⟨['p','a'], 'c', .ghan, ['p','a','c']⟩, rfl⟩⟩
  intro e
  unfold initialKuRun InitialKu
  rw [keep_iff]
  cases e.root <;> simp [B173.velarSeries]

/-- Here root identities are read before unrelated vowel grading.
Kāśikā points out that 2.4.56 would already have substituted vī
for aj before ṇyat. We exclude this case, rather than presenting a
putative output as evidence for a possible lexical combination. -/
def ajRun (e : Edge) :=
  keep e (e.last == 'j' && (e.body == ['v','r','a'] ||
    (e.body == ['a'] && e.suffix.ghit)))

def AjVraj (e : Edge) :=
  Trigger e.suffix ∧
    (e.body = ['v','r','a'] ∨ (e.body = ['a'] ∧ (e.suffix = .ghan ∨ e.suffix = .otherGhit))) ∧
    e.last = 'j' ∧ e.result = e.body ++ ['j']

-- coverage: 7.3.60 | exactAj | Protect final j of vraj before ghit and ṇyat and of surviving aj before ghit.
-- reading: 7.3.60 | exactAj | Kāśikā on the named pair with prior vī substitution accounted for, without the Nyāsa addition of vaj. | Segmented lexical root, suffix class and proposed local root without other operations. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.60.htm
theorem exactAj : RuleExact "7.3.60" ajRun AjVraj := by
  refine ⟨?_, ⟨⟨['a'], 'j', .ghan, ['a','j']⟩, rfl⟩,
    ⟨⟨['a'], 'j', .nyat, ['a','j']⟩, rfl⟩⟩
  intro e
  have h : e.suffix.ghit = true ↔ e.suffix = .ghan ∨ e.suffix = .otherGhit := by
    cases e.suffix <;> simp [Suffix.ghit]
  by_cases hj : e.last = 'j' <;> simp [ajRun, keep_iff, h, AjVraj, Retained, hj]

def motionRun (e : Edge) (motion : Bool) :=
  keep e (motion && e.body == ['v','a','Y'] && e.last == 'c')

def Motion (p : Edge × Bool) :=
  p.2 = true ∧ Trigger p.1.suffix ∧ p.1.body = ['v','a','Y'] ∧
    p.1.last = 'c' ∧ p.1.result = ['v','a','Y','c']

-- coverage: 7.3.63 | exactMotion | Keep final c of vañc used of motion before a ghit affix or ṇyat.
-- reading: 7.3.63 | exactMotion | Kāśikā excludes the sense of crookedness and retains the root in the motion sense. | Lexical root, suffix, motion reading and proposed root before other processes. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactMotion : RuleExact "7.3.63" (fun p => motionRun p.1 p.2) Motion := by
  refine ⟨?_, ⟨(⟨['v','a','Y'], 'c', .nyat, ['v','a','Y','c']⟩, true), rfl⟩,
    ⟨(⟨['v','a','Y'], 'c', .nyat, ['v','a','Y','c']⟩, false), rfl⟩⟩
  rintro ⟨e, m⟩
  by_cases hc : e.last = 'c' <;> by_cases hb : e.body = ['v','a','Y'] <;>
    simp [Motion, motionRun, keep_iff, Retained, hb, hc, and_assoc, and_left_comm, and_comm]

def necessaryRun (p : Edge × Bool) :=
  keep p.1 (p.2 && p.1.suffix == .nyat)

def Necessary (p : Edge × Bool) :=
  p.2 = true ∧ p.1.suffix = .nyat ∧ Retained p.1

-- coverage: 7.3.65 | exactNecessary | Retain final c or j before ṇyat in the necessity reading.
-- reading: 7.3.65 | exactNecessary | Kāśikā uses the sense of necessity, with no lexical restriction on the eligible palatal-final base. | Aṅga and proposed result, suffix identity and intended modality supplied by the construction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactNecessary : RuleExact "7.3.65" necessaryRun Necessary := by
  refine ⟨?_, ⟨(⟨['p','a'], 'c', .nyat, ['p','a','c']⟩, true), rfl⟩,
    ⟨(⟨['p','a'], 'c', .ghan, ['p','a','c']⟩, true), rfl⟩⟩
  intro p
  cases h : p.1.suffix <;> simp [Necessary, necessaryRun, keep_iff, Trigger, h]


/-! ## Lexical forms under ghañ, ka and ṇyat

A query tests an affix analysis together with the full local *stem*
(root plus realized suffix). The preceding member is kept separate, so
ni + ubja yields nyubja at junction, pra + yojya yields prayojya and
so forth. For the two fixed forms in 61 we use the b reading of ubj.
The first member in 62 can be a preverb or a nominal. Kāśikā treats
pra and anu as illustrative, e.g. also upa, upāṃśu and ṛtu.
-/

inductive Key where
  | bhuj | ubj | yaj | uc | yac | ruc | vac | rc | yuj | other
  deriving DecidableEq

inductive Prior where
  | bare | pra | ni | anu | different
  deriving DecidableEq

inductive Sense where
  | hand | illness | ritualPart | linguisticName | tenthDay | possible | edible | other
  deriving DecidableEq

structure Named where
  root : Key
  prior : Prior
  suffix : Suffix
  sense : Sense
  result : Text

def fixedRun (q : Named) :=
  q.suffix == .ghan &&
    match q.root with
    | .bhuj => q.prior == .bare && q.sense == .hand && q.result == "Buj".toList ++ ['a']
    | .ubj => q.prior == .ni && q.sense == .illness && q.result == "ubj".toList ++ ['a']
    | _ => false

def HandIllness (q : Named) :=
  q.suffix = .ghan ∧
    ((q.root = .bhuj ∧ q.prior = .bare ∧ q.sense = .hand ∧ q.result = ['B','u','j','a']) ∨
     (q.root = .ubj ∧ q.prior = .ni ∧ q.sense = .illness ∧ q.result = ['u','b','j','a']))

-- coverage: 7.3.61 | exactFixed | Form bhuja for hand without guṇa or velarization, and ni plus ubja for illness without velarization.
-- reading: 7.3.61 | exactFixed | Kāśikā treats the two as fixed ghañ derivatives, with the b reading of ubj. | Lexical source, preceding member, meaning, suffix and root-plus-suffix stem before junction. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.61.htm
theorem exactFixed : RuleExact "7.3.61" fixedRun HandIllness := by
  refine ⟨?_, ⟨⟨.ubj,.ni,.ghan,.illness,"ubja".toList⟩, rfl⟩,
    ⟨⟨.bhuj,.bare,.ghan,.hand,"Boga".toList⟩, rfl⟩⟩
  intro q
  cases h : q.root <;> simp [fixedRun, HandIllness, h, and_assoc] <;> rfl

def ritualRun (q : Named) :=
  q.root == .yaj && q.suffix == .ghan && q.prior != .bare &&
    q.sense == .ritualPart && q.result == "yAj".toList ++ ['a']

def Ritual (q : Named) :=
  q.root = .yaj ∧ q.suffix = .ghan ∧
    (q.prior = .pra ∨ q.prior = .anu ∨ q.prior = .ni ∨ q.prior = .different) ∧
    q.sense = .ritualPart ∧ q.result = ['y','A','j','a']

-- coverage: 7.3.62 | exactRitual | Keep j in ghañ derivatives in yāja naming sacrificial components with pra, anu or comparable preceding members.
-- reading: 7.3.62 | exactRitual | Kāśikā and Nyāsa take the two names as illustrative of other such formations in yaj, excluding nonritual meanings. | Lexical root, preceding member, use for a ritual component, candidate affix and unjoined local stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.62.htm
theorem exactRitual : RuleExact "7.3.62" ritualRun Ritual := by
  refine ⟨?_, ⟨⟨.yaj,.pra,.ghan,.ritualPart,"yAja".toList⟩, rfl⟩,
    ⟨⟨.yaj,.anu,.ghan,.other,"yAja".toList⟩, rfl⟩⟩
  intro q
  cases h : q.prior <;> simp [ritualRun, Ritual, h, and_assoc] <;> rfl

/-- Here only, we include accent in the proposal. The choice of ka
over ghañ is significant even though the segmental output could agree.
Index accents by syllable from zero. -/
def okaRun (p : Named × Nat) :=
  p.1.root == .uc && p.1.suffix == .ka &&
    p.1.result == B175.guna 'u' ++ [B173.velar 'c','a'] && p.2 == 1

def Oka (p : Named × Nat) :=
  p.1.root = .uc ∧ p.1.suffix = .ka ∧ p.1.result = ['o','k','a'] ∧ p.2 = 1

-- coverage: 7.3.64 | exactOka | Form final-accented oka from uc with ka, applying both guṇa and velarization.
-- reading: 7.3.64 | exactOka | Kāśikā identifies both irregular operations and explains ka by final accent, independently of preceding material. | Lexical root, attached suffix, proposed unjoined local stem and local udātta syllable index. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.64.htm
theorem exactOka : RuleExact "7.3.64" okaRun Oka := by
  refine ⟨?_, ⟨(⟨.uc,.ni,.ka,.other,"oka".toList⟩, 1), rfl⟩,
    ⟨(⟨.uc,.ni,.ka,.other,"oka".toList⟩, 0), rfl⟩⟩
  intro p
  simp [okaRun, Oka, B175.guna, B173.velar, and_assoc]

/-! The first interpretation in the Kāśikā on 66 explicitly includes
pra-vac as the name of a text. For ṛc the nipātana also admits ṇyat
itself despite the apparent scope of kyap. The lexical addition tyaj
is outside the named sūtra. The separate, exceptional avivākya name
of day ten of the daśarātra is excluded from the ordinary vac reading.
-/

private def nyStem (q : Named) (base : Text) :=
  q.suffix == .nyat && q.result == base ++ ['y','a']

def listedRun (q : Named) :=
  match q.root with
  | .yaj => nyStem q ['y','A','j']
  | .yac => nyStem q ['y','A','c']
  | .ruc => nyStem q ('r' :: (B175.guna 'u' ++ ['c']))
  | .vac => q.prior == Prior.pra && nyStem q ['v','A','c']
  | .rc => nyStem q (B175.guna 'f' ++ ['c'])
  | _ => false

def Listed (q : Named) :=
  q.suffix = .nyat ∧
   ((q.root = .yaj ∧ q.result = ['y','A','j','y','a']) ∨
    (q.root = .yac ∧ q.result = ['y','A','c','y','a']) ∨
    (q.root = .ruc ∧ q.result = ['r','o','c','y','a']) ∨
    (q.root = .vac ∧ q.prior = .pra ∧ q.result = ['v','A','c','y','a']) ∨
    (q.root = .rc ∧ q.result = ['a','r','c','y','a']))

-- coverage: 7.3.66 | exactListed | With ṇyat retain the palatal of yaj, yāc, ruc, pra-vac and ṛc and derive all five local stems.
-- reading: 7.3.66 | exactListed | Kāśikā first reading with pra-vac even for a text name and ṛc accepting ṇyat by nipātana, excluding the tyaj supplement. | Lexical root, immediate preverb, candidate suffix and unjoined root-plus-suffix stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.66.htm
theorem exactListed : RuleExact "7.3.66" listedRun Listed := by
  refine ⟨?_, ⟨⟨.rc,.bare,.nyat,.other,"arcya".toList⟩, rfl⟩,
    ⟨⟨.vac,.bare,.nyat,.linguisticName,"vAcya".toList⟩, rfl⟩⟩
  intro q
  cases h : q.root <;> simp [listedRun, Listed, h, nyStem, B175.guna, and_left_comm]

def vacRun (q : Named) :=
  q.root == .vac && ![Sense.linguisticName, .tenthDay].contains q.sense &&
    nyStem q ['v','A','c']

def Vac (q : Named) :=
  q.root = .vac ∧ q.sense ≠ .linguisticName ∧ q.sense ≠ .tenthDay ∧
    q.suffix = .nyat ∧ q.result = ['v','A','c','y','a']

-- coverage: 7.3.67 | exactVac | Preserve c of vac in vācya before ṇyat outside linguistic names and the exceptional tenth-day name.
-- reading: 7.3.67 | exactVac | Kāśikā read with its first account at 7.3.66, where pra-vac has a separate grant and avivākya is singled out. | Root, proposed suffix and local stem, with word-name use and the exceptional day identified upstream. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.67.htm
theorem exactVac : RuleExact "7.3.67" vacRun Vac := by
  refine ⟨?_, ⟨⟨.vac,.bare,.nyat,.other,"vAcya".toList⟩, rfl⟩,
    ⟨⟨.vac,.bare,.nyat,.linguisticName,"vAcya".toList⟩, rfl⟩⟩
  intro q
  simp [vacRun, Vac, nyStem, and_assoc, not_or]

def possibleRun (q : Named) :=
  [Prior.pra,.ni].contains q.prior && q.root == .yuj && q.sense == .possible &&
    nyStem q ('y' :: (B175.guna 'u' ++ ['j']))

def Possible (q : Named) :=
  (q.prior = .pra ∨ q.prior = .ni) ∧ q.root = .yuj ∧ q.sense = .possible ∧
    q.suffix = .nyat ∧ q.result = ['y','o','j','y','a']

-- coverage: 7.3.68 | exactPossible | Form prayojya and niyojya with j in the possibility reading of ṇyat.
-- reading: 7.3.68 | exactPossible | Kāśikā takes both specified prefixes with yuj and the meaning of being possible to apply or appoint. | Root, immediate preverb, modal sense, candidate suffix and local stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactPossible : RuleExact "7.3.68" possibleRun Possible := by
  refine ⟨?_, ⟨⟨.yuj,.ni,.nyat,.possible,"yojya".toList⟩, rfl⟩,
    ⟨⟨.yuj,.pra,.nyat,.other,"yojya".toList⟩, rfl⟩⟩
  intro q
  simp [possibleRun, Possible, nyStem, B175.guna, and_assoc]

def foodRun (q : Named) :=
  q.root == .bhuj && q.prior == .bare && q.sense == .edible &&
    nyStem q ('B' :: (B175.guna 'u' ++ ['j']))

def Food (q : Named) :=
  q.root = .bhuj ∧ q.prior = .bare ∧ q.sense = .edible ∧
    q.suffix = .nyat ∧ q.result = ['B','o','j','y','a']

-- coverage: 7.3.69 | exactFood | Form bhojya with j from bhuj and ṇyat for something to be consumed as food.
-- reading: 7.3.69 | exactFood | Kāśikā takes the named derivative and includes anything ingested, including gruel, excluding other objects of enjoyment. | Root, preverb status, semantic class, affix and proposed local stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactFood : RuleExact "7.3.69" foodRun Food := by
  refine ⟨?_, ⟨⟨.bhuj,.bare,.nyat,.edible,"Bojya".toList⟩, rfl⟩,
    ⟨⟨.bhuj,.bare,.nyat,.other,"Bojya".toList⟩, rfl⟩⟩
  intro q
  simp [foodRun, Food, nyStem, B175.guna, and_assoc]


/-! ## 7.3.70–73. Loss of one segment versus loss of the suffix

For leṭ we query the optional step itself, before possible āṭ and
vowel coalescence. The ghu designation is that of 1.1.20. For 72–73
the proposal is the complete residue of the ksa slot, before changes
from the consonant contact. Simple sa does not qualify.
-/

inductive StemType where
  | ghu | other
  deriving DecidableEq

inductive Following where
  | vedicLet | shyan | other
  deriving DecidableEq

structure Loss where
  stem : Text
  classOf : StemType
  after : Following
  result : Text

private def truncate (q : Loss) (v : Char) (optional : Bool) :=
  q.stem.getLast? == some v && (q.result == q.stem.dropLast || optional && q.result == q.stem)

private theorem truncate_iff (q : Loss) (v : Char) (opt : Bool) :
    truncate q v opt = true ↔ ∃ xs, q.stem = xs ++ [v] ∧
      (q.result = xs ∨ opt = true ∧ q.result = xs ++ [v]) := by
  simp only [truncate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨⟨xs, h⟩, k⟩
    exact ⟨xs, h, by simpa [h] using k⟩
  · rintro ⟨xs, h, k⟩
    exact ⟨⟨xs, h⟩, by simpa [h] using k⟩

def ghuRun (q : Loss) :=
  q.classOf == .ghu && q.after == .vedicLet && truncate q 'A' true

def Ghu (q : Loss) :=
  q.classOf = .ghu ∧ q.after = .vedicLet ∧
    ∃ xs, q.stem = xs ++ ['A'] ∧ (q.result = xs ∨ q.result = xs ++ ['A'])

-- coverage: 7.3.70 | exactGhu | Delete or retain the final ā of a ghu stem before leṭ.
-- reading: 7.3.70 | exactGhu | Kāśikā on both choices of vā at the stem operation, prior to augments and coalescence. | Current stem, ghu designation, following lakāra and proposed stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.70.htm
theorem exactGhu : RuleExact "7.3.70" ghuRun Ghu := by
  refine ⟨?_, ⟨⟨"dadA".toList,.ghu,.vedicLet,"dad".toList⟩, rfl⟩,
    ⟨⟨"dadA".toList,.ghu,.other,"dad".toList⟩, rfl⟩⟩
  intro q
  simp [ghuRun, truncate_iff, Ghu, and_assoc]

def oRun (q : Loss) := q.after == .shyan && truncate q 'o' false

def LossO (q : Loss) := q.after = .shyan ∧ q.stem = q.result ++ ['o']

-- coverage: 7.3.71 | exactO | Remove precisely final o of an aṅga before śyan.
-- reading: 7.3.71 | exactO | Kāśikā carries lopa without optionality or the ghu restriction. | Visible stem, following affix and candidate stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactO : RuleExact "7.3.71" oRun LossO := by
  refine ⟨?_, ⟨⟨['S','o'],.other,.shyan,['S']⟩, rfl⟩,
    ⟨⟨['S','o'],.other,.shyan,['S','o']⟩, rfl⟩⟩
  intro q
  simp [oRun, truncate_iff, LossO]

inductive Pada where
  | active | middle | neither
  deriving DecidableEq

inductive Formative where
  | ksa | other
  deriving DecidableEq

structure Ksa where
  root : String
  formative : Formative
  pada : Pada
  onset : Char
  result : Text

def ac (x : Char) := B175.vowels.contains x || x == 'X'

def Vowel (x : Char) :=
  x ∈ ['a','i','u','f','x','e','o','E','O','A','I','U','F','X']

theorem ac_iff (x : Char) : ac x = true ↔ Vowel x := by
  change (['a','i','u','f','x','e','o','E','O','A','I','U','F'].contains x || x == 'X') = true ↔ _
  simp [Vowel, or_assoc]

def ksaRun (q : Ksa) :=
  q.formative == .ksa && ac q.onset && q.result == ['k','s','a'].dropLast

def KsaLoss (q : Ksa) :=
  q.formative = .ksa ∧ Vowel q.onset ∧ q.result = ['k','s']

-- coverage: 7.3.72 | exactKsa | Remove only the last vowel of ksa before any vowel-initial affix, leaving ks.
-- reading: 7.3.72 | exactKsa | Kāśikā and Nyāsa on the last segment of the ksa substitute of cli, excluding ordinary sa. | Formative identity, first sound of following suffix and proposed whole residue. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.72.htm
theorem exactKsa : RuleExact "7.3.72" ksaRun KsaLoss := by
  refine ⟨?_, ⟨⟨"duh",.ksa,.middle,'A',['k','s']⟩, rfl⟩,
    ⟨⟨"duh",.ksa,.middle,'A',[]⟩, rfl⟩⟩
  intro q
  simp [ksaRun, KsaLoss, ac_iff, and_assoc]

def ksaLukRun (q : Ksa) :=
  q.formative == .ksa && ["duh","dih","lih","guh"].contains q.root &&
    q.pada == .middle && ['t','T','d','D','n','l','s','v'].contains q.onset &&
    [[], ['k','s','a']].contains q.result

def KsaLuk (q : Ksa) :=
  q.formative = .ksa ∧ (q.root = "duh" ∨ q.root = "dih" ∨ q.root = "lih" ∨ q.root = "guh") ∧
    q.pada = .middle ∧
    ((q.onset ∈ ['t','T','d','D','n']) ∨ q.onset = 'l' ∨ q.onset = 's' ∨ q.onset = 'v') ∧
    (q.result = [] ∨ q.result = ['k','s','a'])

-- coverage: 7.3.73 | exactKsaLuk | Delete whole ksa or keep it after duh, dih, lih or guh before a dental-initial middle ending.
-- reading: 7.3.73 | exactKsaLuk | Kāśikā includes labiodental v in dental here, with luk removing the entire formative unlike final loss. | Lexical root, formative, pada and onset of ending, proposed whole residue. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.73.htm
theorem exactKsaLuk : RuleExact "7.3.73" ksaLukRun KsaLuk := by
  refine ⟨?_, ⟨⟨"duh",.ksa,.middle,'v',[]⟩, rfl⟩,
    ⟨⟨"duh",.ksa,.middle,'m',[]⟩, rfl⟩⟩
  intro q
  simp [ksaLukRun, KsaLuk, or_assoc, and_assoc]


/-! ## 7.3.74–82. Changes before a śit affix

The suffix with visible ya can be either śyan or, for example, yak.
We use the initial it reading of śit explained by Bālamanoramā on
[7.3.78](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.78.htm).
An ordinary first segment gives none even with a marker at the end,
as in eś. A marked first segment gives its it. Śyan is tagged separately. Pada
is the inflection following this formative, retaining its grammatical
identity even when an ending such as hi has been elided.

The root keys are lexical entries. In the eight-root list we include
śram (explicit in Nyāsa and the chapter edition). The names ṣṭhiv,
klam and cam follow the reading of Bālamanoramā on the pinned text
of 75, with āṅ required on cam. Root outputs precede junction with
external preverbs and the following affix.
-/

inductive Marker where
  | shyan | other (initialIt : Option Char)
  deriving DecidableEq

def Marker.it : Marker → Text
  | .shyan => ['S']
  | .other m => m.toList

def ShMarked (s : Marker) := s = .shyan ∨ s = .other (some 'S')

theorem shMarked_iff (s : Marker) : 'S' ∈ s.it ↔ ShMarked s := by
  cases s with
  | shyan => simp [Marker.it, ShMarked]
  | other m => cases m <;> simp [Marker.it, ShMarked, eq_comm]

inductive Entry where
  | sham | tam | dam | shram | bhram | ksham | klam | mad
  | sthiv | cam | kram | ishU | gam | yam | jna | jan4 | mi9 | mid | other
  deriving DecidableEq

def Entry.text : Entry → Text
  | .sham => ['S','a','m']
  | .tam => ['t','a','m']
  | .dam => ['d','a','m']
  | .shram => ['S','r','a','m']
  | .bhram => ['B','r','a','m']
  | .ksham => ['k','z','a','m']
  | .klam => ['k','l','a','m']
  | .mad => ['m','a','d']
  | .sthiv => ['z','W','i','v']
  | .cam => ['c','a','m']
  | .kram => ['k','r','a','m']
  | .ishU => ['i','z']
  | .gam => ['g','a','m']
  | .yam => ['y','a','m']
  | .jna => ['j','Y','A']
  | .jan4 => ['j','a','n']
  | .mi9 => ['m','I']
  | .mid => ['m','i','d']
  | .other => []

structure Marked where
  root : Entry
  affix : Marker
  result : Text
  pada : Pada := .neither
  preverb : String := ""
  vedic : Bool := false

private def lengthen (t : Text) : Text :=
  match t.reverse with
  | c :: v :: xs => xs.reverse ++ [if v == 'a' then 'A' else if v == 'i' then 'I' else v, c]
  | _ => t

def eightRun (q : Marked) :=
  q.affix == .shyan &&
    [Entry.sham,.tam,.dam,.shram,.bhram,.ksham,.klam,.mad].contains q.root &&
    q.result == lengthen q.root.text

def Eight (q : Marked) :=
  q.affix = .shyan ∧
    ((q.root = .sham ∧ q.result = ['S','A','m']) ∨
     (q.root = .tam ∧ q.result = ['t','A','m']) ∨
     (q.root = .dam ∧ q.result = ['d','A','m']) ∨
     (q.root = .shram ∧ q.result = ['S','r','A','m']) ∨
     (q.root = .bhram ∧ q.result = ['B','r','A','m']) ∨
     (q.root = .ksham ∧ q.result = ['k','z','A','m']) ∨
     (q.root = .klam ∧ q.result = ['k','l','A','m']) ∨
     (q.root = .mad ∧ q.result = ['m','A','d']))

-- coverage: 7.3.74 | exactEight | Lengthen the vowel of precisely the eight entries from śam through mad before śyan.
-- reading: 7.3.74 | exactEight | Kāśikā and Nyāsa include śram as fourth of the eight and contrast other formatives. | Root identity, affix and proposed root before junction. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.74.htm
theorem exactEight : RuleExact "7.3.74" eightRun Eight := by
  refine ⟨?_, ⟨{root := .shram, affix := .shyan, result := "SrAm".toList}, rfl⟩,
    ⟨{root := .bhram, affix := .other (some 'S'), result := "BrAm".toList}, rfl⟩⟩
  intro q
  cases h : q.root <;> simp [eightRun, Eight, h] <;> intro <;> rfl

def threeRun (q : Marked) :=
  q.affix.it.contains 'S' &&
    ([Entry.sthiv,.klam].contains q.root || (q.root == .cam && q.preverb == "A")) &&
    q.result == lengthen q.root.text

def Three (q : Marked) :=
  ShMarked q.affix ∧
    ((q.root = .sthiv ∧ q.result = ['z','W','I','v']) ∨
     (q.root = .klam ∧ q.result = ['k','l','A','m']) ∨
     (q.root = .cam ∧ q.preverb = "A" ∧ q.result = ['c','A','m']))

-- coverage: 7.3.75 | exactThree | Lengthen i of ṣṭhiv and a of klam and ā-prefixed cam before śit affixes.
-- reading: 7.3.75 | exactThree | Bālamanoramā on the pinned wording and Kāśikā on the āṅ restriction, with klam covered also before śap. | Root key, immediate preverb, suffix markers and proposed root alone. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.75.htm
theorem exactThree : RuleExact "7.3.75" threeRun Three := by
  refine ⟨?_, ⟨{root := .cam, affix := .other (some 'S'), preverb := "A", result := "cAm".toList}, rfl⟩,
    ⟨{root := .cam, affix := .other (some 'S'), preverb := "vi", result := "cAm".toList}, rfl⟩⟩
  intro q
  cases h : q.root <;> simp [threeRun, Three, h, shMarked_iff, and_assoc] <;> intros <;> rfl

def kramRun (q : Marked) :=
  q.affix.it.contains 'S' && q.pada == .active && q.root == .kram &&
    q.result == lengthen q.root.text

def Kram (q : Marked) :=
  ShMarked q.affix ∧ q.pada = .active ∧ q.root = .kram ∧ q.result = ['k','r','A','m']

-- coverage: 7.3.76 | exactKram | Lengthen kram to krām before a śit formative followed grammatically by parasmaipada.
-- reading: 7.3.76 | exactKram | Kāśikā carries śit and recognizes parasmaipada even with elision of imperative hi. | Root identity, suffix markers, pada of the ending beyond the formative and proposed root. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactKram : RuleExact "7.3.76" kramRun Kram := by
  refine ⟨?_, ⟨{root := .kram, affix := .other (some 'S'), pada := .active, result := "krAm".toList}, rfl⟩,
    ⟨{root := .kram, affix := .other (some 'S'), pada := .middle, result := "krAm".toList}, rfl⟩⟩
  intro q
  by_cases h : q.root = .kram <;> simp [kramRun, Kram, h, shMarked_iff, and_assoc] <;> intros <;> rfl

def chRun (q : Marked) :=
  q.affix.it.contains 'S' && [Entry.ishU,.gam,.yam].contains q.root &&
    q.result == q.root.text.dropLast ++ ['C']

def FinalCh (q : Marked) :=
  ShMarked q.affix ∧
    ((q.root = .ishU ∧ q.result = ['i','C']) ∨
     (q.root = .gam ∧ q.result = ['g','a','C']) ∨
     (q.root = .yam ∧ q.result = ['y','a','C']))

-- coverage: 7.3.77 | exactCh | Replace the final consonant of udit iṣ, gam and yam by ch before śit.
-- reading: 7.3.77 | exactCh | Kāśikā first analysis selects udit iṣ alone, before subsequent formation of cch. | Lexical key distinguishing homonyms, suffix markers and proposed root. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.77.htm
theorem exactCh : RuleExact "7.3.77" chRun FinalCh := by
  refine ⟨?_, ⟨{root := .gam, affix := .other (some 'S'), result := "gaC".toList}, rfl⟩,
    ⟨{root := .other, affix := .shyan, result := "iC".toList}, rfl⟩⟩
  intro q
  cases h : q.root <;> simp [chRun, FinalCh, h, shMarked_iff] <;> intros <;> rfl


/-! For 78 the result is the *cited ādeśa* in IAST, using the
two B174 series. Thus the proposal for sṛ is dhau before resolution
of au + a. This leaves the phonological interpretation of final
citation a separate. Pā denotes drinking, dā is dāṇ, the two
conjugational entries for sad have the same substitute (Nyāsa).
The abstract catch-all for the remaining roots includes pā 'protect'.
-/

inductive Thematic where
  | paDrink | ghra | dhma | stha | mna | daN | drsh | rGo | srGo | shad | sad | other
  deriving DecidableEq

def Thematic.key : Thematic → String
  | .paDrink => "pā"
  | .ghra => "ghrā"
  | .dhma => "dhmā"
  | .stha => "sthā"
  | .mna => "mnā"
  | .daN => "dā"
  | .drsh => "dṛś"
  | .rGo => "ṛ"
  | .srGo => "sṛ"
  | .shad => "śad"
  | .sad => "sad"
  | .other => ""

structure Theme where
  root : Thematic
  affix : Marker
  rapid : Bool
  result : String

private def byPosition (r : Thematic) :=
  B174.substitutions[B174.themeRoots.idxOf r.key]?

def themeRun (q : Theme) :=
  q.affix.it.contains 'S' && (q.root != .srGo || q.rapid) &&
    byPosition q.root == some q.result

def ThemeChange (q : Theme) :=
  ShMarked q.affix ∧
    ((q.root = .paDrink ∧ q.result = "piba") ∨
     (q.root = .ghra ∧ q.result = "jighra") ∨
     (q.root = .dhma ∧ q.result = "dhama") ∨
     (q.root = .stha ∧ q.result = "tiṣṭha") ∨
     (q.root = .mna ∧ q.result = "mana") ∨
     (q.root = .daN ∧ q.result = "yaccha") ∨
     (q.root = .drsh ∧ q.result = "paśya") ∨
     (q.root = .rGo ∧ q.result = "ṛccha") ∨
     (q.root = .srGo ∧ q.rapid = true ∧ q.result = "dhau") ∨
     (q.root = .shad ∧ q.result = "śīya") ∨
     (q.root = .sad ∧ q.result = "sīda"))

-- coverage: 7.3.78 | exactThemes | Match all eleven roots to their ordered substitutes before an affix with initial ś as it, restricting sṛ to rapid motion.
-- reading: 7.3.78 | exactThemes | Kāśikā and Nyāsa with the initial-marker analysis of Bālamanoramā, returning the ādeśas as cited including dhau. | Lexical root with homonyms distinguished, motion reading, affix initial it and proposed IAST substitute. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.78.htm
theorem exactThemes : RuleExact "7.3.78" themeRun ThemeChange := by
  refine ⟨?_, ⟨⟨.srGo,.other (some 'S'),true,"dhau"⟩, by decide⟩,
    ⟨⟨.srGo,.other (some 'S'),false,"dhau"⟩, by decide⟩⟩
  intro q
  cases h : q.root <;> simp [themeRun, ThemeChange, h, shMarked_iff, and_assoc] <;>
    intros <;> first
    | exact Option.some.injEq _ q.result |>.to_iff.trans eq_comm
    | exact and_congr_right fun _ => Option.some.injEq _ q.result |>.to_iff.trans eq_comm
    | exact fun h => nomatch h


def jaRun (q : Marked) :=
  q.affix.it.contains 'S' && [Entry.jna,.jan4].contains q.root && q.result == ['j','A']

def Ja (q : Marked) :=
  ShMarked q.affix ∧ (q.root = .jna ∨ q.root = .jan4) ∧ q.result = ['j','A']

-- coverage: 7.3.79 | exactJa | Substitute jā for jñā and specifically divādi jan before śit.
-- reading: 7.3.79 | exactJa | Kāśikā and Nyāsa distinguish the jan of arising from the juhotyādi homonym. | Lexical entry, initial it of suffix and proposed root. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.79.htm
theorem exactJa : RuleExact "7.3.79" jaRun Ja := by
  refine ⟨?_, ⟨{root := .jan4, affix := .shyan, result := "jA".toList}, rfl⟩,
    ⟨{root := .other, affix := .shyan, result := "jA".toList}, rfl⟩⟩
  intro q
  simp [jaRun, Ja, shMarked_iff, and_assoc]

/-! The first boundary in the Kāśikā is pūñ through plī inclusive,
not the end of kryādi. Laghu-siddhānta-kaumudī 693 enumerates the
twenty-four. Distinguish the two kṝ and the two vṝ entries by their ñ.
The query asks for shortening of a live final vowel. Other alternations,
in particular samprasāraṇa of jyā, are not computed by this step.
-/

inductive Kryadi where
  | puN | luN | strN | krN | vrN | dhuN | shr | pr | vr | bhr | mr | dr
  | jr | jhr | dhr | nr | kr | rr | gr | jya | ri | li | vli | pli | other
  deriving DecidableEq

private def Kryadi.long : Kryadi → Option Char
  | .puN | .luN | .dhuN => some 'U'
  | .jya => some 'A'
  | .ri | .li | .vli | .pli => some 'I'
  | .other => none
  | _ => some 'F'

private def short : Char → Char
  | 'A' => 'a' | 'I' => 'i' | 'U' => 'u' | 'F' => 'f' | x => x

structure Pu where
  entry : Kryadi
  affix : Marker
  before : Text
  vowel : Char
  result : Text

def puRun (q : Pu) :=
  q.affix.it.contains 'S' && some q.vowel == q.entry.long &&
    q.result == q.before ++ [short q.vowel]

def PuShort (q : Pu) :=
  ShMarked q.affix ∧
   ((q.entry ∈ [Kryadi.puN,.luN,.dhuN] ∧ q.vowel = 'U' ∧ q.result = q.before ++ ['u']) ∨
    (q.entry ∈ [Kryadi.strN,.krN,.vrN,.shr,.pr,.vr,.bhr,.mr,.dr,.jr,.jhr,.dhr,.nr,.kr,.rr,.gr] ∧
      q.vowel = 'F' ∧ q.result = q.before ++ ['f']) ∨
    (q.entry = .jya ∧ q.vowel = 'A' ∧ q.result = q.before ++ ['a']) ∨
    (q.entry ∈ [Kryadi.ri,.li,.vli,.pli] ∧ q.vowel = 'I' ∧ q.result = q.before ++ ['i']))

-- coverage: 7.3.80 | exactPu | Shorten the live final vowel of each of the twenty-four pūādi entries before śit.
-- reading: 7.3.80 | exactPu | Kāśikā first delimitation ending at plī, with Laghu-siddhānta-kaumudī 693 supplying the complete list. | Kryādi lexical identity, affix initial marker, stem split at the final vowel and proposed local result. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.80.htm
theorem exactPu : RuleExact "7.3.80" puRun PuShort := by
  refine ⟨?_, ⟨⟨.strN,.other (some 'S'),['s','t'],'F',['s','t','f']⟩, rfl⟩,
    ⟨⟨.other,.other (some 'S'),['v','r'],'I',['v','r','i']⟩, rfl⟩⟩
  intro q
  cases h : q.entry <;>
    simp [puRun, PuShort, h, shMarked_iff, Kryadi.long, and_assoc] <;>
    intros <;> simp_all [short]

def miRun (q : Marked) :=
  q.affix.it.contains 'S' && q.vedic && q.root == .mi9 &&
    q.result == q.root.text.map short

def Mi (q : Marked) :=
  ShMarked q.affix ∧ q.vedic = true ∧ q.root = .mi9 ∧ q.result = ['m','i']

-- coverage: 7.3.81 | exactMi | Shorten mī of mīnāti before śit in Vedic usage.
-- reading: 7.3.81 | exactMi | Kāśikā and Nyāsa on kryādi mīñ, excluding divādi mīṅ. | Lexical entry, register, suffix initial marker and proposed root. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.81.htm
theorem exactMi : RuleExact "7.3.81" miRun Mi := by
  refine ⟨?_, ⟨{root := .mi9, affix := .other (some 'S'), vedic := true, result := "mi".toList}, rfl⟩,
    ⟨{root := .mi9, affix := .other (some 'S'), result := "mi".toList}, rfl⟩⟩
  intro q
  by_cases h : q.root = .mi9 <;> simp [miRun, Mi, shMarked_iff, h, and_assoc] <;> intros <;> rfl

def midRun (q : Marked) :=
  q.affix.it.contains 'S' && q.root == .mid && q.result == q.root.text.flatMap B175.guna

def Mid (q : Marked) :=
  ShMarked q.affix ∧ q.root = .mid ∧ q.result = ['m','e','d']

-- coverage: 7.3.82 | exactMid | Apply guṇa to i in mid giving med before śit.
-- reading: 7.3.82 | exactMid | Kāśikā contrasts śyan with yak despite the similar surface form. | Lexical source, initial it of the following affix and proposed root. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactMid : RuleExact "7.3.82" midRun Mid := by
  refine ⟨?_, ⟨{root := .mid, affix := .shyan, result := "med".toList}, rfl⟩,
    ⟨{root := .mid, affix := .other none, result := "med".toList}, rfl⟩⟩
  intro q
  by_cases h : q.root = .mid <;> simp [midRun, Mid, shMarked_iff, h, and_assoc] <;> intros <;> rfl

end Panini.Certified.RootGrades
