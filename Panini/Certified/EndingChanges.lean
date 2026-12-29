import Panini.RuleExact
import Panini.Batch.B160
import Panini.Batch.B161
import Panini.Batch.B164

/-!
# Changes of affix and stem at the boundaries of 7.1

The principal reading is the Kāśikā, with comparison of the text
rather than relying on numbering alone.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/

One SLP1 code represents one phoneme. In particular J, P, Q, K, C
and G are jh, ph, ḍh, kh, ch and gh. Each step tests the proposed
new material at its own grammatical site. Later accent assignment,
lengthening, junction and consonant changes are independent. The
inputs come from an analysis with the relevant lexical identities
and designations, at the moment a *live* target can be edited.
-/
namespace Panini.Certified.EndingChanges
open Batch
open B164 (Sounds Slot)

/-! ## Suffixal segments

In 1 the pair of sounds is taken after abstracting from the individual
markers of the suffix, as explained in the Nyāsa. Nasalization belongs
to the glide. It is a property of the traditional recitation, not
recoverable from a Romanized yu common to distinct affixes.

In 2 the consonant alone is replaced, before accent assignment.
We take the second Kāśikā account excluding suffixes after verbal
roots and the cases where a segment is instead an it. In particular
this is no substitution for initial kh of khaś or gh of ghañ.
-/

inductive Source where
  | nonAffix | afterRoot | otherAffix
  deriving Repr, DecidableEq

structure Glide where
  source : Source
  sounds : Sounds
  nasalAt : List Nat
  output : Sounds
  deriving Repr

def glideRun (q : Glide) :=
  q.source != .nonAffix && q.nasalAt.contains 0 &&
    match q.sounds with
    | [c,'u'] => if c == 'y' then q.output == ['a','n','a']
        else c == 'v' && q.output == ['a','k','a']
    | _ => false

def YuVu (q : Glide) :=
  (q.source = .afterRoot ∨ q.source = .otherAffix) ∧ 0 ∈ q.nasalAt ∧
    ((q.sounds = ['y','u'] ∧ q.output = ['a','n','a']) ∨
     (q.sounds = ['v','u'] ∧ q.output = ['a','k','a']))

-- coverage: 7.1.1 | exactYuVu | Replace the suffix bodies yu and vu by ana and aka respectively when their glide is nasal.
-- reading: 7.1.1 | exactYuVu | Kāśikā and Nyāsa abstract from suffix markers and require nasal yaṇ, excluding the oral glide of yus and the like. | Source category, whole suffix body, zero-based positions of nasalized sounds and proposed new body. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
theorem exactYuVu : RuleExact "7.1.1" glideRun YuVu := by
  refine ⟨?_,⟨⟨.afterRoot,['y','u'],[0],['a','n','a']⟩,rfl⟩,
    ⟨⟨.otherAffix,['y','u'],[],['a','n','a']⟩,rfl⟩⟩
  intro q
  have hs : (q.source != .nonAffix) = true ↔
      q.source = .afterRoot ∨ q.source = .otherAffix := by cases q.source <;> decide
  simp only [glideRun,YuVu,Bool.and_eq_true,hs,List.contains_iff_mem,and_assoc]
  rcases q.sounds with _|⟨c,_|⟨v,_|⟨d,ds⟩⟩⟩ <;> simp
  by_cases hv : v = 'u' <;> by_cases hc : c = 'y' <;> simp [hv,hc]

structure Initial where
  source : Source
  sounds : Sounds
  itIndices : List Nat
  output : Sounds
  deriving Repr

def targets : List (Char × Sounds) :=
  [('P',['A','y','a','n']),('Q',['e','y']),('K',['I','n']),('C',['I','y']),('G',['i','y'])]

def initialRun (q : Initial) :=
  q.source == .otherAffix && !q.itIndices.contains 0 &&
    targets.any fun p => q.sounds.head? == some p.1 && q.output == p.2 ++ q.sounds.tail

def InitialChange (q : Initial) :=
  q.source = .otherAffix ∧ 0 ∉ q.itIndices ∧
    ∃ xs, (q.sounds = 'P' :: xs ∧ q.output = 'A' :: 'y' :: 'a' :: 'n' :: xs) ∨
      (q.sounds = 'Q' :: xs ∧ q.output = 'e' :: 'y' :: xs) ∨
      (q.sounds = 'K' :: xs ∧ q.output = 'I' :: 'n' :: xs) ∨
      (q.sounds = 'C' :: xs ∧ q.output = 'I' :: 'y' :: xs) ∨
      (q.sounds = 'G' :: xs ∧ q.output = 'i' :: 'y' :: xs)

-- coverage: 7.1.2 | exactInitial | Expand only an affix-initial ph, ḍh, kh, ch or gh to āyan, ey, īn, īy or iy, retaining the remainder.
-- reading: 7.1.2 | exactInitial | Kāśikā second account excludes dhātu suffixes, with it designation taking priority. Nyāsa replaces the single consonant. | Affix origin, citation in SLP1, indexed it analysis and proposed segment sequence. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
theorem exactInitial : RuleExact "7.1.2" initialRun InitialChange := by
  refine ⟨?_,⟨⟨.otherAffix,['G','a'],[],['i','y','a']⟩,rfl⟩,
    ⟨⟨.afterRoot,['G','a','Y'],[0,2],['i','y','a','Y']⟩,rfl⟩⟩
  intro q
  cases h : q.sounds <;> simp [h,initialRun,InitialChange,targets,exists_or,and_assoc]

/-! ## The living jh and its replacement

The entire residual affix is split at one phoneme. A substitution
of jus for the whole ending has already removed the jh site. For 4
and 5 the jh itself must immediately follow the relevant aṅga.
An intervening āṭ, even inside the suffix, leaves 3 applicable.
The designation abhyasta can come either from reduplication or from
a lexical prescription. Neither is inferred by comparing strings.
-/

inductive Domain where
  | active | middle | otherAffix | nonAffix
  deriving DecidableEq, Repr

inductive Status where
  | repeated | lexical | ordinary
  deriving DecidableEq, Repr

structure Jh where
  domain : Domain
  host : Sounds
  status : Status := .ordinary
  before : Sounds := []
  focus : Char := 'J'
  after : Sounds
  output : Sounds
  deriving Repr

def live (q : Jh) := q.focus == 'J' && q.domain != .nonAffix

def Live (q : Jh) :=
  q.focus = 'J' ∧
    (q.domain = .active ∨ q.domain = .middle ∨ q.domain = .otherAffix)

private theorem live_ok (q : Jh) : live q = true ↔ Live q := by
  cases h : q.domain <;> simp [live,Live,h]

def doubled (q : Jh) :=
  q.before.isEmpty && q.status != .ordinary

def Doubled (q : Jh) :=
  q.before = [] ∧ (q.status = .repeated ∨ q.status = .lexical)

private theorem doubled_ok (q : Jh) : doubled q = true ↔ Doubled q := by
  cases h : q.status <;> simp [doubled,Doubled,h]

def middle (q : Jh) :=
  q.domain == .middle && q.before.isEmpty &&
    q.host.getLast?.any (· != 'a')

def Middle (q : Jh) :=
  q.domain = .middle ∧ q.before = [] ∧ ∃ init c, q.host = init ++ [c] ∧ c ≠ 'a'

private theorem middle_ok (q : Jh) : middle q = true ↔ Middle q := by
  have aux : q.host.getLast?.any (· != 'a') = true ↔
      ∃ init c, q.host = init ++ [c] ∧ c ≠ 'a' := by
    have any_ok (u : Option Char) : u.any (· != 'a') = true ↔ ∃ c, u = some c ∧ c ≠ 'a' := by
      cases u <;> simp
    simp only [any_ok,List.getLast?_eq_some_iff]
    constructor
    · rintro ⟨c,⟨xs,h⟩,hc⟩
      exact ⟨xs,c,h,hc⟩
    · rintro ⟨xs,c,h,hc⟩
      exact ⟨c,⟨xs,h⟩,hc⟩
  simp only [middle,Middle,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,aux,and_assoc]

def insert (q : Jh) (xs : Sounds) := q.output == q.before ++ xs ++ q.after

def defaultRun (q : Jh) :=
  live q && !(doubled q || middle q) && insert q ['a','n','t']

def DefaultChange (q : Jh) :=
  Live q ∧ ¬Doubled q ∧ ¬Middle q ∧
    q.output = q.before ++ 'a' :: 'n' :: 't' :: q.after

private def vedicJh : Jh :=
  {domain := .middle,host := ['S','a','y'],before := ['A'],after := ['E'],
   output := ['A','a','n','t','E']}

-- coverage: 7.1.3 | exactAnt | Replace live affixal jh even internally by ant, preserving both flanks, outside the two at environments.
-- reading: 7.1.3 | exactAnt | Kāśikā takes affix membership without initiality, including jhac and the interrupted middle example, after whole-ending priority. | Affix class, phonemic split, current aṅga and origin of abhyasta status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactAnt : RuleExact "7.1.3" defaultRun DefaultChange := by
  refine ⟨?_,⟨vedicJh,rfl⟩,⟨{vedicJh with domain := .nonAffix},rfl⟩⟩
  intro q
  simp only [defaultRun,DefaultChange,Bool.and_eq_true,live_ok,Bool.not_eq_true',
    ← Bool.not_eq_true,Bool.or_eq_true,doubled_ok,middle_ok,insert,beq_iff_eq]
  simp [and_assoc]

def doubleRun (q : Jh) := live q && doubled q && insert q ['a','t']
def middleRun (q : Jh) := live q && middle q && insert q ['a','t']

def DoubleAt (q : Jh) :=
  Live q ∧ Doubled q ∧ q.output = 'a' :: 't' :: q.after
def MiddleAt (q : Jh) :=
  Live q ∧ Middle q ∧ q.output = 'a' :: 't' :: q.after

-- coverage: 7.1.4 | exactDouble | Replace live jh immediately after an abhyasta by at, preserving the rest of the suffix.
-- reading: 7.1.4 | exactDouble | Kāśikā includes lexical abhyastas such as jāgṛ. A prior whole replacement by jus leaves no jh site. | Affix membership and live phonemic split, abhyasta classification of the adjacent stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactDouble : RuleExact "7.1.4" doubleRun DoubleAt := by
  let q : Jh := {domain := .active,host := ['d','a','d'],status := .repeated,after := ['i'],output := ['a','t','i']}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with focus := 'j'},rfl⟩⟩
  intro u
  by_cases h : u.before = [] <;> simp [doubleRun,DoubleAt,doubled_ok,Doubled,live_ok,insert,h,and_assoc]

-- coverage: 7.1.5 | exactMiddle | Replace live middle jh by at only when the sound itself directly follows a non-short-a stem.
-- reading: 7.1.5 | exactMiddle | Kāśikā after vikaraṇa, with āṭ intervening in śayāntai as a counterexample. | Current host sounds, suffix type, full position of jh and proposed result. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.5.htm
theorem exactMiddle : RuleExact "7.1.5" middleRun MiddleAt := by
  refine ⟨?_,⟨{vedicJh with before := [],output := ['a','t','E']},rfl⟩,⟨vedicJh,rfl⟩⟩
  intro q
  by_cases h : q.before = [] <;> simp [middleRun,MiddleAt,middle_ok,Middle,live_ok,insert,h,and_assoc]


/-!
For ruṭ we feed the actual output of 4 or 5 forward, before any
middle t-loss. An operand records the current aṅga, so a deleted
yaṅ leaves an intensive, distinct from plain śīṅ. The vid root is
identified as adādi vid in the sense of knowledge, i.e. the one
with luk of śap, distinct from the nasal-infixed rudhādi verb.
-/

inductive Base where | shiN | intensiveShi | adadiVid | rudhadiVid | other
  deriving DecidableEq, Repr

structure Augment where
  input : Jh
  base : Base
  result : Sounds
  deriving Repr

def rut (q : Augment) :=
  (doubleRun q.input || middleRun q.input) &&
    (match q.base with
     | .shiN => [['r']]
     | .adadiVid => [[],['r']]
     | _ => []).any fun extra => q.result == extra ++ q.input.output

def atSite (q : Augment) :=
  Live q.input ∧ (Doubled q.input ∨ Middle q.input) ∧
    q.input.output = 'a' :: 't' :: q.input.after

private theorem at_ok (q : Augment) :
    (doubleRun q.input || middleRun q.input) = true ↔ atSite q := by
  simp only [Bool.or_eq_true,exactDouble.iff_spec,exactMiddle.iff_spec,
    DoubleAt,MiddleAt,atSite,and_or_left,or_and_right]

def shiRun (q : Augment) := q.base == .shiN && rut q
def vidRun (q : Augment) := q.base == .adadiVid && rut q

def Shi (q : Augment) :=
  q.base = .shiN ∧ atSite q ∧ q.result = 'r' :: 'a' :: 't' :: q.input.after
def Vid (q : Augment) :=
  q.base = .adadiVid ∧ atSite q ∧
    (q.result = 'a' :: 't' :: q.input.after ∨ q.result = 'r' :: 'a' :: 't' :: q.input.after)

private def sleep : Augment :=
  ⟨{domain := .middle,host := ['S','I'],after := ['e'],output := ['a','t','e']},
   .shiN,['r','a','t','e']⟩
private def know : Augment :=
  ⟨{domain := .middle,host := ['v','i','d'],after := ['e'],output := ['a','t','e']},
   .adadiVid,['a','t','e']⟩

-- coverage: 7.1.6 | exactShi | Prefix r to the at replacement of jh following śīṅ, retaining its tail and excluding the intensive with yaṅ lost.
-- reading: 7.1.6 | exactShi | Kāśikā ruṭ on the already substituted at and marked root identity. | Analyzed aṅga identity and preceding jh step, suffix split and proposed affix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactShi : RuleExact "7.1.6" shiRun Shi := by
  refine ⟨?_,⟨sleep,rfl⟩,⟨{sleep with base := .intensiveShi},rfl⟩⟩
  intro q
  by_cases h : q.base = .shiN <;> simp [shiRun,rut,Shi,h,at_ok,-Bool.or_eq_true]
  intro ht
  simp [ht.2.2]

-- coverage: 7.1.7 | exactVid | With adādi vid permit r plus the substituted at or unaugmented at, excluding the other vid roots.
-- reading: 7.1.7 | exactVid | Kāśikā and Nyāsa on vetti as the luk-vikaraṇa root, with both realizations. | Actual aṅga and root class and preceding jh step including the proposed outcome before ruṭ. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.7.htm
theorem exactVid : RuleExact "7.1.7" vidRun Vid := by
  refine ⟨?_,⟨know,rfl⟩,⟨{know with base := .rudhadiVid},rfl⟩⟩
  intro q
  by_cases h : q.base = .adadiVid <;> simp [vidRun,rut,Vid,h,at_ok,-Bool.or_eq_true]
  intro ht
  simp [ht.2.2]

example : vidRun {know with result := ['r','a','t','e']} = true := rfl

/-!
## The instrumental plural

These are the ordinary prescription and the deictic prohibition,
considered apart from the Vedic bahulam of 10. The spelling is
that available to the prescription, before etva and later
deictic substitutions. A k inserted into a deictic is part of the
analysis, so the identity of that deictic has not been lost.
-/

structure Instrumental where
  stem : Sounds
  ending : B161.Sup
  deictic : Option B160.Demonstrative
  inserts : Sounds
  output : Sounds
  deriving Repr

def kind (q : Instrumental) : B160.Kind :=
  match q.deictic with
  | some d => .deictic d (q.inserts.contains 'k')
  | none => .common

def hasBhis (q : Instrumental) :=
  q.ending == .bhis && q.stem.getLast? == some 'a'

def aisRun (q : Instrumental) :=
  hasBhis q && !(kind q).blocksAis && q.output == ['E','s']

def bhisRun (q : Instrumental) :=
  hasBhis q && (kind q).blocksAis && q.output == ['B','i','s']

def AStem (q : Instrumental) :=
  q.ending = .bhis ∧ ∃ xs, q.stem = xs ++ ['a']

def Plain (q : Instrumental) :=
  (q.deictic = some .idam ∨ q.deictic = some .adas) ∧ 'k' ∉ q.inserts

private theorem bhis_ok (q : Instrumental) : hasBhis q = true ↔ AStem q := by
  simp [hasBhis,AStem,List.getLast?_eq_some_iff]

private theorem block_ok (q : Instrumental) : (kind q).blocksAis = true ↔ Plain q := by
  unfold Plain
  rw [← List.contains_iff_mem]
  rcases h : q.deictic with _|(_|_) <;>
    cases hi : q.inserts.contains 'k' <;> simp only [kind,h,hi] <;> decide

def Ais (q : Instrumental) := AStem q ∧ ¬Plain q ∧ q.output = ['E','s']
def Bhis (q : Instrumental) := AStem q ∧ Plain q ∧ q.output = ['B','i','s']

private def ima : Instrumental :=
  ⟨['i','m','a','k','a'],.bhis,some .idam,['k','a'],['E','s']⟩

-- coverage: 7.1.9 | exactAis | Short-a stems replace bhis by ais outside the two unmodified deictics.
-- reading: 7.1.9 | exactAis | Kāśikā normal rule before etva, resolving 11 and apart from the Vedic extensions and suspensions of 10. | Live suP, current stem, deictic provenance and inserted material. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactAis : RuleExact "7.1.9" aisRun Ais := by
  refine ⟨?_,⟨ima,rfl⟩,⟨{ima with ending := .jas},rfl⟩⟩
  intro q
  simp only [aisRun,Ais,Bool.and_eq_true,bhis_ok,Bool.not_eq_true',← Bool.not_eq_true,
    block_ok,beq_iff_eq,and_assoc]

-- coverage: 7.1.11 | exactBhis | Retain bhis against ais with idam or adas when no k has been inserted.
-- reading: 7.1.11 | exactBhis | Kāśikā akos excludes imaka and amuka but retains the internal deictic identity. | Operative short-a stem, suP, demonstrative source and insertion analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactBhis : RuleExact "7.1.11" bhisRun Bhis := by
  let q : Instrumental := ⟨['a'],.bhis,some .idam,[],['B','i','s']⟩
  refine ⟨?_,⟨q,rfl⟩,⟨{ima with output := ['B','i','s']},rfl⟩⟩
  intro u
  simp only [bhisRun,Bhis,Bool.and_eq_true,bhis_ok,block_ok,beq_iff_eq,and_assoc]


/-!
## Endings at a stem site

`Ending.sup` identifies the actual, or for asuṅ prospective, suP,
including su of address. `shi` is the special short-i replacement,
a sarvanāmasthāna in its own right. Long śī and other non-suP
endings fall under `other`. Number compatibility of a stem and
the existence of a live slot are determined before these queries.
-/

inductive Ending where
  | sup (name : B161.Sup) | shi | other
  deriving DecidableEq, Repr

structure Environment where
  affix : Ending
  neuter : Bool := false
  address : Bool := false
  deriving Repr

def su (e : Environment) := e.affix == .sup .su
def call (e : Environment) := su e && e.address
def strong (e : Environment) :=
  e.affix == .shi || (!e.neuter &&
    [Ending.sup .su,.sup .au,.sup .jas,.sup .am,.sup .auT].contains e.affix)

def Su (e : Environment) := e.affix = .sup .su
def Call (e : Environment) := Su e ∧ e.address = true
def Strong (e : Environment) :=
  e.affix = .shi ∨ (e.neuter = false ∧
    (e.affix = .sup .su ∨ e.affix = .sup .au ∨ e.affix = .sup .jas ∨
      e.affix = .sup .am ∨ e.affix = .sup .auT))

private theorem su_ok (e) : su e = true ↔ Su e := by simp [su,Su]
private theorem call_ok (e) : call e = true ↔ Call e := by simp [call,Call,su_ok]
private theorem strong_ok (e) : strong e = true ↔ Strong e := by simp [strong,Strong]

/-!
A lexical head designates the relevant end of the aṅga, and
`left` the rest of it. The dṛk label is the kviṇ formation with
underlying dṛś, before the tripādī changes. Arbitrary material may
precede it, including ī, tā, yā or sa. On this analysis see the Nyāsa
at https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.83.htm . The base div used as a noun is distinguished from
the marked verbal root even where their segments agree.
-/

inductive Head where
  | drk | svavas | svatavas | divNoun | divRoot
  | pathin | mathin | rbhuksin | pums
  | sakhi | usanas | purudamsas | anehas | krostu | catur | anaduh
  | other (s : Sounds)
  deriving DecidableEq, Repr

def Head.sounds : Head → Sounds
  | .drk => ['d','f','S']
  | .svavas => "svavas".toList
  | .svatavas => "svatavas".toList
  | .divNoun | .divRoot => ['d','i','v']
  | .pathin => B164.pathin
  | .mathin => B164.mathin
  | .rbhuksin => B164.rbhuksin
  | .pums => B164.pums
  | .sakhi => B164.sakhi
  | .usanas => "uSanas".toList
  | .purudamsas => "purudaMsas".toList
  | .anehas => "anehas".toList
  | .krostu => B164.krostu
  | .catur => "catur".toList
  | .anaduh => "anaquh".toList
  | .other s => s

inductive Role where | bha | pada | other
  deriving DecidableEq, Repr

structure Noun where
  head : Head
  left : Sounds := []
  site : Environment
  role : Role := .other
  register : B160.Usage := .ordinary
  result : String × Sounds
  deriving Repr

def accept (q : Noun) (tag : String) (form : Sounds) :=
  q.result == (tag,q.left ++ form)

def Gives (q : Noun) (tag : String) (form : Sounds) :=
  q.result.1 = tag ∧ q.result.2 = q.left ++ form

private theorem accept_ok (q t f) : accept q t f = true ↔ Gives q t f := by
  simp [accept,Gives,Prod.ext_iff]

def numRun (q : Noun) :=
  q.register == .vedic && su q.site &&
    [Head.drk,.svavas,.svatavas].contains q.head &&
      accept q "num" (B164.insertAfterVowel q.head.sounds 'n')

def VedicNum (q : Noun) :=
  q.register = .vedic ∧ Su q.site ∧
    ((q.head = .drk ∧ Gives q "num" "dfnS".toList) ∨
     (q.head = .svavas ∧ Gives q "num" "svavans".toList) ∨
     (q.head = .svatavas ∧ Gives q "num" "svatavans".toList))

private def singular : Environment := {affix := .sup .su}
private def dual : Environment := {affix := .sup .au}

-- coverage: 7.1.83 | exactNum | Insert num after the last vowel of Vedic dṛk, svavas and svatavas before su, preserving the preceding material.
-- reading: 7.1.83 | exactNum | Kāśikā and Nyāsa, dṛk designating the kviṇ dṛś formation before the final phonological operations. | Lexical identity, preceding material, register, live ending and proposed intermediate. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.83.htm
theorem exactNum : RuleExact "7.1.83" numRun VedicNum := by
  let q : Noun :=
    {head := .drk,left := ['I'],site := singular,register := .vedic,result := ("num","IdfnS".toList)}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with register := .ordinary},rfl⟩⟩
  intro u
  cases h : u.head <;> simp [numRun,VedicNum,h,su_ok,accept_ok,and_assoc] <;> intros <;> rfl

def divRun (q : Noun) :=
  su q.site && q.head == .divNoun && accept q "aut" (B164.replaceLast q.head.sounds ['O'])

def Div (q : Noun) :=
  Su q.site ∧ q.head = .divNoun ∧ Gives q "aut" ['d','i','O']

-- coverage: 7.1.84 | exactDiv | The nominal div replaces only its final v by au before su, excluding the marked verbal root.
-- reading: 7.1.84 | exactDiv | Kāśikā unmarked nominal entry and Nyāsa before the glide substitution yielding dyau. | Nominal or verbal lexical identity, live ending, left material and proposed intermediate. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.84.htm
theorem exactDiv : RuleExact "7.1.84" divRun Div := by
  let q : Noun := {head := .divNoun,site := singular,result := ("aut",['d','i','O'])}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with head := .divRoot},rfl⟩⟩
  intro u
  by_cases h : u.head = .divNoun <;> simp [divRun,Div,su_ok,h,accept_ok,and_assoc]
  intro _
  rfl

/-!
## The three stems in -in and the asuṅ substitute

The original lexical identity is retained across the three ordered
instructions. 85 changes the final n before su. 86 changes i even
where the preceding replacement has yielded i-ā. 87 replaces th
alone. No contraction, lengthening or retroflexion is applied here.
The bha operation has its own designation and does not require a
sarvanāmasthāna. It can also be used with a bha designation arising
outside a case paradigm.
-/

def trio (h : Head) := [Head.pathin,.mathin,.rbhuksin].contains h
def Trio (h : Head) := h = .pathin ∨ h = .mathin ∨ h = .rbhuksin
def finalRun (q : Noun) :=
  su q.site && trio q.head && accept q "āt" (B164.replaceLast q.head.sounds ['A'])

def LongA (q : Noun) :=
  Su q.site ∧
    ((q.head = .pathin ∧ Gives q "āt" "paTiA".toList) ∨
     (q.head = .mathin ∧ Gives q "āt" "maTiA".toList) ∨
     (q.head = .rbhuksin ∧ Gives q "āt" "fBukziA".toList))

private def path : Noun :=
  {head := .pathin,site := singular,result := ("āt","paTiA".toList)}

-- coverage: 7.1.85 | exactLongA | Replace final n by oral ā before su in pathin, mathin and ṛbhukṣin.
-- reading: 7.1.85 | exactLongA | Kāśikā pure ā, retaining the original i at this stage. | Lexical head, preceding material and live ending including su of address. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactLongA : RuleExact "7.1.85" finalRun LongA := by
  refine ⟨?_,⟨path,rfl⟩,⟨{path with site := dual},rfl⟩⟩
  intro q
  cases h : q.head <;> simp [finalRun,LongA,su_ok,h,trio,accept_ok,and_assoc] <;> intros <;> rfl

def lower (q : Noun) :=
  let prior := if su q.site then B164.replaceLast q.head.sounds ['A'] else q.head.sounds
  prior.map (fun c => if c == 'i' then 'a' else c)

def lowerRun (q : Noun) :=
  strong q.site && trio q.head && accept q "at" (lower q)

def finish (q : Noun) (body : Sounds) :=
  body ++ [if q.site.affix = .sup .su then 'A' else 'n']

def Lower (q : Noun) :=
  Strong q.site ∧
    ((q.head = .pathin ∧ Gives q "at" (finish q "paTa".toList)) ∨
     (q.head = .mathin ∧ Gives q "at" (finish q "maTa".toList)) ∨
     (q.head = .rbhuksin ∧ Gives q "at" (finish q "fBukza".toList)))


-- coverage: 7.1.86 | exactLower | The i of each of the three stems becomes short a before a sarvanāmasthāna, including after 85.
-- reading: 7.1.86 | exactLower | Kāśikā short a independent of later optional lengthening after ṣ. | Lexical head, preceding material, live ending and neuter status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactLower : RuleExact "7.1.86" lowerRun Lower := by
  let q : Noun := {path with site := dual,result := ("at","paTan".toList)}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with site := {affix := .sup .shas}},rfl⟩⟩
  intro u
  cases h : u.head <;> simp [lowerRun,Lower,h,accept_ok,strong_ok,trio,lower,finish,su,and_assoc]
  all_goals intro _; split <;> rfl

def nasalRun (q : Noun) :=
  strong q.site && (trio q.head && q.head.sounds.contains 'T') &&
    accept q "nth" ((lower q).flatMap fun c => if c == 'T' then ['n','T'] else [c])

def Nasal (q : Noun) :=
  Strong q.site ∧
    ((q.head = .pathin ∧ Gives q "nth" (finish q "panTa".toList)) ∨
     (q.head = .mathin ∧ Gives q "nth" (finish q "manTa".toList)))

-- coverage: 7.1.87 | exactNasal | After the i change, th becomes nth for pathin and mathin before a sarvanāmasthāna.
-- reading: 7.1.87 | exactNasal | Nyāsa consonantal replacement alone, with no th site in ṛbhukṣin. | Head identity, preceding material, suffix and neuter status. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.87.htm
theorem exactNasal : RuleExact "7.1.87" nasalRun Nasal := by
  let q := {path with result := ("nth","panTaA".toList)}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with head := .rbhuksin},rfl⟩⟩
  intro u
  have has (x : Head) : trio x = true ∧ x.sounds.contains 'T' = true ↔
      x = .pathin ∨ x = .mathin := by
    cases x <;> first | decide | simp [trio]
  simp only [nasalRun,Nasal,Bool.and_eq_true,has,strong_ok,accept_ok,and_assoc]
  cases h : u.head <;> simp [lower,finish,su,h]
  all_goals intro _; split <;> rfl

def bhaRun (q : Noun) :=
  q.role == .bha && trio q.head && accept q "ṭi-lopa" (B164.dropTi q.head.sounds)

def BhaLoss (q : Noun) :=
  q.role = .bha ∧
    ((q.head = .pathin ∧ Gives q "ṭi-lopa" "paT".toList) ∨
     (q.head = .mathin ∧ Gives q "ṭi-lopa" "maT".toList) ∨
     (q.head = .rbhuksin ∧ Gives q "ṭi-lopa" "fBukz".toList))

-- coverage: 7.1.88 | exactBha | Delete the last vowel and its tail from pathin, mathin and ṛbhukṣin as bha.
-- reading: 7.1.88 | exactBha | Kāśikā and Nyāsa drop the incompatible strong-ending requirement and use the actual bha designation. | Lexical head, preceding material and grammatical designation from the upstream analysis. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.88.htm
theorem exactBha : RuleExact "7.1.88" bhaRun BhaLoss := by
  let q : Noun := {path with site := {affix := .sup .shas},role := .bha,result := ("ṭi-lopa","paT".toList)}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with role := .pada},rfl⟩⟩
  intro u
  cases h : u.head <;> simp [bhaRun,BhaLoss,h,trio,accept_ok,and_assoc] <;> intros <;> rfl

def pumsRun (q : Noun) :=
  strong q.site && q.head == .pums &&
    accept q "asuṅ" (B164.replaceLast q.head.sounds ['a','s'])

def Pums (q : Noun) :=
  Strong q.site ∧ q.head = .pums ∧ Gives q "asuṅ" "pumas".toList

-- coverage: 7.1.89 | exactPums | With a prospective sarvanāmasthāna replace the final s of pums by asuṅ, preserving prior compound material.
-- reading: 7.1.89 | exactPums | Nyāsa ṅ for final placement and u for ugit effects. The technical label survives before num and accent. | Underlying pums before anusvāra, surrounding material and intended strong slot. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.89.htm
theorem exactPums : RuleExact "7.1.89" pumsRun Pums := by
  let q : Noun := {head := .pums,site := dual,left := "parama".toList,result := ("asuṅ","paramapumas".toList)}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with site := {affix := .sup .shas}},rfl⟩⟩
  intro u
  by_cases h : u.head = .pums <;> simp [pumsRun,Pums,strong_ok,h,accept_ok,and_assoc]
  intro _
  rfl


/-!
## Ṇit effects and anaṅ

We interpret ṇit as a direction to perform ṇit operations. The
designation follows a particular ending token and does not rewrite
the spelling of that ending. This is crucial for ṇal, whose original
marker remains part of the citation on both branches. For 90 we
adopt the Kāśikā's final explanation of the t as indicating a sound
class, including dyo. The input is from the first evaluation of this
operation, before any later guṇa of citragu could produce an o.
-/

inductive Force where | operative | suspended | other
  deriving DecidableEq, Repr

structure Transfer where
  site : Environment
  head : Head
  id : Nat
  result : Nat × Force
  deriving Repr

def mark (id : Nat) (out : Nat × Force) (choices : List Force) :=
  (choices.map (Prod.mk id)).contains out

def Marked (q : Transfer) :=
  q.result.1 = q.id ∧ q.result.2 = .operative

private theorem mark_ok (q : Transfer) :
    mark q.id q.result [.operative] = true ↔ Marked q := by
  simp [mark,Marked,Prod.ext_iff]

def oRun (q : Transfer) :=
  strong q.site && q.head.sounds.getLast? == some 'o' &&
    mark q.id q.result [.operative]

def OTransfer (q : Transfer) :=
  Strong q.site ∧ (∃ xs, q.head.sounds = xs ++ ['o']) ∧ Marked q

-- coverage: 7.1.90 | exactO | In the o-final reading, transfer ṇit effects to the following sarvanāmasthāna, including after go and dyo.
-- reading: 7.1.90 | exactO | Kāśikā and Nyāsa final t-qualification as a sound indication on the first stem evaluation, before later guṇa. | Operative stem ending, actual suffix and identifier, neuter status and proposed effect on the token. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.90.htm
theorem exactO : RuleExact "7.1.90" oRun OTransfer := by
  let q : Transfer := ⟨dual,.other B164.go,8,(8,.operative)⟩
  refine ⟨?_,⟨q,rfl⟩,⟨{q with head := .other "citragu".toList},rfl⟩⟩
  intro u
  simp only [oRun,OTransfer,Bool.and_eq_true,strong_ok,mark_ok,beq_iff_eq,List.getLast?_eq_some_iff,and_assoc]

inductive Person where | speaker | addressee | third
  deriving DecidableEq, Repr

structure Perfect where
  name : String
  person : Person
  id : Nat
  result : Nat × Force
  deriving Repr

def nalRun (q : Perfect) :=
  q.name == "ṇal" && q.person == .speaker &&
    mark q.id q.result [.operative,.suspended]

def Nal (q : Perfect) :=
  q.name = "ṇal" ∧ q.person = .speaker ∧ q.result.1 = q.id ∧
    (q.result.2 = .operative ∨ q.result.2 = .suspended)

-- coverage: 7.1.91 | exactNal | For speaker ṇal license applying or suspending the ṇit effects while preserving the identity of the affix.
-- reading: 7.1.91 | exactNal | Nyāsa optional effect rather than erasure of a marker in the cited form. | Perfect suffix identity and token, grammatical person and proposed treatment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.91.htm
theorem exactNal : RuleExact "7.1.91" nalRun Nal := by
  let q : Perfect := ⟨"ṇal",.speaker,7,(7,.suspended)⟩
  refine ⟨?_,⟨q,rfl⟩,⟨{q with person := .third},rfl⟩⟩
  intro u
  simp [nalRun,Nal,mark,Prod.ext_iff,and_or_left,and_assoc]

def friendRun (q : Transfer) :=
  q.head == .sakhi && strong q.site && !call q.site &&
    mark q.id q.result [.operative]

def Friend (q : Transfer) :=
  q.head = .sakhi ∧ Strong q.site ∧ ¬Call q.site ∧ Marked q

private def vocative : Environment := {singular with address := true}

-- coverage: 7.1.92 | exactFriend | Transfer ṇit effects to a strong ending of sakhi other than the singular of address.
-- reading: 7.1.92 | exactFriend | Kāśikā and Nyāsa on asambuddhi. The nominative singular stem replacement in 93 is a separate operation. | Lexical head, ending token and designation inputs, address usage. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactFriend : RuleExact "7.1.92" friendRun Friend := by
  let q : Transfer := ⟨dual,.sakhi,9,(9,.operative)⟩
  refine ⟨?_,⟨q,rfl⟩,⟨{q with site := vocative},rfl⟩⟩
  intro u
  simp only [friendRun,Friend,Bool.and_eq_true,strong_ok,mark_ok,beq_iff_eq,
    Bool.not_eq_true',← Bool.not_eq_true,call_ok,and_assoc]

def an (q : Noun) :=
  accept q "anaṅ" (B164.replaceLast q.head.sounds ['a','n'])

def sakhiRun (q : Noun) :=
  q.head == .sakhi && (su q.site && !call q.site) && an q

def Sakhi (q : Noun) :=
  q.head = .sakhi ∧ Su q.site ∧ q.site.address = false ∧ Gives q "anaṅ" "saKan".toList

private theorem normal_su (e : Environment) :
    (su e && !call e) = true ↔ Su e ∧ e.address = false := by
  rw [← su_ok]
  cases h : su e <;> simp [call,h]

-- coverage: 7.1.93 | exactSakhi | Before su outside address, replace sakhi's final i with anaṅ leaving sakhan before lengthening.
-- reading: 7.1.93 | exactSakhi | Kāśikā su and inherited asambuddhi with Nyāsa on final placement by ṅ. | Lexical head and preceding material, suP and address status. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.93.htm
theorem exactSakhi : RuleExact "7.1.93" sakhiRun Sakhi := by
  let q : Noun := {head := .sakhi,site := singular,result := ("anaṅ","saKan".toList)}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with site := vocative},rfl⟩⟩
  intro u
  unfold sakhiRun Sakhi
  rw [Bool.and_eq_true,Bool.and_eq_true,normal_su,beq_iff_eq,an,accept_ok]
  by_cases h : u.head = .sakhi <;> simp [h,and_assoc]
  intros
  rfl

/-!
The additional Uśanas case reported under 94 is included as an
option at the anaṅ step. After choosing anaṅ, the two outcomes of
later n deletion are not yet distinguished. The keys of the other
two stems in -as have no such address option.
-/

def moreRun (q : Noun) :=
  su q.site &&
    (if call q.site then q.head == .usanas && (an q || accept q "retain" q.head.sounds)
     else (q.head.sounds.getLast? == some 'f' ||
       [Head.usanas,.purudamsas,.anehas].contains q.head) && an q)

def WithAn (q : Noun) :=
  ∃ xs c, q.head.sounds = xs ++ [c] ∧ Gives q "anaṅ" (xs ++ ['a','n'])

def More (q : Noun) :=
  Su q.site ∧
    ((q.site.address = false ∧
      ((∃ xs, q.head.sounds = xs ++ ['f']) ∨ q.head = .usanas ∨
        q.head = .purudamsas ∨ q.head = .anehas) ∧ WithAn q) ∨
     (q.site.address = true ∧ q.head = .usanas ∧
       (WithAn q ∨ Gives q "retain" q.head.sounds)))

private theorem an_ok (q : Noun) (hne : q.head.sounds ≠ []) :
    an q = true ↔ WithAn q := by
  rw [an,accept_ok]
  unfold WithAn B164.replaceLast
  constructor
  · intro h
    exact ⟨_,_,(List.dropLast_concat_getLast hne).symm,h⟩
  · rintro ⟨xs,c,h,h'⟩
    simpa [h] using h'

-- coverage: 7.1.94 | exactMore | Before nonvocative su replace final ṛ or the last segment of Uśanas, Purudaṃsas and Anehas by anaṅ, with a vocative option for Uśanas.
-- reading: 7.1.94 | exactMore | Kāśikā and Nyāsa including optional vocative Uśanas, before any later n deletion. | Stem key and phonemes, preceding material, live suP and address usage. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.94.htm
theorem exactMore : RuleExact "7.1.94" moreRun More := by
  let q : Noun := {head := .usanas,site := vocative,result := ("anaṅ","uSanaan".toList)}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with head := .anehas},rfl⟩⟩
  intro u
  by_cases hn : u.head.sounds = []
  · have ne (h : Head) (he : h.sounds ≠ []) : u.head ≠ h := fun h' => he (h' ▸ hn)
    simp [moreRun,More,hn,ne .usanas (by decide),ne .purudamsas (by decide),ne .anehas (by decide)]
  by_cases hs : Su u.site <;> cases ha : u.site.address <;>
    simp [moreRun,More,an_ok _ hn,accept_ok,call,su_ok,hs,ha,List.getLast?_eq_some_iff]


/-!
## The tṛc form of kroṣṭu

The label krostu denotes the conventional tun noun in the vṛtti,
not every string ending in those sounds. Transfer supplies the form
of the corresponding tṛc derivative of kruś, with final udātta on
that derivative. This is an intermediate before feminine suffixation
and later accentual operations. The masculine or neuter oblique query
uses the current shape of the suffix after prior augment decisions.
In particular a prefixed n in the ending makes the onset consonantal,
and num at the end of the stem removes the final u site.
-/

inductive Accent where | finalHigh | original | other
  deriving DecidableEq, Repr

structure Jackal where
  head : Head
  left : Sounds := []
  feminine : Bool := false
  site : Environment
  priorAugments : List String := []
  result : Sounds × Accent
  deriving Repr

def model (q : Jackal) : Sounds × Accent :=
  (q.left ++ B164.replaceLast q.head.sounds ['f'],.finalHigh)
def Modelled (q : Jackal) :=
  q.result.1 = q.left ++ "krozwf".toList ∧ q.result.2 = .finalHigh

def transfer (q : Jackal) :=
  q.head == .krostu && q.result == model q
private theorem transfer_ok (q : Jackal) :
    transfer q = true ↔ q.head = .krostu ∧ Modelled q := by
  by_cases h : q.head = .krostu <;> simp [transfer,h,model,Modelled,Prod.ext_iff]
  intro _
  rfl

def nominalRun (q : Jackal) := strong q.site && !call q.site && transfer q
def Nominal (q : Jackal) :=
  Strong q.site ∧ ¬Call q.site ∧ q.head = .krostu ∧ Modelled q

def femRun (q : Jackal) := q.feminine && transfer q
def Feminine (q : Jackal) :=
  q.feminine = true ∧ q.head = .krostu ∧ Modelled q

private def jackal : Jackal :=
  {head := .krostu,site := dual,result := ("krozwf".toList,.finalHigh)}

-- coverage: 7.1.95 | exactJackal | In a strong slot other than sambuddhi the conventional kroṣṭu stem takes the form kroṣṭṛ with final high accent.
-- reading: 7.1.95 | exactJackal | Kāśikā rūpātideśa from the tṛc derivative of kruś, before any further inflectional changes. | Conventional noun identity, left material, current slot, neuter status and address. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactJackal : RuleExact "7.1.95" nominalRun Nominal := by
  refine ⟨?_,⟨jackal,rfl⟩,⟨{jackal with site := vocative},rfl⟩⟩
  intro q
  simp only [nominalRun,Nominal,Bool.and_eq_true,strong_ok,Bool.not_eq_true',
    ← Bool.not_eq_true,call_ok,transfer_ok,and_assoc]

-- coverage: 7.1.96 | exactFemale | Feminine meaning independently supplies the same final-accented kroṣṭṛ even without a strong ending.
-- reading: 7.1.96 | exactFemale | Kāśikā semantic striyām reading independent of an overt feminine suffix, prior to 4.1.5. | Lexical head, preceding material and feminine meaning including before later suffix loss. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactFemale : RuleExact "7.1.96" femRun Feminine := by
  let q := {jackal with feminine := true,site := {affix := .other}}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with result := (B164.krostu,.original)},rfl⟩⟩
  intro u
  simp only [femRun,Feminine,Bool.and_eq_true,transfer_ok]

/-- These are the slots from the third triplet onward. The live
endings are given in their forms after removal of markers. -/
def obliqueOnset : Ending → Option Char
  | .sup .TA | .sup .Am => some 'A'
  | .sup .bhyAm | .sup .bhis | .sup .bhyas => some 'B'
  | .sup .nge => some 'e'
  | .sup .ngasi | .sup .ngas => some 'a'
  | .sup .os => some 'o'
  | .sup .ngi => some 'i'
  | .sup .sup => some 's'
  | _ => none

def vowelOblique (e : Ending) := (obliqueOnset e).any B164.vowel

def VowelOblique (e : Ending) :=
  e = .sup .TA ∨ e = .sup .nge ∨ e = .sup .ngasi ∨ e = .sup .ngas ∨
    e = .sup .os ∨ e = .sup .Am ∨ e = .sup .ngi

private theorem oblique_ok (e : Ending) : vowelOblique e = true ↔ VowelOblique e := by
  unfold VowelOblique
  rcases e with s|_|_
  · cases s <;> decide
  all_goals decide

def optionalRun (q : Jackal) :=
  !q.feminine && q.head == .krostu && vowelOblique q.site.affix &&
    !q.priorAugments.any (["num","nuṭ"].contains ·) &&
    [model q,(q.left ++ q.head.sounds,.original)].contains q.result

def OptionalJackal (q : Jackal) :=
  q.feminine = false ∧ q.head = .krostu ∧ VowelOblique q.site.affix ∧
    "num" ∉ q.priorAugments ∧ "nuṭ" ∉ q.priorAugments ∧
    (Modelled q ∨ (q.result.1 = q.left ++ B164.krostu ∧ q.result.2 = .original))

-- coverage: 7.1.97 | exactOptional | Permit kroṣṭṛ with final high accent or retained kroṣṭu in nonfeminine vowel-initial obliques unless prior num or nuṭ intervenes.
-- reading: 7.1.97 | exactOptional | Kāśikā prior num and nuṭ and Nyāsa aprāpta option distinct from compulsory feminine transfer. | Lexical head, preceding material, suffix, feminine meaning and actual augment history of the site. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.97.htm
theorem exactOptional : RuleExact "7.1.97" optionalRun OptionalJackal := by
  let q := {jackal with site := {affix := .sup .nge}}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with priorAugments := ["num"]},rfl⟩⟩
  intro u
  have ha : (!u.priorAugments.any (["num","nuṭ"].contains ·)) = true ↔
      "num" ∉ u.priorAugments ∧ "nuṭ" ∉ u.priorAugments := by
    rw [Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true]
    simp [and_or_left,exists_or]
  simp only [optionalRun,OptionalJackal,Bool.and_eq_true,ha,oblique_ok,beq_iff_eq,
    List.contains_iff_mem,Bool.not_eq_true',and_assoc]
  by_cases h : u.head = .krostu <;> simp [h,model,Modelled,Prod.ext_iff]
  intros
  rfl

/-! ## Augments with catur and anaḍuh

Use the m-marked insertion site. Á marks a long ā with the udātta
explicitly prescribed by 98. Short a in 99 is represented without a
further accent prescription. Any left-hand compound member survives.
This stage precedes yaṇ and the additional num for anaḍuh in su.
-/

def augmentRun (short : Bool) (q : Noun) :=
  (if short then call q.site else strong q.site && !call q.site) &&
    [Head.catur,.anaduh].contains q.head &&
    accept q (if short then "am" else "ām")
      (B164.insertAfterVowel q.head.sounds (if short then 'a' else 'Á'))

def LongAugment (q : Noun) :=
  Strong q.site ∧ ¬Call q.site ∧
    ((q.head = .catur ∧ Gives q "ām" "catuÁr".toList) ∨
     (q.head = .anaduh ∧ Gives q "ām" "anaquÁh".toList))
def ShortAugment (q : Noun) :=
  Call q.site ∧
    ((q.head = .catur ∧ Gives q "am" "catuar".toList) ∨
     (q.head = .anaduh ∧ Gives q "am" "anaquah".toList))

private def dear : Noun :=
  {head := .catur,left := "priya".toList,site := dual,result := ("ām","priyacatuÁr".toList)}

-- coverage: 7.1.98 | exactLongAugment | Insert udātta ā after the last vowel of catur and anaḍuh, also compound-final, in a strong slot outside the vocative exception.
-- reading: 7.1.98 | exactLongAugment | Kāśikā tadanta with 99 taking priority. The supplementary feminine provision is a separate operation. | Lexical end of stem, arbitrary left member material, valid suffix, neuter and address features. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.98.htm
theorem exactLongAugment : RuleExact "7.1.98" (augmentRun false) LongAugment := by
  refine ⟨?_,⟨dear,rfl⟩,⟨{dear with site := vocative},rfl⟩⟩
  intro q
  cases h : q.head <;>
    simp [augmentRun,LongAugment,h,accept_ok,strong_ok,← Bool.not_eq_true,call_ok,and_assoc] <;>
    intros <;> rfl

-- coverage: 7.1.99 | exactShortAugment | Insert short a at the same site for the singular of address with catur and anaḍuh as the lexical end of a stem.
-- reading: 7.1.99 | exactShortAugment | Kāśikā exception to 98, including the priya compounds before glide formation. | Terminal lexical identity, preceding material, suP and actual address usage. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactShortAugment : RuleExact "7.1.99" (augmentRun true) ShortAugment := by
  let q := {dear with site := vocative,result := ("am","priyacatuar".toList)}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with site := singular},rfl⟩⟩
  intro u
  cases h : u.head <;>
    simp [augmentRun,ShortAugment,h,accept_ok,call_ok,and_assoc] <;> intros <;> rfl


/-!
## The long vocalic ṝ

The focus is a single sound in the current root aṅga, including
secondary length as in desideratives. `outside` is separate material
such as a preverb. The site carries any competing guṇa or vṛddhi
operation prescribed there, prior by the conflict instruction under
102. These are the regular prescriptions before the separate Vedic
bahulam of 103. We include r from 1.1.51 in the result and do not
anticipate later lengthening.
-/

inductive Grade where | guna | vrddhi
  deriving DecidableEq, Repr

inductive UnitKind where | root | nominal | other
  deriving DecidableEq, Repr

structure Liquid where
  kind : UnitKind
  outside : Sounds := []
  before : Sounds
  focus : Char
  after : Sounds := []
  grade : Option Grade := none
  result : Sounds
  deriving Repr

def rr (q : Liquid) :=
  q.kind == .root && q.focus == 'F' && q.grade.isNone

def RootR (q : Liquid) :=
  q.kind = .root ∧ q.focus = 'F' ∧ (∀ g, q.grade ≠ some g)

private theorem rr_ok (q : Liquid) : rr q = true ↔ RootR q := by
  cases h : q.grade <;> simp [rr,RootR,h,and_assoc]

def rounded (q : Liquid) :=
  q.before.reverse.head?.any B164.labial

def Labial (q : Liquid) :=
  ∃ init c, q.before = init ++ [c] ∧
    (c = 'p' ∨ c = 'P' ∨ c = 'b' ∨ c = 'B' ∨ c = 'm' ∨ c = 'v')

private theorem rounded_ok (q : Liquid) : rounded q = true ↔ Labial q := by
  have h (x : Option Char) : x.any B164.labial = true ↔
      ∃ c, x = some c ∧ B164.labial c = true := by cases x <;> simp
  simp only [rounded,Labial,h,List.head?_reverse,List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨c,⟨xs,he⟩,hc⟩
    exact ⟨xs,c,he,by simpa [B164.labial] using hc⟩
  · rintro ⟨xs,c,he,hc⟩
    exact ⟨c,⟨xs,he⟩,by simpa [B164.labial] using hc⟩

def liquidRun (lab : Bool) (q : Liquid) :=
  rr q && q.after.isEmpty && rounded q == lab &&
    q.result == q.outside ++ q.before ++ [if lab then 'u' else 'i','r']

def Ir (q : Liquid) :=
  RootR q ∧ q.after = [] ∧ ¬Labial q ∧
    q.result = q.outside ++ (q.before ++ ['i','r'])

def Ur (q : Liquid) :=
  RootR q ∧ q.after = [] ∧ Labial q ∧
    q.result = q.outside ++ (q.before ++ ['u','r'])

private def motion : Liquid :=
  {kind := .root,outside := "sam".toList,before := [],focus := 'F',result := "samir".toList}

-- coverage: 7.1.100 | exactIr | Regular root-final ṝ becomes ir except after a root-internal labial and under competing guṇa or vṛddhi.
-- reading: 7.1.100 | exactIr | Kāśikā includes derived ṝ, with 102 and grading priority, apart from the Vedic bahulam of 103. | Root boundary, current segments, external material and competing grade at the site. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactIr : RuleExact "7.1.100" (liquidRun false) Ir := by
  refine ⟨?_,⟨motion,rfl⟩,⟨{motion with grade := some .guna},rfl⟩⟩
  intro q
  simp only [liquidRun,Ir,Bool.and_eq_true,rr_ok,List.isEmpty_iff,beq_iff_eq,
    ← Bool.not_eq_true,rounded_ok,List.append_assoc,and_assoc]
  rfl

def penultRun (q : Liquid) :=
  rr q && q.after.length == 1 &&
    q.result == q.outside ++ q.before ++ ['i','r'] ++ q.after

def Penult (q : Liquid) :=
  RootR q ∧ ∃ last, q.after = [last] ∧
    q.result = q.outside ++ (q.before ++ ['i','r',last])

-- coverage: 7.1.101 | exactPenult | Regular penultimate ṝ in a root becomes ir before its last sound, leaving that sound intact.
-- reading: 7.1.101 | exactPenult | Kāśikā and Nyāsa on upadhā of the root, outside competing grade. Rule 102 specifies final ṝ. | Focus within the root, any preceding material and any competing grade. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.101.htm
theorem exactPenult : RuleExact "7.1.101" penultRun Penult := by
  let q : Liquid := {kind := .root,before := ['k'],focus := 'F',after := ['t'],result := "kirt".toList}
  refine ⟨?_,⟨q,rfl⟩,⟨{q with kind := .nominal},rfl⟩⟩
  intro u
  rcases h : u.after with _|⟨c,_|⟨d,ds⟩⟩ <;> simp [penultRun,Penult,h,rr_ok,and_assoc]

-- coverage: 7.1.102 | exactUr | Replace regular final root ṝ by ur following a labial consonant including v inside the root, subject to grading priority.
-- reading: 7.1.102 | exactUr | Kāśikā includes labiodental v, excludes preverb-final labials, and gives guṇa and vṛddhi priority before separate Vedic usage. | Root and preverb boundaries, current root segments and any competing grade. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactUr : RuleExact "7.1.102" (liquidRun true) Ur := by
  let q : Liquid := {kind := .root,before := ['v'],focus := 'F',result := "vur".toList}
  refine ⟨?_,⟨q,rfl⟩,⟨{motion with result := "samur".toList},rfl⟩⟩
  intro u
  simp only [liquidRun,Ur,Bool.and_eq_true,rr_ok,List.isEmpty_iff,beq_iff_eq,
    rounded_ok,List.append_assoc,and_assoc]
  rfl

end Panini.Certified.EndingChanges
