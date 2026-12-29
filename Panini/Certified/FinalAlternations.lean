import Panini.RuleExact
import Panini.Batch.B200

/-!
# Which alternatives can a single local step produce?

Each proposed answer describes the replacement of one sound. Outside
context stays unchanged. An option to retain the input is a positive
answer in an optional rule's domain. Outside that domain the rule
contributes nothing, even if other rules could give the same answer.
-/
namespace Panini.Certified.FinalAlternations
open Batch.B200

/-!
## The reduplicative syllable

The Bālamanoramā counts 24 jhal sounds and explains why the relevant
positions are oral stops. Prior treatment of h and the sibilants must
be supplied by the analysis of the abhyāsa. All twenty oral stops,
including those already unaspirated, are treated here.
-/
structure Copy where
  inCopy : Bool
  segment : Sound
  answer : Sound

def grade (x : Sound) : Option Sound :=
  if (decode .jh 12).contains x then
    (varga x).map fun p => stop p ((decode .jh 10).contains x) false
  else none

def copyRun (q : Copy) := q.inCopy && grade q.segment == some q.answer

def CopySpec (q : Copy) :=
  q.inCopy = true ∧ ∃ (p : Place) (voice aspirate : Bool),
    q.segment = stop p voice aspirate ∧ q.answer = stop p voice false

private theorem grade_stop (p : Place) (v a : Bool) :
    grade (stop p v a) = some (stop p v false) := by
  cases p <;> cases v <;> cases a <;> decide

private theorem grade_domain (x : Sound) (h : grade x ≠ none) :
    ∃ (p : Place) (v a : Bool), x = stop p v a := by
  refine ⟨(varga x).getD .dental, (decode .jh 10).contains x,
    ([Sound.gh,.jh,.«ḍh»,.dh,.bh,.kh,.ch,.«ṭh»,.th,.ph].contains x), ?_⟩
  cases x <;> first | rfl | exact (h rfl).elim

-- coverage: 8.4.54 | exactCopy | A stop in the reduplicative syllable must take the unaspirated grade of the same place and voice.
-- reading: 8.4.54 | exactCopy | Bālamanoramā on the twenty attainable stops and the distribution of car and jaś by phonetic proximity. | Abhyāsa boundary, sound at the step following previous treatment of h and sibilants, proposed answer. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.54.htm
theorem exactCopy : RuleExact "8.4.54" copyRun CopySpec := by
  refine ⟨?_,⟨⟨true,.bh,.b⟩,rfl⟩,⟨⟨true,.bh,.p⟩,rfl⟩⟩
  intro q
  simp only [copyRun, Bool.and_eq_true,beq_iff_eq,CopySpec]
  constructor
  · rintro ⟨h,hg⟩
    obtain ⟨p,v,a,hs⟩ := grade_domain q.segment (by simp [hg])
    rw [hs,grade_stop] at hg
    exact ⟨h,p,v,a,hs,(Option.some.inj hg).symm⟩
  · rintro ⟨h,p,v,a,hs,ha⟩
    exact ⟨h, by rw [hs,ha,grade_stop]⟩

/-!
## Nasalization at pause

Read aṇ with the first ṇ, including the savarṇa variants of its three
vowels. Neither quantity nor accent is changed. The rule reads the
pragṛhya designation directly. In particular, a long vowel cannot be
rejected for its length alone. Two options can coincide in sound.
-/
structure Silence where
  vowel : Nucleus
  prag : Bool
  next : Option Sound
  answer : Nucleus

def pauseRun (q : Silence) :=
  q.next.isNone && !q.prag && (decode .a 1).contains q.vowel.base &&
    [q.vowel,{ q.vowel with nasalized := true }].contains q.answer

def PauseSpec (q : Silence) :=
  q.next = none ∧ q.prag = false ∧
  (q.vowel.base = .a ∨ q.vowel.base = .i ∨ q.vowel.base = .u) ∧
  q.answer.base = q.vowel.base ∧ q.answer.quantity = q.vowel.quantity ∧
  q.answer.tone = q.vowel.tone ∧
  (q.vowel.nasalized = true → q.answer.nasalized = true)

private theorem nucleus_iff (x y : Nucleus) :
    (y = x ∨ y = {x with nasalized := true}) ↔
    y.base = x.base ∧ y.quantity = x.quantity ∧ y.tone = x.tone ∧
    (x.nasalized = true → y.nasalized = true) := by
  obtain ⟨_,_,_,b₁⟩ := x
  obtain ⟨_,_,_,b₂⟩ := y
  cases b₁ <;> cases b₂ <;> simp

private def ii (b : Bool) : Nucleus := ⟨.i,.long,.udatta,b⟩

-- coverage: 8.4.57 | exactNasalPause | At pause optionally nasalize non-pragṛhya a, i and u, preserving base vowel, quantity and tone.
-- reading: 8.4.57 | exactNasalPause | Kāśikā with Nyāsa taking the first ṇ as the endpoint of aṇ. Includes long forms and uses the grammatical pragṛhya designation as supplied. | Quantity, tone, nasality, pragṛhya status, presence of a following sound and proposed nucleus. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.57.htm
theorem exactNasalPause : RuleExact "8.4.57" pauseRun PauseSpec := by
  refine ⟨?_,⟨⟨ii false,false,none,ii true⟩,rfl⟩,
    ⟨⟨ii false,true,none,ii true⟩,rfl⟩⟩
  intro q
  have h : decode .a 1 = [.a,.i,.u] := by decide
  cases hn : q.vowel.nasalized <;> simp [pauseRun,PauseSpec,h,nucleus_iff,and_assoc,hn]

/-!
## After ud

This is the initial substitution of the sūtra itself. The Kāśikā's
discussion of skand in verse and in the name of a disease is an
additional proposal, not a third root in the text of this rule.
We predict the first replacement described by the Nyāsa, before
further devoicing, doubling or loss. Root identity is lexical. The
initial sound at the step must also be s. Arbitrary remaining
material is conserved.
-/
inductive Root where | stand | support | leap | other
  deriving DecidableEq

structure Adjacent where
  before : Option String
  root : Root
  input : List Sound
  output : List Sound

def afterUd (q : Adjacent) : Option (List Sound) :=
  if q.before == some "ud" && [Root.stand, .support].contains q.root then
    if q.input.head? == some .s then
      (varga (Batch.B200.before .dental true false .s)).map fun place =>
        stop place false true :: q.input.drop 1
    else none
  else none

def udRun (q : Adjacent) := afterUd q == some q.output
def UdSpec (q : Adjacent) :=
  q.before = some "ud" ∧ (q.root = .stand ∨ q.root = .support) ∧
    ∃ tail, q.input = .s :: tail ∧ q.output = .th :: tail

-- coverage: 8.4.61 | exactAfterUd | After ud replace just the initial s of sthā and stambh by th with the remaining material intact.
-- reading: 8.4.61 | exactAfterUd | Nyāsa on pūrvasavarṇa selecting dental aspirated th before further cluster operations. The skand supplements are separate. | Immediately preceding preverb in contact, lexical root, whole input from the onset and proposed output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.61.htm
theorem exactAfterUd : RuleExact "8.4.61" udRun UdSpec := by
  refine ⟨?_,⟨⟨some "ud",.stand,[.s,.th,.a],[.th,.th,.a]⟩,rfl⟩,
    ⟨⟨some "ud",.other,[.s,.n,.a],[.th,.n,.a]⟩,rfl⟩⟩
  intro q
  have h : varga (Batch.B200.before .dental true false .s) = some .dental := by decide
  have hplace : stop .dental false true = .th := rfl
  cases hi : q.input with
  | nil => simp [udRun,afterUd,UdSpec,hi,apply_ite]
  | cons x xs =>
    by_cases hb : q.before = some "ud" <;>
      by_cases hr : q.root = Root.stand ∨ q.root = Root.support <;>
      by_cases hx : x = Sound.s <;>
      simp [udRun,afterUd,UdSpec,hb,hr,hi,hx,h,hplace]
    exact eq_comm

end Panini.Certified.FinalAlternations
