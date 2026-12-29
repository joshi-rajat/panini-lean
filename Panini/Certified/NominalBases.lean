import Panini.RuleExact
import Panini.Batch.B152
import Panini.Batch.B147
import Panini.Certified.StemLength
import Panini.Certified.StemChanges

/-!
# Contexts and residual operations on nominal and verbal bases

Readings follow the Kāśikā, Puṣpā edition, by the wording of the
pinned sūtras. Chapter sites are cited with each entry. Spelling in
examples and lexical tests is SLP1 with one character per sound.
Analysed components, original entries, visible sounds at the relevant
step, suffixes and their effective markers, reference and register
are supplied by the upstream analysis. We test a proposed local
output, before further inflection, sandhi and other independent rules
except where the joined result is explicitly included.

In usage-based provisions a witness is an actual reading of the
specified locus in the relevant construction. Collections of readings
are independent inputs, so a result is relative to the supplied
evidence. A choice of bahulam is not interpreted as unrestricted free
variation at every word.
-/
namespace Panini.Certified.NominalBases

abbrev Text := List Char
def w (s : String) := s.toList
def vowels := w "aAiIuUfFxeEoO"
def ik := w "iIuUfFx"
def ac (c : Char) := vowels.contains c

/-! ## Headings

Positions are local to the indicated pāda unless otherwise noted.
These tests give the requirements transmitted by the heading, prior
to any local restriction or more specific rule. -/
inductive Requirement where
  | aluk | followingMember | connected | anga | ardha | other (id : Nat)
  deriving DecidableEq
structure Scope where
  number : Nat
  previous : List Requirement
  current : List Requirement

def transmit (cs : List Requirement) (x : Scope) :=
  !cs.isEmpty && x.current == cs ++ x.previous

def alukHead (x : Scope) :=
  transmit (if x.number ≤ 1 || x.number > 139 then []
    else if x.number < 25 then [.aluk,.followingMember] else [.followingMember]) x
def AlukHead (x : Scope) :=
  (x.number ∈ List.range' 2 23 ∧ x.current = .aluk :: .followingMember :: x.previous) ∨
  (x.number ∈ List.range' 25 115 ∧ x.current = .followingMember :: x.previous)

-- coverage: 6.3.1 | exactAluk | Transmit aluk through 6.3.24 and the following-member condition through 6.3.139, starting at 6.3.2.
-- reading: 6.3.1 | exactAluk | Kāśikā treats the two portions as headings ending before ānaṅ and before aṅgasya, respectively. | Address in 6.3, pending and proposed lists of requirements. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactAluk : RuleExact "6.3.1" alukHead AlukHead := by
  refine ⟨?_,⟨⟨24,[],[.aluk,.followingMember]⟩,by decide⟩,
    ⟨⟨25,[],[.aluk,.followingMember]⟩,by decide⟩⟩
  intro x
  simp only [AlukHead,List.mem_range'_1]
  unfold alukHead
  split
  · rename_i h
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    simp [transmit]
    omega
  · rename_i h
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    split
    · simp [transmit,show 2 ≤ x.number by omega,show x.number < 2 + 23 by omega,
        show ¬ 25 ≤ x.number by omega]
    · simp [transmit,show 25 ≤ x.number by omega,show x.number < 25 + 115 by omega,
        show ¬ x.number < 2 + 23 by omega]

def heading (lo hi : Nat) (c : Requirement) (x : Scope) :=
  lo < x.number && x.number < hi && transmit [c] x
private theorem heading_iff (lo hi : Nat) (c : Requirement) (x : Scope) :
    heading lo hi c x ↔
      x.number ∈ List.range' (lo+1) (hi-(lo+1)) ∧ x.current = c :: x.previous := by
  simp only [heading,transmit,Bool.and_eq_true,decide_eq_true_eq,List.mem_range'_1]
  simp
  omega

-- coverage: 6.3.114 | exactContact | Require saṃhitā in the remaining rules of 6.3 after the heading.
-- reading: 6.3.114 | exactContact | Kāśikā on connected speech, including the contrast of continuous vidma hi with a break. | Address in 6.3 and contexts before and after transmission. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactContact : RuleExact "6.3.114" (heading 114 140 .connected)
    (fun x => x.number ∈ List.range' 115 25 ∧ x.current = .connected :: x.previous) := by
  refine ⟨?_,⟨⟨135,[],[.connected]⟩,by decide⟩,⟨⟨114,[],[.connected]⟩,by decide⟩⟩
  exact heading_iff _ _ _

structure Address where
  chapter : Nat
  quarter : Nat
  number : Nat
  deriving DecidableEq

/-- Bounds for all the pādas touched by the aṅga heading. -/
def lastNumber : Nat → Nat → Nat
  | 6,4 => 175
  | 7,1 => 103
  | 7,2 => 118
  | 7,3 => 120
  | 7,4 => 97
  | _,_ => 0
structure Extended extends Scope where
  chapter : Nat
  quarter : Nat
def anga (x : Extended) :=
  (if x.chapter == 6 then 1 else 0) < x.number &&
    x.number ≤ lastNumber x.chapter x.quarter && transmit [.anga] x.toScope
def Anga (x : Extended) :=
  ((x.chapter = 6 ∧ x.quarter = 4 ∧ 2 ≤ x.number ∧ x.number ≤ 175) ∨
   (x.chapter = 7 ∧ 1 ≤ x.number ∧
     ((x.quarter = 1 ∧ x.number ≤ 103) ∨ (x.quarter = 2 ∧ x.number ≤ 118) ∨
      (x.quarter = 3 ∧ x.number ≤ 120) ∨ (x.quarter = 4 ∧ x.number ≤ 97)))) ∧
    x.current = .anga :: x.previous

-- coverage: 6.4.1 | exactAnga | Add the aṅga requirement after 6.4.1 through the last rule of chapter seven.
-- reading: 6.4.1 | exactAnga | Kāśikā transmits aṅga in the relation suited to each recipient rule, without fixing a single genitive function. | Full position and contexts before and after transmission. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactAnga : RuleExact "6.4.1" anga Anga := by
  refine ⟨?_,⟨⟨⟨97,[],[.anga]⟩,7,4⟩,by decide⟩,
    ⟨⟨⟨1,[],[.anga]⟩,8,1⟩,by decide⟩⟩
  intro x
  simp [anga,Anga,transmit]
  unfold lastNumber
  split <;> split <;> try omega
  all_goals by_cases h : x.chapter = 7 <;> simp_all <;> omega

-- coverage: 6.4.46 | exactArdha | Add the ārdhadhātuka condition to 6.4.47–68.
-- reading: 6.4.46 | exactArdha | Kāśikā from the heading until immediately before na lyapi. | Number in 6.4 and input and output requirements. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactArdha : RuleExact "6.4.46" (heading 46 69 .ardha)
    (fun x => x.number ∈ List.range' 47 22 ∧ x.current = .ardha :: x.previous) := by
  refine ⟨?_,⟨⟨68,[.anga],[.ardha,.anga]⟩,by decide⟩,
    ⟨⟨69,[.anga],[.ardha,.anga]⟩,by decide⟩⟩
  exact heading_iff _ _ _


/-! ## Counterfactual visibility

The inclusive ā bhāt extends through the bha heading, to the end
of 6.4. This is explicit at the end of the Kāśikā and in the
Siddhāntakaumudī
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.22.htm .
A query concerns one realized change and one operation being tested.
The āśraya identities distinguish occurrences of the conditioning
element, not merely identical strings. We include the two specific
visibility exceptions in the vṛtti. The result is the reading
available to the second operation without undoing the first change.
-/
inductive Change where
  | vuk | yut | other
  deriving DecidableEq
inductive Test where
  | uvan | yan | other
  deriving DecidableEq
structure Visibility where
  origin : Address
  consumer : Address
  firstSupport : Nat
  nextSupport : Nat
  change : Change
  test : Test
  before : Text
  after : Text
  readOut : Text
  retained : Text

def inside (a : Address) :=
  (a.chapter,a.quarter) == (6,4) && 22 < a.number && a.number < 176
def InSection (a : Address) :=
  a.chapter = 6 ∧ a.quarter = 4 ∧ a.number ∈ List.range' 23 153
private theorem inside_iff (a : Address) : inside a ↔ InSection a := by
  simp [inside,InSection,List.mem_range'_1,and_assoc]
  omega

def hide (x : Visibility) :=
  inside x.origin && inside x.consumer && x.firstSupport == x.nextSupport &&
    ![(Change.vuk,Test.uvan),(.yut,.yan)].contains (x.change,x.test)
def inspect (x : Visibility) :=
  (x.readOut,x.retained) == (if hide x then x.before else x.after,x.after)
def Shared (x : Visibility) :=
  InSection x.origin ∧ InSection x.consumer ∧ x.firstSupport = x.nextSupport ∧
    ¬ (x.change = .vuk ∧ x.test = .uvan) ∧ ¬ (x.change = .yut ∧ x.test = .yan)
def View (x : Visibility) :=
  ((Shared x ∧ x.readOut = x.before) ∨ (¬ Shared x ∧ x.readOut = x.after)) ∧
    x.retained = x.after

private def kill : Visibility :=
  ⟨⟨6,4,36⟩,⟨6,4,105⟩,1,1,.other,.other,w "han",w "ja",w "han",w "ja"⟩

-- coverage: 6.4.22 | exactView | Read the unchanged state for a common support within the ābhīya rules while keeping the actual change.
-- reading: 6.4.22 | exactView | Kāśikā inclusive through the bha domain, except vuk before uvaṅ and yuṭ before yaṇ. One directed visibility comparison. | Producer and consumer addresses, conditioning occurrences, operation types, states and proposed read and retained states. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactView : RuleExact "6.4.22" inspect View := by
  refine ⟨?_,⟨kill,by decide⟩,⟨{kill with nextSupport := 2},by decide⟩⟩
  intro x
  have h : hide x ↔ Shared x := by
    cases e : x.change <;> simp [hide,Shared,inside_iff,and_assoc,e]
  by_cases k : Shared x
  · simp [inspect,View,h,k]
  · simp [inspect,View,h,k]

theorem visibilityEffect :
    inspect kill ∧ Batch.B152.hiEnding (String.mk kill.readOut) = "hi" ∧
    Batch.B152.hiEnding (String.mk kill.retained) = "" ∧
    inspect {kill with nextSupport := 2, readOut := w "ja"} := by decide

/-! ## Two ārdhadhātuka operations -/
structure Roast where
  original : Text
  ardha : Bool
  marks : Text
  out : Text

/-- The r of the replacement appears after the last vowel, while
the old r and s vanish. The unchanged option precedes independent
assimilation in forms like bhrajjana. In the k/ṅ environment
samprasāraṇa takes precedence according to the Siddhāntakaumudī
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.47.htm . -/
def rearrange (s : Text) := s.take 1 ++ (s.drop 2).take 1 ++ ['r'] ++ s.drop 4
def roast (x : Roast) :=
  x.ardha && !(x.marks.contains 'k' || x.marks.contains 'N') &&
  x.original == w "Brasj" && [x.original,rearrange x.original].contains x.out
private def bharj : Roast := ⟨w "Brasj",true,[],w "Barj"⟩

-- coverage: 6.4.47 | exactRoast | Optionally replace the r and penultimate s of original bhrasj with r immediately after the vowel before an ārdhadhātuka.
-- reading: 6.4.47 | exactRoast | Kāśikā on the mit placement and priority of samprasāraṇa in k and ṅ contexts. | Root at upadeśa, effective suffix classification and markers, proposed local root. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactRoast : RuleExact "6.4.47" roast
    (fun x => x.ardha ∧ 'k' ∉ x.marks ∧ 'N' ∉ x.marks ∧ x.original = w "Brasj" ∧
      (x.out = w "Brasj" ∨ x.out = w "Barj")) := by
  refine ⟨?_,⟨bharj,by decide⟩,⟨{bharj with marks := ['k']},by decide⟩⟩
  intro x
  by_cases h : x.original = w "Brasj" <;>
    simp [roast,h,and_assoc,show rearrange (w "Brasj") = w "Barj" by decide]

/-- The optional atideśa is specifically for aṅga operations. It
does not replace the suffix itself with ciṇ or direct a substitution
of the root outside that domain. The actual i of iṭ goes before the
given formative. 'plain' leaves even its independent iṭ rules open. -/
inductive Formative where
  | sya | sic | siyut | tasi | other
  deriving DecidableEq
inductive Voice where
  | impersonal | passive | agent
  deriving DecidableEq
inductive Treatment where
  | plain | cinForAnga
  deriving DecidableEq
structure ExtendedIt where
  ardha : Bool
  taught : Text
  voice : Voice
  id : Formative
  sounds : Text
  out : Text
  treatment : Treatment

def vowelEnd (s : Text) := s.getLast?.any ac
def VowelEnd (s : Text) := ∃ c ∈ vowels, s.getLast? = some c
private theorem vowelEnd_iff (s : Text) : vowelEnd s ↔ VowelEnd s := by
  cases h : s.getLast? <;> simp [vowelEnd,VowelEnd,ac,h]

def cin (x : ExtendedIt) :=
  x.ardha && x.voice != .agent && x.id != .other &&
    (vowelEnd x.taught || [w "han",w "grah",w "dfS"].contains x.taught) &&
    [(Treatment.plain,x.sounds),(.cinForAnga,'i' :: x.sounds)].contains (x.treatment,x.out)
def Cin (x : ExtendedIt) :=
  x.ardha ∧ (x.voice = .impersonal ∨ x.voice = .passive) ∧
    (x.id = .sya ∨ x.id = .sic ∨ x.id = .siyut ∨ x.id = .tasi) ∧
    (VowelEnd x.taught ∨ x.taught = w "han" ∨ x.taught = w "grah" ∨ x.taught = w "dfS") ∧
    ((x.treatment = .plain ∧ x.out = x.sounds) ∨
      (x.treatment = .cinForAnga ∧ x.out = ['i'] ++ x.sounds))
private def gives : ExtendedIt := ⟨true,w "dA",.passive,.sya,w "sya",w "isya",.cinForAnga⟩

-- coverage: 6.4.62 | exactCin | Optionally pair ciṇ treatment of the aṅga and prefixing iṭ to sya, sic, sīyuṭ or tāsi in bhāva or karman after a taught vowel-final stem or han, grah or dṛś.
-- reading: 6.4.62 | exactCin | Kāśikā limits the transfer to aṅga rules. Both coupled outcomes before separate operations including ordinary iṭ. | Upadeśa spelling, voice, ārdhadhātuka formative identity and sounds, proposed affix and treatment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactCin : RuleExact "6.4.62" cin Cin := by
  refine ⟨?_,⟨gives,by decide⟩,⟨{gives with treatment := .plain},by decide⟩⟩
  intro x
  cases hv : x.voice <;> cases hi : x.id <;> simp [cin,Cin,hv,hi,vowelEnd_iff,and_assoc]


/-! ## Penultimate vowels

We use the strong ending and vowel operations of StemLength.
The lexical member is identified independently of developments
like ṛ to ar. In 11 we follow the Kāśikā's avyutpatti analysis of
the names. Thus a tṛn or tṛc derivative is identified by suffix
history, not by the surface cluster tṛ, and naptṛ etc. are separately
named entries. The current ṛ-stem input is at the ar stage after
7.3.110. We show the change before any final deletion. -/

open StemLength (Site Sup Strong strong_iff longRun long_iff Lengthened)

inductive Agent where
  | trn | trc | other
  deriving DecidableEq
structure Kinsman where
  member : String
  suffix : Agent
  ending : Sup
  locus : Site

def relatives := ["svasf","naptf","nezwf","tvazwf","kzattf","hotf","potf","praSAstf"]
def kin (x : Kinsman) :=
  x.ending.strong && x.locus.target == 'a' &&
    ((x.member == "ap" && x.locus.right == ['p']) ||
    ((x.suffix != .other || relatives.contains x.member) && x.locus.right == ['r'])) &&
    longRun x.locus

def Kin (x : Kinsman) :=
  Strong x.ending ∧ x.locus.target = 'a' ∧
    ((x.member = "ap" ∧ x.locus.right = ['p']) ∨
     (((x.suffix = .trn ∨ x.suffix = .trc) ∨
        x.member = "svasf" ∨ x.member = "naptf" ∨ x.member = "nezwf" ∨
        x.member = "tvazwf" ∨ x.member = "kzattf" ∨ x.member = "hotf" ∨
        x.member = "potf" ∨ x.member = "praSAstf") ∧ x.locus.right = ['r'])) ∧
    x.locus.result = x.locus.left ++ 'A' :: x.locus.right

private def worker : Kinsman :=
  ⟨"kartf",.trc,.au,⟨w "kart",'a',['r'],w "kartAr"⟩⟩

-- coverage: 6.4.11 | exactKinsman | Lengthen the penult of ap, both tṛ derivatives, svasṛ and all seven named bases from naptṛ before a non-sambuddhi strong ending.
-- reading: 6.4.11 | exactKinsman | Kāśikā lexical analysis for the named series. The target is a of ap or of ar after guṇa, prior to final deletion. | Lexical final member, independently established suffix history and strong status, current stem split at a candidate vowel. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactKinsman : RuleExact "6.4.11" kin Kin := by
  refine ⟨?_,⟨worker,by decide⟩,⟨{worker with ending := .sambuddhi},by decide⟩⟩
  intro x
  by_cases h : x.locus.target = 'a' <;> cases e : x.suffix <;>
    simp [kin,Kin,relatives,strong_iff,long_iff,Lengthened,StemLength.Length,h,e,and_assoc]

/-- The Kāśikā gives neṣṭārau and tvaṣṭārau. In both lexical
entries ṭ is unaspirated. The tṛ suffix branches are disabled here. -/
theorem lexicalDuals :
    kin ⟨"nezwf",.other,.au,⟨w "nezw",'a',['r'],w "nezwAr"⟩⟩ ∧
    kin ⟨"tvazwf",.other,.au,⟨w "tvazw",'a',['r'],w "tvazwAr"⟩⟩ ∧
    ¬ kin ⟨"nezWf",.other,.au,⟨w "nezW",'a',['r'],w "nezWAr"⟩⟩ ∧
    ¬ kin ⟨"tvazWf",.other,.au,⟨w "tvazW",'a',['r'],w "tvazWAr"⟩⟩ := by decide

structure Nasal where
  stem : Site
  ending : Sup

def group (s : Site) :=
  s.right == ['n'] && (s.target == 'i' ||
    (s.target == 'a' && [w "h",w "pUz",w "aryam"].any (fun p => p.reverse.isPrefixOf s.left.reverse)))

def Member (s : Site) :=
  s.right = ['n'] ∧ (s.target = 'i' ∨ (s.target = 'a' ∧
    ((∃ p, s.left = p ++ w "h") ∨ (∃ p, s.left = p ++ w "pUz") ∨
      ∃ p, s.left = p ++ w "aryam")))

private theorem ending_iff (s t : Text) :
    t.reverse.isPrefixOf s.reverse ↔ ∃ p, s = p ++ t := by
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨r,h⟩
    exact ⟨r.reverse,by simpa using congrArg List.reverse h.symm⟩
  · rintro ⟨p,rfl⟩
    exact ⟨p.reverse,by simp⟩

private theorem group_iff (s : Site) : group s ↔ Member s := by
  simp only [group,Member,List.any_cons,List.any_nil,Bool.or_false,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq,ending_iff]

def restrict (x : Nasal) :=
  group x.stem && if x.ending == .shi then longRun x.stem else x.stem.result == x.stem.old
def Restriction (x : Nasal) :=
  Member x.stem ∧ ((x.ending = .shi ∧ Lengthened x.stem) ∨
    (x.ending ≠ .shi ∧ x.stem.result = x.stem.left ++ x.stem.target :: x.stem.right))
private def staff : Nasal := ⟨⟨w "daRq",'i',['n'],w "daRqIn"⟩,.shi⟩

-- coverage: 6.4.12 | exactRestriction | Constrain upadhā lengthening of bases ending in in, han, pūṣan or aryaman to śi before the next rule's extension.
-- reading: 6.4.12 | exactRestriction | Kāśikā niyama excludes even other penult-based lengthenings, without blocking lengthening on another ground. | Final stem with visible penult and resolved ending. The preserved branch means unchanged at this step. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactRestriction : RuleExact "6.4.12" restrict Restriction := by
  refine ⟨?_,⟨staff,by decide⟩,⟨{staff with ending := .au},by decide⟩⟩
  intro x
  by_cases h : x.ending = .shi <;>
    simp [restrict,Restriction,h,group_iff,long_iff,Site.old]

def extend (x : Nasal) :=
  x.ending == .su && group x.stem && longRun x.stem

-- coverage: 6.4.13 | exactSu | Extend penultimate lengthening in those four endings to nominative singular su apart from sambuddhi.
-- reading: 6.4.13 | exactSu | Kāśikā adds non-vocative su to the śi resolution of the preceding rule. | Current stem with ending classification distinguishing sambuddhi. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactSu : RuleExact "6.4.13" extend
    (fun x => x.ending = .su ∧ Member x.stem ∧ Lengthened x.stem) := by
  refine ⟨?_,⟨{staff with ending := .su},by decide⟩,⟨{staff with ending := .sambuddhi},by decide⟩⟩
  intro x
  simp [extend,group_iff,long_iff,and_assoc]


/-! ## Vedic variants and evidence-sensitive choices

A collection contains cited utterances, not decisions about operations.
The identity groups tokens of the same construction and use. The two
strings around the queried constituent are its surrounding material.
We work on analysed citations before further sound changes. Testing
the full frame matters because the same element can have different
behaviour in another word, verse or sense. A cited but structurally
impossible change does not pass. A corpus can be empty, or have
several readings for a single construction. -/
structure Evidence where
  construction : Nat
  left : Text
  right : Text
  citations : List (Nat × Text)
def attested (e : Evidence) (s : Text) :=
  e.citations.contains (e.construction,e.left ++ s ++ e.right)
def Attested (e : Evidence) (s : Text) :=
  ∃ r ∈ e.citations, r.1 = e.construction ∧ r.2 = e.left ++ (s ++ e.right)
private theorem attested_iff (e : Evidence) (s : Text) :
    attested e s ↔ Attested e s := by
  simp only [attested,Attested,List.contains_iff,List.append_assoc]
  constructor
  · intro h
    exact ⟨_,h,rfl,rfl⟩
  · rintro ⟨⟨id,t⟩,h,rfl,rfl⟩
    exact h

open StemChanges (Past PastDomain)
structure VersePast where
  vedic : Bool
  site : Past
  evidence : Evidence

def extension (x : VersePast) :=
  x.vedic && StemChanges.addPast 'A' x.site && attested x.evidence x.site.out.1

private def yoke : VersePast :=
  ⟨true,⟨.lang,.other,'y',w "unak",(w "Ayunak",some 0)⟩,
    ⟨1,[],[],[(1,w "Ayunak")]⟩⟩

-- coverage: 6.4.73 | exactVedicAt | Allow an attested high-accented āṭ in luṅ, laṅ or lṛṅ even at non-vowel onset in Vedic use.
-- reading: 6.4.73 | exactVedicAt | Kāśikā dṛśyate extends beyond the ordinary āṭ environment. This grant is before the māṅ rules. | Lakāra, present stem, register, analysed Vedic citations and proposed output and new accent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactVedicAt : RuleExact "6.4.73" extension
    (fun x => x.vedic ∧ StemChanges.AddPast 'A' x.site ∧ Attested x.evidence x.site.out.1) := by
  refine ⟨?_,⟨yoke,by decide⟩,⟨{yoke with vedic := false},by decide⟩⟩
  intro x
  have d : StemChanges.selectPast x.site ↔ PastDomain x.site := by
    cases h : x.site.tense <;> simp [StemChanges.selectPast,PastDomain,h]
  simp [extension,StemChanges.addPast,StemChanges.AddPast,d,Prod.ext_iff,attested_iff,and_assoc]

/-- The two additional outcomes reverse the normal distribution. The
standing prohibitive and ordinary non-prohibitive outcomes have their
own rules in 71, 72 and 74. For māṅ the long augment can occur even
before a consonant under 73. -/
def reversedPast (x : VersePast) :=
  x.vedic && StemChanges.selectPast x.site && attested x.evidence x.site.out.1 &&
    let s := x.site.first :: x.site.tail
    if x.site.link == .prohibitiveMang then
      let initial := if ac x.site.first then ['A'] else ['a','A']
      (initial.map fun v => (v :: s,some 0)).contains x.site.out
    else x.site.out == (s,none)
def ReversedPast (x : VersePast) :=
  x.vedic ∧ PastDomain x.site ∧ Attested x.evidence x.site.out.1 ∧
    ((x.site.link = .prohibitiveMang ∧
      ((x.site.first ∉ vowels ∧ x.site.out = ('a' :: x.site.first :: x.site.tail,some 0)) ∨
        x.site.out = ('A' :: x.site.first :: x.site.tail,some 0))) ∨
     (x.site.link = .other ∧ x.site.out = (x.site.first :: x.site.tail,none)))
private def injunctive : VersePast :=
  ⟨true,⟨.lung,.other,'j',w "aniz",(w "janiz",none)⟩,
    ⟨2,[],w "WA",[(2,w "janizWA")]⟩⟩

-- coverage: 6.4.75 | exactPastReversal | In Vedic luṅ, laṅ and lṛṅ admit cited omission of augment without māṅ and cited augmentation with māṅ.
-- reading: 6.4.75 | exactPastReversal | Kāśikā bahulam as usage-governed reversals of 71–74. Aṭ before a consonant, āṭ before vowels or as in 73. | Prohibitive relation, register, tense, stem, citations at this locus and proposed form and added accent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactPastReversal : RuleExact "6.4.75" reversedPast ReversedPast := by
  refine ⟨?_,⟨injunctive,by decide⟩,⟨yoke,by decide⟩⟩
  intro x
  have d : StemChanges.selectPast x.site ↔ PastDomain x.site := by
    cases h : x.site.tense <;> simp [StemChanges.selectPast,PastDomain,h]
  cases h : x.site.link <;> by_cases hv : x.site.first ∈ vowels <;>
    simp [reversedPast,ReversedPast,attested_iff,d,h,hv,ac,and_assoc]

/-- The grammatical dual identifies two occurrences of ire. The
second has re preceded by the iṭ which that consonantal onset
has occasioned. Reapplication gives re even there, as explained
by the Nyāsa
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.76.htm . -/
inductive PerfectEnding where
  | irec | itWithRe | other
  deriving DecidableEq
structure Ire where
  vedic : Bool
  source : PerfectEnding
  ending : Text
  evidence : Evidence
  out : Text
def re (x : Ire) :=
  x.vedic && x.source != .other && x.ending == w "ire" &&
    [x.ending,x.ending.tail].contains x.out && attested x.evidence x.out
private def seen : Ire :=
  ⟨true,.itWithRe,w "ire",⟨3,w "paridadfS",[],[(3,w "paridadfSre")]⟩,w "re"⟩

-- coverage: 6.4.76 | exactRe | In Vedic usage allow cited re or retention of ire for both the original perfect ending and ire reconstituted by iṭ.
-- reading: 6.4.76 | exactRe | Kāśikā and Nyāsa on the dual, bahulam resolved by the usage of the construction. | Register, ending history, visible ending, citation evidence and proposed ending. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactRe : RuleExact "6.4.76" re
    (fun x => x.vedic ∧ (x.source = .irec ∨ x.source = .itWithRe) ∧ x.ending = w "ire" ∧
      (x.out = w "ire" ∨ x.out = w "re") ∧ Attested x.evidence x.out) := by
  refine ⟨?_,⟨seen,by decide⟩,⟨{seen with source := .other},by decide⟩⟩
  intro x
  by_cases h : x.ending = w "ire" <;> cases hs : x.source <;>
    simp [re,h,hs,attested_iff,and_assoc,show (w "ire").tail = w "re" by decide]


/-! ## Pairs, augments and substitution in compounds -/
structure Parents where
  first : Text
  second : Text
  dvandva : Bool
  dual : Bool
  northern : Bool
  vedic : Bool
  out : Text

def changeLast (s : Text) (a : String) := s.dropLast ++ w a

def pair (reverse : Bool) (x : Parents) :=
  x.dvandva && x.dual &&
    if reverse then
      x.vedic && x.first == w "pitf" && x.second == w "mAtf" &&
        x.out == changeLast x.first "arA" ++ changeLast x.second "arA"
    else
      x.northern && x.first == w "mAtf" && x.second == w "pitf" &&
        x.out == changeLast x.first "ara" ++ changeLast x.second "arO"

private def northern : Parents :=
  ⟨w "mAtf",w "pitf",true,true,true,false,w "mAtarapitarO"⟩
private def versePair : Parents :=
  ⟨w "pitf",w "mAtf",true,true,false,true,w "pitarAmAtarA"⟩

-- coverage: 6.3.32 | exactNorthern | Form the northern mātara-pitarau in the parent dual.
-- reading: 6.3.32 | exactNorthern | Kāśikā araṅ for mātṛ according to northern teachers. This tests their special grant only. | Ordered parents, dvandva, number and school, proposed full dual form. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactNorthern : RuleExact "6.3.32" (pair false)
    (fun x => x.dvandva ∧ x.dual ∧ x.northern ∧ x.first = w "mAtf" ∧
      x.second = w "pitf" ∧ x.out = w "mAtarapitarO") := by
  refine ⟨?_,⟨northern,by decide⟩,⟨{northern with northern := false},by decide⟩⟩
  intro x
  by_cases h : x.first = w "mAtf" <;> by_cases k : x.second = w "pitf" <;>
    simp [pair,h,k,and_assoc,
      show changeLast (w "mAtf") "ara" ++ changeLast (w "pitf") "arO" = w "mAtarapitarO" by decide]

-- coverage: 6.3.33 | exactFather | Give the Vedic father-first parent dual pitarāmātarā.
-- reading: 6.3.33 | exactFather | Kāśikā with arāṅ in the first member and guṇa plus Vedic ā in the second. | Ordered entries, dvandva, dual and Vedic register, proposed joined form. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactFather : RuleExact "6.3.33" (pair true)
    (fun x => x.dvandva ∧ x.dual ∧ x.vedic ∧ x.first = w "pitf" ∧
      x.second = w "mAtf" ∧ x.out = w "pitarAmAtarA") := by
  refine ⟨?_,⟨versePair,by decide⟩,⟨{versePair with vedic := false},by decide⟩⟩
  intro x
  by_cases h : x.first = w "pitf" <;> by_cases k : x.second = w "mAtf" <;>
    simp [pair,h,k,and_assoc,
      show changeLast (w "pitf") "arA" ++ changeLast (w "mAtf") "arA" = w "pitarAmAtarA" by decide]

inductive Analogy where
  | plain | accSing
  deriving DecidableEq
structure Augment where
  start : Text
  final : Char
  suffixMarks : Text
  out : Text
  analogy : Analogy
def am (x : Augment) :=
  x.suffixMarks.contains 'K' && (w "iIuUfFxeEoO").contains x.final &&
    !(x.start.any ac) && (x.out,x.analogy) == (x.start ++ [x.final,'a','m'],Analogy.accSing)
private def cow : Augment := ⟨['g'],'o',['K'],w "goam",.accSing⟩

-- coverage: 6.3.68 | exactAm | Add am with the status of accusative singular am to a monosyllabic ic-final member before a khit derivative.
-- reading: 6.3.68 | exactAm | Kāśikā atideśa at the point of insertion, before guṇa, gliding or other operations, including possible neuter luk. | First member split at its final, markers of the following member's suffix and resulting sounds and treatment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactAm : RuleExact "6.3.68" am
    (fun x => 'K' ∈ x.suffixMarks ∧ x.final ∈ w "iIuUfFxeEoO" ∧
      (∀ c ∈ x.start, c ∉ vowels) ∧
      x.out = (x.start ++ [x.final]) ++ w "am" ∧ x.analogy = .accSing) := by
  refine ⟨?_,⟨cow,by decide⟩,⟨{cow with analogy := .plain},by decide⟩⟩
  intro x
  simp [am,ac,and_assoc,show w "am" = ['a','m'] by decide]

structure Negative where
  lexical : Bool
  nanj : Bool
  second : String
  out : String × String
def retained (x : Negative) :=
  x.lexical && x.nanj && Batch.B147.retainedWords.contains x.second &&
    x.out == ("na",x.second)
private def sky : Negative := ⟨true,true,"aka",("na","aka")⟩

-- coverage: 6.3.75 | exactNegative | Preserve nañ unchanged in the eleven fixed compounds, without adding n to the second member.
-- reading: 6.3.75 | exactNegative | Kāśikā lexical readings, including asatya and aka before coalescence. Internal formations such as puṃsaka are inputs. | Lexical versus compositional use, nañ analysis, second member and proposed pair. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactNegative : RuleExact "6.3.75" retained
    (fun x => x.lexical ∧ x.nanj ∧ (x.second = "BrAw" ∨ x.second = "pAt" ∨
      x.second = "vedas" ∨ x.second = "asatya" ∨ x.second = "muci" ∨ x.second = "kula" ∨
      x.second = "Ka" ∨ x.second = "puMsaka" ∨ x.second = "kzatra" ∨ x.second = "kra" ∨
      x.second = "aka") ∧ x.out.1 = "na" ∧ x.out.2 = x.second) := by
  refine ⟨?_,⟨sky,by decide⟩,⟨{sky with out := ("a","naka")},by decide⟩⟩
  intro x
  simp [retained,Batch.B147.retainedWords,Prod.ext_iff,and_assoc]

structure Subtract where
  initial : Text
  nextNanj : Bool
  rest : Text
  out : Text × Text
def oneLess (x : Subtract) :=
  x.initial == w "eka" && x.nextNanj &&
    x.out == (changeLast x.initial "Ad",w "na" ++ x.rest)
private def nineteen : Subtract :=
  ⟨w "eka",true,w "viMSati",(w "ekAd",w "naviMSati")⟩

-- coverage: 6.3.76 | exactOneLess | Retain nañ after initial eka and attach āduk to the end of eka.
-- reading: 6.3.76 | exactOneLess | Kāśikā compound with nañ heading the embedded member, showing the vowel join and left attachment before optional nasal assimilation. | First member, following nañ analysis and remainder of the embedded compound, proposed pair. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactOneLess : RuleExact "6.3.76" oneLess
    (fun x => x.initial = w "eka" ∧ x.nextNanj ∧ x.out.1 = w "ekAd" ∧
      x.out.2 = 'n' :: 'a' :: x.rest) := by
  refine ⟨?_,⟨nineteen,by decide⟩,⟨{nineteen with nextNanj := false},by decide⟩⟩
  intro x
  by_cases h : x.initial = w "eka" <;>
    simp [oneLess,h,Prod.ext_iff,and_assoc,show changeLast (w "eka") "Ad" = w "ekAd" by decide,
      show w "na" = ['n','a'] by decide]

structure Warm where
  tatpurusa : Bool
  first : Text
  next : Text
  out : Text
def warm (x : Warm) :=
  x.tatpurusa && x.first == w "ku" && x.next == w "uzRa" &&
    [w "kava",w "kA",w "kat"].contains x.out
private def mild : Warm := ⟨true,w "ku",w "uzRa",w "kava"⟩

-- coverage: 6.3.107 | exactWarm | Before uṣṇa in a tatpuruṣa permit kava and kā for ku alongside the default kat.
-- reading: 6.3.107 | exactWarm | Kāśikā triple reading before coalescence and voicing. | Compound type and both lexical members, proposed first-member form. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactWarm : RuleExact "6.3.107" warm
    (fun x => x.tatpurusa ∧ x.first = w "ku" ∧ x.next = w "uzRa" ∧
      (x.out = w "kava" ∨ x.out = w "kA" ∨ x.out = w "kat")) := by
  refine ⟨?_,⟨mild,by decide⟩,⟨{mild with out := w "ku"},by decide⟩⟩
  intro x
  simp [warm,and_assoc]


/-! ## Usage-sensitive compounds -/
structure Locative where
  tatpurusa : Bool
  krtFinal : Bool
  caseNo : Nat
  sup : Text
  out : Text
  evidence : Evidence
def locative (x : Locative) :=
  x.tatpurusa && x.krtFinal && x.caseNo == 7 &&
    [x.sup,[]].contains x.out && attested x.evidence x.out
private def whisper : Locative :=
  ⟨true,true,7,['e'],['e'],⟨1,w "karR",w "japa",[(1,w "karRejapa")]⟩⟩

-- coverage: 6.3.14 | exactLocative | Govern retention of a locative before a kṛt member in a tatpuruṣa by received use.
-- reading: 6.3.14 | exactLocative | Kāśikā direct formulation of bahulam with both attested aluk and luk. Wider supplementary extensions in Nyāsa are separate. | Compound and suffix analysis, case, resolved locative segment and evidence for that join. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactLocative : RuleExact "6.3.14" locative
    (fun x => x.tatpurusa ∧ x.krtFinal ∧ x.caseNo = 7 ∧
      (x.out = x.sup ∨ x.out = []) ∧ Attested x.evidence x.out) := by
  refine ⟨?_,⟨whisper,by decide⟩,⟨{whisper with out := []},by decide⟩⟩
  intro x
  simp [locative,attested_iff,and_assoc]

inductive Feminine where
  | ngi | ap | other
  deriving DecidableEq
inductive Follows where
  | member | tva | other
  deriving DecidableEq
structure Female where
  origin : Feminine
  vowel : Char
  follows : Follows
  name : Bool
  vedic : Bool
  evidence : Evidence
  out : Char
def short (x : Female) :=
  [(Feminine.ngi,'I'),(.ap,'A')].contains (x.origin,x.vowel) &&
    (x.out == x.vowel || x.out == (if x.vowel == 'I' then 'i' else 'a')) &&
    attested x.evidence [x.out]
def Short (x : Female) :=
  ((x.origin = .ngi ∧ x.vowel = 'I' ∧ (x.out = 'I' ∨ x.out = 'i')) ∨
   (x.origin = .ap ∧ x.vowel = 'A' ∧ (x.out = 'A' ∨ x.out = 'a'))) ∧
    Attested x.evidence [x.out]
private theorem short_iff (x : Female) : short x ↔ Short x := by
  cases h : x.origin <;> by_cases i : x.vowel = 'I' <;> by_cases a : x.vowel = 'A' <;>
    simp_all [short,Short,attested_iff]
private def revati : Female :=
  ⟨.ngi,'I',.member,true,false,⟨1,w "revat",w "putra",[(1,w "revatiputra")]⟩,'i'⟩
private def goat : Female :=
  ⟨.ap,'A',.tva,false,true,⟨2,w "aj",w "tva",[(2,w "ajatva"),(2,w "ajAtva")]⟩,'a'⟩

-- coverage: 6.3.63 | exactFeminine | Resolve shortening or retention of ṅī and āp before a further member in names or chandas.
-- reading: 6.3.63 | exactFeminine | Kāśikā bahulam by attested usage in either domain, testing both quantities. | Feminine suffix, vowel, name status and register, following member and analysed citations. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactFeminine : RuleExact "6.3.63"
    (fun x : Female => x.follows == .member && (x.name || x.vedic) && short x)
    (fun x => x.follows = .member ∧ (x.name ∨ x.vedic) ∧ Short x) := by
  refine ⟨?_,⟨revati,by decide⟩,⟨goat,by decide⟩⟩
  intro x
  simp [short_iff,and_assoc]

-- coverage: 6.3.64 | exactTva | Extend attested shortening and retention of ṅī and āp to Vedic tva.
-- reading: 6.3.64 | exactTva | Kāśikā limits the inherited domain to chandas since the name interpretation does not arise before tva. | Feminine suffix and vowel, tva analysis, register and citations. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactTva : RuleExact "6.3.64"
    (fun x : Female => x.follows == .tva && x.vedic && short x)
    (fun x => x.follows = .tva ∧ x.vedic ∧ Short x) := by
  refine ⟨?_,⟨goat,by decide⟩,⟨{goat with vedic := false},by decide⟩⟩
  intro x
  simp [short_iff,and_assoc]

structure Carry where
  connected : Bool
  stem : Site
  next : Text
  piluClass : Bool
def carry (x : Carry) :=
  x.connected && x.stem.right.isEmpty && x.next == w "vaha" &&
    ik.contains x.stem.target && x.stem.old != w "pIlu" && !x.piluClass && longRun x.stem
private def sage : Carry := ⟨true,⟨w "fz",'i',[],w "fzI"⟩,w "vaha",false⟩

-- coverage: 6.3.121 | exactCarry | Lengthen final ik before vaha in saṃhitā, excluding pīlu and its class.
-- reading: 6.3.121 | exactCarry | Kāśikā including the supplementary pīlvādi exclusion. | First member at proposed target, external pīlvādi membership, following member and contact. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactCarry : RuleExact "6.3.121" carry
    (fun x => x.connected ∧ x.stem.right = [] ∧ x.next = w "vaha" ∧
      x.stem.target ∈ ik ∧ x.stem.old ≠ w "pIlu" ∧ x.piluClass = false ∧ Lengthened x.stem) := by
  refine ⟨?_,⟨sage,by decide⟩,⟨{sage with connected := false},by decide⟩⟩
  intro x
  simp [carry,long_iff,and_assoc]


end Panini.Certified.NominalBases

