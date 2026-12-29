import Panini.RuleExact
import Panini.GradeNames
import Panini.Pragrhya

/-!
# The opening definitions

The query for a grade is a single segment of any duration, not a
segment selected as the output of grade substitution. The counter is
in mātrās. Zero and all values above two yield neither grade. Pitch,
nasalization and origin do not affect the designation. The citations
of the right-hand groups are interpreted with t governing what follows.
The specification lists the denotata independently of the decoding
algorithm. The declaration concerns the grade *names* and does not
select a replacement in a derivation.
-/
namespace Panini.Certified.Opening
open Batch
open Initial

structure Phone where
  base : Sound
  time : Nat
  accent : B200.Accent
  nasal : Bool
  derived : Bool

def grade (g : B001.Grade) (x : Phone) : Bool :=
  match x.time with
  | 1 => GradeNames.applies false true true g (.voice ⟨x.base,.short,x.accent,x.nasal⟩)
  | 2 => GradeNames.applies false true true g (.voice ⟨x.base,.long,x.accent,x.nasal⟩)
  | _ => false

def vr (x : Phone) := x.time = 2 ∧ (x.base = .a ∨ x.base = .ai ∨ x.base = .au)
def gu (x : Phone) :=
  (x.base = .a ∧ x.time = 1) ∨ (x.time = 2 ∧ (x.base = .e ∨ x.base = .o))

private theorem classifier (x : Phone) :
    (grade .vrddhi x = true ↔ vr x) ∧ (grade .guna x = true ↔ gu x) := by
  obtain ⟨src,t,a,n,d⟩ := x
  match t with
  | 0 => simp [grade,vr,gu]
  | 1 | 2 =>
    have eq (rootSound : Sound) (q : B200.Quantity) (g : B001.Grade) :
        GradeNames.applies false true true g (.voice ⟨rootSound,q,a,n⟩) =
        GradeNames.applies false true true g (.voice ⟨rootSound,q,.udatta,false⟩) := by
      cases g <;> rfl
    simp only [grade,eq,vr,gu]
    cases src <;> decide +kernel
  | k+3 => simp [grade,vr,gu]

-- coverage: 1.1.1 | exactVr | The designation vṛddhi holds precisely for two-mātrā ā, ai and au, including original and derived sounds.
-- reading: 1.1.1 | exactVr | Kāśikā on ād-aiC, taking each sound separately and enforcing two mātrās even on aiC. | A sound base, duration in mātrās, pitch, nasality and origin. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.1.htm
-- connects: Panini.GradeNames | Panini.Derivation.Homogeneity | exactVr | Extend the duration-restricted grade test to arbitrary natural durations.
theorem exactVr : RuleExact "1.1.1" (grade .vrddhi) vr :=
  ⟨fun x => (classifier x).1, ⟨⟨.ai,2,.anudatta,true,false⟩,by decide⟩,
   ⟨⟨.ai,4,.udatta,false,true⟩,by decide⟩⟩

-- coverage: 1.1.2 | exactGu | The guṇa name accepts short a and two-mātrā e and o regardless of derivational origin, pitch or nasality.
-- reading: 1.1.2 | exactGu | Kāśikā on ad-eṄ with t fixing the length of both a and each member of eṄ. | A sound base, duration in mātrās, pitch, nasality and origin. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.2.htm
theorem exactGu : RuleExact "1.1.2" (grade .guna) gu :=
  ⟨fun x => (classifier x).2, ⟨⟨.a,1,.udatta,false,true⟩,by decide⟩,
   ⟨⟨.a,2,.udatta,false,false⟩,by decide⟩⟩


/-- The query is the proposed uninterrupted group itself. A
one-member list, an empty list and any list with a vowel fail. -/
def conjoined (xs : List Sound) :=
  ∃ x second zs, xs = x :: second :: zs ∧ ∀ unit ∈ decode .a 4, unit ∉ xs

-- coverage: 1.1.7 | exactCluster | At least two uninterrupted consonants receive the collective label on any proposed group.
-- reading: 1.1.7 | exactCluster | Kāśikā on a collective of two or more hal sounds without intervening vowels. | Any proposed segment inside a continuous utterance, mapped to the sound representatives. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.7.htm
theorem exactCluster : RuleExact "1.1.7" cluster conjoined := by
  refine ⟨?_,⟨[.g,.n],by decide⟩,⟨[.g,.a,.n],by decide⟩⟩
  intro xs
  constructor
  · intro h
    have len := (cluster_iff xs).mp h |>.1
    match xs with
    | [] | [_] => simp at len
    | fst :: snd :: rest => exact ⟨fst,snd,rest,rfl,fun _ mv => no_vowel_in_cluster h mv⟩
  · rintro ⟨x,second,zs,rfl,exclude⟩
    apply (cluster_iff _).mpr
    refine ⟨by simp,fun unit hv => ?_⟩
    have yes := (consonant_iff unit).mpr (fun mem => exclude _ mem hv)
    simpa [consonant] using yes

-- coverage: 1.1.8 | exactNasal | The pronunciation uses mouth and nose together exactly in the nasalized class. Oral alone and nose alone fail.
-- reading: 1.1.8 | exactNasal | Kāśikā on joint oral and nasal production, distinguishing nose-only anusvāra. | The channels of a pronounced sound are supplied, not inferred from orthography. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.8.htm
theorem exactNasal : RuleExact "1.1.8" anunasika (fun ch => ch = .both) :=
  ⟨anunasika_iff,⟨.both,rfl⟩,⟨.noseOnly,rfl⟩⟩

/-- Reference classes of oral bases in table order. Pitch and nasal
variants do not split these classes. For vocalic liquids the optional
supplement can be included or left out. -/
def members (joint : Bool) : Sound → List Sound
  | .k | .kh | .g | .gh | .«ṅ» => [.«ṅ», .gh, .g, .kh, .k]
  | .c | .ch | .j | .jh | .«ñ» => [.«ñ», .jh, .j, .ch, .c]
  | .«ṭ» | .«ṭh» | .«ḍ» | .«ḍh» | .«ṇ» => [.«ṇ», .«ḍh», .«ḍ», .«ṭh», .«ṭ»]
  | .t | .th | .d | .dh | .n => [.n, .dh, .d, .th, .t]
  | .p | .ph | .b | .bh | .m => [.m, .bh, .b, .ph, .p]
  | .«ṛ» => if joint then [.«ṛ»,.«ḷ»] else [.«ṛ»]
  | .«ḷ» => if joint then [.«ṛ»,.«ḷ»] else [.«ḷ»]
  | x => [x]

abbrev Pair := Bool × Sound × Sound

def comparable : Pair → Bool
  | (true,x,second) => savarnaWithVarttika x second
  | (false,x,second) => savarna x second

private theorem computed (joint : Bool) (x : Sound) :
    sounds.dropLast.filter (fun second => comparable (joint,x,second)) = members joint x := by
  cases joint <;> cases x <;> decide +kernel

-- coverage: 1.1.9 | exactKin | With 1.1.10 applied, comparing place and internal effort gives exactly the listed classes for every pair, either with or without the liquid supplement.
-- reading: 1.1.9 | exactKin | Kāśikā, comparing oral place and effort at the grammatical stage, with the following mixed exclusion. The ṛ–ḷ supplement is separately switchable. | Two sound representatives after abstracting pitch, duration, nasality and external effort. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.9.htm
theorem exactKin : RuleExact "1.1.9" comparable (fun q => q.2.2 ∈ members q.1 q.2.1) := by
  refine ⟨?_,⟨(false,.k,.«ṅ»),by decide⟩,⟨(true,.k,.t),by decide⟩⟩
  rintro ⟨jointFlag,x,second⟩
  change comparable (jointFlag,x,second) = true ↔ second ∈ members jointFlag x
  rw [←computed, List.mem_filter]
  simp [mem_sounds_dropLast]

def excluded (pair : Sound × Sound) :=
  consonant pair.1 != consonant pair.2

def mixed (pair : Sound × Sound) :=
  (pair.1 ∈ decode .a 4 ∧ pair.2 ∈ decode .h 14) ∨
  (pair.2 ∈ decode .a 4 ∧ pair.1 ∈ decode .h 14)

-- coverage: 1.1.10 | exactMixed | The exclusion of unlike vowel and consonant types applies in both directions regardless of apparent oral agreement.
-- reading: 1.1.10 | exactMixed | Kāśikā on prohibiting mutual savarṇa designation for vowel and consonant. The resulting relation is computed in exactKin. | Any ordered pair of grammatical sounds. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.10.htm
theorem exactMixed : RuleExact "1.1.10" excluded mixed := by
  refine ⟨?_,⟨(.i,.«ś»),by decide⟩,⟨(.k,.t),by decide⟩⟩
  rintro ⟨x,z⟩
  have h (unit : Sound) : unit ∈ decode .a 4 ↔ consonant unit = false := by
    cases unit <;> decide
  have k (unit : Sound) : unit ∈ decode .h 14 ↔ consonant unit = true := by simp [consonant]
  simp only [excluded,mixed,h,k]
  cases consonant x <;> cases consonant z <;> decide


/-! ## 1.1.11–19

Analyze the contribution of an individual rule to the pragṛhya
decision. The analysis identifies the actual ending, not merely
the grammatical number of a sentence. The spoken form is an arbitrary
nonempty segment sequence after marker removal. Base and quantity
use the conventional ordinary vowel inventory of Pragrhya. Pitch does
not distinguish the triggers. The two uñ rules share a context but
license different contributions. The unmarked branch leaves later
sandhi open.
-/

open Pragrhya (Form Rule Outcome Following Ground triggers outcomes)

structure Request where
  w : Form
  context : Following
  result : Outcome

def offered : Rule → List Outcome
  | .vocativeO | .un => [.plain,.marked]
  | .nasal => [.nasalU]
  | _ => [.marked]

def licensed (r : Rule) (q : Request) :=
  decide (r ∈ triggers q.w q.context) && decide (q.result ∈ offered r)

def meaning (r : Rule) (q : Request) :=
  Ground q.w q.context r ∧
    match r with
    | .vocativeO | .un => q.result = .plain ∨ q.result = .marked
    | .nasal => q.result = .nasalU
    | _ => q.result = .marked

theorem effect (r : Rule) (q : Request) :
    licensed r q = true ↔ meaning r q := by
  simp only [licensed,Bool.and_eq_true,decide_eq_true_eq,
    Pragrhya.mem_triggers_iff,meaning]
  cases r <;> simp [offered]

/-- The union of all local contributions, with an ordinary fallback
only in the absence of triggers, is the separately implemented parser. -/
theorem combine (q : Request) :
    q.result ∈ outcomes q.w q.context ↔
      (q.result = .plain ∧ triggers q.w q.context = []) ∨
      ∃ r, licensed r q = true := by
  rw [Pragrhya.mem_outcomes_iff]
  obtain ⟨w,c,o⟩ := q
  simp only [effect,meaning,Pragrhya.triggers_empty_iff]
  cases o with
  | plain =>
    simp only [Pragrhya.Licensed,true_and]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro (h|h)
      · exact ⟨.vocativeO,h,Or.inl trivial⟩
      · exact ⟨.un,h,Or.inl trivial⟩
    · rintro ⟨r,h,e⟩
      cases r <;> simp at e
      · exact Or.inl h
      · exact Or.inr h
  | marked =>
    simp only [Pragrhya.Licensed,reduceCtorEq,false_and,false_or]
    constructor
    · rintro ⟨r,h⟩
      cases r
      · exact ⟨.dual,h,trivial⟩
      · exact ⟨.adas,h,trivial⟩
      · exact ⟨.she,h,trivial⟩
      · exact ⟨.single,h,trivial⟩
      · exact ⟨.particleO,h,trivial⟩
      · exact ⟨.vocativeO,h,trivial⟩
      · exact ⟨.un,h,trivial⟩
      · exact ⟨.un,h,trivial⟩
      · exact ⟨.locative,h,trivial⟩
    · exact fun ⟨_,h,_⟩ => ⟨_,h⟩
  | nasalU =>
    simp only [Pragrhya.Licensed,reduceCtorEq,false_and,false_or]
    constructor
    · exact fun h => ⟨.nasal,h,trivial⟩
    · rintro ⟨r,h,e⟩
      cases r <;> simp at e
      exact h

theorem nasal_result (w : Form) (c : Following) :
    licensed .nasal ⟨w,c,.nasalU⟩ = true ↔
    ⟨[],.longU,true,true⟩ ∈ Pragrhya.readings w c := by
  rw [Pragrhya.nasalU_iff,effect]
  simp [meaning,Ground]

private theorem makeRule (id : String) (r : Rule) (w : Form) (c : Following) (o : Outcome)
    (h : licensed r ⟨w,c,o⟩ = true)
    (h' : licensed r ⟨.ang,.other,.marked⟩ = false) :
    RuleExact id (licensed r) (meaning r) :=
  ⟨effect r,⟨_,h⟩,⟨_,h'⟩⟩

/-!
### The maṇīva disagreement

The Kāśikā adds a bar on marking in maṇīva and similar cases. In a
different analysis, the Tattvabodhinī on this page reports that Kaiyaṭa
and others reject the added prohibition. On the latter reading, va can
mean iva. The text *maṇīva* therefore need not arise from coalescence
of two vowels. The input here includes the following word with all its
segments, independently of the answer. We certify the latter reading,
and separately compute the disagreement on the four examples expressly
listed by the Kāśikā. No claim is made to enumerate every possible case
of the latter's open-ended ādi. See the final paragraph at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.11.htm .
-/



structure DualQuery where
  first : Form
  nextWord : List Pragrhya.Phone
  result : Outcome

def regularDual (q : DualQuery) :=
  licensed .dual ⟨q.first,.other,q.result⟩

def regularDualSpec (q : DualQuery) : Prop :=
  (q.first.analysis.ending = .nominalDual ∨ q.first.analysis.ending = .verbalDual) ∧
  (q.first.last = .longI ∨ q.first.last = .longU ∨ q.first.last = .listed .e) ∧
  q.result = .marked

def iva : List Pragrhya.Phone := [.listed .i,.listed .v,.listed .a]
def va : List Pragrhya.Phone := [.listed .v,.listed .a]
def mani : List Pragrhya.Phone := [.listed .m,.listed .a,.listed .«ṇ»]
def dampati : List Pragrhya.Phone :=
  [.listed .d,.listed .a,.listed .m,.listed .p,.listed .a,.listed .t]
def jampati : List Pragrhya.Phone :=
  [.listed .j,.listed .a,.listed .m,.listed .p,.listed .a,.listed .t]
def rodasi : List Pragrhya.Phone :=
  [.listed .r,.listed .o,.listed .d,.listed .a,.listed .s]
def four := [mani,dampati,jampati,rodasi]

def illustratedBan (q : DualQuery) :=
  regularDual q && !(q.nextWord == iva && q.first.last == .longI &&
    four.contains q.first.initial)

def pair (stem following : List Pragrhya.Phone) : DualQuery :=
  ⟨.word stem .longI {ending := .nominalDual}, following,.marked⟩

theorem disputed_pairs (stem : List Pragrhya.Phone) (h : stem ∈ four) :
    regularDual (pair stem iva) = true ∧ illustratedBan (pair stem iva) = false ∧
    regularDual (pair stem va) = true ∧ illustratedBan (pair stem va) = true := by
  have marked (next : List Pragrhya.Phone) : regularDual (pair stem next) = true := by
    rw [regularDual,effect]
    simp [meaning, Ground, pair, Form.analysis, Form.last]
  have different : (va == iva) = false := by decide
  refine ⟨marked _, ?_, marked _, ?_⟩
  · simp [illustratedBan, marked, pair, Form.last, Form.initial,h]
  · rw [illustratedBan, marked]
    simp [different,pair]

theorem preserved_mani : (pair mani va).first.sounds ++ va =
    [.listed .m,.listed .a,.listed .«ṇ»,.longI,.listed .v,.listed .a] := rfl

-- coverage: 1.1.11 | exactDual | Nominal or verbal dual endings in ī, ū or e are pragṛhya. Compare the maṇīva readings in disputed_pairs.
-- reading: 1.1.11 | exactDual | Kaiyaṭa as reported by the Tattvabodhinī rejects the extra prohibition on maṇīva. A following va can mean iva. The Kāśikā with the additional prohibition is a distinct reading. | Ordinary segments, analyzed ending of the first word, arbitrary following word and proposed designation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.11.htm
theorem exactDual : RuleExact "1.1.11" regularDual regularDualSpec := by
  constructor
  · intro q
    rw [regularDual, effect]
    simp [meaning,Ground,regularDualSpec,and_assoc]
  · exact ⟨pair mani va, by decide⟩
  · exact ⟨⟨.word mani .longI {}, va, .marked⟩, by decide⟩

-- coverage: 1.1.12 | exactAdas | In forms of adas, final ī, ū or e immediately after m is pragṛhya.
-- reading: 1.1.12 | exactAdas | Kāśikā. Retain inherited e in the test, even though the gloss gives no attested example. | Ordinary segment sequence, particle identity, ending analysis, locative sense and following context. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.12.htm
theorem exactAdas : RuleExact "1.1.12" (licensed .adas) (meaning .adas) :=
  makeRule _ _ (.word [.listed .m] .longU {adas := true}) .other .marked (by decide) (by decide)

-- coverage: 1.1.13 | exactShe | The ending śe is pragṛhya.
-- reading: 1.1.13 | exactShe | Kāśikā. The audible e must belong to the Vedic substitute śe. | Ordinary segment sequence, particle identity, ending analysis, locative sense and following context. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.13.htm
theorem exactShe : RuleExact "1.1.13" (licensed .she) (meaning .she) :=
  makeRule _ _ (.word [] (.listed .e) {ending := .she}) .other .marked (by decide) (by decide)

-- coverage: 1.1.14 | exactSingle | A particle consisting of a single vowel, except āṅ, is pragṛhya.
-- reading: 1.1.14 | exactSingle | Kāśikā. Count all the segments in the particle. Distinguish āṅ from unmarked ā. | Ordinary segment sequence, particle identity, ending analysis, locative sense and following context. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.14.htm
theorem exactSingle : RuleExact "1.1.14" (licensed .single) (meaning .single) :=
  makeRule _ _ (.particle [] (.listed .i)) .other .marked (by decide) (by decide)

-- coverage: 1.1.15 | exactParticleO | A particle ending in o is pragṛhya.
-- reading: 1.1.15 | exactParticleO | Kāśikā. Test final o without any restriction on how many segments precede it. | Ordinary segment sequence, particle identity, ending analysis, locative sense and following context. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.15.htm
theorem exactParticleO : RuleExact "1.1.15" (licensed .particleO) (meaning .particleO) :=
  makeRule _ _ (.particle [.listed .h] (.listed .o)) .other .marked (by decide) (by decide)

-- coverage: 1.1.16 | exactVocativeO | Vocative o before non-Vedic iti admits both marking and ordinary treatment.
-- reading: 1.1.16 | exactVocativeO | Kāśikā. Śākalya allows optional pragṛhya for o conditioned by sambuddhi in this context. | Ordinary segment sequence, particle identity, ending analysis, locative sense and following context. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.16.htm
theorem exactVocativeO : RuleExact "1.1.16" (licensed .vocativeO) (meaning .vocativeO) :=
  makeRule _ _ (.word [] (.listed .o) {ending := .sambuddhi}) .nonVedicIti .plain (by decide) (by decide)

-- coverage: 1.1.17 | exactUn | Before non-Vedic iti, uñ admits both marked and ordinary treatment.
-- reading: 1.1.17 | exactUn | Kāśikā. Continue the context and optionality from 1.1.16 for uñ. The nasal reading is a separate additional license. | Ordinary segment sequence, particle identity, ending analysis, locative sense and following context. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.17.htm
theorem exactUn : RuleExact "1.1.17" (licensed .un) (meaning .un) :=
  makeRule _ _ .un .nonVedicIti .marked (by decide) (by decide)

-- coverage: 1.1.18 | exactNasalU | The additional option for uñ before non-Vedic iti yields nasal long ū, marked pragṛhya.
-- reading: 1.1.18 | exactNasalU | Kāśikā. Read 1.1.18 together with the preceding gloss. Lengthening and nasalization belong to the same output. | Ordinary segment sequence, particle identity, ending analysis, locative sense and following context. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.17.htm
theorem exactNasalU : RuleExact "1.1.18" (licensed .nasal) (meaning .nasal) :=
  makeRule _ _ .un .nonVedicIti .nasalU (by decide) (by decide)

-- coverage: 1.1.19 | exactLocative | Final ī or ū expressing locative sense is pragṛhya.
-- reading: 1.1.19 | exactLocative | Kāśikā. Use the locative function even when no ordinary locative ending is overt. | Ordinary segment sequence, particle identity, ending analysis, locative sense and following context. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.19.htm
theorem exactLocative : RuleExact "1.1.19" (licensed .locative) (meaning .locative) :=
  makeRule _ _ (.word [] .longI {locativeSense := true}) .other .marked (by decide) (by decide)

end Panini.Certified.Opening
