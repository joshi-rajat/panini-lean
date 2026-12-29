import Panini.RuleExact
import Panini.Batch.B126

/-!
# Final consonants, the desiderative and the reduplicative syllable

We follow the Kāśikā on 7.4, with the Nyāsa where specified below.
Numbers and lexical distinctions are those of the individual sūtras,
even when two are printed together in other editions.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/

Each query concerns one rule at the stage where it operates. A result
describes what that rule contributes, before separate operations such
as accent assignment, palatalization in a different domain, devoicing,
vowel junctions or the later realization of an augment. Local exceptions
and the general proposals they override are separate judgements. Empty
menus are silence, distinct from a prohibition or a permitted unchanged
alternative. Lexical identifiers name dictionary entries, not the
spelling of a surface form.

Phones use the ordinary morphological inventory of B126. Accent and
nasality of vowels are immaterial here. They are carried by the analysis
outside the projection tested below. We use effective stems and suffixes,
after marker removal and any relevant earlier changes. In particular
a preceding iṭ changes the onset of a suffix. The suffix whose presence
induces reduplication is distinguished from the sounds next to the copy.
-/
namespace Panini.Certified.RepeatedBase

open Batch.B126 (Phone Form)

private def begins (xs : Form) (ps : Form) := xs.head?.any ps.contains

private theorem begins_iff (xs ps : Form) :
    begins xs ps = true ↔ ∃ x ∈ ps, ∃ tail, xs = x :: tail := by
  cases xs <;> simp [begins,List.contains_iff_mem]

private theorem starts (xs : Form) (p : Phone) :
    begins xs [p] = true ↔ ∃ tail, xs = p :: tail := by
  simp [begins_iff]

/-! ## 7.4.49–53

These are queries at the end of an aṅga, with the left identity giving
the source of the final element. In particular tās is the future formative
tāsi and as is the root 'be', even when its a is gone. The right side is
the complete following suffix, with an explicit outside case.
See also Nyāsa on 51 for the absence of ordinary as examples and on
52 for the e of the first person singular middle.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.52.htm
-/

inductive Origin where
  | tasi | asBhu | didhi | vevi | other
  deriving DecidableEq

inductive Right where
  | ardhadhatuka | otherSuffix | outside
  deriving DecidableEq

structure Junction where
  stem : Form
  origin : Origin := .other
  right : Form
  category : Right := .otherSuffix
  out : Form

/-- The tested string covers the whole aṅga and its suffix. -/
def atEnd (q : Junction) (fromPhone : Phone) (toPhones : Form) : Bool :=
  q.category != .outside && q.stem.getLast? == some fromPhone &&
    q.out == q.stem.dropLast ++ toPhones ++ q.right

def Replaces (q : Junction) (p : Phone) (ys : Form) : Prop :=
  (q.category = .ardhadhatuka ∨ q.category = .otherSuffix) ∧
    ∃ xs, q.stem = xs ++ [p] ∧ q.out = xs ++ (ys ++ q.right)

theorem atEnd_iff (q : Junction) (p : Phone) (ys : Form) :
    atEnd q p ys = true ↔ Replaces q p ys := by
  have h : q.category ≠ .outside ↔
      q.category = .ardhadhatuka ∨ q.category = .otherSuffix := by
    cases q.category <;> decide
  simp only [atEnd, Replaces, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    h, List.getLast?_eq_some_iff, and_assoc]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨xs,hs⟩,ho⟩
    exact ⟨xs,hs,by simpa [hs,List.dropLast_append_of_ne_nil,List.append_assoc] using ho⟩
  · rintro ⟨xs,hs,ho⟩
    exact ⟨⟨xs,hs⟩,by simp [hs,ho,List.dropLast_append_of_ne_nil]⟩

def dental (q : Junction) :=
  q.category == .ardhadhatuka && begins q.right [.p .s] && atEnd q (.p .s) [.p .t]

def DentalSpec (q : Junction) :=
  q.category = .ardhadhatuka ∧ (∃ t, q.right = .p .s :: t) ∧ Replaces q (.p .s) [.p .t]

private def vas : Junction :=
  {stem := [.p .v,.p .a,.p .s], right := [.p .s,.p .y,.p .a],
   category := .ardhadhatuka, out := [.p .v,.p .a,.p .t,.p .s,.p .y,.p .a]}

-- coverage: 7.4.49 | exactDental | Substitute t for final s of the aṅga before an s-initial ārdhadhātuka.
-- reading: 7.4.49 | exactDental | Kāśikā carries t and checks both s sounds and the following suffix class | Current stem, suffix sounds, class and proposed junction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactDental : RuleExact "7.4.49" dental DentalSpec := by
  refine ⟨?_,⟨vas,by decide⟩,⟨{vas with category := .otherSuffix},by decide⟩⟩
  intro q
  simp [dental,DentalSpec,starts,atEnd_iff,and_assoc]

private def futureOrBe (q : Junction) := [Origin.tasi,.asBhu].contains q.origin

def FutureOrBe (q : Junction) := q.origin = .tasi ∨ q.origin = .asBhu

private theorem future_iff (q : Junction) : futureOrBe q = true ↔ FutureOrBe q := by
  simp [futureOrBe,FutureOrBe]

def omitS (onset : Sound) (q : Junction) :=
  futureOrBe q && begins q.right [.p onset] && atEnd q (.p .s) []

def OmitSpec (onset : Sound) (q : Junction) :=
  FutureOrBe q ∧ (∃ t, q.right = .p onset :: t) ∧ Replaces q (.p .s) []

private theorem omit_iff (x : Sound) (q : Junction) :
    omitS x q = true ↔ OmitSpec x q := by
  simp [omitS,OmitSpec,starts,atEnd_iff,future_iff,and_assoc]

private def asi : Junction :=
  {stem := [.p .a,.p .s], origin := .asBhu, right := [.p .s,.p .i],
   out := [.p .a,.p .s,.p .i]}

-- coverage: 7.4.50 | exactOmitS | Delete the s of tāsi or as before an s-initial suffix.
-- reading: 7.4.50 | exactOmitS | Kāśikā carries the s onset but drops the ārdhadhātuka restriction of 49 | Identity of final element, stem, current suffix and proposed junction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactOmitS : RuleExact "7.4.50" (omitS .s) (OmitSpec .s) :=
  ⟨omit_iff .s, ⟨asi,by decide⟩, ⟨{asi with origin := .other},by decide⟩⟩

private def kartarau : Junction :=
  {stem := [.p .k,.p .a,.p .r,.p .t,.aa,.p .s], origin := .tasi, right := [.p .r,.p .au],
   out := [.p .k,.p .a,.p .r,.p .t,.aa,.p .r,.p .au]}

-- coverage: 7.4.51 | exactOmitR | Extend the same deletion to an r-initial suffix.
-- reading: 7.4.51 | exactOmitR | Kāśikā carries both tāsi and as, though Nyāsa notes the r examples ordinarily involve tāsi | Identity of final element, current stem and suffix, proposed junction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactOmitR : RuleExact "7.4.51" (omitS .r) (OmitSpec .r) :=
  ⟨omit_iff .r, ⟨kartarau,by decide⟩, ⟨asi,by decide⟩⟩

def aspirate (q : Junction) :=
  futureOrBe q && q.right == [.p .e] && atEnd q (.p .s) [.p .h]

def AspirateSpec (q : Junction) :=
  FutureOrBe q ∧ q.right = [.p .e] ∧ Replaces q (.p .s) [.p .h]

-- coverage: 7.4.52 | exactH | Substitute h for the s of tāsi or as before e.
-- reading: 7.4.52 | exactH | Kāśikā and Nyāsa read the actual e ending and replace deletion by h | Stem and final element identity, complete effective suffix, proposed junction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactH : RuleExact "7.4.52" aspirate AspirateSpec := by
  refine ⟨?_,⟨{asi with stem := [.p .s],right := [.p .e],out := [.p .h,.p .e]},by decide⟩,
    ⟨asi,by decide⟩⟩
  intro q
  simp [aspirate,AspirateSpec,future_iff,atEnd_iff,and_assoc]

def longILoss (q : Junction) :=
  [Origin.didhi,.vevi].contains q.origin && begins q.right [.p .y,.p .i,.ii] &&
    atEnd q .ii []

def LongILossSpec (q : Junction) :=
  (q.origin = .didhi ∨ q.origin = .vevi) ∧
    (∃ x ∈ [Phone.p .y,.p .i,.ii], ∃ t, q.right = x :: t) ∧ Replaces q .ii []

private def didhya : Junction :=
  {stem := [.p .d,.ii,.p .dh,.ii], origin := .didhi, right := [.p .y,.p .a],
   out := [.p .d,.ii,.p .dh,.p .y,.p .a]}

-- coverage: 7.4.53 | exactLongI | Delete final ī of dīdhī or vevī before a suffix beginning with y, i or ī.
-- reading: 7.4.53 | exactLongI | Kāśikā and Nyāsa resume deletion from 50, with only the last sound targeted | Root entry, current stem and suffix, proposed junction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactLongI : RuleExact "7.4.53" longILoss LongILossSpec := by
  refine ⟨?_,⟨didhya,by decide⟩,⟨{didhya with origin := .other},by decide⟩⟩
  intro q
  simp [longILoss,LongILossSpec,begins_iff,atEnd_iff,and_assoc]

/-! ## 7.4.54–58

The immediate vocalic instruction is given as a delta, with the target
the vowel of the specified root, not the final sound of a consonant-final
root. In jñapi this means the remaining vowel following the prior loss
of ṇi, and ṛdh receives the prescribed ī before the independent r
continuation. We keep the s of is before 7.4.49. The muc alternative
records whether the ordinary kit block on guṇa is lifted here.

The extension to rādh in the sense of injury follows the supplement
reported at 54. Ghu is a separately established designation. The
lexical keys distinguish the three mā entries and both mi entries
as in the Nyāsa. The named śak entry is śakḷ 'be able'.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.55.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.57.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.58.htm
-/

inductive Trigger where
  | san | lit | slu | yan | yanLuk | niCan | can | ac | otherSuffix | none
  deriving DecidableEq

inductive Entry where
  | miLong | duMi | maAng | ma | meAng | rabh | labh | sak | pat | pad | radh
  | ap | jnapi | rdh | dambh | muc | other
  deriving DecidableEq

inductive SanStep where
  | vowel (value : Form)
  | guna (value : Form)
  | keepKit
  deriving DecidableEq

structure Desire where
  root : Entry
  trigger : Trigger := .san
  right : Form := [.p .s,.p .a]
  ghu : Bool := false
  injury : Bool := false
  objects : List Nat := []
  proposed : SanStep

private def realSan (q : Desire) := q.trigger == .san && begins q.right [.p .s]
def SanS (q : Desire) := q.trigger = .san ∧ ∃ t, q.right = .p .s :: t

private theorem realSan_iff (q : Desire) : realSan q = true ↔ SanS q := by
  simp [realSan,SanS,starts]

private def select (q : Desire) (gate : Bool) (xs : List SanStep) :=
  realSan q && (if gate then xs else []).contains q.proposed

private theorem select_iff (q : Desire) (gate : Bool) (xs : List SanStep) :
    select q gate xs = true ↔ SanS q ∧ gate = true ∧ q.proposed ∈ xs := by
  cases gate <;> simp [select,realSan_iff,List.contains_iff_mem]

def insertIs (q : Desire) :=
  select q (q.ghu || [Entry.miLong,.duMi,.maAng,.ma,.meAng,.rabh,.labh,.sak,.pat,.pad].contains q.root ||
    (q.root == .radh && q.injury)) [.vowel [.p .i,.p .s]]

def IsSpec (q : Desire) :=
  SanS q ∧
  (q.ghu = true ∨ q.root = .miLong ∨ q.root = .duMi ∨
    q.root = .maAng ∨ q.root = .ma ∨ q.root = .meAng ∨
    q.root = .rabh ∨ q.root = .labh ∨ q.root = .sak ∨
    q.root = .pat ∨ q.root = .pad ∨ (q.root = .radh ∧ q.injury = true)) ∧
  q.proposed = .vowel [.p .i,.p .s]

private def pat : Desire := {root := .pat, proposed := .vowel [.p .i,.p .s]}

-- coverage: 7.4.54 | exactIs | Replace the root vowel by is before s-initial san for the mi and mā entries, ghu, five further roots and injurious rādh.
-- reading: 7.4.54 | exactIs | Kāśikā and Nyāsa including both mi roots, three mā entries and the injury supplement, before the new s is affected by 49 | Lexical stem, ghu, sense, trigger and its effective sounds, proposed vowel edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactIs : RuleExact "7.4.54" insertIs IsSpec := by
  refine ⟨?_,⟨pat,by decide⟩,⟨{pat with right := [.p .i,.p .s,.p .a]},by decide⟩⟩
  intro q
  simp [insertIs,select_iff,IsSpec,or_assoc]

def longOnly (q : Desire) :=
  select q ([Entry.ap,.jnapi,.rdh].contains q.root) [.vowel [.ii]]

def LongOnlySpec (q : Desire) :=
  SanS q ∧ (q.root = .ap ∨ q.root = .jnapi ∨ q.root = .rdh) ∧
    q.proposed = .vowel [.ii]

private def jnap : Desire := {root := .jnapi, proposed := .vowel [.ii]}

-- coverage: 7.4.55 | exactLongOnly | Substitute ī for the root vowel of āp, jñapi or ṛdh before s-initial san.
-- reading: 7.4.55 | exactLongOnly | Kāśikā after the prior ṇi loss of jñapi, keeping the effective s onset from 54 | Stem identity at that stage, suffix and actual onset, proposed root edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactLongOnly : RuleExact "7.4.55" longOnly LongOnlySpec := by
  refine ⟨?_,⟨jnap,by decide⟩,⟨{jnap with proposed := .vowel [.p .i]},by decide⟩⟩
  intro q
  simp [longOnly,select_iff,LongOnlySpec]

def twoQuantities (q : Desire) :=
  select q (q.root == .dambh) [.vowel [.p .i],.vowel [.ii]]

def TwoSpec (q : Desire) :=
  SanS q ∧ q.root = .dambh ∧ (q.proposed = .vowel [.p .i] ∨ q.proposed = .vowel [.ii])

private def dambh : Desire := {root := .dambh, proposed := .vowel [.p .i]}

-- coverage: 7.4.56 | exactDambh | Give dambh either i or ī as its vowel before s-initial san.
-- reading: 7.4.56 | exactDambh | Kāśikā reads ca to preserve ī as well as i, before independent nasal loss and devoicing | Root, trigger and effective suffix, proposed root edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactDambh : RuleExact "7.4.56" twoQuantities TwoSpec := by
  refine ⟨?_,⟨dambh,by decide⟩,⟨{dambh with right := [.p .i,.p .s,.p .a]},by decide⟩⟩
  intro q
  simp [twoQuantities,select_iff,TwoSpec]

def release (q : Desire) :=
  select q (q.root == .muc && q.objects.isEmpty) [.guna [.p .o],.keepKit]

def ReleaseSpec (q : Desire) :=
  SanS q ∧ q.root = .muc ∧ (¬∃ x, x ∈ q.objects) ∧
    (q.proposed = .guna [.p .o] ∨ q.proposed = .keepKit)

private def calf : Desire := {root := .muc, proposed := .guna [.p .o]}

-- coverage: 7.4.57 | exactRelease | Allow guṇa u to o or retention of the kit block in intransitive muc before s-initial san.
-- reading: 7.4.57 | exactRelease | Kāśikā includes the patient as grammatical agent or an unintended object, counting objects only in the current analysis | Root, syntactically intended objects, suffix with onset and proposed guṇa branch | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactRelease : RuleExact "7.4.57" release ReleaseSpec := by
  refine ⟨?_,⟨calf,by decide⟩,⟨{calf with objects := [1]},by decide⟩⟩
  intro q
  have h : (¬∃ x, x ∈ q.objects) ↔ q.objects = [] := by
    cases q.objects <;> simp
  simp [release,select_iff,ReleaseSpec,h,and_assoc]

/-- The complete copy disappears only if an actual vowel instruction
from this group is established. The section also supplies the standing
abhyāsa locus to the following rules through the end of the chapter. -/
structure Loss where
  event : Desire
  copy : Form
  afterCopy : Form
  result : Form

def removeCopy (q : Loss) :=
  let d := q.event
  !q.copy.isEmpty && d.proposed != .keepKit &&
    (insertIs d || longOnly d || twoQuantities d || release d) && q.result == q.afterCopy

def LossSpec (q : Loss) :=
  (∃ x t, q.copy = x :: t) ∧ q.event.proposed ≠ .keepKit ∧
  (IsSpec q.event ∨ LongOnlySpec q.event ∨ TwoSpec q.event ∨ ReleaseSpec q.event) ∧
  q.result = q.afterCopy

private def muksa : Loss :=
  ⟨calf,[.p .m,.p .u],[.p .m,.p .o,.p .c,.p .s,.p .a],[.p .m,.p .o,.p .c,.p .s,.p .a]⟩

-- coverage: 7.4.58 | exactCopyLoss | Erase the entire copy after the realized vowel changes of 54–57, excluding a declined guṇa and san-like caṅ.
-- reading: 7.4.58 | exactCopyLoss | Kāśikā and Nyāsa require the actual change in this san context. The abhyāsa heading continues through the following rules | Proposed prior vowel instruction with its full context, actual copy and following material, proposed output | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactCopyLoss : RuleExact "7.4.58" removeCopy LossSpec := by
  refine ⟨?_,⟨muksa,by decide⟩,⟨{muksa with event := {calf with proposed := .keepKit}},by decide⟩⟩
  intro q
  cases h : q.copy <;>
    simp [removeCopy,LossSpec,h,exactIs.iff_spec,exactLongOnly.iff_spec,
      exactDambh.iff_spec,exactRelease.iff_spec,and_assoc,or_assoc]

theorem actualSanRequired (q : Loss) (h : removeCopy q = true) :
    q.event.trigger = .san := by
  rcases (exactCopyLoss.iff_spec q).mp h with ⟨_,_,h,_⟩
  rcases h with h | h | h | h <;> exact h.1.1

/-! ## Operations on the copy

The input copy is already identified by the doubling rules. Its extent,
the base following it and the grammatical trigger are separate. The
restriction to a suffix other than the specific **ac** of carācara
follows the supplement at 59. It concerns a particular derivation,
not arbitrary vowel-initial suffixes. Ślu and yaṅ-luk record surviving
derivational history, even when no suffix sounds remain.

A site query proposes a complete new copy when the indicated phone
is edited. The output of a whole-copy query is also the entire copy,
including any unaffected material. For 59 the question asks for the
short realization of a vowel, including identity on a short input.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.61.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.62.htm
-/

private def active : Trigger → Bool
  | .ac | .none => false
  | _ => true

def InScope (x : Trigger) := x ≠ .none ∧ x ≠ .ac

private theorem active_iff (x : Trigger) : active x = true ↔ InScope x := by
  cases x <;> simp [active,InScope]

structure Site where
  trigger : Trigger
  root : String
  prior : Form := []
  focus : Phone
  rest : Form := []
  vedic : Bool := false
  intervening : List String := []
  out : Form

private def oneSite (q : Site) (target : Option Phone) : Bool :=
  active q.trigger && target.any (fun x => q.out == (q.prior ++ [x]) ++ q.rest)

def SiteResult (q : Site) (x : Phone) := q.out = q.prior ++ x :: q.rest

private theorem site_iff (q : Site) (x : Option Phone) :
    oneSite q x = true ↔ InScope q.trigger ∧
      ∃ y, x = some y ∧ SiteResult q y := by
  cases x <;> simp [oneSite,SiteResult,active_iff]

private def short : Phone → Option Phone
  | .aa => some (.p .a)
  | .ii | .p .e | .p .ai => some (.p .i)
  | .uu | .p .o | .p .au => some (.p .u)
  | .rr => some (.p .«ṛ»)
  | .p sym => if (decode .a 2).contains sym then some (.p sym) else none

def ShortMate (x y : Phone) :=
  (x ∈ [Phone.p .a,.aa] ∧ y = .p .a) ∨
  (x ∈ [Phone.p .i,.ii,.p .e,.p .ai] ∧ y = .p .i) ∨
  (x ∈ [Phone.p .u,.uu,.p .o,.p .au] ∧ y = .p .u) ∨
  (x ∈ [Phone.p .«ṛ»,.rr] ∧ y = .p .«ṛ») ∨
  (x = .p .«ḷ» ∧ y = .p .«ḷ»)

private theorem short_iff (x y : Phone) : short x = some y ↔ ShortMate x y := by
  have h : decode .a 2 = [.a,.i,.u,.«ṛ»,.«ḷ»] := by decide
  cases x with
  | p sym => cases sym <;> simp [short,h,ShortMate,eq_comm]
  | _ => simp [short,ShortMate,eq_comm]

def shorten (q : Site) := oneSite q (short q.focus)

def ShortSpec (q : Site) :=
  InScope q.trigger ∧ ∃ y, ShortMate q.focus y ∧ SiteResult q y

private def dhau : Site :=
  {trigger := .san,root := "ḍhauk",prior := [.p .«ḍh»],focus := .p .au,
   rest := [.p .k],out := [.p .«ḍh»,.p .u,.p .k]}

-- coverage: 7.4.59 | exactShort | Determine the short realization of the indicated abhyāsa vowel, including e and ai to i and o and au to u.
-- reading: 7.4.59 | exactShort | Kāśikā with the anaci supplement and short equivalents of 1.1.48 | Suffix history, copy decomposed at the target, complete proposed copy | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactShort : RuleExact "7.4.59" shorten ShortSpec := by
  refine ⟨?_,⟨dhau,by decide⟩,⟨{dhau with out := [.p .«ḍh»,.p .a,.p .k]},by decide⟩⟩
  intro q
  simp [shorten,ShortSpec,site_iff,short_iff]

structure Copy where
  trigger : Trigger
  root : String
  form : Form
  base : Form := []
  markers : List Sound := []
  out : Form

private def retainFirst : Form → Form
  | [] => []
  | x :: xs => x :: xs.filter Phone.vowel

/-- Scan the tail in its original order, spelling every surviving vowel. -/
def OnlyVowels : Form → Form → Prop
  | [], ys => ys = []
  | x :: xs, ys =>
    (x.vowel = true ∧ ∃ zs, ys = x :: zs ∧ OnlyVowels xs zs) ∨
    (x.vowel = false ∧ OnlyVowels xs ys)

private theorem filter_iff (xs ys : Form) : ys = xs.filter Phone.vowel ↔ OnlyVowels xs ys := by
  induction xs generalizing ys with
  | nil => simp [OnlyVowels]
  | cons x xs ih =>
    cases h : x.vowel <;> simp [OnlyVowels,h,List.filter_cons,← ih]

def ordinary (q : Copy) :=
  active q.trigger && !q.form.isEmpty && q.out == retainFirst q.form

def OrdinarySpec (q : Copy) :=
  InScope q.trigger ∧ ∃ x xs ys, q.form = x :: xs ∧ q.out = x :: ys ∧ OnlyVowels xs ys

private def sth : Copy :=
  {trigger := .san,root := "sthā",form := [.p .s,.p .th,.p .a],out := [.p .s,.p .a]}

-- coverage: 7.4.60 | exactFirst | Remove every noninitial consonant of the copy, including all consonants if its first sound is a vowel.
-- reading: 7.4.60 | exactFirst | Kāśikā deletion reading with 59's ac exclusion, the ordinary intervention before narrower provisions such as 61 | Current copy, trigger and proposed whole copy | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactFirst : RuleExact "7.4.60" ordinary OrdinarySpec := by
  refine ⟨?_,⟨sth,by decide⟩,⟨{sth with trigger := .ac},by decide⟩⟩
  intro q
  cases h : q.form <;>
    simp [ordinary,OrdinarySpec,active_iff,h,retainFirst,← filter_iff,and_assoc,exists_and_left]

/-- The Kāśikā supplements śar with khar to include the t of tuk
before ch. Bālamanoramā carries ādi from 7.4.60, so the khay must
be initial apart from its immediate predecessor. Test the first
pair of the unreduced copy. In u-cicchiṣati the earlier insertion
of tuk leaves t and ch at the beginning of the part copied. -/
private def marked (prev x : Phone) :=
  (decode .kh 13).contains prev.radical && (decode .kh 12).contains x.radical

def Marked (prev x : Phone) :=
  prev.radical ∈ [Sound.kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p,.«ś»,.«ṣ»,.s] ∧
    x.radical ∈ [Sound.kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p]

private theorem marked_iff (prev x : Phone) : marked prev x = true ↔ Marked prev x := by
  have h : decode .kh 13 = [.kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p,.«ś»,.«ṣ»,.s] := by decide
  have g : decode .kh 12 = [.kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p] := by decide
  simp only [marked,Marked,h,g,Bool.and_eq_true,List.contains_iff_mem]

def afterSibilant (q : Copy) :=
  active q.trigger && match q.form with
  | x :: y :: xs => marked x y && q.out == y :: xs.filter Phone.vowel
  | _ => false

def SibilantSpec (q : Copy) :=
  InScope q.trigger ∧ ∃ x y xs ys, q.form = x :: y :: xs ∧ Marked x y ∧
    q.out = y :: ys ∧ OnlyVowels xs ys

-- coverage: 7.4.61 | exactKhay | Retain khay after initial śar or supplementary khar, removing all other consonants of the copy.
-- reading: 7.4.61 | exactKhay | Kāśikā with its khar supplement for tuk and Bālamanoramā carrying ādi from 60 for the initial cluster | Copy before consonant reduction, suffix history and proposed full copy | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactKhay : RuleExact "7.4.61" afterSibilant SibilantSpec := by
  refine ⟨?_,⟨{sth with out := [.p .th,.p .a]},by decide⟩,⟨sth,by decide⟩⟩
  intro q
  match h : q.form with
  | [] | [_] | _ :: _ :: _ =>
    simp [afterSibilant,SibilantSpec,h,active_iff,marked_iff,← filter_iff,and_assoc,
      exists_and_left]

/-- No later cluster can turn a failing initial pair into a site for 61. -/
theorem initialOnly (q : Copy) (x y : Phone) (xs : Form)
    (e : q.form = x :: y :: xs) (h : ¬ Marked x y) : afterSibilant q = false := by
  have no : marked x y = false := Bool.eq_false_iff.mpr (mt (marked_iff x y).mp h)
  simp [afterSibilant,e,no]

/-- The śc in vṛśc is internal, as in the discussion of vavraśca.
This checks the copy before ṛ is replaced by a. The control contrasts
the initial cluster of the desiderative of uch after tuk. -/
theorem clusterControls :
    let cut : Copy :=
      {trigger := .lit, root := "vraśc", form := [.p .v,.p .«ṛ»,.p .«ś»,.p .c],
       out := [.p .v,.p .«ṛ»]}
    ordinary cut = true ∧
    afterSibilant {cut with out := [.p .«ṛ»,.p .c]} = false ∧
    afterSibilant
      {trigger := .san, root := "uch", form := [.p .t,.p .ch,.p .i,.p .«ṣ»],
       out := [.p .ch,.p .i]} = true := by decide

private def palatal : Phone → Option Phone
  | .p .k => some (.p .c)
  | .p .kh => some (.p .ch)
  | .p .g => some (.p .j)
  | .p .gh | .p .h => some (.p .jh)
  | .p .«ṅ» => some (.p .«ñ»)
  | _ => none

def PalatalMate (x y : Phone) :=
  (x = .p .k ∧ y = .p .c) ∨ (x = .p .kh ∧ y = .p .ch) ∨
  (x = .p .g ∧ y = .p .j) ∨ ((x = .p .gh ∨ x = .p .h) ∧ y = .p .jh) ∨
  (x = .p .«ṅ» ∧ y = .p .«ñ»)

private theorem palatal_iff (x y : Phone) : palatal x = some y ↔ PalatalMate x y := by
  cases x with
  | p sym => cases sym <;> simp [palatal,PalatalMate,eq_comm]
  | _ => simp [palatal,PalatalMate]

def toPalatal (q : Site) := oneSite q (palatal q.focus)

def PalatalSpec (q : Site) :=
  InScope q.trigger ∧ ∃ y, PalatalMate q.focus y ∧ SiteResult q y

private def ha : Site :=
  {trigger := .lit,root := "hṛ",focus := .p .h,rest := [.p .a],out := [.p .jh,.p .a]}

-- coverage: 7.4.62 | exactPalatal | Map each velar to the corresponding palatal and h to jh in the copy.
-- reading: 7.4.62 | exactPalatal | Kāśikā with Bālamanoramā on matching voicing and aspiration, before 63–64 and the later 8.4.54 reduction | Suffix history, identified letter of the copy and complete proposed copy | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactPalatal : RuleExact "7.4.62" toPalatal PalatalSpec := by
  refine ⟨?_,⟨ha,by decide⟩,⟨{ha with out := [.p .j,.p .a]},by decide⟩⟩
  intro q
  simp [toPalatal,PalatalSpec,site_iff,palatal_iff]

/-- A block is a positive verdict for keeping k in its original position.
The key kavate identifies the bhvādi entry, excluding kauti and kuvate. -/
private def keepK (q : Site) :=
  q.trigger == .yan && q.focus == .p .k && oneSite q (some q.focus)

private theorem keepK_iff (q : Site) :
    keepK q = true ↔ q.trigger = .yan ∧ q.focus = .p .k ∧ SiteResult q (.p .k) := by
  by_cases h : q.trigger = .yan <;> by_cases hx : q.focus = .p .k <;>
    simp [keepK,site_iff,h,hx,InScope]

def kavate (q : Site) := q.root == "kavate" && keepK q
def KavSpec (q : Site) :=
  q.root = "kavate" ∧ q.trigger = .yan ∧ q.focus = .p .k ∧ SiteResult q (.p .k)

private def kav : Site :=
  {trigger := .yan,root := "kavate",focus := .p .k,rest := [.p .u],out := [.p .k,.p .u]}

-- coverage: 7.4.63 | exactKavate | Preserve the k of the kavate copy in yaṅ against 62.
-- reading: 7.4.63 | exactKavate | Kāśikā uses the present-stem citation to exclude kauti and kuvate. The yaṅ suffix is present | Lexical entry, trigger and whole copy at the k site | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactKavate : RuleExact "7.4.63" kavate KavSpec := by
  refine ⟨?_,⟨kav,by decide⟩,⟨{kav with root := "kuvate"},by decide⟩⟩
  intro q
  simp [kavate,KavSpec,keepK_iff]

def plough (q : Site) := q.vedic && q.root == "kṛṣ" && keepK q
def PloughSpec (q : Site) :=
  q.vedic = true ∧ q.root = "kṛṣ" ∧ q.trigger = .yan ∧
    q.focus = .p .k ∧ SiteResult q (.p .k)

-- coverage: 7.4.64 | exactPlough | Keep k in the Vedic intensive copy of kṛṣ.
-- reading: 7.4.64 | exactPlough | Kāśikā retains the negative rule and yaṅ from 63 and adds chandas | Lexical root, register, trigger, position and proposed entire copy | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactPlough : RuleExact "7.4.64" plough PloughSpec := by
  refine ⟨?_,⟨{kav with root := "kṛṣ",vedic := true},by decide⟩,
    ⟨{kav with root := "kṛṣ"},by decide⟩⟩
  intro q
  simp [plough,PloughSpec,keepK_iff,and_assoc]

/-! ## 7.4.66–70

For 66 the r continuation of 1.1.51 is shown before the renewed
noninitial consonant loss of 60. For 67–68 the vowel replacing the
glide is shown before 6.1.108. In vyath the y receives i and v stays
under 6.1.37. A simple svap is distinct from the causative svāpi.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.68.htm
-/

private def tailMenu (q : Copy) (choices : List Form) :=
  (choices.map (q.form.dropLast ++ ·)).contains q.out

def FinalEdit (q : Copy) (p : Phone) (new : Form) :=
  ∃ prior, q.form = prior ++ [p] ∧ q.out = prior ++ new

private theorem tail_iff (q : Copy) (p : Phone) (new : Form) :
    (q.form.getLast? == some p && tailMenu q [new]) = true ↔ FinalEdit q p new := by
  simp only [tailMenu,List.map_singleton,List.contains_iff_mem,List.mem_singleton,
    Bool.and_eq_true,beq_iff_eq,List.getLast?_eq_some_iff,FinalEdit]
  constructor
  · rintro ⟨⟨xs,h⟩,ho⟩
    exact ⟨xs,h,by simpa [h,List.dropLast_append_of_ne_nil] using ho⟩
  · rintro ⟨xs,h,ho⟩
    exact ⟨⟨xs,h⟩,by simp [h,ho,List.dropLast_append_of_ne_nil]⟩

def liquid (q : Copy) :=
  active q.trigger &&
    ((q.form.getLast? == some (.p .«ṛ») || q.form.getLast? == some .rr) &&
    tailMenu q [[.p .a,.p .r]])

def LiquidSpec (q : Copy) :=
  InScope q.trigger ∧ (FinalEdit q (.p .«ṛ») [.p .a,.p .r] ∨ FinalEdit q .rr [.p .a,.p .r])

private def vr : Copy :=
  {trigger := .lit,root := "vṛt",form := [.p .v,.p .«ṛ»],out := [.p .v,.p .a,.p .r]}

-- coverage: 7.4.66 | exactLiquid | Substitute a for final ṛ or ṝ of the copy, retaining the r continuation at this stage.
-- reading: 7.4.66 | exactLiquid | Kāśikā and Nyāsa before renewed 60 and subsequent r augments, outside the Vedic restriction | Trigger, current copy and proposed complete intermediate copy | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactLiquid : RuleExact "7.4.66" liquid LiquidSpec := by
  refine ⟨?_,⟨vr,by decide⟩,⟨{vr with out := [.p .v,.p .a]},by decide⟩⟩
  intro q
  simp only [liquid,LiquidSpec,← tail_iff,Bool.and_eq_true,Bool.or_eq_true,active_iff,
    or_and_right]

def glide (q : Site) :=
  if q.root == "dyut" && q.focus == .p .y then oneSite q (some (.p .i))
  else if q.root == "svāpi" && q.intervening.isEmpty && q.focus == .p .v
    then oneSite q (some (.p .u))
  else false

def GlideSpec (q : Site) :=
  InScope q.trigger ∧
    ((q.root = "dyut" ∧ q.focus = .p .y ∧ SiteResult q (.p .i)) ∨
     (q.root = "svāpi" ∧ q.intervening = [] ∧ q.focus = .p .v ∧ SiteResult q (.p .u)))

private def sleep : Site :=
  {trigger := .san,root := "svāpi",prior := [.p .s],focus := .p .v,
   rest := [.aa,.p .p],out := [.p .s,.p .u,.aa,.p .p]}

-- coverage: 7.4.67 | exactGlide | Vocalize the copied y of dyut or v of causative svāpi to i or u respectively.
-- reading: 7.4.67 | exactGlide | Kāśikā and Nyāsa require direct dependence on svāpi without intervening derivation, operating before consonant loss | Lexical base, intervening derivational layers, trigger and complete copy at the glide | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactGlide : RuleExact "7.4.67" glide GlideSpec := by
  refine ⟨?_,⟨sleep,by decide⟩,⟨{sleep with intervening := ["ṇvul","kyac"]},by decide⟩⟩
  intro q
  by_cases d : q.root = "dyut"
  · simp [glide,GlideSpec,d,site_iff,show "dyut" ≠ "svāpi" by decide,and_left_comm]
  · simp [glide,GlideSpec,d,site_iff,and_assoc,and_left_comm,and_comm]

def vyath (q : Site) :=
  q.root == "vyath" && q.trigger == .lit && q.focus == .p .y && oneSite q (some (.p .i))

def VyathSpec (q : Site) :=
  q.root = "vyath" ∧ q.trigger = .lit ∧ q.focus = .p .y ∧ SiteResult q (.p .i)

private def tremble : Site :=
  {trigger := .lit,root := "vyath",prior := [.p .v],focus := .p .y,
   rest := [.p .a,.p .th],out := [.p .v,.p .i,.p .a,.p .th]}

-- coverage: 7.4.68 | exactVyath | Vocalize the y of the vyath copy to i in the perfect, leaving v in place.
-- reading: 7.4.68 | exactVyath | Kāśikā chooses y before 60 and preserves initial v under 6.1.37 | Root identity, trigger and copied segment in its full context | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactVyath : RuleExact "7.4.68" vyath VyathSpec := by
  refine ⟨?_,⟨tremble,by decide⟩,⟨{tremble with trigger := .yan},by decide⟩⟩
  intro q
  by_cases h : q.trigger = .lit <;> simp [vyath,VyathSpec,site_iff,h,InScope,and_assoc]

def goLong (q : Copy) :=
  q.trigger == .lit && q.root == "iṇ" && q.markers.contains .k &&
    (q.form.getLast? == some (.p .i) && tailMenu q [[.ii]])

def GoSpec (q : Copy) :=
  q.trigger = .lit ∧ q.root = "iṇ" ∧ .k ∈ q.markers ∧ FinalEdit q (.p .i) [.ii]

private def go : Copy :=
  {trigger := .lit,root := "iṇ",form := [.p .i],markers := [.k],out := [.ii]}

-- coverage: 7.4.69 | exactGo | Lengthen i to ī in the iṇ copy before kit liṭ.
-- reading: 7.4.69 | exactGo | Kāśikā looks at kit status in the perfect, with the copied vowel still available despite yaṇ in the base | Actual root, trigger, effective it designations, copy and proposed output | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactGo : RuleExact "7.4.69" goLong GoSpec := by
  refine ⟨?_,⟨go,by decide⟩,⟨{go with markers := []},by decide⟩⟩
  intro q
  rw [goLong,Bool.and_eq_true,tail_iff]
  simp [GoSpec,and_assoc]

/-- Nyāsa on 70 rejects a newly shortened initial ā as a source
of lengthening. The input records the original sound as well as the
current beginning of the copy. An a reached from ṛ by 66 is eligible.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.70.htm
-/
structure Initial where
  q : Copy
  original : Phone

def initialLong (i : Initial) :=
  i.q.trigger == .lit && i.original != .aa &&
    i.q.form.head? == some (.p .a) && i.q.out == .aa :: i.q.form.drop 1

def InitialSpec (i : Initial) :=
  i.q.trigger = .lit ∧ i.original ≠ .aa ∧
    ∃ t, i.q.form = .p .a :: t ∧ i.q.out = .aa :: t

private def arch : Initial :=
  ⟨{trigger := .lit,root := "arc",form := [.p .a],base := [.p .a,.p .r,.p .c],out := [.aa]},.p .a⟩

-- coverage: 7.4.70 | exactInitial | Lengthen initial short a of a perfect copy, excluding the shortened reflex of original ā.
-- reading: 7.4.70 | exactInitial | Nyāsa on the force of t in at, with liṭ retained but no kit requirement | Initial quantity before shortening, present copy, trigger and proposed result | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.70.htm
theorem exactInitial : RuleExact "7.4.70" initialLong InitialSpec := by
  refine ⟨?_,⟨arch,by decide⟩,⟨{arch with original := .aa},by decide⟩⟩
  intro i
  cases h : i.q.form <;>
    simp [initialLong,InitialSpec,h,and_assoc,exists_and_left]

/-- For nuṭ the input includes a candidate 70 transition, which is
verified, and an independent result for the following base. The augment
goes at the beginning of that base. The r portion of vocalic ṛ counts
as one consonant by the special interpretation of dvihal at 71.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.72.htm
-/
structure Nut where
  earlier : Initial
  baseOut : Form

private def countsAsHal (x : Phone) := x.hal || x.radical == .«ṛ»

private def twoHal (xs : Form) := xs.countP countsAsHal == 2

def DoubleHal (xs : Form) :=
  ∃ x y, xs.filter countsAsHal = [x,y]

private theorem two_iff (xs : Form) : twoHal xs = true ↔ DoubleHal xs := by
  simp only [twoHal,DoubleHal,beq_iff_eq,List.countP_eq_length_filter]
  cases xs.filter countsAsHal with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys => simp [and_assoc,exists_and_left]

private def augmentN (n : Nut) :=
  initialLong n.earlier && n.baseOut == [.p .n] ++ n.earlier.q.base

def NutSpec (n : Nut) :=
  InitialSpec n.earlier ∧ n.baseOut = .p .n :: n.earlier.q.base

private theorem nut_iff (n : Nut) : augmentN n = true ↔ NutSpec n := by
  simp [augmentN,NutSpec,exactInitial.iff_spec]

def twoBase (n : Nut) := twoHal n.earlier.q.base && augmentN n
def TwoBaseSpec (n : Nut) := DoubleHal n.earlier.q.base ∧ NutSpec n

private def archNut : Nut := ⟨arch,[.p .n,.p .a,.p .r,.p .c]⟩

-- coverage: 7.4.71 | exactTwoBase | Insert nuṭ at the beginning of the two-consonant base after the lengthening of 70.
-- reading: 7.4.71 | exactTwoBase | Kāśikā and Nyāsa count the r component of ṛ and require the earlier lengthening | Prior copy transition, base including effective consonants and proposed augmented base | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactTwoBase : RuleExact "7.4.71" twoBase TwoBaseSpec := by
  refine ⟨?_,⟨archNut,by decide⟩,⟨{archNut with baseOut := arch.q.base},by decide⟩⟩
  intro n
  simp [twoBase,TwoBaseSpec,two_iff,nut_iff]

def attain (n : Nut) := n.earlier.q.root == "aśnoti" && augmentN n
def AttainSpec (n : Nut) := n.earlier.q.root = "aśnoti" ∧ NutSpec n

private def ashNut : Nut :=
  ⟨⟨{arch.q with root := "aśnoti",base := [.p .a,.p .«ś»]},.p .a⟩,[.p .n,.p .a,.p .«ś»]⟩

-- coverage: 7.4.72 | exactAttain | Extend nuṭ to the aśnoti base after the same perfect lengthening.
-- reading: 7.4.72 | exactAttain | Kāśikā distinguishes aśū in aśnoti from aś in aśnāti without requiring two consonants | Exact lexical entry, prior copy transition, base and proposed output | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactAttain : RuleExact "7.4.72" attain AttainSpec := by
  refine ⟨?_,⟨ashNut,by decide⟩,⟨archNut,by decide⟩⟩
  intro n
  simp [attain,AttainSpec,nut_iff]

theorem nutContrasts :
    twoHal [.p .«ṛ»,.p .dh] = true ∧ twoBase ashNut = false ∧ attain ashNut = true ∧
    attain {ashNut with earlier := {ashNut.earlier with q :=
      {ashNut.earlier.q with root := "aśnāti"}}} = false := by decide

/-- The key bhū denotes the simple root in the perfect, including the
perfect auxiliary. A derivative in yaṅ-luk has its own base identity.
The Tattvabodhinī rejects the reported restriction to agent readings. -/
def bhu (q : Copy) :=
  q.trigger == .lit && q.root == "bhū" &&
    (q.form.getLast? == some (.p .u) && tailMenu q [[.p .a]])

def BhuSpec (q : Copy) :=
  q.trigger = .lit ∧ q.root = "bhū" ∧ FinalEdit q (.p .u) [.p .a]

private def become : Copy :=
  {trigger := .lit,root := "bhū",form := [.p .bh,.p .u],out := [.p .bh,.p .a]}

-- coverage: 7.4.73 | exactBhu | Substitute a for the copied u of bhū before liṭ.
-- reading: 7.4.73 | exactBhu | Bālamanoramā and Tattvabodhinī take bhavati as root citation, including passive uses, after ordinary shortening | Actual base identity, trigger, current copy and proposed result | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.73.htm
theorem exactBhu : RuleExact "7.4.73" bhu BhuSpec := by
  refine ⟨?_,⟨become,by decide⟩,⟨{become with trigger := .san},by decide⟩⟩
  intro q
  rw [bhu,Bool.and_eq_true,tail_iff]
  simp [BhuSpec,and_assoc]

/-! ## 7.4.75–77

Here ślu is the specific replacement of śap, not merely absence of
a visible class sign. The groups are the identified consecutive entries
of the juhotyādi class in Kāśikā. Before the i instructions a liquid
vowel has already undergone 66 and consonant reduction.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.75.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.76.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.77.htm
-/
private def sluEdit (q : Copy) (keys : List String) (old new : Phone) :=
  q.trigger == .slu && keys.contains q.root &&
    (q.form.getLast? == some old && tailMenu q [[new]])

private theorem slu_iff (q : Copy) (keys : List String) (old new : Phone) :
    sluEdit q keys old new = true ↔
      q.trigger = .slu ∧ q.root ∈ keys ∧ FinalEdit q old [new] := by
  rw [sluEdit,Bool.and_eq_true,tail_iff]
  simp [and_assoc]

def clean (q : Copy) := sluEdit q ["ṇijir","vijir","viṣḷ"] (.p .i) (.p .e)
def CleanSpec (q : Copy) :=
  q.trigger = .slu ∧ (q.root = "ṇijir" ∨ q.root = "vijir" ∨ q.root = "viṣḷ") ∧
    FinalEdit q (.p .i) [.p .e]

private def nij : Copy :=
  {trigger := .slu,root := "ṇijir",form := [.p .n,.p .i],out := [.p .n,.p .e]}

-- coverage: 7.4.75 | exactClean | Give the copied i guṇa e at ślu for the three entries starting at ṇijir.
-- reading: 7.4.75 | exactClean | Kāśikā lists ṇijir, vijir and viṣḷ, with literal ślu | Dhātupāṭha identity, trigger history, copy and proposed result | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactClean : RuleExact "7.4.75" clean CleanSpec := by
  refine ⟨?_,⟨nij,by decide⟩,⟨{nij with trigger := .lit},by decide⟩⟩
  intro q
  simp [clean,CleanSpec,slu_iff]

def carry (q : Copy) := sluEdit q ["bhṛñ","māṅ","ohāṅ"] (.p .a) (.p .i)
def CarrySpec (q : Copy) :=
  q.trigger = .slu ∧ (q.root = "bhṛñ" ∨ q.root = "māṅ" ∨ q.root = "ohāṅ") ∧
    FinalEdit q (.p .a) [.p .i]

private def bhr : Copy :=
  {trigger := .slu,root := "bhṛñ",form := [.p .bh,.p .a],out := [.p .bh,.p .i]}

-- coverage: 7.4.76 | exactCarry | Substitute i in the copy for bhṛñ, māṅ and ohāṅ at ślu.
-- reading: 7.4.76 | exactCarry | Kāśikā carries the count of three and ślu from 75, excluding jahāti | Lexical entry, trigger and copy after ordinary adjustment, proposed result | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactCarry : RuleExact "7.4.76" carry CarrySpec := by
  refine ⟨?_,⟨bhr,by decide⟩,⟨{bhr with root := "jahāti"},by decide⟩⟩
  intro q
  simp [carry,CarrySpec,slu_iff]

def fill (q : Copy) := sluEdit q ["arti","piparti"] (.p .a) (.p .i)
def FillSpec (q : Copy) :=
  q.trigger = .slu ∧ (q.root = "arti" ∨ q.root = "piparti") ∧
    FinalEdit q (.p .a) [.p .i]

-- coverage: 7.4.77 | exactFill | Extend i substitution at ślu to the copies of arti and piparti.
-- reading: 7.4.77 | exactFill | Kāśikā and Nyāsa retain i and ślu after the ordinary adjustment of ṛ in the copy | Lexical entry, trigger and current copy, proposed result | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactFill : RuleExact "7.4.77" fill FillSpec := by
  refine ⟨?_,⟨{bhr with root := "arti",form := [.p .a],out := [.p .i]},by decide⟩,
    ⟨bhr,by decide⟩⟩
  intro q
  simp [fill,FillSpec,slu_iff]

/-! ## 7.4.79–81

The right-hand phonology in the following tests is the beginning of
the base immediately **after the copy**. The san itself can be farther
right. In particular the base can show guṇa and a glide although
the copy reflects its earlier vocalism. The separate caṅ transfer
does not change the direct trigger tested here.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.80.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.81.htm
-/
def sanA (q : Copy) :=
  q.trigger == .san && (q.form.getLast? == some (.p .a) && tailMenu q [[.p .i]])

def SanASpec (q : Copy) := q.trigger = .san ∧ FinalEdit q (.p .a) [.p .i]

private def pac : Copy :=
  {trigger := .san,root := "pac",form := [.p .p,.p .a],base := [.p .p,.p .a,.p .c],
   out := [.p .p,.p .i]}

-- coverage: 7.4.79 | exactSanA | Substitute i for final short a of the copy in san derivation.
-- reading: 7.4.79 | exactSanA | Kāśikā t qualification excludes long ā and san replaces the earlier ślu condition | Current copy, suffix identity and proposed whole copy | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactSanA : RuleExact "7.4.79" sanA SanASpec := by
  refine ⟨?_,⟨pac,by decide⟩,⟨{pac with form := [.p .p,.aa]},by decide⟩⟩
  intro q
  rw [sanA,Bool.and_eq_true,tail_iff]
  simp [SanASpec]

private def semivowels := (decode .y 6).map Phone.p
private def labials := [Phone.p .p,.p .ph,.p .b,.p .bh,.p .m]

private def beforeA (allowed : Form) : Form → Bool
  | x :: y :: _ => allowed.contains x && y.radical == .a
  | _ => false

def BeforeA (allowed xs : Form) :=
  ∃ x ∈ allowed, ∃ y t, xs = x :: y :: t ∧ (y = .p .a ∨ y = .aa)

private theorem beforeA_iff (allowed xs : Form) :
    beforeA allowed xs = true ↔ BeforeA allowed xs := by
  have h (x : Phone) : x.radical = .a ↔ x = .p .a ∨ x = .aa := by
    cases x <;> simp [Phone.radical]
  cases xs with
  | nil => simp [beforeA,BeforeA]
  | cons x xs =>
    cases xs <;> simp [beforeA,BeforeA,h,and_assoc,exists_and_left,exists_and_right,and_left_comm]

private def uEdit (q : Copy) :=
  (q.form.getLast? == some (.p .u) || q.form.getLast? == some .uu) && tailMenu q [[.p .i]]

def UEditSpec (q : Copy) := FinalEdit q (.p .u) [.p .i] ∨ FinalEdit q .uu [.p .i]

private theorem uEdit_iff (q : Copy) : uEdit q = true ↔ UEditSpec q := by
  simp only [uEdit,UEditSpec,← tail_iff,Bool.and_eq_true,Bool.or_eq_true,or_and_right]

def sanU (q : Copy) :=
  q.trigger == .san && beforeA (labials ++ semivowels ++ [.p .j]) q.base && uEdit q

def SanUSpec (q : Copy) :=
  q.trigger = .san ∧
  BeforeA [.p .p,.p .ph,.p .b,.p .bh,.p .m,.p .y,.p .v,.p .r,.p .l,.p .j] q.base ∧
  UEditSpec q

private def pu : Copy :=
  {trigger := .san,root := "pūṅ",form := [.p .p,.p .u],base := [.p .p,.p .a,.p .v],
   out := [.p .p,.p .i]}

-- coverage: 7.4.80 | exactSanU | Change copied u or ū to i in san before an immediately adjacent labial, glide or j followed by a or ā.
-- reading: 7.4.80 | exactSanU | Kāśikā and Nyāsa test the following base in its current form, admitting no intervening sound | Trigger, copy-final vowel, beginning of following base and proposed copy | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactSanU : RuleExact "7.4.80" sanU SanUSpec := by
  refine ⟨?_,⟨pu,by decide⟩,⟨{pu with base := [.p .p,.uu]},by decide⟩⟩
  intro q
  have h : semivowels = [.p .y,.p .v,.p .r,.p .l] := by decide
  simp [sanU,SanUSpec,beforeA_iff,h,labials,uEdit_iff,and_assoc]

private def looseU (q : Copy) :=
  [some (Phone.p .u),some .uu].contains q.form.getLast? &&
    (q.out == q.form || tailMenu q [[.p .i]])

def LooseSpec (q : Copy) :=
  UEditSpec q ∨ ((∃ xs, q.form = xs ++ [.p .u] ∨ q.form = xs ++ [.uu]) ∧ q.out = q.form)

private theorem loose_iff (q : Copy) : looseU q = true ↔ LooseSpec q := by
  rw [LooseSpec,← uEdit_iff]
  simp [looseU,uEdit,List.getLast?_eq_some_iff,exists_or,and_or_left,or_comm,or_assoc]

def sixSan (q : Copy) :=
  q.trigger == .san && ["sravati","śṛṇoti","dravati","pravati","plavati","cyavati"].contains q.root &&
    beforeA semivowels q.base.tail && looseU q

def SixSanSpec (q : Copy) :=
  q.trigger = .san ∧
  (q.root = "sravati" ∨ q.root = "śṛṇoti" ∨ q.root = "dravati" ∨ q.root = "pravati" ∨
    q.root = "plavati" ∨ q.root = "cyavati") ∧
  (∃ x xs, q.base = x :: xs ∧ BeforeA [.p .y,.p .v,.p .r,.p .l] xs) ∧ LooseSpec q

private def flow : Copy :=
  {trigger := .san,root := "sravati",form := [.p .s,.p .u],
   base := [.p .s,.p .r,.aa,.p .v],out := [.p .s,.p .i]}

-- coverage: 7.4.81 | exactSixSan | Permit i or the original u-vowel for the six named roots when a glide and a or ā follow one intervening sound.
-- reading: 7.4.81 | exactSixSan | Kāśikā and Nyāsa extend the domain of 80 by exactly one sound before yaṇ and make this new case optional | Root key, san, current base, copy and proposed output | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactSixSan : RuleExact "7.4.81" sixSan SixSanSpec := by
  refine ⟨?_,⟨flow,by decide⟩,⟨{flow with base := [.p .s,.p .r,.uu]},by decide⟩⟩
  intro q
  have h : semivowels = [.p .y,.p .v,.p .r,.p .l] := by decide
  cases e : q.base <;>
    simp [sixSan,SixSanSpec,e,h,beforeA_iff,loose_iff,and_assoc,exists_and_left,BeforeA]

theorem separatedGlide :
    sanU flow = false ∧ sixSan flow = true ∧
      sixSan {flow with out := flow.form} = true := by decide

/-! ## Intensives

The two triggers here distinguish actual yaṅ from a derivation whose
yaṅ underwent luk. Other instances of luk are outside this extension.
The following augment results explicitly identify both the right
edge of the copy and its continuation into the stem.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.83.htm
-/

private def repeated (t : Trigger) := [Trigger.yan,.yanLuk].contains t
def Intensive (t : Trigger) := t = .yan ∨ t = .yanLuk

private theorem repeated_iff (t : Trigger) : repeated t = true ↔ Intensive t := by
  simp [repeated,Intensive]

private def grade : Phone → Option Form
  | .p .i | .ii => some [.p .e]
  | .p .u | .uu => some [.p .o]
  | .p .«ṛ» | .rr => some [.p .a,.p .r]
  | .p .«ḷ» => some [.p .a,.p .l]
  | _ => none

def Guna (x : Phone) (y : Form) :=
  (x.radical = .i ∧ y = [.p .e]) ∨ (x.radical = .u ∧ y = [.p .o]) ∨
  (x.radical = .«ṛ» ∧ y = [.p .a,.p .r]) ∨ (x.radical = .«ḷ» ∧ y = [.p .a,.p .l])

private theorem grade_iff (x : Phone) (y : Form) : grade x = some y ↔ Guna x y := by
  cases x with
  | p sym => cases sym <;> simp [grade,Guna,Phone.radical,eq_comm]
  | _ => simp [grade,Guna,Phone.radical,eq_comm]

def intensiveGrade (q : Copy) :=
  repeated q.trigger && (q.form.getLast? >>= grade).any (fun ys => tailMenu q [ys])

def GradeSpec (q : Copy) :=
  Intensive q.trigger ∧ ∃ x ys, Guna x ys ∧ FinalEdit q x ys

private theorem final_iff (q : Copy) (x : Phone) (ys : Form) :
    FinalEdit q x ys ↔ q.form.getLast? = some x ∧ tailMenu q [ys] = true := by
  rw [← tail_iff,Bool.and_eq_true,beq_iff_eq]

-- coverage: 7.4.82 | exactGrade | Give final ik of the copy its guṇa under yaṅ and yaṅ-luk.
-- reading: 7.4.82 | exactGrade | Kāśikā limits luk to yaṅ-luk and takes the effective ik vowel at this step, with liquid continuations | Current complete copy, trigger history and proposed result | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactGrade : RuleExact "7.4.82" intensiveGrade GradeSpec := by
  refine ⟨?_,⟨{become with trigger := .yan,out := [.p .bh,.p .o]},by decide⟩,
    ⟨become,by decide⟩⟩
  intro q
  simp only [intensiveGrade,GradeSpec,Bool.and_eq_true,repeated_iff,final_iff,← grade_iff]
  cases h : q.form.getLast? with
  | none => simp
  | some x => cases hg : grade x <;> simp [hg,and_left_comm,and_assoc,exists_and_left]

/-- A short vowel exposed for lengthening after the earlier ordinary
copy operations. The Bālamanoramā takes the target to be the vowel in
the copy. History of augment markers is distinct from the markers of
the following suffix. For an ik already graded by 82 the current
vowel, not its former short value, is presented. -/
structure LengthSite where
  q : Site
  augmentMarkers : List (List Sound)

private def longMate : Phone → Option Phone
  | .p .a => some .aa
  | .p .i => some .ii
  | .p .u => some .uu
  | .p .«ṛ» | .p .«ḷ» => some .rr
  | _ => none

def LengthPair (x y : Phone) :=
  (x = .p .a ∧ y = .aa) ∨ (x = .p .i ∧ y = .ii) ∨
  (x = .p .u ∧ y = .uu) ∨ ((x = .p .«ṛ» ∨ x = .p .«ḷ») ∧ y = .rr)

private theorem long_iff (x y : Phone) : longMate x = some y ↔ LengthPair x y := by
  cases x with
  | p sym => cases sym <;> simp [longMate,LengthPair,eq_comm]
  | _ => simp [longMate,LengthPair]

def intensiveLong (l : LengthSite) :=
  repeated l.q.trigger && !l.augmentMarkers.any (·.contains .k) &&
    oneSite l.q (longMate l.q.focus)

def LengthSpec (l : LengthSite) :=
  Intensive l.q.trigger ∧ (∀ ms ∈ l.augmentMarkers, .k ∉ ms) ∧
    ∃ y, LengthPair l.q.focus y ∧ SiteResult l.q y

private def cookLong : LengthSite :=
  ⟨{trigger := .yan,root := "pac",prior := [.p .p],focus := .p .a,out := [.p .p,.aa]},[]⟩

-- coverage: 7.4.83 | exactLength | Lengthen a short vowel in the intensive copy unless an augment of that copy has k as it.
-- reading: 7.4.83 | exactLength | Bālamanoramā vowel-in-copy reading in yaṅ and yaṅ-luk after ordinary copy changes, retaining the kit veto | Effective vowel site, complete history of copy augment markers, trigger and proposed copy | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.83.htm
theorem exactLength : RuleExact "7.4.83" intensiveLong LengthSpec := by
  refine ⟨?_,⟨cookLong,by decide⟩,⟨{cookLong with augmentMarkers := [[.k]]},by decide⟩⟩
  intro l
  cases h : l.q.trigger <;>
    simp [intensiveLong,LengthSpec,repeated_iff,Intensive,site_iff,h,InScope,long_iff,
      ← Bool.not_eq_true,List.any_eq_true,List.contains_iff_mem,and_assoc]

/-! ## 7.4.84–89

An augment is attached to the right of the copy (k-it). A nasal
continuation records anusvāra and the padāntavat status which permits
later optional parasavarṇa. This is the analysis of the Kāśikā and
Nyāsa at 85, including where the following letter is outside jhal.
The base is the stem as available for this particular operation.
Prior independent nasal loss in yaṅ can thus already have applied.
In 86 the explicit daś citation also forces loss of the n of daṃś
in yaṅ-luk. We retain that change in the same output.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.85.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.87.htm
-/

inductive Extra where
  | sounds (value : Form)
  | anusvara (treatedAsFinal : Bool)
  deriving DecidableEq

structure Augmented where
  copy : Form
  followingCopy : Extra
  marker : Sound
  base : Form
  deriving DecidableEq

structure Insertion where
  trigger : Trigger
  root : String
  copy : Form
  base : Form
  originalVowel : Phone
  out : Augmented

private def attach (q : Insertion) (base : Form) (extra : Extra) :=
  Augmented.mk q.copy extra .k base

private def generate (q : Insertion) (gate : Bool) (base : Form) (xs : List Extra) :=
  (if gate then xs.map (attach q base) else []).contains q.out

def Attached (q : Insertion) (base : Form) (extra : Extra) :=
  q.out.copy = q.copy ∧ q.out.marker = .k ∧ q.out.followingCopy = extra ∧ q.out.base = base

private theorem generate_iff (q : Insertion) (gate : Bool) (base : Form) (xs : List Extra) :
    generate q gate base xs = true ↔ gate = true ∧ ∃ x ∈ xs, Attached q base x := by
  have h (x : Extra) : attach q base x = q.out ↔ Attached q base x := by
    unfold Attached attach
    cases q.out
    simp [eq_comm,and_assoc,and_left_comm,and_comm]
  cases gate <;> simp [generate,List.mem_map,h]

private theorem single_iff (q : Insertion) (gate : Bool) (base : Form) (x : Extra) :
    generate q gate base [x] = true ↔ gate = true ∧ Attached q base x := by
  simp [generate_iff]

def eight (q : Insertion) :=
  generate q (repeated q.trigger &&
    ["vañcu","sraṃsu","dhvaṃsu","bhraṃsu","kas","pat","pad","skand"].contains q.root)
    q.base [.sounds [.p .n,.ii]]

def EightSpec (q : Insertion) :=
  Intensive q.trigger ∧
    (q.root = "vañcu" ∨ q.root = "sraṃsu" ∨ q.root = "dhvaṃsu" ∨ q.root = "bhraṃsu" ∨
     q.root = "kas" ∨ q.root = "pat" ∨ q.root = "pad" ∨ q.root = "skand") ∧
    Attached q q.base (.sounds [.p .n,.ii])

private def fall : Insertion :=
  {trigger := .yan,root := "pat",copy := [.p .p,.p .a],base := [.p .p,.p .a,.p .t],
   originalVowel := .p .a,
   out := ⟨[.p .p,.p .a],.sounds [.p .n,.ii],.k,[.p .p,.p .a,.p .t]⟩}

-- coverage: 7.4.84 | exactEight | Append nīk to the intensive copy of all eight roots from vañcu through skand.
-- reading: 7.4.84 | exactEight | Kāśikā in both yaṅ and yaṅ-luk preserving the long ī and any independent base adjustment | Lexical entry, derivational trigger, current copy and base, proposed attachment | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactEight : RuleExact "7.4.84" eight EightSpec := by
  refine ⟨?_,⟨fall,by decide⟩,⟨{fall with trigger := .lit},by decide⟩⟩
  intro q
  simp [eight,single_iff,EightSpec,repeated_iff,and_assoc]

private def nasalEnding (xs : Form) :=
  xs.getLast?.any [Phone.p .«ṅ»,.p .«ñ»,.p .«ṇ»,.p .n,.p .m].contains

def NasalEnding (xs : Form) :=
  ∃ p x, xs = p ++ [x] ∧
    (x = .p .«ṅ» ∨ x = .p .«ñ» ∨ x = .p .«ṇ» ∨ x = .p .n ∨ x = .p .m)

private theorem nasal_iff (xs : Form) : nasalEnding xs = true ↔ NasalEnding xs := by
  have h : NasalEnding xs ↔ ∃ x, xs.getLast? = some x ∧
      (x = .p .«ṅ» ∨ x = .p .«ñ» ∨ x = .p .«ṇ» ∨ x = .p .n ∨ x = .p .m) := by
    simp only [NasalEnding,List.getLast?_eq_some_iff]
    constructor
    · rintro ⟨p,x,hx,h⟩
      exact ⟨x,⟨p,hx⟩,h⟩
    · rintro ⟨x,⟨p,hx⟩,h⟩
      exact ⟨p,x,hx,h⟩
  rw [h]
  unfold nasalEnding
  cases xs.getLast? <;> simp

def nasalIntensive (q : Insertion) :=
  generate q (repeated q.trigger && q.copy.getLast? == some (.p .a) &&
    q.originalVowel != .aa && nasalEnding q.base) q.base [.anusvara true]

def NasalSpec (q : Insertion) :=
  Intensive q.trigger ∧ (∃ p, q.copy = p ++ [.p .a]) ∧ q.originalVowel ≠ .aa ∧
    NasalEnding q.base ∧ Attached q q.base (.anusvara true)

private def yam : Insertion :=
  {trigger := .yan,root := "yam",copy := [.p .y,.p .a],base := [.p .y,.p .a,.p .m],
   originalVowel := .p .a,
   out := ⟨[.p .y,.p .a],.anusvara true,.k,[.p .y,.p .a,.p .m]⟩}

-- coverage: 7.4.85 | exactNasal | Append nuk realized as anusvāra with pada-edge treatment after copy-final short a when the intensive base ends in a nasal.
-- reading: 7.4.85 | exactNasal | Kāśikā and Nyāsa reject a formerly long ā and preserve the later parasavarṇa option even for non-jhal contact | Original vowel, effective copy, base and trigger, proposed augment with its edge treatment | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactNasal : RuleExact "7.4.85" nasalIntensive NasalSpec := by
  refine ⟨?_,⟨yam,by decide⟩,⟨{yam with originalVowel := .aa},by decide⟩⟩
  intro q
  simp [nasalIntensive,single_iff,NasalSpec,repeated_iff,nasal_iff,
    List.getLast?_eq_some_iff,and_assoc]

private def biteBase (q : Insertion) :=
  if q.root == "daṃś" && q.base == [.p .d,.p .a,.p .n,.p .«ś»]
  then [.p .d,.p .a,.p .«ś»] else q.base

def japa (q : Insertion) :=
  generate q (repeated q.trigger && ["jap","jabh","dah","daṃś","bhañj","paś"].contains q.root)
    (biteBase q) [.anusvara true]

def JapaSpec (q : Insertion) :=
  Intensive q.trigger ∧
  (q.root = "jap" ∨ q.root = "jabh" ∨ q.root = "dah" ∨ q.root = "daṃś" ∨
   q.root = "bhañj" ∨ q.root = "paś") ∧
  ((q.root = "daṃś" ∧ q.base = [.p .d,.p .a,.p .n,.p .«ś»] ∧
      Attached q [.p .d,.p .a,.p .«ś»] (.anusvara true)) ∨
    ((q.root ≠ "daṃś" ∨ q.base ≠ [.p .d,.p .a,.p .n,.p .«ś»]) ∧
      Attached q q.base (.anusvara true)))

private def bite : Insertion :=
  {trigger := .yanLuk,root := "daṃś",copy := [.p .d,.p .a],
   base := [.p .d,.p .a,.p .n,.p .«ś»],originalVowel := .p .a,
   out := ⟨[.p .d,.p .a],.anusvara true,.k,[.p .d,.p .a,.p .«ś»]⟩}

-- coverage: 7.4.86 | exactJapa | Extend nuk to the six roots beginning with jap and remove the n of daṃś even in yaṅ-luk.
-- reading: 7.4.86 | exactJapa | Kāśikā takes daś as a direction to remove the nasal and paś as the sūtra root, with both intensive triggers | Exact lexical entry, copy and current root body, trigger and proposed result at both sites | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactJapa : RuleExact "7.4.86" japa JapaSpec := by
  refine ⟨?_,⟨bite,by decide⟩,⟨{bite with out := {bite.out with base := bite.base}},by decide⟩⟩
  intro q
  by_cases h : q.root = "daṃś" <;>
    by_cases hb : q.base = [.p .d,.p .a,.p .n,.p .«ś»] <;>
      simp [japa,JapaSpec,single_iff,biteBase,repeated_iff,h,hb,and_assoc]

private def carPhal (key : String) := ["car","ñiphalā","phal"].contains key

def CarPhal (key : String) :=
  key = "car" ∨ key = "ñiphalā" ∨ key = "phal"

private theorem carPhal_iff (key : String) : carPhal key = true ↔ CarPhal key := by
  simp [carPhal,CarPhal]

def move (q : Insertion) :=
  generate q (repeated q.trigger && carPhal q.root) q.base [.anusvara true]

def MoveSpec (q : Insertion) :=
  Intensive q.trigger ∧ CarPhal q.root ∧ Attached q q.base (.anusvara true)

private def car : Insertion :=
  {trigger := .yan,root := "car",copy := [.p .c,.p .a],base := [.p .c,.p .a,.p .r],
   originalVowel := .p .a,
   out := ⟨[.p .c,.p .a],.anusvara true,.k,[.p .c,.p .a,.p .r]⟩}

-- coverage: 7.4.87 | exactMove | Add nuk to the intensive copy of car and either phal entry.
-- reading: 7.4.87 | exactMove | Nyāsa distinguishes ñiphalā in splitting from phal in production and includes both, prior to the separate vowel change | Lexical entry, trigger, current copy and base and proposed augment | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.87.htm
theorem exactMove : RuleExact "7.4.87" move MoveSpec := by
  refine ⟨?_,⟨car,by decide⟩,⟨{car with root := "yam"},by decide⟩⟩
  intro q
  simp [move,single_iff,MoveSpec,carPhal_iff,repeated_iff,and_assoc]

/-! At 88 the changed vowel belongs to the part following the copy.
At 89 the same two roots require a following t-initial suffix, even
outside reduplication. The result is the actual base after the u edit,
before any separate treatment of the liquid or a change in length.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.88.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.89.htm
-/

inductive Place where
  | inCopy | rootAfterCopy | simpleRoot | elsewhere
  deriving DecidableEq

structure RootSite where
  root : String
  trigger : Trigger
  place : Place
  beforeVowel : Form
  atVowel : Phone
  afterVowel : Form
  suffix : Option Form := none
  out : Form

private def substituteU (q : RootSite) :=
  carPhal q.root && q.atVowel == .p .a &&
    q.out == (q.beforeVowel ++ [.p .u]) ++ q.afterVowel

def NewU (q : RootSite) :=
  CarPhal q.root ∧ q.atVowel = .p .a ∧ q.out = q.beforeVowel ++ .p .u :: q.afterVowel

private theorem substituteU_iff (q : RootSite) : substituteU q = true ↔ NewU q := by
  simp [substituteU,carPhal_iff,NewU,and_assoc]

def intensiveU (q : RootSite) :=
  repeated q.trigger && q.place == .rootAfterCopy && substituteU q

def IntensiveUSpec (q : RootSite) :=
  Intensive q.trigger ∧ q.place = .rootAfterCopy ∧ NewU q

private def walk : RootSite :=
  {root := "car",trigger := .yan,place := .rootAfterCopy,beforeVowel := [.p .c],
   atVowel := .p .a,afterVowel := [.p .r],out := [.p .c,.p .u,.p .r]}

-- coverage: 7.4.88 | exactIntensiveU | Give the a of car or either phal after the intensive copy short u.
-- reading: 7.4.88 | exactIntensiveU | Kāśikā reads para to exclude the copy itself, in yaṅ and yaṅ-luk. The immediate instruction is short u | Actual root, trigger, site relative to the copy, split stem and proposed result | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactIntensiveU : RuleExact "7.4.88" intensiveU IntensiveUSpec := by
  refine ⟨?_,⟨walk,by decide⟩,⟨{walk with place := .inCopy},by decide⟩⟩
  intro q
  simp [intensiveU,IntensiveUSpec,repeated_iff,substituteU_iff,and_assoc]

def tSuffix (q : RootSite) :=
  [Place.simpleRoot,.rootAfterCopy].contains q.place &&
    (q.suffix.getD []).head? == some (.p .t) && substituteU q

def TSuffixSpec (q : RootSite) :=
  (q.place = .simpleRoot ∨ q.place = .rootAfterCopy) ∧
    (∃ xs, q.suffix = some (.p .t :: xs)) ∧ NewU q

private def walkNoun : RootSite :=
  {walk with trigger := .otherSuffix,place := .simpleRoot,suffix := some [.p .t,.p .i]}

-- coverage: 7.4.89 | exactTSuffix | Substitute short u for the a of car or either phal before a t-initial suffix without requiring an intensive.
-- reading: 7.4.89 | exactTSuffix | Kāśikā and Nyāsa drop the copy and yaṅ restrictions, retaining the same roots and root-vowel operation | Root, site and split stem, effective following suffix if any and proposed result | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactTSuffix : RuleExact "7.4.89" tSuffix TSuffixSpec := by
  refine ⟨?_,⟨walkNoun,by decide⟩,⟨walk,by decide⟩⟩
  intro q
  cases h : q.suffix with
  | none => simp [tSuffix,TSuffixSpec,h]
  | some xs =>
    cases xs <;> simp [tSuffix,TSuffixSpec,h,substituteU_iff,and_assoc]

theorem twoVowelSites :
    intensiveU walk = true ∧ intensiveU walkNoun = false ∧
      tSuffix walk = false ∧ tSuffix walkNoun = true := by decide

end Panini.Certified.RepeatedBase
