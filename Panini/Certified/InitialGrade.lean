import Panini.RuleExact
import Panini.Certified.VrddhiBases
import Panini.Batch.B175

/-!
# Special grades, the causative aorist, perfect and ka

Forms use the SLP1 encoding of VrddhiBases. A query supplies a
grammatical analysis with a focus on a vowel. The left and right
strings exhaust the sounds of the current aṅga around the focus.
A vowel is penultimate exactly when one sound remains on its right.
A consonant cannot itself be a candidate for a vowel quantity change.
The result is the complete changed aṅga at this step, before junction
with the suffix. A rule is tested for its own proposal. More specific
rules have separate queries, so the proposal need not survive a conflict.
-/

namespace Panini.Certified.InitialGrade

open VrddhiBases
open Batch

structure Stem where
  left : Text
  v : Nucleus
  right : Text

def spell (s : Stem) (t : Text) := s.left ++ t ++ s.right
def source (s : Stem) := s.left ++ sound s.v :: s.right

def brief : Nucleus → Char
  | .a | .aa => 'a'
  | .i | .ii | .e | .ai => 'i'
  | .u | .uu | .o | .au => 'u'
  | .r | .rr => 'f'
  | .l => 'x'

def Short (v : Nucleus) (u : Char) : Prop :=
  (v ∈ [.a,.aa] ∧ u = 'a') ∨ (v ∈ [.i,.ii,.e,.ai] ∧ u = 'i') ∨
  (v ∈ [.u,.uu,.o,.au] ∧ u = 'u') ∨ (v ∈ [.r,.rr] ∧ u = 'f') ∨
  (v = .l ∧ u = 'x')

theorem brief_iff (v : Nucleus) (u : Char) : u = brief v ↔ Short v u := by
  cases v <;> simp [Short, brief]

def Reduced (s : Stem) (out : Text) :=
  ∃ u, Short s.v u ∧ out = s.left ++ u :: s.right

theorem reduced_iff (s : Stem) (out : Text) :
    out = spell s [brief s.v] ↔ Reduced s out := by
  simp [Reduced, spell, ← brief_iff]

/-- A primary root denotes the relevant lexical entry, not a secondary
verb with the same last sounds. In particular a yaṅ-luk formation is
a derivative. The effective affix sequence retains the ṇi governing
the stem even after its deletion. In repeated ṇi the earlier dropped
ṇi is not a deleted portion of the nominal or verbal base itself.
The deletion field records sounds lost *from that base* in forming
the ṇi derivative, including consonants deleted together with a vowel.
See Kāśikā at 7.4.1 and Nyāsa at 7.4.2. -/
inductive Origin where
  | root (key : String)
  | derived (key : String)
  | nominal (key : String)
  deriving DecidableEq

inductive Morph where
  | ni | cang | lit | other (key : String)
  deriving DecidableEq

structure Aorist where
  entry : Origin
  stem : Stem
  chain : List Morph
  lost : Text := []
  markers : Text := []
  vedic : Bool := false

structure Trial where
  x : Aorist
  out : Text

def atCang (x : Aorist) :=
  x.stem.right.length == 1 && x.chain.take 2 == [.ni, .cang]

def AtCang (x : Aorist) :=
  (∃ a, x.stem.right = [a]) ∧ ∃ rest, x.chain = .ni :: .cang :: rest

theorem cang_iff (x : Aorist) : atCang x = true ↔ AtCang x := by
  unfold atCang AtCang
  cases x.chain with
  | nil => simp
  | cons h t => cases t <;> simp [List.length_eq_one_iff, and_assoc]

def applyAt (q : Trial) (test : Bool) (slots : List Text) : Bool :=
  atCang q.x && test && (slots.map (spell q.x.stem)).contains q.out

theorem apply_iff (q : Trial) (b : Bool) (slots : List Text) :
    applyAt q b slots = true ↔
      AtCang q.x ∧ b = true ∧ ∃ t ∈ slots, q.out = spell q.x.stem t := by
  simp [applyAt, cang_iff, List.mem_map, eq_comm (a := q.out), and_assoc]

def shorten (q : Trial) := applyAt q true [[brief q.x.stem.v]]

def Shorten (q : Trial) := AtCang q.x ∧ Reduced q.x.stem q.out

def doRoot : Aorist := ⟨.root "kf", ⟨['k'],.aa,['r']⟩,[.ni,.cang],[],[],false⟩

-- coverage: 7.4.1 | exactShorten | Replace the penultimate vowel by its short equivalent in a base before ṇi followed by caṅ.
-- reading: 7.4.1 | exactShorten | Kāśikā takes the upadhā after the independent ṇi operations and before reduplication, prior to the following exceptions | Segmented current aṅga and effective affix history including elided ṇi | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.1.htm
theorem exactShorten : RuleExact "7.4.1" shorten Shorten := by
  refine ⟨fun q => ?_, ⟨⟨doRoot,"kar".toList⟩, by decide⟩,
    ⟨⟨{doRoot with chain := [.ni,.other "Sap"]},"kar".toList⟩, by decide⟩⟩
  simp [shorten, apply_iff, Shorten, reduced_iff]

example : shorten ⟨{doRoot with stem := ⟨['k'],.aa,"Nkz".toList⟩},"kaNkz".toList⟩ = false :=
  by decide

def blocked (x : Aorist) :=
  x.lost.any ("aAiIuUfFx".toList.contains ·) ||
    x.entry == .root "SAsu" || x.markers.contains 'f'

def protection (q : Trial) := applyAt q (blocked q.x) [[sound q.x.stem.v]]

def Protection (q : Trial) :=
  AtCang q.x ∧ ((∃ v ∈ q.x.lost, v ∈ "aAiIuUfFx".toList) ∨
    q.x.entry = .root "SAsu" ∨ 'f' ∈ q.x.markers) ∧ q.out = source q.x.stem

def garland : Aorist := {doRoot with entry := .nominal "mAlA", stem := ⟨['m'],.aa,['l']⟩, lost := ['A']}

-- coverage: 7.4.2 | exactProtection | Preserve the penult in the caṅ environment for ak loss, śāsu in instruction or a root with ṛ as marker.
-- reading: 7.4.2 | exactProtection | Kāśikā and Nyāsa include both simple ak deletion and loss of a longer part containing ak | Current aṅga, deleted base material, resolved entry, it markers and effective sequence | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.2.htm
theorem exactProtection : RuleExact "7.4.2" protection Protection := by
  refine ⟨fun q => ?_, ⟨⟨garland, "mAl".toList⟩, by decide⟩,
    ⟨⟨{garland with lost := ['n']}, "mAl".toList⟩, by decide⟩⟩
  simp [protection, apply_iff, Protection, blocked, List.any_eq_true, spell, source, or_assoc]

def alternants : List Origin :=
  ["BrAj","BAs","BAz","dIp","jIv","mIl","pIq"].map Origin.root

def shine (q : Trial) := applyAt q (alternants.contains q.x.entry)
  [[brief q.x.stem.v], [sound q.x.stem.v]]

def Shine (q : Trial) :=
  AtCang q.x ∧ (q.x.entry = .root "BrAj" ∨ q.x.entry = .root "BAs" ∨
    q.x.entry = .root "BAz" ∨ q.x.entry = .root "dIp" ∨ q.x.entry = .root "jIv" ∨
    q.x.entry = .root "mIl" ∨ q.x.entry = .root "pIq") ∧
  (Reduced q.x.stem q.out ∨ q.out = source q.x.stem)

def lamp : Aorist := {doRoot with entry := .root "dIp", stem := ⟨['d'],.ii,['p']⟩}

-- coverage: 7.4.3 | exactShine | Offer both shortening and retention of the penult for all seven listed bases in the ṇi and caṅ sequence.
-- reading: 7.4.3 | exactShine | Kāśikā rejects the ṛ markers on bhrāj and bhās and treats the kāṇyādi extension as a separate supplement | Resolved entry, focused aṅga and affix history | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.3.htm
theorem exactShine : RuleExact "7.4.3" shine Shine := by
  refine ⟨fun q => ?_, ⟨⟨lamp, "dip".toList⟩, by decide⟩, ⟨⟨doRoot,"kAr".toList⟩, by decide⟩⟩
  simp only [shine, apply_iff, Shine, alternants, List.contains_iff_mem, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or,
    exists_eq_left, reduced_iff]
  simp [spell, source]

example : shine ⟨lamp, "dIp".toList⟩ = true := by decide


/-! In 7.4.4 the output includes the reduplicant. Its other material
comes from independent reduplication of the original root by
sthānivadbhāva. The two special changes are obligatory together. -/

structure Double where
  x : Aorist
  copy : Stem
  doubled : Text

def drink (q : Double) :=
  atCang q.x && q.x.entry == .root "pA.drink" &&
    q.doubled == spell q.copy ['I'] ++ spell q.x.stem []

def Drink (q : Double) :=
  AtCang q.x ∧ q.x.entry = .root "pA.drink" ∧
  q.doubled = q.copy.left ++ 'I' :: (q.copy.right ++ q.x.stem.left ++ q.x.stem.right)

def drinking : Double :=
  ⟨{doRoot with entry := .root "pA.drink", stem := ⟨['p'],.aa,['y']⟩},
   ⟨['p'],.aa,[]⟩, "pIpy".toList⟩

-- coverage: 7.4.4 | exactDrink | Delete the penult of pā in drinking before ṇi and caṅ and give the reduplicant long ī in the same result.
-- reading: 7.4.4 | exactDrink | Kāśikā and Nyāsa on pibati exclude the protective root and yaṅ-luk and take both substitutions together | Primary lexical identity, aṅga after yuk, effective affixes and independently analyzed reduplicant | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.4.htm
theorem exactDrink : RuleExact "7.4.4" drink Drink := by
  refine ⟨fun q => ?_, ⟨drinking, by decide⟩,
    ⟨{drinking with doubled := "pIpAy".toList}, by decide⟩⟩
  simp [Drink, drink, cang_iff, spell, and_assoc]

example : drink {drinking with doubled := "pipy".toList} = false ∧
    drink {drinking with x := {drinking.x with entry := .root "pA.guard"}} = false :=
  by decide

def stand (q : Trial) := applyAt q (q.x.entry == .root "sTA") [['i']]

def Stand (q : Trial) :=
  AtCang q.x ∧ q.x.entry = .root "sTA" ∧ q.out = q.x.stem.left ++ 'i' :: q.x.stem.right

def standing : Aorist := {doRoot with entry := .root "sTA", stem := ⟨['s','T'],.aa,['p']⟩}

-- coverage: 7.4.5 | exactStand | Substitute short i for the upadhā of sthā before ṇi and caṅ.
-- reading: 7.4.5 | exactStand | Kāśikā on tiṣṭhati and Tattvabodhinī on excluding the intensive with yaṅ-luk | Current lexical entry, aṅga after puk and affix history | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.5.htm
theorem exactStand : RuleExact "7.4.5" stand Stand := by
  refine ⟨fun q => ?_, ⟨⟨standing,"sTip".toList⟩, by decide⟩,
    ⟨⟨{standing with entry := .derived "tAsTA"},"sTip".toList⟩, by decide⟩⟩
  simp [stand, apply_iff, Stand, spell]

def smell (q : Trial) := applyAt q (q.x.entry == .root "GrA") [['i'],[brief q.x.stem.v]]

def Smell (q : Trial) :=
  AtCang q.x ∧ q.x.entry = .root "GrA" ∧
    (q.out = q.x.stem.left ++ 'i' :: q.x.stem.right ∨ Reduced q.x.stem q.out)

def smelling : Aorist := {doRoot with entry := .root "GrA", stem := ⟨['G','r'],.aa,['p']⟩}

-- coverage: 7.4.6 | exactSmell | Allow short i or the regular shortening of the penult of ghrā in the ṇi and caṅ sequence.
-- reading: 7.4.6 | exactSmell | Kāśikā on jighrati gives both ghrip and ghrap, carrying the operation of 5 optionally | Current root, aṅga after puk and effective affix sequence | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.6.htm
theorem exactSmell : RuleExact "7.4.6" smell Smell := by
  refine ⟨fun q => ?_, ⟨⟨smelling,"Grip".toList⟩, by decide⟩,
    ⟨⟨smelling,"GrAp".toList⟩, by decide⟩⟩
  simp [smell, apply_iff, Smell, or_and_right, exists_or, ← reduced_iff, spell]

example : smell ⟨smelling,"Grap".toList⟩ = true := by decide

/-! These two rules inspect the original penultimate vocalic r before
the treatments they displace. Nyāsa identifies the alternatives by
their sources, respectively 7.1.101, 7.3.86 and 7.2.114. These are
competing derivations supplied independently of the caṅ option.
Their immediate ir, ar or ār is shown before separate lengthening.
The ordinary option is queried prior to the Vedic override. -/

inductive Rival where
  | iSubstitution | guna | vrddhi
  deriving DecidableEq

def rivalText : Rival → Text
  | .iSubstitution => ['i','r']
  | .guna => ['a','r']
  | .vrddhi => ['A','r']

def RivalGrade (p : Rival) (q : Trial) :=
  (p = .iSubstitution ∧ q.out = q.x.stem.left ++ 'i' :: 'r' :: q.x.stem.right) ∨
  (p = .guna ∧ q.out = q.x.stem.left ++ 'a' :: 'r' :: q.x.stem.right) ∨
  (p = .vrddhi ∧ q.out = q.x.stem.left ++ 'A' :: 'r' :: q.x.stem.right)

theorem rival_iff (p : Rival) (q : Trial) :
    q.out = spell q.x.stem (rivalText p) ↔ RivalGrade p q := by
  cases p <;> simp [RivalGrade,rivalText,spell]

def atLiquid (x : Aorist) := [Nucleus.r,.rr].contains x.stem.v

def Liquid (q : Trial) := AtCang q.x ∧ (q.x.stem.v = .r ∨ q.x.stem.v = .rr)

def rChoice (p : Rival × Trial) :=
  applyAt p.2 (atLiquid p.2.x) [['f'],rivalText p.1]

def RChoice (p : Rival × Trial) :=
  Liquid p.2 ∧ (p.2.out = p.2.x.stem.left ++ 'f' :: p.2.x.stem.right ∨ RivalGrade p.1 p.2)

def turn : Aorist := {doRoot with entry := .root "vft", stem := ⟨['v'],.r,['t']⟩}

-- coverage: 7.4.7 | exactRChoice | Allow short ṛ at either ṛ or ṝ in the penult before ṇi and caṅ, alternatively retaining the independent grade.
-- reading: 7.4.7 | exactRChoice | Kāśikā and Nyāsa treat ṛ as overriding ir, ar or ār optionally, before the Vedic specialization | Pre-grade aṅga, effective affixes and competing substitution from the ordinary ṇi derivation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.7.htm
theorem exactRChoice : RuleExact "7.4.7" rChoice RChoice := by
  refine ⟨fun p => ?_, ⟨(.guna,⟨turn,"vft".toList⟩), by decide⟩,
    ⟨(.guna,⟨turn,"vArt".toList⟩), by decide⟩⟩
  simp only [rChoice, apply_iff, RChoice, List.mem_cons, List.not_mem_nil, or_false,
    or_and_right, exists_or, exists_eq_left, rival_iff]
  simp [atLiquid, Liquid, spell, and_assoc]

def rVedic (q : Trial) := applyAt q (atLiquid q.x && q.x.vedic) [['f']]

def RVedic (q : Trial) :=
  Liquid q ∧ q.x.vedic = true ∧ q.out = q.x.stem.left ++ 'f' :: q.x.stem.right

def grow : Aorist :=
  {turn with entry := .root "vfD", stem := ⟨['v'],.r,['D']⟩, vedic := true}

-- coverage: 7.4.8 | exactRVedic | Require short ṛ for the vocalic-r penult before ṇi and caṅ in the Vedic register.
-- reading: 7.4.8 | exactRVedic | Kāśikā makes the preceding substitution mandatory in chandas, retaining neither grade nor long ṝ | Pre-grade aṅga, register and effective affixes | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.8.htm
theorem exactRVedic : RuleExact "7.4.8" rVedic RVedic := by
  refine ⟨fun q => ?_, ⟨⟨grow,"vfD".toList⟩, by decide⟩,
    ⟨⟨grow,"varD".toList⟩, by decide⟩⟩
  simp [rVedic, apply_iff, atLiquid, RVedic, Liquid, spell, and_assoc]

example : rChoice (.guna,⟨grow,"varD".toList⟩) = true ∧
    rVedic ⟨{grow with vedic := false},"vfD".toList⟩ = false ∧
    (let x := {turn with stem := ⟨['k'],.rr,['t']⟩, entry := .root "kFt"}
     rChoice (.iSubstitution,⟨x,"kft".toList⟩) = true ∧
     rChoice (.iSubstitution,⟨x,"kirt".toList⟩) = true) := by decide


/-! ## Perfect

These operations see the root before reduplication, unprefixed.
The entry and the actual next formative are separate. The marks
include effective markers, so a transferred kit or an effective ṇit
is visible. A vṛddhi site by 7.2.115 has priority with a final vowel.
In particular that exception does not cover the medial ṛ of ṛcch.
-/

structure Perfect where
  entry : Origin
  stem : Stem
  next : Morph
  marks : Text

structure Result where
  base : Text
  suppressCopy : Bool := false
  deriving DecidableEq

structure Question where
  x : Perfect
  proposed : Result

def perfectRun (q : Question) (b : Bool) (choices : List Result) :=
  q.x.next == .lit && b && choices.contains q.proposed

def Returned (q : Question) (txt : Text) (suppress := false) :=
  q.proposed.base = txt ∧ q.proposed.suppressCopy = suppress

theorem perfect_iff (q : Question) (b : Bool) (choices : List Result) :
    perfectRun q b choices = true ↔
    q.x.next = .lit ∧ b = true ∧ q.proposed ∈ choices := by
  simp [perfectRun, and_assoc]

theorem return_iff (q : Question) (t : Text) (b : Bool) :
    q.proposed = ⟨t,b⟩ ↔ Returned q t b := by
  rcases q with ⟨_,⟨_,_⟩⟩
  simp [Returned]

def protect (q : Question) :=
  perfectRun q (q.x.entry == .root "deN.guard") [⟨"digi".toList,true⟩]

def Protect (q : Question) :=
  q.x.entry = .root "deN.guard" ∧ q.x.next = .lit ∧ Returned q ['d','i','g','i'] true

def guardian : Perfect := ⟨.root "deN.guard", ⟨['d'],.e,[]⟩,.lit,[]⟩

-- coverage: 7.4.9 | exactProtect | Supply digi without reduplication for deṅ in protection when directly followed by liṭ.
-- reading: 7.4.9 | exactProtect | Kāśikā and Nyāsa identify the protective deṅ under dayati, excluding daya in donation and suppressing the ordinary copy | Lexical entry and immediately following formative, before the glide change in digye | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.9.htm
theorem exactProtect : RuleExact "7.4.9" protect Protect := by
  refine ⟨fun q => ?_, ⟨⟨guardian,⟨"digi".toList,true⟩⟩, by decide⟩,
    ⟨⟨guardian,⟨"digi".toList,false⟩⟩, by decide⟩⟩
  simp [protect, perfect_iff, Protect, return_iff, and_left_comm, String.toList]

def stronger (x : Perfect) := x.stem.right.isEmpty && x.marks.any (fun c => c == 'Y' || c == 'R')

def Stronger (x : Perfect) :=
  x.stem.right = [] ∧ ('Y' ∈ x.marks ∨ 'R' ∈ x.marks)

theorem stronger_iff (x : Perfect) : stronger x = true ↔ Stronger x := by
  simp [stronger, Stronger, List.any_eq_true, and_or_left, exists_or]

def cluster : Text → Bool
  | h :: k :: _ => B175.consonants.contains h && B175.consonants.contains k
  | _ => false

def Cluster (s : Text) :=
  ∃ h ∈ B175.consonants, ∃ k ∈ B175.consonants, ∃ rest, s = h :: k :: rest

theorem cluster_iff (s : Text) : cluster s = true ↔ Cluster s := by
  match s with
  | [] | [_] | _ :: _ :: _ => simp [Cluster, cluster]

def ar (q : Question) : Result := ⟨spell q.x.stem ['a','r'],false⟩

def Guna (q : Question) :=
  Returned q (q.x.stem.left ++ 'a' :: 'r' :: q.x.stem.right)

theorem ar_iff (q : Question) : q.proposed = ar q ↔ Guna q := by
  simp [ar, Guna, return_iff, spell]

def onsetGrade (q : Question) :=
  perfectRun q (!stronger q.x && cluster q.x.stem.left && q.x.stem.v == .r &&
    q.x.stem.right.isEmpty) [ar q]

def OnsetGrade (q : Question) :=
  q.x.next = .lit ∧ ¬Stronger q.x ∧ Cluster q.x.stem.left ∧
    q.x.stem.v = .r ∧ q.x.stem.right = [] ∧ Guna q

def remember : Perfect := ⟨.root "smf", ⟨['s','m'],.r,[]⟩,.lit,['k']⟩

-- coverage: 7.4.10 | exactOnsetGrade | Turn final ṛ of a cluster-initial base into ar before liṭ even with kit, yielding to priority vṛddhi.
-- reading: 7.4.10 | exactOnsetGrade | Kāśikā and Nyāsa take the initial cluster before reduplication, leaving the suṭ-kṛ extension to the separate supplement | Segmented unprefixed base, immediate formative and effective markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.10.htm
theorem exactOnsetGrade : RuleExact "7.4.10" onsetGrade OnsetGrade := by
  refine ⟨fun q => ?_, ⟨⟨remember,⟨"smar".toList,false⟩⟩, by decide⟩,
    ⟨⟨{remember with marks := ['R']},⟨"smar".toList,false⟩⟩, by decide⟩⟩
  simp [onsetGrade, perfect_iff, OnsetGrade, ← stronger_iff, cluster_iff, ar_iff, and_assoc]

/-- The printed negative in the opening gloss of the online Kāśikā
conflicts with its examples and its own assertion of a guṇa grant.
Follow the affirmative analysis in Nyāsa. The surface c of ṛcch
has already arisen from tuk under 6.1.73. -/
def lexGrade (q : Question) :=
  let s := q.x.stem
  let hit := (s.v == .rr && s.right.isEmpty) ||
    (s.left.isEmpty && s.v == .r &&
     ((q.x.entry == .root "fcC" && s.right == ['c','C']) ||
      (q.x.entry == .root "f" && s.right.isEmpty)))
  perfectRun q (!stronger q.x && hit) [ar q]

def LexGrade (q : Question) :=
  q.x.next = .lit ∧ ¬Stronger q.x ∧
    ((q.x.stem.v = .rr ∧ q.x.stem.right = []) ∨
      (q.x.stem.left = [] ∧ q.x.stem.v = .r ∧
        ((q.x.entry = .root "fcC" ∧ q.x.stem.right = ['c','C']) ∨
        (q.x.entry = .root "f" ∧ q.x.stem.right = [])))) ∧ Guna q

def reachRoot : Perfect := ⟨.root "fcC",⟨[],.r,['c','C']⟩,.lit,['R']⟩

-- coverage: 7.4.11 | exactLexGrade | Give ar before liṭ for ṛcch, the single root ṛ and all final ṝ bases outside overriding vṛddhi.
-- reading: 7.4.11 | exactLexGrade | Nyāsa takes the affirmative guṇa reading of the Kāśikā examples, before the optional short substitute of 12 | Root identity, focused base including tuk, actual perfect suffix analysis and effective markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.11.htm
theorem exactLexGrade : RuleExact "7.4.11" lexGrade LexGrade := by
  refine ⟨fun q => ?_, ⟨⟨reachRoot,⟨"arcC".toList,false⟩⟩, by decide⟩,
    ⟨⟨remember,⟨"smar".toList,false⟩⟩, by decide⟩⟩
  simp [lexGrade, perfect_iff, LexGrade, ← stronger_iff, ar_iff, and_assoc]

def breakRoot : Perfect := ⟨.root "SF.hurt",⟨['S'],.rr,[]⟩,.lit,['k']⟩

def breakChoice (q : Question) :=
  let s := q.x.stem
  perfectRun q (!stronger q.x && q.x.marks.contains 'k' &&
    [.root "SF.hurt",.root "dF.split",.root "pF.fillGuard"].contains q.x.entry &&
    s.v == .rr && s.right.isEmpty) [⟨spell s ['f'],false⟩, ar q]

def BreakChoice (q : Question) :=
  q.x.next = .lit ∧ ¬Stronger q.x ∧ 'k' ∈ q.x.marks ∧
    (q.x.entry = .root "SF.hurt" ∨ q.x.entry = .root "dF.split" ∨
      q.x.entry = .root "pF.fillGuard") ∧ q.x.stem.v = .rr ∧ q.x.stem.right = [] ∧
    (Returned q (q.x.stem.left ++ ['f']) ∨ Guna q)

-- coverage: 7.4.12 | exactBreakChoice | For śṝ, dṝ and pṝ allow short ṛ beside ar in the kit perfect guṇa context.
-- reading: 7.4.12 | exactBreakChoice | Bālamanoramā restricts the option to kit liṭ and Nyāsa takes short ṛ to the exclusion of independent i and u treatments | Lexical entries, focused aṅga, next formative and effective markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.12.htm
theorem exactBreakChoice : RuleExact "7.4.12" breakChoice BreakChoice := by
  refine ⟨fun q => ?_, ⟨⟨breakRoot,⟨"Sf".toList,false⟩⟩, by decide⟩,
    ⟨⟨breakRoot,⟨"Sir".toList,false⟩⟩, by decide⟩⟩
  by_cases h : q.x.stem.right = [] <;>
    simp [breakChoice, perfect_iff, BreakChoice, ← stronger_iff, ar_iff, return_iff,
      spell, h, and_assoc]

example : lexGrade ⟨breakRoot,⟨"Sar".toList,false⟩⟩ = true ∧
    breakChoice ⟨breakRoot,⟨"Sar".toList,false⟩⟩ = true ∧
    breakChoice ⟨{breakRoot with marks := []},⟨"Sf".toList,false⟩⟩ = false := by decide


/-! ## The ka exponent

Here the actual affix is visible together with its marker-free
exponent. In particular kan can have the same exponent as ka. For
kap the operation is tested on the final constituent, before the
enclosing compound has been made. This accounts for the absence of
a separate 1.2.48 change in Kāśikā. -/

inductive KaKind where
  | kap | unadi (key : String) | other (key : String)
  deriving DecidableEq

inductive Formation where
  | ap (suffix : String)
  | other (entry : Origin)
  deriving DecidableEq

structure Nominal where
  stem : Stem
  sourceType : Formation
  affix : KaKind
  exponent : Text
  out : Text

def anFinal (q : Nominal) :=
  q.stem.right.isEmpty && "aAiIuU".toList.contains (sound q.stem.v)

def AnFinal (q : Nominal) :=
  q.stem.right = [] ∧ q.stem.v ∈ [.a,.aa,.i,.ii,.u,.uu]

theorem an_iff (q : Nominal) : anFinal q = true ↔ AnFinal q := by
  cases h : q.stem.v <;> simp [anFinal, h, AnFinal, sound, String.toList]

def ka (q : Nominal) :=
  let rare := q.affix == .unadi "kan" &&
    [.other (.root "rA"),.other (.root "DA")].contains q.sourceType
  q.exponent == ['k','a'] && anFinal q && !rare && q.out == spell q.stem [brief q.stem.v]

def Ka (q : Nominal) :=
  q.exponent = ['k','a'] ∧ AnFinal q ∧
    (q.affix = .unadi "kan" → q.sourceType ≠ .other (.root "rA") ∧
      q.sourceType ≠ .other (.root "DA")) ∧ Reduced q.stem q.out

def girl : Nominal :=
  ⟨⟨"kumAr".toList,.ii,[]⟩, .other (.derived "kumArI"), .other "kan", ['k','a'],
    "kumAri".toList⟩

-- coverage: 7.4.13 | exactKa | Shorten a final vowel of the first aṇ class before ka including marked forms, except the rāka and dhāka uṇādi cases.
-- reading: 7.4.13 | exactKa | Kāśikā and Nyāsa use the first ṇ and include kan, with the uṇādi irregularities and prior to the kap override | Base analysis, final sounds, exact suffix family and marker-free exponent | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.13.htm
theorem exactKa : RuleExact "7.4.13" ka Ka := by
  refine ⟨fun q => ?_, ⟨girl, by decide⟩,
    ⟨⟨⟨['r'],.aa,[]⟩,.other (.root "rA"),.unadi "kan",['k','a'],['r','a']⟩, by decide⟩⟩
  by_cases h : q.affix = .unadi "kan" <;> simp [ka, Ka, an_iff, reduced_iff, and_assoc, h]

def kap (q : Nominal) :=
  q.affix == .kap && anFinal q && q.out == spell q.stem [sound q.stem.v]

def Kap (q : Nominal) :=
  q.affix = .kap ∧ AnFinal q ∧ q.out = source q.stem

def many : Nominal := {girl with affix := .kap, out := "kumArI".toList}

-- coverage: 7.4.14 | exactKap | Preserve final aṇ before the technical kap even when an ordinary ka would trigger shortening.
-- reading: 7.4.14 | exactKap | Kāśikā on the compound-final suffix before compounding, prior to the following āp option | Aṅga segmentation and technical affix identity | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.14.htm
theorem exactKap : RuleExact "7.4.14" kap Kap := by
  refine ⟨fun q => ?_, ⟨many, by decide⟩,
    ⟨{many with out := "kumAri".toList}, by decide⟩⟩
  simp [kap, Kap, an_iff, spell, source, and_assoc]

def apOrigin : Formation → Bool
  | .ap _ => true
  | _ => false

theorem ap_iff (f : Formation) : apOrigin f = true ↔ ∃ s, f = .ap s := by
  cases f <;> simp [apOrigin]

def apChoice (q : Nominal) :=
  q.affix == .kap && apOrigin q.sourceType && q.stem.v == .aa &&
    q.stem.right.isEmpty && [source q.stem,spell q.stem [brief q.stem.v]].contains q.out

def ApChoice (q : Nominal) :=
  q.affix = .kap ∧ (∃ p, q.sourceType = .ap p) ∧ q.stem.v = .aa ∧
  q.stem.right = [] ∧ (q.out = q.stem.left ++ ['A'] ∨ q.out = q.stem.left ++ ['a'])

def bed : Nominal :=
  ⟨⟨"Kawv".toList,.aa,[]⟩,.ap "wAp",.kap,['k','a'],"Kawva".toList⟩

-- coverage: 7.4.15 | exactApChoice | For an āp-final base before kap choose either retained ā or shortened a.
-- reading: 7.4.15 | exactApChoice | Kāśikā makes the prohibition optional specifically on āp-final bases | Aṅga with its feminine suffix classification and the following affix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.15.htm
theorem exactApChoice : RuleExact "7.4.15" apChoice ApChoice := by
  refine ⟨fun q => ?_, ⟨bed, by decide⟩,
    ⟨{bed with sourceType := .other (.nominal "other")}, by decide⟩⟩
  by_cases h : q.stem.v = .aa <;> by_cases u : q.stem.right = [] <;>
    simp [apChoice, ApChoice, ap_iff, h, u, spell, source, sound, brief, and_assoc]

example : apChoice {bed with out := "KawvA".toList} = true ∧
    apChoice many = false ∧
    ka {girl with stem := ⟨['g'],.o,[]⟩, out := ['g','u']} = false := by decide


/-! ## 7.3.4 and the exceptions to insertion

Reuse the first-vowel operation of VrddhiBases. The lexical analysis
names the whole targeted constituent as well as its initial lexical
unit (before stem-final changes) and its remaining units. Thus śvan
can be identified in śva-bhastra, and svapati is distinct from an
unrelated word with the same first few letters. Segmental changes
are made in the actually supplied spelling of the whole constituent.
As in 7.3.3, grade eligibility and placement precede these rules.
-/

inductive Use where
  | reciprocal | ordinaryConduct | other
  deriving DecidableEq

structure Initial where
  first : String
  others : List String
  whole : String
  member : Member
  affix : Affix
  out : Text
  use : Use := .other
  padaBreak : Bool := false
  exponent : Text := []
  past : List String := []

def doors : List String :=
  ["dvAra","svara","vyalkaSa","svasti","svar","sPyakfta","svAdumfdu","Svan","sva"]

def Doors (s : String) :=
  s = "dvAra" ∨ s = "svara" ∨ s = "vyalkaSa" ∨ s = "svasti" ∨ s = "svar" ∨
  s = "sPyakfta" ∨ s = "svAdumfdu" ∨ s = "Svan" ∨ s = "sva"

theorem doors_iff (s : String) : doors.contains s = true ↔ Doors s := by
  simp [doors, Doors]

def insertRun (q : Initial) :=
  marked q.affix && doors.contains q.first && aic q.member == some q.out

def Insert (q : Initial) :=
  Marked q.affix ∧ Doors q.first ∧ AtGlide q.member q.out

def doorGuard : Initial :=
  {first := "dvAra", others := ["pAla"], whole := "dvArapAla",
   member := ⟨['d','v'],.aa,"rapAla".toList⟩, affix := ⟨.taddhita,['R'],"aR"⟩,
   out := "dOvArapAla".toList}

-- coverage: 7.3.4 | exactInsert | Insert ai before y or au before v in place of initial grade for dvārādi and bases beginning with those entries.
-- reading: 7.3.4 | exactInsert | Kāśikā enumerates nine entries including svara and svar, with tadādi extension even without a pada boundary | First lexical unit, segmented grading target with full remaining material and marked taddhita | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.4.htm
theorem exactInsert : RuleExact "7.3.4" insertRun Insert := by
  refine ⟨fun q => ?_, ⟨doorGuard, by decide⟩,
    ⟨{doorGuard with out := "dvArapAla".toList}, by decide⟩⟩
  simp [insertRun, Insert, marked_iff, doors, Doors, aic_iff, and_assoc]

def restored (q : Initial) (criterion : Bool) :=
  marked q.affix && criterion && (aic q.member).isSome && q.out == render true q.member

def Restored (q : Initial) :=
  Marked q.affix ∧ (∃ t, AtGlide q.member t) ∧ Reads true q.member q.out

theorem restore_iff (q : Initial) (b : Bool) :
    restored q b = true ↔ b = true ∧ Restored q := by
  cases h : aic q.member <;>
    simp [restored, Restored, marked_iff, ← aic_iff, h, render_iff, and_assoc, and_left_comm]

/-- The semantic prohibition addresses the entire reciprocal use,
including the feminine ṇac formation followed by añ. The latter is
the example in Kāśikā, not a restriction in the wording. -/
def mutualRun (q : Initial) :=
  restored q (q.use == .reciprocal && (q.padaBreak || doors.contains q.first ||
    q.whole == "nyagroDa"))

def Mutual (q : Initial) :=
  q.use = .reciprocal ∧ (q.padaBreak = true ∨ Doors q.first ∨ q.whole = "nyagroDa") ∧
    Restored q

def shout : Initial :=
  {first := "vi", others := ["ava","kroSa"], whole := "vyavakroSa",
   member := ⟨['v','y'],.a,"vakroSa".toList⟩, affix := ⟨.taddhita,['Y'],"aY"⟩,
   use := .reciprocal, past := ["Rac"], padaBreak := true, out := "vyAvakroSa".toList}

-- coverage: 7.3.6 | exactMutual | In a reciprocal action cancel both the prospective glide insertion and the bar to normal grade, giving first-vowel vṛddhi.
-- reading: 7.3.6 | exactMutual | Kāśikā and Nyāsa on karmavyatihāra as the semantic restriction, illustrated by ṇac followed by añ | Target, lexical constituents, sense of the formation, pada boundary and taddhita markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.6.htm
theorem exactMutual : RuleExact "7.3.6" mutualRun Mutual := by
  refine ⟨fun q => ?_, ⟨shout, by decide⟩, ⟨{shout with use := .other}, by decide⟩⟩
  simp [mutualRun, Mutual, restore_iff, doors, Doors, or_assoc, and_assoc]

def welcomes (q : Initial) :=
  restored q (["svAgata","svaDvara","svaNga","vyaNga","vyaqa","svapati"].contains q.whole ||
    (q.whole == "vyavahAra" && q.use == .ordinaryConduct))

def Welcomes (q : Initial) :=
  (q.whole = "svAgata" ∨ q.whole = "svaDvara" ∨ q.whole = "svaNga" ∨
    q.whole = "vyaNga" ∨ q.whole = "vyaqa" ∨ q.whole = "svapati" ∨
    (q.whole = "vyavahAra" ∧ q.use = .ordinaryConduct)) ∧ Restored q

def conduct : Initial :=
  {shout with
    whole := "vyavahAra", others := ["ava","hAra"], past := ["GaY"],
    member := ⟨['v','y'],.a,"vahAra".toList⟩, affix := ⟨.taddhita,['k'],"Wak"⟩,
    use := .ordinaryConduct, out := "vyAvahAra".toList}

-- coverage: 7.3.7 | exactWelcomes | Restore ordinary first-vowel grade for the seven svāgatādi entries including vyavahāra in its conventional conduct sense.
-- reading: 7.3.7 | exactWelcomes | Kāśikā includes svapati despite the lack of a pada-final v and distinguishes vyavahāra here from the reciprocal use of 6 | Whole lexical item, sense, current first-vowel segmentation and affix markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.7.htm
theorem exactWelcomes : RuleExact "7.3.7" welcomes Welcomes := by
  refine ⟨fun q => ?_, ⟨conduct, by decide⟩,
    ⟨{conduct with use := .reciprocal}, by decide⟩⟩
  simp [welcomes, Welcomes, restore_iff, or_assoc]

def dog (q : Initial) := q.first == "Svan" && !q.others.isEmpty

def Dog (q : Initial) := q.first = "Svan" ∧ q.others ≠ []

theorem dog_iff (q : Initial) : dog q = true ↔ Dog q := by simp [dog, Dog]

/-- Follow Nyāsa on the indicative use of iñ. The current
marker-free exponent includes substitutions such as ika for ṭhañ.
An inner iñ can govern even if its segment will be lost before
the newly attached taddhita. The history is in attachment order. -/
def dogGrade (q : Initial) :=
  restored q (dog q && (q.affix.key == "iY" || q.exponent.head? == some 'i' ||
    q.past.getLast? == some "iY"))

def DogGrade (q : Initial) :=
  Dog q ∧ (q.affix.key = "iY" ∨ (∃ t, q.exponent = 'i' :: t) ∨
    (∃ u, q.past = u ++ ["iY"])) ∧ Restored q

def bellows : Initial :=
  {first := "Svan", others := ["Bastra"], whole := "SvaBastra",
   member := ⟨['S','v'],.a,"Bastra".toList⟩, affix := ⟨.taddhita,['Y'],"iY"⟩,
   out := "SvABastra".toList, exponent := ['i']}

-- coverage: 7.3.8 | exactDogGrade | Restore ordinary grade for a śvan-first compound under iñ, i-initial taddhitas and a further taddhita on an iñ derivative.
-- reading: 7.3.8 | exactDogGrade | Nyāsa interprets iñ as indicative of initial i and retains the iñ-final analysis before deletion in secondary derivation | Lexical compound members, effective taddhita, exponent and prior affix history | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.8.htm
theorem exactDogGrade : RuleExact "7.3.8" dogGrade DogGrade := by
  refine ⟨fun q => ?_, ⟨bellows, by decide⟩,
    ⟨{bellows with out := "SOvaBastra".toList}, by decide⟩⟩
  cases h : q.exponent <;>
    simp [dogGrade, DogGrade, restore_iff, dog_iff, List.getLast?_eq_some_iff, h,
      and_assoc, or_assoc]

def dogPaw (q : Initial) :=
  let hit := q.first == "Svan" && q.others.getLast? == some "pada"
  hit && (restored q true || insertRun q)

def DogPaw (q : Initial) :=
  q.first = "Svan" ∧ (∃ xs, q.others = xs ++ ["pada"]) ∧ (Restored q ∨ Insert q)

def paw : Initial :=
  {bellows with
    others := ["pada"], whole := "Svapada",
    member := ⟨['S','v'],.a,"pada".toList⟩, exponent := ['a'],
    affix := ⟨.taddhita,['R'],"aR"⟩, out := "SvApada".toList}

-- coverage: 7.3.9 | exactDogPaw | In a compound beginning with śvan and ending with the word pada permit either ordinary grade or au insertion.
-- reading: 7.3.9 | exactDogPaw | Kāśikā and Bālamanoramā include aṇ, without carrying the iñ condition. The independent lengthening in śauvāpada follows this operation | Lexical boundaries of the entire compound, current segmentation and marked taddhita | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.9.htm
theorem exactDogPaw : RuleExact "7.3.9" dogPaw DogPaw := by
  refine ⟨fun q => ?_, ⟨paw, by decide⟩,
    ⟨{paw with out := "Svapada".toList}, by decide⟩⟩
  simp [dogPaw, DogPaw, restore_iff, List.getLast?_eq_some_iff, exactInsert.iff_spec,
    and_assoc]

example : dogPaw {paw with out := "SOvapada".toList} = true ∧ dogGrade paw = false ∧
    dogGrade {paw with past := ["iY"]} = true ∧
    dogGrade {paw with exponent := "ika".toList, affix := ⟨.taddhita,['Y'],"WaY"⟩} = true :=
  by decide


/-! ## The scope of uttarapada and two double grades

7.3.10 supplies the referent of an otherwise unbound grade in a
following rule. It is not a grant of grade for arbitrary compounds.
An instruction records the contribution of that following rule
after its own conditions and any choice have been evaluated. A
separately explicit pūrvapada action remains on the left, and
the unnamed operation, including a prohibition, binds on the
right. The query includes both resulting strings. The interval
ends immediately before han in 7.3.32. -/

inductive Direction where
  | grade | preserve
  deriving DecidableEq

structure Instruction where
  chapter : Nat
  quarter : Nat
  serial : Nat
  explicitFirst : Option Direction
  unbound : Direction
  site : Query

def bindSecond (i : Instruction) :=
  let active := i.chapter == 7 && i.quarter == 3 && 10 < i.serial && i.serial < 32
  run i.site active [(i.explicitFirst == some .grade, i.unbound == .grade)]

def BindSecond (i : Instruction) :=
  Marked i.site.affix ∧ i.chapter = 7 ∧ i.quarter = 3 ∧
  11 ≤ i.serial ∧ i.serial ≤ 31 ∧
  ((i.explicitFirst = some .grade ∧
     ((i.unbound = .grade ∧ Target i.site true true) ∨
      (i.unbound = .preserve ∧ Target i.site true false))) ∨
   (i.explicitFirst ≠ some .grade ∧
     ((i.unbound = .grade ∧ Target i.site false true) ∨
      (i.unbound = .preserve ∧ Target i.site false false))))

def rainy : Query :=
  ⟨⟨['p'],.uu,"rva".toList⟩,⟨['v'],.a,"rzA".toList⟩,⟨.taddhita,['k'],"Wak"⟩,
    [.part,.season],⟨false,true,"pUrva".toList,"vArzA".toList⟩⟩

-- coverage: 7.3.10 | exactBindSecond | Bind the unqualified grade instruction of 7.3.11 through 31 to the latter member, preserving any separate first-member action.
-- reading: 7.3.10 | exactBindSecond | Kāśikā and Nyāsa on the adhikāra ending before han, including prescriptions without an explicit ablative | Located grade or prohibition from a subsequent rule, independent first-member direction, member analysis and marked affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactBindSecond : RuleExact "7.3.10" bindSecond BindSecond := by
  refine ⟨fun i => ?_, ⟨⟨7,3,11,none,.grade,rainy⟩, by decide⟩,
    ⟨⟨7,3,32,none,.grade,rainy⟩, by decide⟩⟩
  have l : 10 < i.serial ↔ 11 ≤ i.serial := by omega
  have h : i.serial < 32 ↔ i.serial ≤ 31 := by omega
  have b (x y : Option Direction) : (x == y) = decide (x = y) := by
    by_cases h : x = y
    · simp [h]
    · exact (beq_eq_false_iff_ne.mpr h).trans (by simp [h])
  have d : (Direction.preserve == Direction.grade) = false := by decide
  by_cases f : i.explicitFirst = some .grade <;> cases u : i.unbound <;>
    simp [bindSecond, BindSecond, run_iff, f, u, l, h, b, d, and_assoc]

example : seasonRun rainy = true ∧ bindSecond ⟨7,3,11,none,.grade,rainy⟩ = true :=
  by decide

/-- hṛd is examined after the independent substitution for hṛdaya.
Bhagā represents the feminine of bhaga before in-aṅ. The particular
mantra form cited in Kāśikā has añ in the udgātrādi derivation of
5.1.129, not the ordinary ṣyañ of saubhāgya. -/
structure HeartSite where
  site : Query
  mantra : Bool
  udgatradi : Bool

def mantraUse (x : HeartSite) :=
  x.mantra && x.udgatradi && x.site.affix.key == "aY" &&
    name x.site.l == "su" && name x.site.r == "Baga"

def MantraUse (x : HeartSite) :=
  x.mantra = true ∧ x.udgatradi = true ∧ x.site.affix.key = "aY" ∧
    name x.site.l = "su" ∧ name x.site.r = "Baga"

theorem mantra_iff (x : HeartSite) : mantraUse x = true ↔ MantraUse x := by
  simp [mantraUse, MantraUse, and_assoc]

def heart (x : HeartSite) :=
  bindSecond ⟨7,3,19,some .grade, if mantraUse x then .preserve else .grade, x.site⟩ &&
    ["hfd","Baga","BagA","sinDu"].contains (name x.site.r)

def Heart (x : HeartSite) :=
  Marked x.site.affix ∧
    ((MantraUse x ∧ Target x.site true false) ∨ (¬MantraUse x ∧ Target x.site true true)) ∧
    (name x.site.r = "hfd" ∨ name x.site.r = "Baga" ∨
      name x.site.r = "BagA" ∨ name x.site.r = "sinDu")

def friendBase : HeartSite :=
  ⟨⟨⟨['s'],.u,[]⟩,⟨['h'],.r,['d']⟩,⟨.taddhita,['R'],"aR"⟩,[],
      ⟨true,true,"sO".toList,"hArd".toList⟩⟩,false,false⟩

-- coverage: 7.3.19 | exactHeart | Grade both members with hṛd, bhaga or sindhu last, retaining second bhaga in the specified mantra derivation.
-- reading: 7.3.19 | exactHeart | Kāśikā with the udgātrādi subhaga mantra exception, the feminine bhagā example and Nyāsa on hṛd substitution | Both current member spellings, mantra register, derivational class and effective taddhita | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.19.htm
theorem exactHeart : RuleExact "7.3.19" heart Heart := by
  refine ⟨fun x => ?_, ⟨friendBase, by decide⟩,
    ⟨{friendBase with site := rainy}, by decide⟩⟩
  cases h : mantraUse x <;> simp [heart, Heart, exactBindSecond.iff_spec,
    BindSecond, ← mantra_iff, h, and_assoc]

example : let x : HeartSite :=
    ⟨⟨⟨['s'],.u,[]⟩,⟨['B'],.a,"ga".toList⟩,⟨.taddhita,['Y'],"aY"⟩,[],
      ⟨true,false,"sO".toList,"Baga".toList⟩⟩,true,true⟩
    heart x = true ∧ heart {x with mantra := false} = false := by decide

/-- Anuśatikādi is expressly open. Check the printed lexical entries
by citation name, before any loss at the join. Other attested members
are supplied as an independently classified extension of the gaṇa,
as are the classes for other lexical rules. An extension must not
lift the affix condition on rājapuruṣa. -/
structure Series where
  site : Query
  citation : String
  additional : List String

def printed : List String :=
  ["anuSatika","anuhoqa","anusaMvaraRa","anusaMvatsara","aNgAraveRu","asihatya",
   "vaDyoga","puzkarasad","anuharat","kurukata","kurupaYcAla","udakaSudDa",
   "ihaloka","paraloka","sarvaloka","sarvapuruza","sarvaBUmi","prayoga","parastrI",
   "sUtranaqa","SatakumBa","suKaSayana","paradAra","aBigama","aDideva","aDiBUta","caturvidyA"]

def seriesRun (x : Series) :=
  let test := if x.citation == "rAjapuruza" then x.site.affix.key == "zyaY"
    else (printed ++ x.additional).contains x.citation
  test && bindSecond ⟨7,3,20,some .grade,.grade,x.site⟩

def SeriesReading (x : Series) :=
  ((x.citation = "rAjapuruza" ∧ x.site.affix.key = "zyaY") ∨
    (x.citation ≠ "rAjapuruza" ∧ (x.citation ∈ printed ∨ x.citation ∈ x.additional))) ∧
    Marked x.site.affix ∧ Target x.site true true

def royal : Series :=
  ⟨⟨⟨['r'],.aa,"ja".toList⟩,⟨['p'],.u,"ruza".toList⟩,⟨.taddhita,['Y'],"zyaY"⟩,[],
      ⟨true,true,"rAja".toList,"pOruza".toList⟩⟩,"rAjapuruza",[]⟩

-- coverage: 7.3.20 | exactSeries | Apply both initial grades to anuśatikādi compounds and restrict rājapuruṣa to ṣyañ.
-- reading: 7.3.20 | exactSeries | Kāśikā uses asihatya and an open ākṛtigaṇa, including the further illustrated instances and the specific restriction on rājapuruṣa | Lexical citation of the compound, additional attested gaṇa entries, segmented members and technical affix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.20.htm
theorem exactSeries : RuleExact "7.3.20" seriesRun SeriesReading := by
  refine ⟨fun x => ?_, ⟨royal, by decide⟩,
    ⟨{royal with site := {royal.site with affix := ⟨.taddhita,['Y'],"PiY"⟩},
                 additional := ["rAjapuruza"]}, by decide⟩⟩
  by_cases h : x.citation = "rAjapuruza" <;>
    simp [seriesRun, SeriesReading, h, exactBindSecond.iff_spec, BindSecond]

end Panini.Certified.InitialGrade
