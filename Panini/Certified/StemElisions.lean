import Panini.RuleExact
import Panini.Batch.B152
import Panini.Batch.B155

/-!
# Stem and ending operations from 6.4.84 onward

Readings follow the Kāśikā in the Puṣpā edition, matched to the
pinned text by the words of the sūtras
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/ .
Supplementary commentary locations are given below where useful.

We test one local prescription at a time. The input is a segmented
analysis giving the current aṅga, the relevant lexical and derivational
history and the following affix. This includes which sounds are visible
to this particular operation under 6.4.22. Lexical tags denote the
actual entries or suffixes, distinguishing homonyms. Preverbs remain
outside the stem. The spelling uses SLP1, with f/F for ṛ/ṝ, x for ḷ,
S/z for ś/ṣ and N for ṅ. The affix sounds are post-marker and include
visible augments. Its effective marker list incorporates atideśa.
The suffix assignment, phonemic segmentation, technical classifications
and interpretation of the utterance are upstream analyses.

The output is the proposed replacement of the affected constituent
at that step. Where stated we include a regular fallback or the
immediate collapse of adjacent vowels. Competing and later operations
are separate, including further affix treatment and sandhi. A negative
test means no grant from the particular rule. Supplementary provisions
of the commentaries are separate unless expressly included.
-/

namespace Panini.Certified.StemElisions

open Batch
abbrev Text := List Char

inductive Series where
  | nominal | sarva | other
  deriving DecidableEq
/-- ni denotes ṇi, ang the specific aṅ, ani the suffix aṇ,
loc the locative singular ṅi, shi the long śī and inst the
instrumental singular called āṅ. -/
inductive AffixId where
  | hi | ni | cin | namul | khac | kta | ktavatu | gha | is | man | tran | kvi
  | ang | thal | su | ani | loc | shi | inst | other
  deriving DecidableEq
inductive Lakara where
  | lung | lit | other
  deriving DecidableEq
structure Affix where
  tag : AffixId := .other
  sounds : Text
  marks : Text := []
  series : Series := .other
  tense : Lakara := .other

def vowels := "aAiIuUfFxeEoO".toList
def ac (c : Char) := vowels.contains c
def Jhal (c : Char) := c ∈ "kKgGcCjJwWqQtTdDpPbB".toList ∨ c ∈ ['S','z','s','h']
def Hal (c : Char) := Jhal c ∨ c ∈ "NYRnm".toList ∨ c ∈ ['y','l','r','v']

private theorem jhal_iff (c : Char) : B152.jhal c ↔ Jhal c := by
  change ("kKgGcCjJwWqQtTdDpPbB".toList ++ ['S','z','s','h']).contains c ↔ _
  simp [Jhal,or_assoc]
private theorem hal_iff (c : Char) : B152.hal c ↔ Hal c := by
  change (B152.jhal c || ("NYRnm".toList ++ ['y','l','r','v']).contains c) ↔ _
  simp [Hal,jhal_iff,or_assoc]

def Affix.kn (a : Affix) := a.marks.any (fun c => c == 'k' || c == 'N')
def Marked (a : Affix) := 'k' ∈ a.marks ∨ 'N' ∈ a.marks
private theorem kn_iff (a : Affix) : a.kn ↔ Marked a := by
  simp [Affix.kn,Marked,List.any_eq_true,and_or_left,exists_or]

def Affix.vowel (a : Affix) := a.sounds.head?.any ac
def Vowel (a : Affix) := ∃ c t, a.sounds = c :: t ∧ c ∈ vowels
private theorem vowel_iff (a : Affix) : a.vowel ↔ Vowel a := by
  cases h : a.sounds <;> simp [Affix.vowel,Vowel,h,ac]

def Affix.consonant (a : Affix) := a.sounds.head?.any B152.hal
def Consonant (a : Affix) := ∃ c t, a.sounds = c :: t ∧ Hal c
private theorem consonant_iff (a : Affix) : a.consonant ↔ Consonant a := by
  cases h : a.sounds <;> simp [Affix.consonant,Consonant,h,hal_iff]

private def cluster (s : Text) :=
  match s.reverse with
  | d :: c :: _ => B152.hal c && B152.hal d
  | _ => false
def Cluster (s : Text) := ∃ p c d, s = p ++ [c,d] ∧ Hal c ∧ Hal d
private theorem cluster_iff (s : Text) : cluster s ↔ Cluster s := by
  unfold cluster
  constructor
  · match h : s.reverse with
    | [] | [_] => simp
    | d :: c :: t =>
      intro k
      exact ⟨t.reverse,c,d,by simpa using congrArg List.reverse h,
        by simpa [hal_iff] using k⟩
  · rintro ⟨t,c,d,rfl,hc,hd⟩
    simp [hal_iff,hc,hd]

private def dual : Affix := {sounds := ['O'],series := .nominal}
private def tas : Affix := {sounds := "tas".toList,series := .sarva,marks := ['N']}
private def hi : Affix := {tas with sounds := "hi".toList,tag := .hi}
private def anti : Affix := {tas with sounds := "anti".toList}
private def atus : Affix := {sounds := "atus".toList,marks := ['k'],tense := .lit}
private def kta : Affix := {sounds := "ta".toList,marks := ['k'],tag := .kta}
private def ni : Affix := {sounds := ['i'],marks := ['R','c'],tag := .ni}

/-! ## Yaṇ, its prohibition, and vuk

For bhū the Nyāsa takes tadanta. The unit is final bhū in
pratibhū etc., not an unrelated nominal ending in ū. The relevant
root-internal consonant before the final vowel in bhū and sudhī
is a singleton bh or dh. The earlier material, including any su
of sudhī, is preserved. The inherited yaṇ grant requires another
vowel. Its compound qualification from 82–83 excludes a preceding
member unrelated by gati or kāraka. The special grant to varṣābhū
in 84 takes precedence. The prohibition in 85 leaves regular
uvaṅ or iyaṅ, while 86 shows both in Vedic use.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.85.htm
-/

inductive Source where
  | varshabhu | bhu | sudhi | hu | snu | other
  deriving DecidableEq
inductive Relation where
  | simple | gati | karaka | otherMember
  deriving DecidableEq
structure Glide where
  left : Text
  last : Char
  source : Source
  link : Relation := .simple
  following : Affix
  vedic : Bool := false
  out : Text

def nominal (x : Glide) := x.following.series == .nominal && x.following.vowel
def Nominal (x : Glide) := x.following.series = .nominal ∧ Vowel x.following
private theorem nominal_iff (x : Glide) : nominal x ↔ Nominal x := by
  simp [nominal,Nominal,vowel_iff]

def rainy (x : Glide) :=
  x.source == .varshabhu && x.last == 'U' && nominal x && x.out == x.left ++ ['v']
def Rainy (x : Glide) :=
  x.source = .varshabhu ∧ x.last = 'U' ∧ Nominal x ∧ x.out = x.left ++ ['v']
private def rain : Glide :=
  {left := "varzAB".toList,last := 'U',source := .varshabhu,link := .karaka,
   following := dual,out := "varzABv".toList}

-- coverage: 6.4.84 | exactRainy | Varṣābhū receives v for final ū before a vowel-initial sup.
-- reading: 6.4.84 | exactRainy | Kāśikā with Nyāsa on the special yaṇ grant despite the bhū block. Separate supplements for other compounds are excluded. | Lexical identity, current final, sup identity and onset, proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactRainy : RuleExact "6.4.84" rainy Rainy := by
  refine ⟨?_,⟨rain,by decide⟩,⟨{rain with following := anti},by decide⟩⟩
  intro x
  simp [rainy,Rainy,nominal_iff,and_assoc]

private def bhSite (x : Glide) :=
  nominal x && x.left.any ac && x.link != .otherMember
def BhSite (x : Glide) :=
  Nominal x ∧ (∃ c ∈ x.left, c ∈ vowels) ∧
    (x.link = .simple ∨ x.link = .gati ∨ x.link = .karaka)
private theorem bhSite_iff (x : Glide) : bhSite x ↔ BhSite x := by
  cases h : x.link <;> simp [bhSite,BhSite,h,nominal_iff,ac]

def options (opt : Bool) (x : Glide) (i y : Char) :=
  let tails := if opt then [[i,y],[y]] else [[i,y]]
  (tails.map (x.left ++ ·)).contains x.out

def pair (opt : Bool) (x : Glide) :=
  bhSite x && ((x.source == .bhu && x.last == 'U' && options opt x 'u' 'v') ||
    (x.source == .sudhi && x.last == 'I' && options opt x 'i' 'y'))

def Block (x : Glide) := BhSite x ∧
  ((x.source = .bhu ∧ x.last = 'U' ∧ x.out = x.left ++ ['u','v']) ∨
   (x.source = .sudhi ∧ x.last = 'I' ∧ x.out = x.left ++ ['i','y']))

private def surety : Glide :=
  {rain with source := .bhu,link := .gati,left := "pratiB".toList,out := "pratiBuv".toList}

-- coverage: 6.4.85 | exactBlock | Bar yaṇ for bhū-final and sudhī stems and retain regular uv or iy in its place.
-- reading: 6.4.85 | exactBlock | Kāśikā with Nyāsa takes bhū as the final root in the earlier multi-vowel sup environment, leaving varṣābhū to 6.4.84. Before the Vedic option. | Final lexical unit and its preceding material, prior member relation and vowel-initial sup. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactBlock : RuleExact "6.4.85" (pair false) Block := by
  refine ⟨?_,⟨surety,by decide⟩,⟨{surety with out := "pratiBv".toList},by decide⟩⟩
  intro x
  simp [pair,Block,options,bhSite_iff,and_assoc,eq_comm (a := x.out)]

def both (x : Glide) := x.vedic && pair true x
def Both (x : Glide) := x.vedic ∧ BhSite x ∧
  ((x.source = .bhu ∧ x.last = 'U' ∧ (x.out = x.left ++ ['u','v'] ∨ x.out = x.left ++ ['v'])) ∨
   (x.source = .sudhi ∧ x.last = 'I' ∧ (x.out = x.left ++ ['i','y'] ∨ x.out = x.left ++ ['y'])))

private def wise : Glide :=
  {left := "suD".toList,last := 'I',source := .sudhi,link := .gati,
   following := {dual with sounds := "as".toList},vedic := true,out := "suDy".toList}

-- coverage: 6.4.86 | exactBoth | In Vedic usage allow yaṇ as well as the expanded uv or iy in the two blocked cases.
-- reading: 6.4.86 | exactBoth | Kāśikā takes ubhayathā to admit both forms of bhū and sudhī in this nominal context. | Lexical identity, prior member relation, register, actual stem and following sup analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactBoth : RuleExact "6.4.86" both Both := by
  refine ⟨?_,⟨wise,by decide⟩,⟨{wise with vedic := false},by decide⟩⟩
  intro x
  simp [both,pair,Both,options,bhSite_iff,and_assoc,eq_comm (a := x.out)]

def verbal (x : Glide) :=
  [Source.hu,.snu].contains x.source && x.last == 'u' && x.left.any ac &&
    !cluster x.left && x.following.series == .sarva && x.following.vowel &&
    x.out == x.left ++ ['v']
def Verbal (x : Glide) :=
  (x.source = .hu ∨ x.source = .snu) ∧ x.last = 'u' ∧ (∃ c ∈ x.left, c ∈ vowels) ∧
  ¬ Cluster x.left ∧ x.following.series = .sarva ∧ Vowel x.following ∧ x.out = x.left ++ ['v']

private def press : Glide :=
  {left := "sun".toList,last := 'u',source := .snu,following := anti,out := "sunv".toList}

-- coverage: 6.4.87 | exactVerbal | Replace final u of hu and śnu by v before vowel-initial sārvadhātuka when another vowel occurs and no cluster precedes u.
-- reading: 6.4.87 | exactVerbal | Kāśikā tests the cluster across the śnu boundary, excluding āpnuvanti. | Current aṅga with final root or suffix identity and actual suffix class and onset. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactVerbal : RuleExact "6.4.87" verbal Verbal := by
  refine ⟨?_,⟨press,by decide⟩,
    ⟨{press with left := "Apn".toList,out := "Apnv".toList},by decide⟩⟩
  intro x
  simp [verbal,Verbal,vowel_iff,ac,← cluster_iff,and_assoc]

def vuk (x : Glide) :=
  x.source == .bhu && x.following.tense != .other && x.following.vowel &&
    x.out == (x.left ++ [x.last]) ++ ['v']
def Vuk (x : Glide) :=
  x.source = .bhu ∧ (x.following.tense = .lung ∨ x.following.tense = .lit) ∧
    Vowel x.following ∧ x.out = x.left ++ [x.last,'v']

private def became : Glide :=
  {left := "baB".toList,last := 'U',source := .bhu,following := atus,out := "baBUv".toList}

-- coverage: 6.4.88 | exactVuk | Append v to the stem of bhū before a vowel-initial luṅ or liṭ ending.
-- reading: 6.4.88 | exactVuk | Kāśikā vuk is a final augment leaving the ū of bhū intact. | Current stem and final root identity, ending with lakāra history and visible onset. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactVuk : RuleExact "6.4.88" vuk Vuk := by
  refine ⟨?_,⟨became,by decide⟩,⟨{became with out := "baBv".toList},by decide⟩⟩
  intro x
  cases h : x.following.tense <;> simp [vuk,Vuk,h,vowel_iff,and_assoc]


/-! ## The penultimate sound

The algorithms use the edit on unrestricted strings from B155.
The reference predicates describe the resulting pieces.
The input shows goh or doṣ after guṇa. For 91 the scope is the
Nyāsa's mental disaffection, not every pollution of an object.
The lexical mit designation includes designations made by a gaṇa.
We follow the direct reading of 92 without carrying vā from 91.
In 93 the operation is positive lengthening of the already short
penultimate, even if an earlier ṇi has ceased to be visible.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.90.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.91.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.93.htm
-/

inductive Verb where
  | guh | dus | hlad | chad | gam | han | jan | khan | ghas | ghasFromAd
  | tan | pat | bhas | other
  deriving DecidableEq

structure Penult where
  verb : Verb := .other
  left : Text
  middle : Char
  last : Char
  following : Affix
  next : AffixId := .other
  mit : Bool := false
  disaffection : Bool := false
  preverbs : List Text := []
  vedic : Bool := false
  out : Text

def Penult.old (x : Penult) := x.left ++ [x.middle,x.last]
def changeAt (x : Penult) (chs : List (Option Char)) :=
  (chs.map (B155.editPenult x.old)).contains x.out
private theorem change_iff (x : Penult) (chs : List (Option Char)) :
    changeAt x chs ↔ ∃ c ∈ chs, x.out = x.left ++ c.toList ++ [x.last] := by
  simp [changeAt,Penult.old,B155.editPenult_at,eq_comm]

def conceal (x : Penult) :=
  x.verb == .guh && x.middle == 'o' && x.last == 'h' && x.following.vowel &&
    changeAt x [some 'U']
def Conceal (x : Penult) :=
  x.verb = .guh ∧ x.middle = 'o' ∧ x.last = 'h' ∧ Vowel x.following ∧
    x.out = x.left ++ ['U','h']

private def hide : Penult :=
  {verb := .guh,left := ['g'],middle := 'o',last := 'h',following := ni,out := "gUh".toList}

-- coverage: 6.4.89 | exactConceal | Substitute ū for penultimate o of goh before a vowel-initial suffix.
-- reading: 6.4.89 | exactConceal | Kāśikā takes the cited graded form seriously. Ungraded guh and consonant-initial suffixes are outside the operation. | Lexical root, current stem and actual suffix sounds. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactConceal : RuleExact "6.4.89" conceal Conceal := by
  refine ⟨?_,⟨hide,by decide⟩,⟨{hide with middle := 'u'},by decide⟩⟩
  intro x
  by_cases h : x.last = 'h' <;> simp [conceal,Conceal,h,change_iff,vowel_iff,and_assoc]

def spoilSite (x : Penult) :=
  x.verb == .dus && x.middle == 'o' && x.last == 'z' && x.following.tag == .ni
def SpoilSite (x : Penult) :=
  x.verb = .dus ∧ x.middle = 'o' ∧ x.last = 'z' ∧ x.following.tag = .ni
private theorem spoil_iff (x : Penult) : spoilSite x ↔ SpoilSite x := by
  simp [spoilSite,SpoilSite,and_assoc]

def spoil (x : Penult) := spoilSite x && changeAt x [some 'U']
def Spoil (x : Penult) := SpoilSite x ∧ x.out = x.left ++ ['U',x.last]

private def bad : Penult :=
  {verb := .dus,left := ['d'],middle := 'o',last := 'z',following := ni,out := "dUz".toList}

-- coverage: 6.4.90 | exactSpoil | Change penultimate o of doṣ to ū before ṇi.
-- reading: 6.4.90 | exactSpoil | Kāśikā base prescription on the graded stem before the semantic option of 6.4.91. | Current grade and root identity, following affix identity and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactSpoil : RuleExact "6.4.90" spoil Spoil := by
  refine ⟨?_,⟨bad,by decide⟩,⟨{bad with following := atus},by decide⟩⟩
  intro x
  simp [spoil,Spoil,spoil_iff,change_iff]

def aversion (x : Penult) := x.disaffection && spoilSite x && changeAt x [some 'U',some 'o']
def Aversion (x : Penult) := x.disaffection ∧ SpoilSite x ∧
  (x.out = x.left ++ ['U',x.last] ∨ x.out = x.left ++ ['o',x.last])

-- coverage: 6.4.91 | exactAversion | In mental disaffection both doṣ and dūṣ are admitted before ṇi.
-- reading: 6.4.91 | exactAversion | Nyāsa takes cittavirāga as aprītatā, covering alienation of mind and excluding ordinary spoiling. | Meaning, current aṅga, lexical entry and following affix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactAversion : RuleExact "6.4.91" aversion Aversion := by
  refine ⟨?_,⟨{bad with disaffection := true,out := "doz".toList},by decide⟩,⟨bad,by decide⟩⟩
  intro x
  simp [aversion,Aversion,spoil_iff,change_iff,and_assoc]

private def shorts : List (Char × Char) :=
  [('a','a'),('A','a'),('i','i'),('I','i'),('e','i'),('E','i'),
   ('u','u'),('U','u'),('o','u'),('O','u'),('f','f'),('F','f'),('x','x')]

def shorten (x : Penult) :=
  shorts.any (fun p => x.middle == p.1 && changeAt x [some p.2])

def Shorten (x : Penult) :=
  ((x.middle = 'a' ∨ x.middle = 'A') ∧ x.out = x.left ++ ['a',x.last]) ∨
  ((x.middle = 'i' ∨ x.middle = 'I' ∨ x.middle = 'e' ∨ x.middle = 'E') ∧
     x.out = x.left ++ ['i',x.last]) ∨
  ((x.middle = 'u' ∨ x.middle = 'U' ∨ x.middle = 'o' ∨ x.middle = 'O') ∧
     x.out = x.left ++ ['u',x.last]) ∨
  ((x.middle = 'f' ∨ x.middle = 'F') ∧ x.out = x.left ++ ['f',x.last]) ∨
  (x.middle = 'x' ∧ x.out = x.left ++ ['x',x.last])

private theorem shorten_iff (x : Penult) : shorten x ↔ Shorten x := by
  simp [shorten,shorts,Shorten,change_iff,or_and_right,or_assoc]

def causative (x : Penult) := x.mit && x.following.tag == .ni
def Causative (x : Penult) := x.mit ∧ x.following.tag = .ni
private theorem causative_iff (x : Penult) : causative x ↔ Causative x := by
  simp [causative,Causative]

def cause (x : Penult) := causative x && shorten x
def Cause (x : Penult) := Causative x ∧ Shorten x

private def quiet : Penult :=
  {left := ['S'],middle := 'A',last := 'm',mit := true,following := ni,out := "Sam".toList}

-- coverage: 6.4.92 | exactCause | Shorten the penultimate vowel of a mit root before ṇi.
-- reading: 6.4.92 | exactCause | Kāśikā direct reading without the alternative carried vā. The input is the current grade of the penultimate. | Mit standing, segmented stem and direct affix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactCause : RuleExact "6.4.92" cause Cause := by
  refine ⟨?_,⟨quiet,by decide⟩,⟨{quiet with mit := false},by decide⟩⟩
  intro x
  simp [cause,Cause,causative_iff,shorten_iff]

def restore (x : Penult) :=
  causative x && [AffixId.cin,.namul].contains x.next &&
  [('a','A'),('i','I'),('u','U'),('f','F')].any
    (fun p => x.middle == p.1 && changeAt x [some p.1,some p.2])

def Lengths (x : Penult) (v w : Char) :=
  x.middle = v ∧ (x.out = x.left ++ [v,x.last] ∨ x.out = x.left ++ [w,x.last])
def Restore (x : Penult) :=
  Causative x ∧ (x.next = .cin ∨ x.next = .namul) ∧
  (Lengths x 'a' 'A' ∨ Lengths x 'i' 'I' ∨ Lengths x 'u' 'U' ∨ Lengths x 'f' 'F')

private def calmed : Penult :=
  {quiet with middle := 'a',next := .cin,out := "SAm".toList}

-- coverage: 6.4.93 | exactRestore | After shortening allow the long or short penultimate of a mit before ṇi followed by ciṇ or ṇamul.
-- reading: 6.4.93 | exactRestore | Kāśikā positive length option, including renewed ṇi after earlier deletion. Input is the current short vowel with a long counterpart. | Current mit analysis, two successive affixes and proposed stem, earlier opacity resolved. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactRestore : RuleExact "6.4.93" restore Restore := by
  refine ⟨?_,⟨calmed,by decide⟩,⟨{calmed with next := .other},by decide⟩⟩
  intro x
  simp [restore,Restore,Lengths,causative_iff,change_iff,and_assoc]

def khac (x : Penult) := (x.following.tag,x.next) == (AffixId.ni,AffixId.khac) && shorten x
def Khac (x : Penult) := x.following.tag = .ni ∧ x.next = .khac ∧ Shorten x

private def burn : Penult :=
  {left := ['t'],middle := 'A',last := 'p',following := ni,next := .khac,out := "tap".toList}

-- coverage: 6.4.94 | exactKhac | Shorten the penultimate vowel before ṇi followed by khac independently of mit status.
-- reading: 6.4.94 | exactKhac | Kāśikā keeps ṇi as the immediate context and khac as the outer affix. | Current penultimate, surrounding sounds and identities of both affixes. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactKhac : RuleExact "6.4.94" khac Khac := by
  refine ⟨?_,⟨burn,by decide⟩,⟨{burn with next := .other},by decide⟩⟩
  intro x
  simp [khac,Khac,shorten_iff,and_assoc]

private def reduce (r : Verb) (x : Penult) :=
  x.verb == r && x.middle == 'A' && x.last == 'd' && changeAt x [some 'a']
def Reduce (r : Verb) (x : Penult) :=
  x.verb = r ∧ x.middle = 'A' ∧ x.last = 'd' ∧ x.out = x.left ++ ['a','d']
private theorem reduce_iff (r : Verb) (x : Penult) : reduce r x ↔ Reduce r x := by
  by_cases h : x.last = 'd' <;> simp [reduce,Reduce,h,change_iff,and_assoc]

def delight (x : Penult) :=
  reduce .hlad x && [AffixId.kta,.ktavatu].contains x.following.tag
def Delight (x : Penult) :=
  Reduce .hlad x ∧ (x.following.tag = .kta ∨ x.following.tag = .ktavatu)

private def glad : Penult :=
  {verb := .hlad,left := "hl".toList,middle := 'A',last := 'd',following := kta,
   out := "hlad".toList}

-- coverage: 6.4.95 | exactDelight | Hlād shortens the penultimate ā before kta or ktavatu.
-- reading: 6.4.95 | exactDelight | Kāśikā niṣṭhā construction before nasalization. The extension by splitting the rule for ktin is separate. | Lexical hlād, current sounds and niṣṭhā identity. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactDelight : RuleExact "6.4.95" delight Delight := by
  refine ⟨?_,⟨glad,by decide⟩,⟨{glad with following := ni},by decide⟩⟩
  intro x
  simp [delight,Delight,reduce_iff]

def cover (x : Penult) :=
  reduce .chad x && x.following.tag == .gha && x.preverbs.length < 2
def Cover (x : Penult) :=
  Reduce .chad x ∧ x.following.tag = .gha ∧ (x.preverbs = [] ∨ ∃ p, x.preverbs = [p])

private def covered : Penult :=
  {verb := .chad,left := ['C'],middle := 'A',last := 'd',
   following := {tag := .gha,sounds := ['a']},preverbs := ["pra".toList],out := "Cad".toList}

-- coverage: 6.4.96 | exactCover | Chād shortens ā before gha with zero or one preverb.
-- reading: 6.4.96 | exactCover | Kāśikā includes the explicit restriction on two or more preverbs, using the visible stem after ṇi deletion. | Final root, surrounding sounds, preverb sequence and suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactCover : RuleExact "6.4.96" cover Cover := by
  refine ⟨?_,⟨covered,by decide⟩,
    ⟨{covered with preverbs := ["sam".toList,"upa".toList,"ati".toList]},by decide⟩⟩
  intro x
  match h : x.preverbs with
  | [] | [_] | _ :: _ :: _ => simp [cover,Cover,h,reduce_iff,and_assoc]

/-- Nyāsa explains the separate rule by sam-upa-ati-cchadi, where
the preceding numerical restriction has ceased.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.97.htm -/
def four (x : Penult) :=
  reduce .chad x && [AffixId.is,.man,.tran,.kvi].contains x.following.tag
def Four (x : Penult) := Reduce .chad x ∧ (x.following.tag = .is ∨ x.following.tag = .man ∨
  x.following.tag = .tran ∨ x.following.tag = .kvi)

-- coverage: 6.4.97 | exactFour | Chād shortens ā before is, man, tran and kvi even with several preverbs.
-- reading: 6.4.97 | exactFour | Kāśikā and Nyāsa take the four suffixes independently of the preverb count in 6.4.96. | Current aṅga, root and technical suffix identity. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactFour : RuleExact "6.4.97" four Four := by
  refine ⟨?_,⟨{covered with following := {tag := .is,sounds := "is".toList},
                            preverbs := ["sam".toList,"upa".toList,"ati".toList]},by decide⟩,⟨covered,by decide⟩⟩
  intro x
  simp [four,Four,reduce_iff]

/-! Both the lexical ghas and the ghas substitute for ad qualify.
We follow the Kāśikā in 99–100 without carrying the 98 exception
for aṅ. See also the Nyāsa under 98
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.98.htm .
-/

def lose (roots : List Verb) (x : Penult) :=
  roots.contains x.verb && x.following.kn && changeAt x [none]
def Lose (x : Penult) := Marked x.following ∧ x.out = x.left ++ [x.last]
private theorem lose_iff (roots : List Verb) (x : Penult) :
    lose roots x ↔ x.verb ∈ roots ∧ Lose x := by
  simp [lose,Lose,change_iff,kn_iff,and_assoc]

def five (x : Penult) :=
  x.following.vowel && x.following.tag != .ang &&
    lose [.gam,.han,.jan,.khan,.ghas,.ghasFromAd] x
def Five (x : Penult) :=
  Vowel x.following ∧ x.following.tag ≠ .ang ∧
    (x.verb = .gam ∨ x.verb = .han ∨ x.verb = .jan ∨ x.verb = .khan ∨
     x.verb = .ghas ∨ x.verb = .ghasFromAd) ∧ Lose x

private def gone : Penult :=
  {verb := .gam,left := "jag".toList,middle := 'a',last := 'm',following := atus,
   out := "jagm".toList}

-- coverage: 6.4.98 | exactFive | Delete the penultimate of gam, han, jan, khan and ghas before a vowel-initial k or ṅ marked affix other than aṅ.
-- reading: 6.4.98 | exactFive | Kāśikā with Nyāsa admits the ghas replacement of ad as well as lexical ghas. | Root identity and history, current stem, markers, suffix identity and onset. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactFive : RuleExact "6.4.98" five Five := by
  refine ⟨?_,⟨gone,by decide⟩,⟨{gone with following :=
    {tag := .ang,sounds := ['a'],marks := ['N']}},by decide⟩⟩
  intro x
  simp [five,Five,vowel_iff,lose_iff,and_assoc]

def spread (x : Penult) := x.vedic && x.following.vowel && lose [.tan,.pat] x
def Spread (x : Penult) :=
  x.vedic ∧ Vowel x.following ∧ (x.verb = .tan ∨ x.verb = .pat) ∧ Lose x

private def fly : Penult :=
  {verb := .pat,left := "pap".toList,middle := 'a',last := 't',
   following := {atus with sounds := "ima".toList},vedic := true,out := "papt".toList}

-- coverage: 6.4.99 | exactSpread | Vedic tan and pat lose the penultimate before a vowel-initial k or ṅ marked suffix.
-- reading: 6.4.99 | exactSpread | Kāśikā restricts the deletion by register and retains the vowel-onset requirement. | Lexical root, register, current stem and affix with effective markers. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactSpread : RuleExact "6.4.99" spread Spread := by
  refine ⟨?_,⟨fly,by decide⟩,⟨{fly with vedic := false},by decide⟩⟩
  intro x
  simp [spread,Spread,vowel_iff,lose_iff,and_assoc]

def eat (x : Penult) :=
  x.vedic && (x.following.vowel || x.following.consonant) && lose [.ghas,.ghasFromAd,.bhas] x
def Eat (x : Penult) :=
  x.vedic ∧ (Vowel x.following ∨ Consonant x.following) ∧
  (x.verb = .ghas ∨ x.verb = .ghasFromAd ∨ x.verb = .bhas) ∧ Lose x

private def feeding : Penult :=
  {verb := .bhas,left := "baB".toList,middle := 'a',last := 's',vedic := true,
   following := {tas with sounds := "tAm".toList},out := "baBs".toList}

-- coverage: 6.4.100 | exactEat | Vedic ghas and bhas lose the penultimate before both consonant-initial and vowel-initial marked suffixes.
-- reading: 6.4.100 | exactEat | Kāśikā applies the rule after doubling in babdhām, before consonant deletion, aspiration and voicing. | Visible stem, register, lexical or substituted root and k or ṅ marked suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactEat : RuleExact "6.4.100" eat Eat := by
  refine ⟨?_,⟨feeding,by decide⟩,⟨{feeding with following := {tas with marks := []}},by decide⟩⟩
  intro x
  simp [eat,Eat,vowel_iff,consonant_iff,lose_iff,and_assoc]


/-! ## Dhi and luk

An ending proposal records whether a suffix remains. Thus an
unchanged ending, a replacement and whole-affix luk are testable.
A suffix with zero audible segments is distinct from luk.
For 101–103 we follow the Kāśikā's wording. In particular the
consonant-onset test at 101 rejects hi bearing an initial iṭ. A hi
already replaced by tātaṅ is no longer the cited ending.
The Sanskrit Documents heading of 102 has the pinned long pṝ. Its
Nyāsa allows the two vṛ entries and explains why Vedic śṛṇu-dhi
preempts the otherwise applicable luk. Later lengthening of dhi
is outside this prescription.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.101.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.102.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.103.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.104.htm
-/

inductive Stem where
  | hu | sru | srnu | prFill | kr | vrN | vrY | other
  deriving DecidableEq
inductive Slot where
  | visible (sounds : Text)
  | luk
  deriving DecidableEq

structure Order where
  stem : Stem
  current : Text
  following : Affix
  vedic : Bool := false
  out : Slot

def dhi (test : Order → Bool) (x : Order) :=
  x.following.tag == .hi && test x && x.out == .visible ['D','i']
def Dhi (x : Order) := x.following.tag = .hi ∧ x.out = .visible ['D','i']
private theorem dhi_iff (test : Order → Bool) (x : Order) :
    dhi test x ↔ Dhi x ∧ test x := by
  simp [dhi,Dhi,and_assoc,and_left_comm,and_comm]

def regular (x : Order) :=
  x.following.consonant && (x.stem == .hu || x.current.getLast?.any B152.jhal)
def Regular (x : Order) :=
  Dhi x ∧ Consonant x.following ∧
    (x.stem = .hu ∨ ∃ p c, x.current = p ++ [c] ∧ Jhal c)
private theorem jhalEnd (s : Text) :
    s.getLast?.any B152.jhal ↔ ∃ p c, s = p ++ [c] ∧ Jhal c := by
  constructor
  · cases h : s.getLast? with
    | none => simp
    | some c =>
      obtain ⟨p,rfl⟩ := List.getLast?_eq_some_iff.mp h
      exact fun k => ⟨p,c,rfl,(jhal_iff c).mp k⟩
  · rintro ⟨p,c,rfl,k⟩
    simp [jhal_iff,k]

private def offer : Order :=
  {stem := .hu,current := "juhu".toList,following := hi,out := .visible ['D','i']}

-- coverage: 6.4.101 | exactRegular | Replace consonant-initial imperative hi by dhi after hu or a jhal-final stem.
-- reading: 6.4.101 | exactRegular | Kāśikā and Nyāsa take the onset condition on the ending and the final jhal on the aṅga. | Terminal verbal unit, current sounds and identity of the ending after any visible augment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactRegular : RuleExact "6.4.101" (dhi regular) Regular := by
  refine ⟨?_,⟨offer,by decide⟩,⟨{offer with stem := .other,current := "rud".toList,following := {hi with sounds := "ihi".toList}},by decide⟩⟩
  intro x
  simp [dhi_iff,Regular,regular,consonant_iff,jhalEnd]

def vedicList (x : Order) :=
  x.vedic && [Stem.sru,.srnu,.prFill,.kr,.vrN,.vrY].contains x.stem
def VedicList (x : Order) :=
  Dhi x ∧ x.vedic ∧ (x.stem = .sru ∨ x.stem = .srnu ∨ x.stem = .prFill ∨
    x.stem = .kr ∨ x.stem = .vrN ∨ x.stem = .vrY)
private def listen : Order :=
  {offer with stem := .srnu,current := "SfRu".toList,vedic := true}

-- coverage: 6.4.102 | exactVedicList | Vedic hi becomes dhi after śru, śṛṇu, pṝ, kṛ and vṛ.
-- reading: 6.4.102 | exactVedicList | Sanskrit Documents Kāśikā and Nyāsa include vṛṅ and vṛñ, distinguishing śṛṇu from bare śru and overriding hi loss there. | Actual immediately preceding stem identity, register and current hi. | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.102.htm
theorem exactVedicList : RuleExact "6.4.102" (dhi vedicList) VedicList := by
  refine ⟨?_,⟨listen,by decide⟩,⟨{listen with vedic := false},by decide⟩⟩
  intro x
  simp [dhi_iff,vedicList,VedicList]

def notNgit (x : Order) := x.vedic && !x.following.marks.contains 'N'
def NotNgit (x : Order) := Dhi x ∧ x.vedic ∧ 'N' ∉ x.following.marks

private def rejoice : Order :=
  {stem := .other,current := "rAram".toList,vedic := true,
   following := {hi with marks := ['p']},out := .visible ['D','i']}

-- coverage: 6.4.103 | exactNotNgit | Vedic hi without ṅ status receives dhi independently of the preceding list.
-- reading: 6.4.103 | exactNotNgit | Kāśikā and Nyāsa follow the non-ṅit branch available through 3.4.88. | Vedic use, actual hi and its effective markers, proposed ending. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactNotNgit : RuleExact "6.4.103" (dhi notNgit) NotNgit := by
  refine ⟨?_,⟨rejoice,by decide⟩,⟨{rejoice with following := hi},by decide⟩⟩
  intro x
  simp [dhi_iff,notNgit,NotNgit]

/-- The following row begins at ciṇ or another left affix. Its tail
is the series of affixes after it at this stage. We operate on
the first slot once, including in a longer chain such as akāritarām.
The deleted slot remains in the result, inhibiting iteration through
it under the opacity described at 104. -/
structure Row where
  left : AffixId
  following : List Text
  out : List Slot

def afterCin (x : Row) :=
  x.left == .cin && !x.following.isEmpty &&
    x.out == .luk :: x.following.tail.map Slot.visible
def AfterCin (x : Row) := x.left = .cin ∧
  ∃ a rest, x.following = a :: rest ∧ x.out = .luk :: rest.map Slot.visible

private def comparison : Row :=
  ⟨.cin,["ta".toList,"tarAm".toList],[.luk,.visible "tarAm".toList]⟩

-- coverage: 6.4.104 | exactAfterCin | Apply luk to the first suffix after ciṇ, preserving all further slots.
-- reading: 6.4.104 | exactAfterCin | Kāśikā and Nyāsa prevent repeated deletion through the first invisible ta in akāritarām. | Left affix identity and sequence of following suffix slots with visible sounds. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactAfterCin : RuleExact "6.4.104" afterCin AfterCin := by
  refine ⟨?_,⟨comparison,by decide⟩,⟨{comparison with out := [.luk,.luk]},by decide⟩⟩
  intro x
  cases h : x.following <;> simp [afterCin,AfterCin,h,and_assoc]

def afterA (x : Order) :=
  x.current.getLast? == some 'a' && x.following.tag == .hi && x.out == .luk
def AfterA (x : Order) :=
  (∃ p, x.current = p ++ ['a']) ∧ x.following.tag = .hi ∧ x.out = .luk

private def cook : Order :=
  {stem := .other,current := "paca".toList,following := hi,out := .luk}

-- coverage: 6.4.105 | exactAfterA | Apply luk to imperative hi after a short-a-final aṅga.
-- reading: 6.4.105 | exactAfterA | Kāśikā takes the time restriction of at to exclude ā. | Current aṅga, grammatical identity of the next ending and proposed suffix slot. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactAfterA : RuleExact "6.4.105" afterA AfterA := by
  refine ⟨?_,⟨cook,by decide⟩,⟨{cook with current := "lunA".toList},by decide⟩⟩
  intro x
  simp [afterA,AfterA,List.getLast?_eq_some_iff,and_assoc]

/-! ## Affix-final u and karoti

In 106 we include the commentarial addition of a Vedic option.
As usual we test the general grant before lexical exceptions,
in particular the special śṛṇu treatment. Rule 107 is about
the final u alone, even when the affix contains other segments.
In 110 the classification of the following ending includes the
historical sārvadhātuka admitted in the Kāśikā, for example when
hi has undergone luk in kuru. The history field records the
original ending regardless of the visible slot.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.106.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.110.htm
-/

inductive UOrigin where
  | u | otherAffix | root
  deriving DecidableEq
structure UEdge where
  left : Text
  last : Char
  origin : UOrigin
  karoti : Bool := false
  following : Affix

def uDomain (x : UEdge) :=
  x.last == 'u' && x.origin != .root && !cluster x.left
def UDomain (x : UEdge) :=
  x.last = 'u' ∧ (x.origin = .u ∨ x.origin = .otherAffix) ∧ ¬Cluster x.left
private theorem u_iff (x : UEdge) : uDomain x ↔ UDomain x := by
  cases h : x.origin <;> simp [uDomain,UDomain,h,← cluster_iff,and_assoc]

structure UCommand extends UEdge where
  vedic : Bool := false
  out : Slot

def afterU (x : UCommand) :=
  uDomain x.toUEdge && x.following.tag == .hi &&
    (if x.vedic then [Slot.luk,.visible x.following.sounds] else [.luk]).contains x.out
def AfterU (x : UCommand) := UDomain x.toUEdge ∧ x.following.tag = .hi ∧
  (x.out = .luk ∨ (x.vedic ∧ x.out = .visible x.following.sounds))

private def gather : UCommand :=
  {left := "cin".toList,last := 'u',origin := .otherAffix,following := hi,out := .luk}

-- coverage: 6.4.106 | exactAfterU | Apply luk to hi after affix-final short u not preceded by a cluster, also permitting retention in Vedic use.
-- reading: 6.4.106 | exactAfterU | Kāśikā with the stated Vedic supplement. General result before the special override at śṛṇu. | Affix versus root origin, current stem, hi analysis, register and suffix proposal. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactAfterU : RuleExact "6.4.106" afterU AfterU := by
  refine ⟨?_,⟨gather,by decide⟩,⟨{gather with left := "Apn".toList},by decide⟩⟩
  intro x
  cases h : x.vedic <;> simp [afterU,AfterU,h,u_iff,and_assoc]

structure UChange extends UEdge where
  out : Text

private def mv (a : Affix) := a.sounds.head?.any (fun c => c == 'm' || c == 'v')
def MV (a : Affix) := ∃ t, a.sounds = 'm' :: t ∨ a.sounds = 'v' :: t
private theorem mv_iff (a : Affix) : mv a ↔ MV a := by
  cases h : a.sounds <;> simp [mv,MV,h,exists_or]

def uOption (x : UChange) :=
  uDomain x.toUEdge && mv x.following && [x.left,x.left ++ [x.last]].contains x.out
def UOption (x : UChange) :=
  UDomain x.toUEdge ∧ MV x.following ∧ (x.out = x.left ∨ x.out = x.left ++ [x.last])

private def vas : Affix := {tas with sounds := "vas".toList}
private def pressing : UChange :=
  {left := "sun".toList,last := 'u',origin := .otherAffix,following := vas,out := "sun".toList}

-- coverage: 6.4.107 | exactUOption | Before a suffix starting with m or v, retain or remove just the unclustered final short u of an affix.
-- reading: 6.4.107 | exactUOption | Kāśikā distinguishes final-sound deletion from affix luk, before the karoti exception. | Source of final u, preceding sounds, actual suffix onset and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactUOption : RuleExact "6.4.107" uOption UOption := by
  refine ⟨?_,⟨pressing,by decide⟩,⟨{pressing with out := "su".toList},by decide⟩⟩
  intro x
  simp [uOption,UOption,u_iff,mv_iff,and_assoc]

def obligatory (x : UChange) :=
  x.karoti && x.origin == .u && x.last == 'u' && x.out == x.left
def Obligatory (x : UChange) :=
  x.karoti ∧ x.origin = .u ∧ x.last = 'u' ∧ x.out = x.left
private theorem mandatory_iff (x : UChange) : obligatory x ↔ Obligatory x := by
  simp [obligatory,Obligatory,and_assoc]

def doMV (x : UChange) := mv x.following && obligatory x
def DoMV (x : UChange) := MV x.following ∧ Obligatory x

private def doing : UChange :=
  {left := "kur".toList,last := 'u',origin := .u,karoti := true,following := vas,
   out := "kur".toList}

-- coverage: 6.4.108 | exactDoMV | Delete karoti's u affix obligatorily before initial m or v.
-- reading: 6.4.108 | exactDoMV | Kāśikā takes nityam as superseding the optional u treatment. | Root identity, current stem and affix-final u, visible onset of the next suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactDoMV : RuleExact "6.4.108" doMV DoMV := by
  refine ⟨?_,⟨doing,by decide⟩,⟨{doing with out := "kuru".toList},by decide⟩⟩
  intro x
  simp [doMV,DoMV,mv_iff,mandatory_iff]

def doY (x : UChange) := x.following.sounds.head? == some 'y' && obligatory x
def DoY (x : UChange) :=
  (∃ t, x.following.sounds = 'y' :: t) ∧ Obligatory x
private def yat : Affix := {tas with sounds := "yAt".toList}

-- coverage: 6.4.109 | exactDoY | Delete karoti's u affix obligatorily before a y-initial suffix.
-- reading: 6.4.109 | exactDoY | Kāśikā keeps the mandatory mode and karoti restriction with the new onset. | Root and affix identities, actual onset and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactDoY : RuleExact "6.4.109" doY DoY := by
  refine ⟨?_,⟨{doing with following := yat},by decide⟩,⟨doing,by decide⟩⟩
  intro x
  cases h : x.following.sounds <;> simp [doY,DoY,h,mandatory_iff]

def weak (a : Affix) := a.series == .sarva && a.kn
def Weak (a : Affix) := a.series = .sarva ∧ Marked a
private theorem weak_iff (a : Affix) : weak a ↔ Weak a := by simp [weak,Weak,kn_iff]

structure Make where
  prior : Text
  base : Text
  origin : UOrigin
  karoti : Bool
  history : Affix
  visible : Slot
  out : Text

def toU (x : Make) :=
  x.karoti && x.origin == .u && x.base == "karu".toList && weak x.history &&
    x.out == x.prior ++ (x.base.set 1 'u')
def ToU (x : Make) :=
  x.karoti ∧ x.origin = .u ∧ x.base = ['k','a','r','u'] ∧ Weak x.history ∧
    x.out = x.prior ++ ['k','u','r','u']

private def make : Make := ⟨[],"karu".toList,.u,true,hi,.luk,"kuru".toList⟩

-- coverage: 6.4.110 | exactToU | Change a in karu to u before k or ṅ marked sārvadhātuka, including the historical ending of kuru.
-- reading: 6.4.110 | exactToU | Kāśikā bhūtapūrva interpretation. The analyzed following suffix can be absent at the visible junction. | Karoti base, u suffix, historical ending with effective markers and visible slot. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactToU : RuleExact "6.4.110" toU ToU := by
  refine ⟨?_,⟨make,by decide⟩,⟨{make with history := {hi with marks := ['p']}},by decide⟩⟩
  intro x
  have h : "karu".toList = ['k','a','r','u'] := rfl
  by_cases k : x.base = ['k','a','r','u'] <;> simp [toU,ToU,k,h,weak_iff,and_assoc]

theorem kuru :
    afterU {left := "kar".toList,last := 'u',origin := .u,karoti := true,
            following := make.history,out := make.visible} ∧ toU make ∧
    uOption {doing with out := "kuru".toList} ∧ ¬ doMV {doing with out := "kuru".toList} := by
  decide


/-! ## The a of śnam and as, and the ā of śnā and the abhyasta

The origin of the selected a distinguishes the class infix and
as 'be' from other occurrences. The right-hand stretch of the root
after the infix can be arbitrary. Abhyasta is a technical designation,
not a string-repetition test. It includes the independent assignments
of 6.1.6 such as daridrā. Jahāti refers to hāk in the giving-up sense,
distinct from the hāṅ entry. 116 varies short i against the ī of 113,
and 117 adds the third form before hi.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.114.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.117.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.119.htm
-/

inductive UnitA where
  | snam | asBe | other
  deriving DecidableEq
structure AInside where
  left : Text
  unit : UnitA
  sounds : Text
  right : Text
  following : Affix
  out : Text

def aInside (x : AInside) :=
  weak x.following && [(UnitA.snam,['n','a']),(.asBe,['a','s'])].contains (x.unit,x.sounds) &&
    x.out == x.left ++ x.sounds.erase 'a' ++ x.right
def AInsideChange (x : AInside) :=
  Weak x.following ∧
    ((x.unit = .snam ∧ x.sounds = ['n','a'] ∧ x.out = x.left ++ 'n' :: x.right) ∨
     (x.unit = .asBe ∧ x.sounds = ['a','s'] ∧ x.out = x.left ++ 's' :: x.right))

private def breakStem : AInside := ⟨"Bi".toList,.snam,['n','a'],['d'],tas,"Bind".toList⟩
private def be : AInside := ⟨[],.asBe,['a','s'],[],hi,['s']⟩

-- coverage: 6.4.111 | exactAInside | Delete the a of the śnam infix or the root as before marked sārvadhātuka.
-- reading: 6.4.111 | exactAInside | Kāśikā reads śna and as separately. The surviving n or s remains in place before further consonant operations. | Lexical unit or infix, surrounding material and k or ṅ marked following suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactAInside : RuleExact "6.4.111" aInside AInsideChange := by
  refine ⟨?_,⟨breakStem,by decide⟩,⟨{breakStem with unit := .other},by decide⟩⟩
  intro x
  cases e : x.unit <;> simp [aInside,AInsideChange,weak_iff,e,and_assoc]
  all_goals intro _ h; rw [h]; simp

inductive LongRoot where
  | daridra | bhi | jahati | jihite | other
  deriving DecidableEq

structure Long where
  root : LongRoot := .other
  left : Text
  last : Char
  sna : Bool := false
  abhyasta : Bool := false
  ghu : Bool := false
  following : Affix
  out : Text

def longSite (x : Long) :=
  weak x.following && (x.sna || x.abhyasta) && x.last == 'A'
def LongSite (x : Long) :=
  Weak x.following ∧ (x.sna ∨ x.abhyasta) ∧ x.last = 'A'
private theorem longSite_iff (x : Long) : longSite x ↔ LongSite x := by
  simp [longSite,LongSite,weak_iff,and_assoc]

def runFinal (test : Long → Bool) (tails : List Text) (x : Long) :=
  test x && (tails.map (x.left ++ ·)).contains x.out
private theorem final_iff (test : Long → Bool) (tails : List Text) (x : Long) :
    runFinal test tails x ↔ test x ∧ ∃ t ∈ tails, x.out = x.left ++ t := by
  simp [runFinal,eq_comm (a := x.out)]

def DropLong (x : Long) := LongSite x ∧ x.out = x.left

private def reap : Long :=
  {left := "lun".toList,last := 'A',sna := true,following := anti,out := "lun".toList}

-- coverage: 6.4.112 | exactDropLong | Delete final ā of a śnā-final or abhyasta stem before marked sārvadhātuka.
-- reading: 6.4.112 | exactDropLong | Kāśikā base grant prior to the consonant-onset prescriptions. | Current final sound, śnā suffix or technical abhyasta status and k or ṅ marked ending. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactDropLong : RuleExact "6.4.112" (runFinal longSite [[]]) DropLong := by
  refine ⟨?_,⟨reap,by decide⟩,⟨{reap with following := {anti with marks := []}},by decide⟩⟩
  intro x
  simp [final_iff,DropLong,longSite_iff]

def longI (x : Long) := longSite x && !x.ghu && x.following.consonant
def LongI (x : Long) :=
  LongSite x ∧ x.ghu = false ∧ Consonant x.following ∧ x.out = x.left ++ ['I']

private def cut : Long := {reap with following := tas,out := "lunI".toList}

-- coverage: 6.4.113 | exactLongI | Change the same final ā to ī before a consonant-initial marked sārvadhātuka, excluding ghu.
-- reading: 6.4.113 | exactLongI | Kāśikā exception to 6.4.112, retaining the prerequisite śnā or abhyasta designation. | Stem and designation history, ghu status, suffix class, markers and onset. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactLongI : RuleExact "6.4.113" (runFinal longI [['I']]) LongI := by
  refine ⟨?_,⟨cut,by decide⟩,⟨{cut with ghu := true},by decide⟩⟩
  intro x
  simp [final_iff,longI,LongI,longSite_iff,consonant_iff,and_assoc]

def markedHal (x : Long) := weak x.following && x.following.consonant
def MarkedHal (x : Long) := Weak x.following ∧ Consonant x.following
private theorem markedHal_iff (x : Long) : markedHal x ↔ MarkedHal x := by
  simp [markedHal,MarkedHal,weak_iff,consonant_iff]

def particular (r : LongRoot) (c : Char) (x : Long) :=
  x.root == r && x.last == c && markedHal x

def Poor (x : Long) :=
  x.root = .daridra ∧ x.last = 'A' ∧ MarkedHal x ∧ x.out = x.left ++ ['i']
private def poor : Long :=
  {root := .daridra,left := "daridr".toList,last := 'A',abhyasta := true,
   following := tas,out := "daridri".toList}

-- coverage: 6.4.114 | exactPoor | Daridrā takes short i for final ā before consonant-initial marked sārvadhātuka.
-- reading: 6.4.114 | exactPoor | Kāśikā and Nyāsa read the root as daridrā despite the sūtra's short citation. The ārdhadhātuka supplement is separate. | Lexical root, actual final, class and effective markers and onset of the next affix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactPoor : RuleExact "6.4.114" (runFinal (particular .daridra 'A') [['i']]) Poor := by
  refine ⟨?_,⟨poor,by decide⟩,⟨{poor with following := anti},by decide⟩⟩
  intro x
  simp [final_iff,particular,Poor,markedHal_iff,and_assoc]

def TwoI (x : Long) := x.out = x.left ++ ['i'] ∨ x.out = x.left ++ ['I']
def Fear (x : Long) := x.root = .bhi ∧ x.last = 'I' ∧ MarkedHal x ∧ TwoI x
private def fear : Long :=
  {root := .bhi,left := "biB".toList,last := 'I',abhyasta := true,
   following := tas,out := "biBi".toList}

-- coverage: 6.4.115 | exactFear | Bhī admits short i or original ī before consonant-initial marked sārvadhātuka.
-- reading: 6.4.115 | exactFear | Kāśikā retains the consonant and marker conditions and excludes ārdhadhātuka as in bhīyate. | Actual bhī stem, suffix class, onset, effective markers and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactFear : RuleExact "6.4.115" (runFinal (particular .bhi 'I') [['i'],['I']]) Fear := by
  refine ⟨?_,⟨fear,by decide⟩,⟨{fear with following := {sounds := "ya".toList,marks := ['k']}},by decide⟩⟩
  intro x
  simp [final_iff,particular,Fear,markedHal_iff,TwoI,and_assoc]

def Leave (x : Long) := x.root = .jahati ∧ x.last = 'A' ∧ MarkedHal x ∧ TwoI x
private def leave : Long :=
  {root := .jahati,left := "jah".toList,last := 'A',abhyasta := true,
   following := tas,out := "jahI".toList}

-- coverage: 6.4.116 | exactLeave | Jahāti takes short i or the ī of 6.4.113 before consonant-initial marked sārvadhātuka.
-- reading: 6.4.116 | exactLeave | Kāśikā varies the two lengths before the special hi and y provisions. | Hāk distinguished from hāṅ, current aṅga, suffix category, onset and markers. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactLeave : RuleExact "6.4.116" (runFinal (particular .jahati 'A') [['i'],['I']]) Leave := by
  refine ⟨?_,⟨leave,by decide⟩,⟨{leave with root := .jihite},by decide⟩⟩
  intro x
  simp [final_iff,particular,Leave,markedHal_iff,TwoI,and_assoc]

def leaveHi (x : Long) := particular .jahati 'A' x && x.following.tag == .hi
def LeaveHi (x : Long) :=
  x.root = .jahati ∧ x.last = 'A' ∧ MarkedHal x ∧ x.following.tag = .hi ∧
  (TwoI x ∨ x.out = x.left ++ ['A'])

private def demand : Long := {leave with following := hi,out := "jahA".toList}

-- coverage: 6.4.117 | exactLeaveHi | Before marked imperative hi, jahāti admits ā as well as i and ī.
-- reading: 6.4.117 | exactLeaveHi | Kāśikā takes ca cumulatively, producing the three stems underlying jahāhi, jahihi and jahīhi. | Lexical root, final ā, hi identity, its current onset and marker status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactLeaveHi :
    RuleExact "6.4.117" (runFinal leaveHi [['i'],['I'],['A']]) LeaveHi := by
  refine ⟨?_,⟨demand,by decide⟩,⟨{demand with following := tas},by decide⟩⟩
  intro x
  simp [final_iff,leaveHi,particular,LeaveHi,markedHal_iff,TwoI,and_assoc,or_assoc]

def leaveY (x : Long) :=
  x.root == .jahati && x.last == 'A' && weak x.following &&
    x.following.sounds.head? == some 'y'
def LeaveY (x : Long) :=
  x.root = .jahati ∧ x.last = 'A' ∧ Weak x.following ∧
  (∃ t, x.following.sounds = 'y' :: t) ∧ x.out = x.left

-- coverage: 6.4.118 | exactLeaveY | Delete the final ā of jahāti before a y-initial marked sārvadhātuka.
-- reading: 6.4.118 | exactLeaveY | Kāśikā deletion gives jah before yāt and other y-initial endings, overriding the two i choices. | Lexical identity, stem final and actual onset, class and markers of the suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactLeaveY : RuleExact "6.4.118" (runFinal leaveY [[]]) LeaveY := by
  refine ⟨?_,⟨{leave with following := yat,out := "jah".toList},by decide⟩,
    ⟨{leave with following := yat},by decide⟩⟩
  intro x
  cases h : x.following.sounds <;> simp [final_iff,leaveY,LeaveY,h,weak_iff,and_assoc]

/-- For as the final s takes e, and 111 removes a independently.
The hi-to-dhi operation sees the unreplaced final s. The field
copy is the whole abhyāsa, empty in as, and the rest is the
current non-copy part of the stem before its last phoneme. -/
structure ECommand where
  ghu : Bool
  asBe : Bool
  copy : Text
  rest : Text
  last : Char
  following : Affix
  out : Text

def commandE (x : ECommand) :=
  (x.ghu || x.asBe) && x.following.tag == .hi && weak x.following &&
    x.out == ((x.copy ++ x.rest ++ [x.last]).drop x.copy.length).dropLast ++ ['e']
def CommandE (x : ECommand) :=
  (x.ghu ∨ x.asBe) ∧ x.following.tag = .hi ∧ Weak x.following ∧ x.out = x.rest ++ ['e']

private def give : ECommand := ⟨true,false,"da".toList,['d'],'A',hi,"de".toList⟩
private def exist : ECommand := ⟨false,true,[],[],'s',hi,['e']⟩

-- coverage: 6.4.119 | exactCommandE | Ghu stems and as replace the final by e and lose the entire reduplicative copy before hi.
-- reading: 6.4.119 | exactCommandE | Kāśikā and Nyāsa couple both edits. As has no abhyāsa and its a is removed separately by 6.4.111. | Ghu or as analysis, abhyāsa boundary, current stem, effective marked hi and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactCommandE : RuleExact "6.4.119" commandE CommandE := by
  refine ⟨?_,⟨give,by decide⟩,⟨{give with out := "dade".toList},by decide⟩⟩
  intro x
  simp [commandE,CommandE,weak_iff,and_assoc,List.append_assoc]

theorem edhi :
    aInside be ∧ commandE exist ∧
    dhi regular {stem := .other,current := be.out,following := be.following,
                 out := .visible ['D','i']} ∧ exist.out ++ ['D','i'] = "eDi".toList := by
  decide


/-! ## The bha domain

The input gives the technical bha status from the independent
designation rules under 1.4. Here we test the stem changes governed
by 6.4.129. An identity denotes the cited final component, so a
preceding word or a complex base is allowed. The output covers
the entire stem. For v becoming u in 131–133 we include contraction
with the following vowel under 6.1.108. In 133 we also perform the
resulting u+u or a+u coalescence inside the selected lexical item.
Other combinations across the left cut, ṣatva, ñatva, voicing and
vṛddhi are separate.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.130.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.131.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.132.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.133.htm
-/

inductive FinalPart where
  | padFromPada | vasu | kvasu | vahNvi | svan | yuvan | maghavan
  | anc | dhatu | atman | vimsati | other
  deriving DecidableEq

structure Bha where
  prior : Text
  part : FinalPart
  body : Text
  bha : Bool
  following : Affix
  taddhita : Bool := false
  mantra : Bool := false
  out : Text

def localEdit (who : List FinalPart) (before after : Text) (x : Bha) :=
  x.bha && who.contains x.part && x.body == before &&
    x.out == x.prior ++ after
def LocalEdit (x : Bha) (before after : Text) :=
  x.bha ∧ x.body = before ∧ x.out = x.prior ++ after
private theorem local_iff (who : List FinalPart) (before after : Text) (x : Bha) :
    localEdit who before after x ↔ x.part ∈ who ∧ LocalEdit x before after := by
  simp [localEdit,LocalEdit,and_assoc,and_left_comm,and_comm]

private def instrument : Affix := {tag := .inst,sounds := ['A'],series := .nominal}
private def biped : Bha :=
  {prior := "dvi".toList,part := .padFromPada,body := "pAd".toList,
   bha := true,following := instrument,out := "dvipad".toList}

def foot (x : Bha) := localEdit [.padFromPada] "pAd".toList "pad".toList x
def Foot (x : Bha) :=
  x.part = .padFromPada ∧ LocalEdit x ['p','A','d'] ['p','a','d']

-- coverage: 6.4.130 | exactFoot | Replace the pād component of a bha stem by pad without disturbing earlier material.
-- reading: 6.4.130 | exactFoot | Kāśikā and Nyāsa identify pād from pāda with lost final a. The replacement concerns just that part. | Status of the full stem, terminal lexical unit, its history and segmented spelling. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactFoot : RuleExact "6.4.130" foot Foot := by
  refine ⟨?_,⟨biped,by decide⟩,⟨{biped with bha := false,following := dual},by decide⟩⟩
  intro x
  simp [foot,Foot,local_iff]

private def vocalize (choices : List FinalPart) (following : Char) (final : Char)
    (u : Char) (x : Bha) :=
  localEdit choices ['v',following,final] [u,final] x

def Vasu (x : Bha) :=
  (x.part = .vasu ∨ x.part = .kvasu) ∧ LocalEdit x ['v','a','s'] ['u','s']

private def knowing : Bha :=
  {prior := "vid".toList,part := .vasu,body := "vas".toList,bha := true,
   following := instrument,out := "vidus".toList}

-- coverage: 6.4.131 | exactVasu | Vocalize v to u in bha stems ending in vasu or kvasu, yielding us before ṣatva.
-- reading: 6.4.131 | exactVasu | Kāśikā extends vasu to kvasu. The following a is absorbed into the samprasāraṇa vowel. | Independent bha designation, cited suffix and its surviving sounds, preceding material. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactVasu :
    RuleExact "6.4.131" (vocalize [.vasu,.kvasu] 'a' 's' 'u') Vasu := by
  refine ⟨?_,⟨knowing,by decide⟩,⟨{knowing with part := .other},by decide⟩⟩
  intro x
  simp [vocalize,Vasu,local_iff]

def Carrier (x : Bha) := x.part = .vahNvi ∧ LocalEdit x ['v','A','h'] ['U','h']
private def carrier : Bha :=
  {prior := "prazWa".toList,part := .vahNvi,body := "vAh".toList,bha := true,
   following := instrument,out := "prazWaUh".toList}

-- coverage: 6.4.132 | exactCarrier | Supply long ū for v in a final vāh component of a bha stem, giving ūh before external coalescence.
-- reading: 6.4.132 | exactCarrier | Kāśikā and Nyāsa take the ṇvi derivative of vah. The ūṭh result precedes the separate vṛddhi of 6.1.89. | Final lexical derivative, current preceding material, bha and stem proposal. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactCarrier :
    RuleExact "6.4.132" (vocalize [.vahNvi] 'A' 'h' 'U') Carrier := by
  refine ⟨?_,⟨carrier,by decide⟩,⟨{carrier with out := "prazWauh".toList},by decide⟩⟩
  intro x
  simp [vocalize,Carrier,local_iff]

/-- The three internal outcomes of joining a samprasāraṇa u
to the preceding segment after the following a has been absorbed.
The table describes input material up to the v, not output strings. -/
private def fuse : Text → Text
  | ['y','u'] => ['y','U']
  | ['m','a','G','a'] => ['m','a','G','o']
  | p => p ++ ['u']
private def group : List (FinalPart × Text) :=
  [(.svan,['S']),(.yuvan,['y','u']),(.maghavan,['m','a','G','a'])]

def three (x : Bha) :=
  !x.taddhita && group.any (fun e =>
    localEdit [e.1] (e.2 ++ ['v','a','n']) (fuse e.2 ++ ['n']) x)
def Three (x : Bha) := x.taddhita = false ∧
  ((x.part = .svan ∧ LocalEdit x "Svan".toList "Sun".toList) ∨
   (x.part = .yuvan ∧ LocalEdit x "yuvan".toList "yUn".toList) ∨
   (x.part = .maghavan ∧ LocalEdit x "maGavan".toList "maGon".toList))

private def young : Bha :=
  {prior := [],part := .yuvan,body := "yuvan".toList,bha := true,
   following := instrument,out := "yUn".toList}

-- coverage: 6.4.133 | exactThree | Vocalize the final v sequence of śvan, yuvan and maghavan before non-taddhita in bha, giving śun, yūn and maghon.
-- reading: 6.4.133 | exactThree | Kāśikā requires actual an-final forms, excluding derivatives such as yuvatī and maghavat. Includes internal vowel joining. | Lexical component and current form, following affix classification and bha designation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactThree : RuleExact "6.4.133" three Three := by
  refine ⟨?_,⟨young,by decide⟩,⟨{young with taddhita := true},by decide⟩⟩
  intro x
  simp [three,Three,group,fuse,local_iff]

/-! ## The vowel of an

The stem is split before its last two phonemes. The specific aṇ
provision of 135 belongs to the exceptions to the preservation at
6.4.167. Han and dhṛtarājan are identified by their lexical source,
so modifications of h or earlier vowels can be handled separately.
The long śī of 136 is the 7.1.19 substitute, distinct from śi.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.135.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.136.htm
-/

inductive AnPart where
  | han | dhrtarajan | other
  deriving DecidableEq

structure An where
  left : Text
  penult : Char
  last : Char
  part : AnPart := .other
  bha : Bool
  following : Affix
  out : Text

def anTest (x : An) := x.bha && (x.penult,x.last) == ('a','n')
def AnTest (x : An) := x.bha ∧ x.penult = 'a' ∧ x.last = 'n'
private theorem an_iff (x : An) : anTest x ↔ AnTest x := by
  simp [anTest,AnTest]

def dropA (x : An) :=
  anTest x && x.out == B155.editPenult (x.left ++ [x.penult,x.last]) none
def DropA (x : An) := AnTest x ∧ x.out = x.left ++ ['n']

private def king : An :=
  {left := "rAj".toList,penult := 'a',last := 'n',bha := true,following := instrument,
   out := "rAjn".toList}

-- coverage: 6.4.134 | exactDropA | Delete the a of a current final an of a bha stem.
-- reading: 6.4.134 | exactDropA | Kāśikā requires n to remain final, excluding the modified base in rājakīya. General grant before later qualifications. | Current stem, its final two sounds and technical bha status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactDropA : RuleExact "6.4.134" dropA DropA := by
  refine ⟨?_,⟨king,by decide⟩,⟨{king with last := 'k'},by decide⟩⟩
  intro x
  by_cases h : x.last = 'n' <;>
    simp [dropA,DropA,an_iff,AnTest,h,B155.editPenult_at,and_assoc]

def retainA (x : An) := anTest x && x.out == x.left ++ [x.penult,x.last]
def RetainA (x : An) := AnTest x ∧ x.out = x.left ++ ['a','n']
private theorem retainA_iff (x : An) : retainA x ↔ RetainA x := by
  by_cases h : x.last = 'n' <;> by_cases k : x.penult = 'a' <;>
    simp [retainA,RetainA,an_iff,AnTest,h,k]

def beforeAn (x : An) :=
  x.following.tag == .ani &&
    (x.left.getLast? == some 'z' || x.part != .other) && dropA x
def BeforeAn (x : An) :=
  x.following.tag = .ani ∧
    ((∃ t, x.left = t ++ ['z']) ∨ x.part = .han ∨ x.part = .dhrtarajan) ∧ DropA x

private def carpenter : An :=
  {king with left := "takz".toList,following := {tag := .ani,sounds := ['a'],marks := ['R']},
             out := "takzn".toList}

-- coverage: 6.4.135 | exactBeforeAn | Before aṇ delete a of final an after ṣ or in han and dhṛtarājan.
-- reading: 6.4.135 | exactBeforeAn | Kāśikā specific aṇ grant despite the general preservation provision at 6.4.167. | Bha status, current final cluster, actual suffix identity and lexical history. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactBeforeAn : RuleExact "6.4.135" beforeAn BeforeAn := by
  refine ⟨?_,⟨carpenter,by decide⟩,
    ⟨{carpenter with left := "sAm".toList,out := "sAmn".toList},by decide⟩⟩
  intro x
  cases h : x.part <;> simp [beforeAn,BeforeAn,exactDropA.iff_spec,h,
    List.getLast?_eq_some_iff,and_assoc]

def twoEndings (x : An) :=
  [AffixId.loc,.shi].contains x.following.tag && (dropA x || retainA x)
def TwoEndings (x : An) :=
  (x.following.tag = .loc ∨ x.following.tag = .shi) ∧ AnTest x ∧
    (x.out = x.left ++ ['n'] ∨ x.out = x.left ++ ['a','n'])

private def atKing : An :=
  {king with following := {tag := .loc,sounds := ['i'],marks := ['N'],series := .nominal},
             out := "rAjan".toList}

-- coverage: 6.4.136 | exactTwoEndings | Allow retention or loss of a in bha-final an before ṅi or long śī.
-- reading: 6.4.136 | exactTwoEndings | Kāśikā with Nyāsa on the distinction from short śi. The cluster prohibition is separate. | Actual ending identity, current stem and bha status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactTwoEndings : RuleExact "6.4.136" twoEndings TwoEndings := by
  refine ⟨?_,⟨atKing,by decide⟩,⟨king,by decide⟩⟩
  intro x
  simp [twoEndings,TwoEndings,exactDropA.iff_spec,DropA,retainA_iff,RetainA,and_or_left]

def protect (x : An) :=
  cluster x.left && x.left.getLast?.any (['v','m'].contains ·) && retainA x
def Protect (x : An) :=
  Cluster x.left ∧ (∃ t c, x.left = t ++ [c] ∧ (c = 'v' ∨ c = 'm')) ∧ RetainA x
private theorem vm (s : Text) :
    s.getLast?.any (['v','m'].contains ·) ↔ ∃ t c, s = t ++ [c] ∧ (c = 'v' ∨ c = 'm') := by
  constructor
  · cases h : s.getLast? with
    | none => simp
    | some c =>
      obtain ⟨t,rfl⟩ := List.getLast?_eq_some_iff.mp h
      exact fun k => ⟨t,c,rfl,by simpa using k⟩
  · rintro ⟨t,c,rfl,k⟩
    simpa using k

private def skin : An := {king with left := "carm".toList,out := "carman".toList}

-- coverage: 6.4.137 | exactProtect | Preserve an after a consonant cluster ending in v or m.
-- reading: 6.4.137 | exactProtect | Kāśikā requires both the cluster and its final consonant. A solitary m or a cluster ending in ṣ does not suffice. | Bha status and entire preceding stretch of the current an-final stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactProtect : RuleExact "6.4.137" protect Protect := by
  refine ⟨?_,⟨skin,by decide⟩,⟨{skin with left := "sAm".toList,out := "sAman".toList},by decide⟩⟩
  intro x
  simp only [protect,Protect,Bool.and_eq_true,cluster_iff,vm,retainA_iff,and_assoc]


/-! ## Ac, root-final ā, and the initial of ātman

Ac in 138 is the n-less form of añc, not the class of vowels.
The two directional outcomes below are before the independent
lengthening seen in dadhīcaḥ and, for ud, with the specific ī
substitution instead of deletion. For 141 āṅ denotes the
instrumental singular, as explained in the Nyāsa.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.138.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.139.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.141.htm
-/

def acDrop (x : Bha) := localEdit [.anc] ['a','c'] ['c'] x
def AcDrop (x : Bha) :=
  x.part = .anc ∧ x.bha ∧ x.body = ['a','c'] ∧ x.out = x.prior ++ ['c']

private def curds : Bha :=
  {prior := "daDi".toList,part := .anc,body := ['a','c'],bha := true,
   following := instrument,out := "daDic".toList}

-- coverage: 6.4.138 | exactAcDrop | Drop a of the n-less ac from añc at the end of a bha stem.
-- reading: 6.4.138 | exactAcDrop | Kāśikā and Nyāsa require the current n-less form, before the distinct prescription after ud. | Bha status, final root identity, current material after any n loss and preceding sounds. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactAcDrop : RuleExact "6.4.138" acDrop AcDrop := by
  refine ⟨?_,⟨curds,by decide⟩,⟨{curds with body := "anc".toList},by decide⟩⟩
  intro x
  simp [acDrop,AcDrop,local_iff,LocalEdit]

structure Direction where
  x : Bha
  preverb : Option Text

def upward (d : Direction) :=
  d.preverb == some "ud".toList && localEdit [.anc] ['a','c'] ['I','c'] d.x
def Upward (d : Direction) :=
  d.preverb = some ['u','d'] ∧ d.x.bha ∧ d.x.part = .anc ∧ d.x.body = ['a','c'] ∧
    d.x.out = d.x.prior ++ ['I','c']

private def north : Direction :=
  ⟨{curds with prior := "ud".toList,out := "udIc".toList},some "ud".toList⟩

-- coverage: 6.4.139 | exactUpward | Change a of the n-less ac from añc to ī immediately after ud in a bha stem.
-- reading: 6.4.139 | exactUpward | Kāśikā treats ud as the preceding preverb and replaces a rather than deleting it. | Adjacent preverb identity, root and current sounds, bha status, proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactUpward : RuleExact "6.4.139" upward Upward := by
  refine ⟨?_,⟨north,by decide⟩,⟨⟨curds,none⟩,by decide⟩⟩
  intro d
  simp [upward,Upward,local_iff,LocalEdit,and_assoc,and_left_comm,and_comm]

def dropDhatu (x : Bha) :=
  x.bha && x.part == .dhatu && x.body.getLast? == some 'A' &&
    x.out == x.prior ++ x.body.dropLast
def DropDhatu (x : Bha) :=
  x.bha ∧ x.part = .dhatu ∧ ∃ p, x.body = p ++ ['A'] ∧ x.out = x.prior ++ p
private def drink : Bha :=
  {prior := "kIlAla".toList,part := .dhatu,body := ['p','A'],bha := true,
   following := instrument,out := "kIlAlap".toList}

-- coverage: 6.4.140 | exactDropDhatu | Delete the final ā of a root at the right edge of a bha stem.
-- reading: 6.4.140 | exactDropDhatu | Kāśikā includes complex bases ending in a root, excluding a purely nominal ā. The separate yogavibhāga is outside this reading. | Identity of the final grammatical unit, current phoneme sequence and bha status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactDropDhatu : RuleExact "6.4.140" dropDhatu DropDhatu := by
  refine ⟨?_,⟨drink,by decide⟩,⟨{drink with part := .other},by decide⟩⟩
  intro x
  simp only [dropDhatu,DropDhatu,Bool.and_eq_true,beq_iff_eq,List.getLast?_eq_some_iff,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨p,h⟩,k⟩
    exact ⟨p,h,by simpa [h] using k⟩
  · rintro ⟨p,h,k⟩
    exact ⟨⟨p,h⟩,by simpa [h] using k⟩

def self (x : Bha) :=
  x.mantra && x.following.tag == .inst && x.bha && x.part == .atman &&
    !x.body.isEmpty && x.out == x.prior ++ x.body.tail
def Self (x : Bha) :=
  x.mantra ∧ x.following.tag = .inst ∧ x.bha ∧ x.part = .atman ∧
    ∃ c t, x.body = c :: t ∧ x.out = x.prior ++ t

private def soul : Bha :=
  {prior := [],part := .atman,body := "Atman".toList,bha := true,mantra := true,
   following := instrument,out := "tman".toList}

-- coverage: 6.4.141 | exactSelf | In mantras remove the initial of ātman in the bha domain before instrumental singular āṅ.
-- reading: 6.4.141 | exactSelf | Kāśikā rule proper with Nyāsa identification of the ending. The separately reported forms outside āṅ are excluded. | Mantra use, final lexical unit and spelling, bha and grammatical identity of the ending. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactSelf : RuleExact "6.4.141" self Self := by
  refine ⟨?_,⟨soul,by decide⟩,⟨{soul with mantra := false},by decide⟩⟩
  intro x
  cases h : x.body <;> simp [self,Self,h,and_assoc]

/-! ## Ti of viṃśati and general ṭi

The former denotes two specific sounds, not the technical segment
beginning with the last vowel. A suffix marked ḍ (SLP1 D is dh,
so the marker is q) is required in each case. Viṃśati may be final
in a longer base. Under the Kāśikā and Nyāsa explanation of 143
the express marker also effects loss of ṭi outside bha, e.g. with
ḍmatup and the root jan. Thus 143 has no bha filter. The two
grants are distinguished before priority and later exceptions.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.142.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.143.htm
-/

def twenty (x : Bha) :=
  x.bha && x.part == .vimsati && x.following.marks.contains 'q' &&
    match x.body.reverse with
    | 'i' :: 't' :: rest => x.out == x.prior ++ rest.reverse
    | _ => false

def Twenty (x : Bha) :=
  x.bha ∧ x.part = .vimsati ∧ 'q' ∈ x.following.marks ∧
    ∃ p, x.body = p ++ ['t','i'] ∧ x.out = x.prior ++ p

private def ordinal : Bha :=
  {prior := "eka".toList,part := .vimsati,body := "viMSati".toList,bha := true,
   following := {sounds := ['a'],marks := ['q','w']},out := "ekaviMSa".toList}

-- coverage: 6.4.142 | exactTwenty | In bha delete the full ti of viṃśati before a ḍ-marked suffix, including in ekaviṃśati.
-- reading: 6.4.142 | exactTwenty | Kāśikā and Nyāsa distinguish the whole named piece from just the final vowel. | Terminal lexical component, current body, preceding material, bha and effective marker list. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactTwenty : RuleExact "6.4.142" twenty Twenty := by
  refine ⟨?_,⟨ordinal,by decide⟩,⟨{ordinal with out := "ekaviMSat".toList},by decide⟩⟩
  intro x
  simp only [twenty,Twenty,Bool.and_eq_true,beq_iff_eq,List.contains_iff,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · split
    · next t h =>
        intro k
        exact ⟨t.reverse,by simpa using congrArg List.reverse h,by simpa using k⟩
    · simp
  · rintro ⟨p,h,k⟩
    simp [h,k]

private def search : Text → Option Text
  | [] => none
  | c :: cs => if ac c then some cs else search cs

private theorem search_iff (xs rest : Text) :
    search xs = some rest ↔
      ∃ t c, xs = t ++ c :: rest ∧ c ∈ vowels ∧ ∀ d ∈ t, d ∉ vowels := by
  induction xs with
  | nil =>
    constructor
    · simp [search]
    · rintro ⟨t,c,h,_⟩
      cases t <;> contradiction
  | cons a xs ih =>
    constructor
    · by_cases h : a ∈ vowels
      · simp only [search,ac,List.contains_iff,h,if_true,Option.some.injEq]
        rintro rfl
        exact ⟨[],a,rfl,h,by simp⟩
      · simp only [search,show ac a = false by simp [ac,h],Bool.false_eq_true,if_false,ih]
        rintro ⟨t,c,rfl,hc,k⟩
        exact ⟨a::t,c,rfl,hc,by simpa using And.intro h k⟩
    · rintro ⟨t,c,e,hc,k⟩
      cases t with
      | nil =>
        simp at e
        rcases e with ⟨rfl,rfl⟩
        simp [search,ac,hc]
      | cons d t =>
        simp at e
        rcases e with ⟨rfl,rfl⟩
        have h : a ∉ vowels := k a (by simp)
        simp only [search,show ac a = false by simp [ac,h],Bool.false_eq_true,if_false]
        exact ih.mpr ⟨t,c,rfl,hc,fun b hb => k b (by simp [hb])⟩

def tiDrop (x : Bha) :=
  x.following.marks.contains 'q' &&
    search (x.prior ++ x.body).reverse == some x.out.reverse
def TiDrop (x : Bha) :=
  'q' ∈ x.following.marks ∧ ∃ c t, x.prior ++ x.body = x.out ++ c :: t ∧
    c ∈ vowels ∧ ∀ d ∈ t, d ∉ vowels

private def lotus : Bha :=
  {prior := [],part := .other,body := "kumuda".toList,bha := false,
   following := {sounds := "mat".toList,marks := ['q','u','p']},out := "kumud".toList}

-- coverage: 6.4.143 | exactTiDrop | Delete ṭi from the last vowel through the end of the aṅga before a ḍ-marked suffix.
-- reading: 6.4.143 | exactTiDrop | Kāśikā and Nyāsa include abha by the force of the marker. General grant before special treatment of viṃśati or further exceptions. | Current complete stem and the effective it markers of the following suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactTiDrop : RuleExact "6.4.143" tiDrop TiDrop := by
  refine ⟨?_,⟨lotus,by decide⟩,⟨{lotus with out := "kumu".toList},by decide⟩⟩
  intro x
  simp only [tiDrop,TiDrop,Bool.and_eq_true,List.contains_iff,beq_iff_eq,search_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨t,c,h,hc,k⟩
    exact ⟨c,t.reverse,by simpa using congrArg List.reverse h,hc,by simpa using k⟩
  · rintro ⟨c,t,h,hc,k⟩
    exact ⟨t.reverse,c,by simp [h],hc,by simpa using k⟩

theorem twoKindsOfTi :
    twenty ordinal ∧ ¬ tiDrop ordinal ∧
    tiDrop {ordinal with out := "ekaviMSat".toList} ∧
    tiDrop {lotus with body := "triMSat".toList,out := "triMS".toList,
                        following := {sounds := "aka".toList,marks := ['q','n']}} := by decide

end Panini.Certified.StemElisions

