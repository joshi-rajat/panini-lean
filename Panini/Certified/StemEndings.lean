import Panini.RuleExact
import Panini.Batch.B157
import Panini.Batch.B158
import Panini.Batch.B159

/-!
# Perfects and final changes of the aṅga

The readings here follow the Kāśikā, Puṣpā edition, chapter 6.4
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
matched by wording to the pinned sūtras. Further sources are noted below.
The spelling uses SLP1. A character represents one sound, including f/F for
ṛ/ṝ, S/z for ś/ṣ and the stop capitals for aspirates.

The input to each rule is an analysed occurrence. The lexical entry,
segmentation into constituents, current sounds visible at this step
(including the effects of asiddhavat), derivational and semantic
history, effective suffix, and technical classifications are supplied
by the preceding analysis. Prefixes outside the constituent remain
untouched. The output is the proposed immediate reading of the changed
constituent, before other rules, sandhi or inflection unless stated.
A general provision gives its grant even if a separate restriction or
more specific rule may defeat it. Independent supplements in the vṛtti
are separate unless explicitly included.
-/

namespace Panini.Certified.StemEndings
open Batch

abbrev Text := List Char
def w (s : String) := s.toList
def vowels := w "aAiIuUfFxeEoO"
def cons := w "kKgGNcCjJYwWqQRtTdDnpPbBmyrlvSzsh"

/-- All three sections use one consonant alphabet, including retroflex ṇ. -/
theorem consonant_agreement (c : Char) :
    cons.contains c = B157.consonant c ∧ cons.contains c = B158.consonant c ∧
    cons.contains c = B159.consonant c := ⟨rfl,rfl,rfl⟩

/-! ## Perfect contraction

The left and right flanks are the complete material on the two sides of
the proposed a in the unrepeated root, after any guṇa etc. 'entry' is
the root spelling before those changes. 'initial' records the initial
at the input to liṭ-specific substitutions. Thus n and s in nam and sah
already count as n and s. We compare sounds rather than requiring absence
of any substitution, since a substitution with the same form does not
count. The two acts of losing the copy and substituting e form one grant.
For the two long ṝ roots we use the pinned reading and analyse tar and
jar at the stage after guṇa. See also the Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.122.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.124.htm .
-/
structure Perfect where
  entry : String
  initial : Char
  copy : Text
  left : Text
  nucleus : Char
  right : Text
  fromGuna : Bool := false
  harm : Bool := false
  lit : Bool := true
  markers : Text := ['k']
  thal : Bool := false
  itAug : Bool := false
  out : Text

def oneHal : Text → Bool
  | [c] => cons.contains c
  | _ => false

private theorem oneHal_iff (cs : Text) :
    oneHal cs ↔ ∃ c ∈ cons, cs = [c] := by
  match cs with
  | [] => simp [oneHal]
  | [c] => simp [oneHal]
  | _ :: _ :: _ => simp [oneHal]

def Perfect.weak (x : Perfect) := x.lit && (x.markers.contains 'k' || x.markers.contains 'N')
def Perfect.augmented (x : Perfect) := x.lit && x.thal && x.itAug
def Perfect.regular (x : Perfect) :=
  oneHal x.left && oneHal x.right && x.nucleus == 'a' &&
  x.copy.head? == some x.initial
def Perfect.contraction (x : Perfect) := x.out == x.left ++ 'e' :: x.right
def Perfect.kept (x : Perfect) := x.out == x.copy ++ x.left ++ x.nucleus :: x.right

def WeakLi (x : Perfect) := x.lit ∧ ('k' ∈ x.markers ∨ 'N' ∈ x.markers)
def SetThal (x : Perfect) := x.lit ∧ x.thal ∧ x.itAug
def BothEnvs (x : Perfect) := WeakLi x ∨ SetThal x
def SimpleA (x : Perfect) :=
  (∃ c ∈ cons, x.left = [c]) ∧ (∃ c ∈ cons, x.right = [c]) ∧
  x.nucleus = 'a' ∧ x.copy.head? = some x.initial
def E (x : Perfect) := x.out = x.left ++ ['e'] ++ x.right
def Full (x : Perfect) := x.out = x.copy ++ (x.left ++ x.nucleus :: x.right)

private theorem regular_iff (x : Perfect) : x.regular ↔ SimpleA x := by
  simp [Perfect.regular,oneHal_iff,SimpleA,and_assoc]
private theorem kept_iff (x : Perfect) : x.kept ↔ Full x := by
  simp [Perfect.kept,Full]
private theorem contracted_iff (x : Perfect) : x.contraction ↔ E x := by
  simp [Perfect.contraction,E]
private theorem environments (x : Perfect) :
    (x.weak ∨ x.augmented) ↔ BothEnvs x := by
  simp [Perfect.weak,Perfect.augmented,BothEnvs,WeakLi,SetThal,and_assoc]

private def pac : Perfect :=
  {entry := "pac", initial := 'p', copy := w "pa", left := ['p'], nucleus := 'a',
   right := ['c'], out := w "pec"}
private def pecitha := {pac with markers := [], thal := true, itAug := true}

def perfectE (x : Perfect) := x.weak && x.regular && x.contraction
def augE (x : Perfect) := x.augmented && x.regular && x.contraction

-- coverage: 6.4.120 | exactPerfect | Replace short a between lone consonants by e and remove the reduplicant before k or ṅ marked liṭ if the initial has not changed due to liṭ.
-- reading: 6.4.120 | exactPerfect | Kāśikā general rule before restrictions. Equal initial sounds count as unchanged, as do independent substitutions. | Complete flanks, copy, initial before liṭ changes and effective markers. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactPerfect : RuleExact "6.4.120" perfectE
    (fun x => WeakLi x ∧ SimpleA x ∧ E x) := by
  refine ⟨?_,⟨pac,by decide⟩,⟨{pac with out := w "papec"},by decide⟩⟩
  intro x
  simp [perfectE,Perfect.weak,WeakLi,regular_iff,contracted_iff,and_assoc]

-- coverage: 6.4.121 | exactAugmented | Apply both operations under the same shape tests before thal with iṭ, independently of k and ṅ.
-- reading: 6.4.121 | exactAugmented | Kāśikā seṭ thal extension in liṭ. | Perfect stem and thal and iṭ history. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactAugmented : RuleExact "6.4.121" augE
    (fun x => SetThal x ∧ SimpleA x ∧ E x) := by
  refine ⟨?_,⟨pecitha,by decide⟩,⟨{pecitha with itAug := false},by decide⟩⟩
  intro x
  simp [augE,Perfect.augmented,SetThal,regular_iff,contracted_iff,and_assoc]

def special (names : List String) (optional longOK : Bool) (x : Perfect) :=
  (x.weak || x.augmented) && names.contains x.entry &&
  (x.nucleus == 'a' || (longOK && x.nucleus == 'A')) &&
  (x.contraction || (optional && x.kept))

private def tar := {pac with entry := "tF", initial := 't', copy := w "ta",
                              left := ['t'], right := ['r'], fromGuna := true, out := w "ter"}
private def radh := {pac with entry := "rAD", initial := 'r', copy := w "ra", left := ['r'],
                              nucleus := 'A', right := ['D'], harm := true, out := w "reD"}
private def jar := {tar with entry := "jF", initial := 'j', copy := w "ja",
                             left := ['j'], out := w "jajar"}
private def raj := {radh with entry := "rAj", right := ['j'], harm := false, out := w "rej"}

-- coverage: 6.4.122 | exactFour | Contract tṝ, phal, bhaj and trap in both perfect environments, including changed initials, clusters and the graded vowel of tar.
-- reading: 6.4.122 | exactFour | Kāśikā's four extensions with tṝ read as tarati and both phal entries included per Nyāsa. | Lexical root, visible nucleus, flanks, ending and marks. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactFour : RuleExact "6.4.122" (special ["tF","Pal","Baj","trap"] false false)
    (fun x => BothEnvs x ∧ (x.entry = "tF" ∨ x.entry = "Pal" ∨ x.entry = "Baj" ∨
      x.entry = "trap") ∧ x.nucleus = 'a' ∧ E x) := by
  refine ⟨?_,⟨tar,by decide⟩,⟨{tar with markers := []},by decide⟩⟩
  intro x
  simp [special,environments,contracted_iff,and_assoc]

def injury (x : Perfect) :=
  x.harm && (x.weak || x.augmented) && x.entry == "rAD" &&
    x.nucleus == 'A' && x.contraction

-- coverage: 6.4.123 | exactInjury | Contract rādh including its long ā in the sense of harming in both environments.
-- reading: 6.4.123 | exactInjury | Kāśikā rādh in hiṃsā, so ā is the target. | Root, sense, visible vowel and ending. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactInjury : RuleExact "6.4.123" injury
    (fun x => x.harm ∧ BothEnvs x ∧ x.entry = "rAD" ∧ x.nucleus = 'A' ∧ E x) := by
  refine ⟨?_,⟨radh,by decide⟩,⟨{radh with harm := false},by decide⟩⟩
  intro x
  simp [injury,environments,contracted_iff,and_assoc]

-- coverage: 6.4.124 | exactThree | Contract jṝ, bhram and tras optionally, coupling e and absence of the copy.
-- reading: 6.4.124 | exactThree | Kāśikā including jar with guṇa, in both inherited perfect environments. | Root entry, current stem and ending. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactThree : RuleExact "6.4.124" (special ["jF","Bram","tras"] true false)
    (fun x => BothEnvs x ∧ (x.entry = "jF" ∨ x.entry = "Bram" ∨ x.entry = "tras") ∧
      x.nucleus = 'a' ∧ (E x ∨ Full x)) := by
  refine ⟨?_,⟨jar,by decide⟩,⟨{jar with out := w "jajer"},by decide⟩⟩
  intro x
  simp [special,environments,contracted_iff,kept_iff,and_assoc]

-- coverage: 6.4.125 | exactSeven | Optionally replace a or ā by e with loss of the copy for the seven roots beginning with phaṇ.
-- reading: 6.4.125 | exactSeven | Kāśikā enumerated group, in both environments, ending at svan before dhvan. | Root entry, current stem, copy and ending. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactSeven : RuleExact "6.4.125" (special B157.phanGroup true true)
    (fun x => BothEnvs x ∧ (x.entry = "PaR" ∨ x.entry = "rAj" ∨ x.entry = "BrAj" ∨
      x.entry = "BrAS" ∨ x.entry = "BlAS" ∨ x.entry = "syam" ∨ x.entry = "svan") ∧
      (x.nucleus = 'a' ∨ x.nucleus = 'A') ∧ (E x ∨ Full x)) := by
  refine ⟨?_,⟨raj,by decide⟩,⟨{raj with out := w "rAj"},by decide⟩⟩
  intro x
  simp [special,B157.phanGroup,environments,contracted_iff,kept_iff,and_assoc]

/-- This tests the denial of the ordinary license, not a veto on a special grant.
In particular tar and jar have independent provisions in 122 and 124. -/
def inhibition (x : Perfect) :=
  (x.weak || x.augmented) && x.regular &&
    (["Sas","dad"].contains x.entry || x.entry.toList.head? == some 'v' || x.fromGuna) && x.kept
private def vam := {pac with entry := "vam", initial := 'v', copy := w "va",
                             left := ['v'], right := ['m'], out := w "vavam"}

-- coverage: 6.4.126 | exactInhibition | Deny both ordinary perfect changes to śas, dad, v-initial roots and a produced by guṇa.
-- reading: 6.4.126 | exactInhibition | Kāśikā inhibition of 120–121 only, including a derived in ar and av, before special grants. | Lexical root and guṇa provenance distinct from current sound, reduplicant and ending. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactInhibition : RuleExact "6.4.126" inhibition
    (fun x => BothEnvs x ∧ SimpleA x ∧ (x.entry = "Sas" ∨ x.entry = "dad" ∨
      x.entry.toList.head? = some 'v' ∨ x.fromGuna) ∧ Full x) := by
  refine ⟨?_,⟨vam,by decide⟩,⟨{vam with out := w "vem"},by decide⟩⟩
  intro x
  simp [inhibition,environments,regular_iff,kept_iff,and_assoc,or_assoc]


/-! ## Final t with ṛ as marker

These are queries at an aṅga with an effective suffix, which need not
be a vibhakti. The ṛ survives only as information for subsequent rules.
See Nyāsa on the distinction between the two su suffixes and the
Siddhāntakaumudī's explicit optional analysis (vā) for maghavan
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.127.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.128.htm .
-/

inductive Ending where
  | nominativeSu | locativeSu | other
  deriving DecidableEq
structure Nasal where
  preceding : Text
  member : Text
  negative : Bool
  ending : Ending
  out : Text
  newMarks : Text

def taggedT (x : Nasal) :=
  x.out == x.preceding ++ x.member.dropLast ++ ['t'] && x.newMarks == ['f']
def horse (x : Nasal) :=
  x.member == w "arvan" && !x.negative && x.ending != .nominativeSu && taggedT x
def generous (x : Nasal) :=
  x.member == w "maGavan" &&
  (taggedT x || (x.out == x.preceding ++ x.member && x.newMarks.isEmpty))
private def arvat : Nasal := ⟨[],w "arvan",false,.locativeSu,w "arvat",['f']⟩
private def maghavat : Nasal := ⟨[],w "maGavan",false,.nominativeSu,w "maGavat",['f']⟩

-- coverage: 6.4.127 | exactHorse | Replace the final n of arvan by t with ṛ as it, unless after nañ or before nominative su.
-- reading: 6.4.127 | exactHorse | Kāśikā with Nyāsa distinguishing locative plural su, open to non-case suffixes as well. | Effective suffix at an aṅga, preceding material, negative analysis and proposed sounds and new markers. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactHorse : RuleExact "6.4.127" horse
    (fun x => x.member = w "arvan" ∧ x.negative = false ∧ x.ending ≠ .nominativeSu ∧
      x.out = x.preceding ++ w "arvat" ∧ x.newMarks = ['f']) := by
  refine ⟨?_,⟨arvat,by decide⟩,⟨{arvat with ending := .nominativeSu},by decide⟩⟩
  intro x
  by_cases h : x.member = w "arvan"
  · simp [horse,taggedT,h,and_assoc,show (w "arvan").dropLast ++ ['t'] = w "arvat" by decide]
  · simp [horse,h]

-- coverage: 6.4.128 | exactGenerous | Give maghavan both the tagged t replacement and retention, including before su.
-- reading: 6.4.128 | exactGenerous | Kāśikā shows paired readings, following the Siddhāntakaumudī's vā for bahulam. Only tṛ is inherited. | Aṅga with an effective suffix, preceding material, output and new markers. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactGenerous : RuleExact "6.4.128" generous
    (fun x => x.member = w "maGavan" ∧
      ((x.out = x.preceding ++ w "maGavat" ∧ x.newMarks = ['f']) ∨
       (x.out = x.preceding ++ w "maGavan" ∧ x.newMarks = []))) := by
  refine ⟨?_,⟨maghavat,by decide⟩,⟨{maghavat with newMarks := []},by decide⟩⟩
  intro x
  by_cases h : x.member = w "maGavan"
  · simp [generous,taggedT,h,show (w "maGavan").dropLast ++ ['t'] = w "maGavat" by decide]
  · simp [generous,h]

/-- The header transmits a condition on the aṅga, independently of its
application at a site. An individual rule can override the default,
as with the force of ḍ at 6.4.143. -/
inductive Requirement where
  | anga | bha | other (description : String)
  deriving DecidableEq
structure Scope where
  chapter : Nat
  pada : Nat
  number : Nat
  existing : List Requirement
  proposed : List Requirement
def inheritBha (x : Scope) :=
  (x.chapter,x.pada) == (6,4) && (List.range' 130 46).contains x.number &&
    x.proposed == .bha :: x.existing

-- coverage: 6.4.129 | exactScope | Transmit a bha requirement to the rules after this heading through the end of chapter six.
-- reading: 6.4.129 | exactScope | Kāśikā adhikāra at 6.4.129. Default transmission before any specific provisions extending the scope. | Rule address, existing requirements and proposed new context. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactScope : RuleExact "6.4.129" inheritBha
    (fun x => x.chapter = 6 ∧ x.pada = 4 ∧ 129 < x.number ∧ x.number ≤ 175 ∧
      x.proposed = .bha :: x.existing) := by
  refine ⟨?_,⟨⟨6,4,175,[.anga],[.bha,.anga]⟩,by decide⟩,
    ⟨⟨6,4,129,[.anga],[.bha,.anga]⟩,by decide⟩⟩
  intro x
  have hf : (∃ i, i < 46 ∧ x.number = 130 + i) ↔ 129 < x.number ∧ x.number ≤ 175 := by
    constructor
    · rintro ⟨i,h,e⟩
      omega
    · intro h
      exact ⟨x.number - 130,by omega,by omega⟩
  simp [inheritBha,List.mem_range',hf,and_assoc]


/-! ## Taddhita junctions

The tag is by derivational identity. In particular ṭac, kha, ḍha-initial
affixes and cha are identified before their phonological substitutions.
The separate field for initial sound records the actual exposed onset
at this step. The tag kya covers exactly kyac and kyaṅ.
The tag an denotes aṇ. See the Nyāsa for ṭac and kha, ḍhañ and ḍhak at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.145.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.147.htm .
-/

inductive Affix where
  | tac | kha | dhaInitial | dualShi | feminineNi | cha | kya | cvi
  | istha | iman | iyas | an | any
  deriving DecidableEq
structure Next where
  tag : Affix := .any
  taddhita : Bool := true
  exposed : Text := []

def ac (c : Char) := vowels.contains c

/-- Backward search, as in the proof for 6.4.143. -/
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


def trimTi (base out : Text) := search base.reverse == some out.reverse
def RemovedTi (base out : Text) := ∃ c t, base = out ++ c :: t ∧ c ∈ vowels ∧
  ∀ d ∈ t, d ∉ vowels
private theorem trimTi_iff (base out : Text) : trimTi base out ↔ RemovedTi base out := by
  simp only [trimTi,beq_iff_eq,search_iff,RemovedTi]
  constructor
  · rintro ⟨t,c,h,hc,k⟩
    exact ⟨c,t.reverse,by simpa using congrArg List.reverse h,hc,by simpa using k⟩
  · rintro ⟨c,t,h,hc,k⟩
    exact ⟨t.reverse,c,by simp [h],hc,by simpa using k⟩

structure Junction where
  bha : Bool
  before : Text
  final : Char
  following : Next
  out : Text

def nasalCut (x : Junction) :=
  x.bha && x.following.taddhita && x.final == 'n' && trimTi (x.before ++ [x.final]) x.out

private def fireName : Junction :=
  ⟨true,w "agniSarma",'n',{exposed := ['i']},w "agniSarm"⟩

-- coverage: 6.4.144 | exactNasalCut | Remove the last vowel and all following sounds of an n-final bha stem before a taddhita.
-- reading: 6.4.144 | exactNasalCut | Kāśikā general ṭi deletion, before specializations, prakṛtibhāva and supplementary rules. | Effective stem, bha and suffix classification. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactNasalCut : RuleExact "6.4.144" nasalCut
    (fun x => x.bha ∧ x.following.taddhita ∧ x.final = 'n' ∧
      RemovedTi (x.before ++ [x.final]) x.out) := by
  refine ⟨?_,⟨fireName,by decide⟩,⟨{fireName with out := w "agniSarma"},by decide⟩⟩
  intro x
  simp [nasalCut,trimTi_iff,and_assoc]

/-- For ahan the rule restricts deletion rather than restricting the
two affixes to ahan. The negative outcome leaves the whole member in
place for other rules (such as loss of just a). -/
structure Member where
  bha : Bool
  first : Text
  last : Text
  following : Next
  out : Text

def dayCut (x : Member) :=
  x.bha && x.following.taddhita && x.last == w "ahan" &&
    if [Affix.tac,.kha].contains x.following.tag then trimTi x.last x.out
    else x.out == x.last
def DayCut (x : Member) :=
  x.bha ∧ x.following.taddhita ∧ x.last = w "ahan" ∧
    (((x.following.tag = .tac ∨ x.following.tag = .kha) ∧ x.out = w "ah") ∨
     (x.following.tag ≠ .tac ∧ x.following.tag ≠ .kha ∧ x.out = w "ahan"))
private def twoDays : Member := ⟨true,w "dvi",w "ahan",{tag := .tac},w "ah"⟩

-- coverage: 6.4.145 | exactDays | Limit ṭi loss of ahan to ṭac and kha, leaving the member intact as regards ṭi before other taddhitas.
-- reading: 6.4.145 | exactDays | Kāśikā niyama restricting ahan alone, not the use of the affixes. | Final member, bha status, suffix and proposed replacement of the member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactDays : RuleExact "6.4.145" dayCut DayCut := by
  refine ⟨?_,⟨twoDays,by decide⟩,⟨{twoDays with following := {}},by decide⟩⟩
  intro x
  by_cases h : x.last = w "ahan"
  · have h' : search (w "ahan").reverse = some (w "ah").reverse := by decide
    cases e : x.following.tag <;> simp [dayCut,DayCut,trimTi,h,h',e,and_assoc]
    all_goals exact fun _ _ => eq_comm
  · simp [dayCut,DayCut,h]

def soundEdit (family : Text) (new : Text) (x : Junction) :=
  x.bha && family.contains x.final && x.out == x.before ++ new
def U (x : Junction) := x.final = 'u' ∨ x.final = 'U'
def grade (x : Junction) := x.following.taddhita && soundEdit ['u','U'] ['o'] x
private def upagu : Junction :=
  ⟨true,w "upag",'u',{tag := .an,exposed := ['a']},w "upago"⟩

-- coverage: 6.4.146 | exactGrade | Replace final u or ū of a bha stem by o before a taddhita.
-- reading: 6.4.146 | exactGrade | Kāśikā general guṇa grant before ḍha and other exceptional or separately attested outcomes. | Current sounds, bha and suffix family. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactGrade : RuleExact "6.4.146" grade
    (fun x => x.following.taddhita ∧ x.bha ∧ U x ∧ x.out = x.before ++ ['o']) := by
  refine ⟨?_,⟨upagu,by decide⟩,⟨{upagu with out := w "upagav"},by decide⟩⟩
  intro x
  simp [grade,soundEdit,U,and_assoc]

def elideU (x : Junction) :=
  x.following.taddhita && x.following.tag == .dhaInitial &&
    (x.before ++ [x.final] != w "kadrU") && soundEdit ['u','U'] [] x
private def vessel : Junction :=
  ⟨true,w "kamaRqal",'u',{tag := .dhaInitial,exposed := w "eya"},w "kamaRqal"⟩

-- coverage: 6.4.147 | exactDha | Delete final u or ū in place of the regular grade before a ḍha-initial taddhita, excluding kadrū.
-- reading: 6.4.147 | exactDha | Kāśikā and Nyāsa on the ḍha group with both ḍhañ and ḍhak. | Bha, base sounds before any further strengthening, affix identity and family. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactDha : RuleExact "6.4.147" elideU
    (fun x => x.following.taddhita ∧ x.following.tag = .dhaInitial ∧
      x.before ++ [x.final] ≠ w "kadrU" ∧ x.bha ∧ U x ∧ x.out = x.before) := by
  refine ⟨?_,⟨vessel,by decide⟩,
    ⟨{vessel with before := w "kadr", final := 'U', out := w "kadr"},by decide⟩⟩
  intro x
  simp [elideU,soundEdit,U,and_assoc]

/-- Include the explicit prohibition for śī replacing the dual au in
148 and 149. The ī test for 148 is phonological, not limited to one
feminine suffix. -/
def afterI (s : Next) := s.exposed.head? == some 'I' && s.tag != .dualShi
def elideAI (x : Junction) :=
  (afterI x.following || x.following.taddhita) && soundEdit ['a','A','i','I'] [] x

private def sakhi : Junction :=
  ⟨true,w "saK",'i',{tag := .feminineNi,taddhita := false,exposed := ['I']},w "saK"⟩

-- coverage: 6.4.148 | exactAI | Elide final a, ā, i or ī of a bha stem before ī or a taddhita.
-- reading: 6.4.148 | exactAI | Kāśikā including the supplementary bar for śī in place of dual au. | Stem sounds and bha, following suffix, origin and visible onset. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactAI : RuleExact "6.4.148" elideAI
    (fun x => ((x.following.exposed.head? = some 'I' ∧ x.following.tag ≠ .dualShi) ∨
      x.following.taddhita) ∧ x.bha ∧ (x.final = 'a' ∨ x.final = 'A' ∨ x.final = 'i' ∨
      x.final = 'I') ∧ x.out = x.before) := by
  refine ⟨?_,⟨sakhi,by decide⟩,⟨{sakhi with following :=
    {tag := .dualShi,taddhita := false,exposed := ['I']}},by decide⟩⟩
  intro x
  simp [elideAI,afterI,soundEdit,and_assoc]


/-! ### Penultimate y and its extensions

The output omits precisely y. We retain the rest as visible to this
operation, even when 148 separately deletes its a. The y of the aṇ
derivative can belong to the lexical base under 149. Entries there
are therefore by history rather than by the possibly strengthened
spelling. For 150 we use an ī affix itself, excluding ī brought in by
the operations at kya and cvi. See Bālamanoramā on 150 and 152, and
the Nyāsa on the two kya suffixes
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.150.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.152.htm .
-/
inductive Origin where
  | base | otherTad | descendant
  deriving DecidableEq
structure YSite where
  bha : Bool
  entry : String
  lunarTime : Bool := false
  before : Text
  prior : Char
  target : Char
  rest : Text
  origin : Origin
  following : Next
  out : Text

def removeY (x : YSite) :=
  x.bha && x.target == 'y' && x.out == x.before ++ x.prior :: x.rest
def RemovedY (x : YSite) :=
  x.bha ∧ x.target = 'y' ∧ x.out = (x.before ++ [x.prior]) ++ x.rest
private theorem removeY_iff (x : YSite) : removeY x ↔ RemovedY x := by
  simp [removeY,RemovedY,and_assoc]

def penult (x : YSite) := x.rest.length == 1
private theorem penult_iff (x : YSite) : penult x ↔ ∃ last, x.rest = [last] := by
  simp [penult,List.length_eq_one_iff]

def lexical (x : YSite) :=
  let f := x.following
  let ng := f.tag == .feminineNi && afterI f
  removeY x && penult x && x.origin == .base &&
    ((x.entry == "matsya" && ng) ||
     (["sUrya","agastya"].contains x.entry &&
       (ng || (f.taddhita && f.tag == .cha))) ||
     (["tizya","puzya"].contains x.entry && x.lunarTime && (f.taddhita || ng)))
def Ni (s : Next) := s.tag = .feminineNi ∧ s.exposed.head? = some 'I'
def LexicalSites (x : YSite) :=
  RemovedY x ∧ (∃ c, x.rest = [c]) ∧ x.origin = .base ∧
    ((x.entry = "matsya" ∧ Ni x.following) ∨
    ((x.entry = "sUrya" ∨ x.entry = "agastya") ∧
      (Ni x.following ∨ (x.following.taddhita ∧ x.following.tag = .cha))) ∨
    ((x.entry = "tizya" ∨ x.entry = "puzya") ∧ x.lunarTime ∧
      (x.following.taddhita ∨ Ni x.following)))
private theorem ni_iff (s : Next) :
    (s.tag = .feminineNi ∧ afterI s) ↔ Ni s := by
  by_cases h : s.tag = .feminineNi <;> simp [h,afterI,Ni]

private def fish : YSite :=
  {bha := true, entry := "matsya", before := w "mat", prior := 's', target := 'y',
   rest := ['a'], origin := .base, following := sakhi.following, out := w "matsa"}

-- coverage: 6.4.149 | exactLexical | Remove penultimate y of sūrya, tiṣya, agastya or matsya in their respective environments, extending the lunar reading to puṣya.
-- reading: 6.4.149 | exactLexical | Kāśikā viṣayaparigaṇana. Matsya has ṅī, sūrya and agastya take cha or ṅī, tiṣya and puṣya require time connected with a constellation. | Bha, lexical association of y, visible segmentation, time sense and affix including ī history. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactLexical : RuleExact "6.4.149" lexical LexicalSites := by
  refine ⟨?_,⟨fish,by decide⟩,⟨{fish with following := {tag := .an}},by decide⟩⟩
  intro x
  simp [lexical,LexicalSites,removeY_iff,penult_iff,ni_iff,and_assoc,or_assoc]

def postHal (x : YSite) := removeY x && cons.contains x.prior
def feminine (x : YSite) :=
  postHal x && penult x && x.origin != .base && afterI x.following &&
    ![Affix.kya,.cvi].contains x.following.tag
def Feminine (x : YSite) :=
  RemovedY x ∧ x.prior ∈ cons ∧ (∃ last, x.rest = [last]) ∧
    (x.origin = .descendant ∨ x.origin = .otherTad) ∧
    x.following.exposed.head? = some 'I' ∧ x.following.tag ≠ .dualShi ∧
    x.following.tag ≠ .kya ∧ x.following.tag ≠ .cvi

private def gargya : YSite :=
  {fish with entry := "garga", before := w "gAr", prior := 'g',
             origin := .descendant, out := w "gArga"}

-- coverage: 6.4.150 | exactTadY | Remove postconsonantal penultimate y belonging to a taddhita before an ī affix.
-- reading: 6.4.150 | exactTadY | Kāśikā and Bālamanoramā. The following affix need not be taddhita and ī introduced by kya or cvi does not count. | Current bha segmentation with y provenance and encountered affix with its own exposed onset. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactTadY : RuleExact "6.4.150" feminine Feminine := by
  refine ⟨?_,⟨gargya,by decide⟩,⟨fish,by decide⟩⟩
  intro x
  cases h : x.origin <;>
    simp [feminine,Feminine,postHal,removeY_iff,penult_iff,afterI,h,and_assoc]

def descent (x : YSite) :=
  postHal x && x.origin == .descendant && x.following.taddhita &&
    x.following.exposed.head? != some 'A'
private def collection := {gargya with following := {exposed := w "aka"}}

-- coverage: 6.4.151 | exactDescent | Remove a patronymic y after a consonant before a taddhita not beginning in ā.
-- reading: 6.4.151 | exactDescent | Kāśikā including the ā-initial exclusion illustrated by gārgyāyaṇa. | Bha, prior consonant candidate, y provenance, outer suffix and onset. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactDescent : RuleExact "6.4.151" descent
    (fun x => RemovedY x ∧ x.prior ∈ cons ∧ x.origin = .descendant ∧
      x.following.taddhita ∧ x.following.exposed.head? ≠ some 'A') := by
  refine ⟨?_,⟨collection,by decide⟩,⟨{collection with following := {exposed := w "Ayana"}},by decide⟩⟩
  intro x
  simp [descent,postHal,removeY_iff,and_assoc]

def extended (x : YSite) :=
  postHal x && x.origin == .descendant && [Affix.kya,.cvi].contains x.following.tag
private def imitate := {gargya with following := {tag := .kya,taddhita := false}}

-- coverage: 6.4.152 | exactExtension | Carry patronymic y deletion after a consonant into kya and cvi formations.
-- reading: 6.4.152 | exactExtension | Kāśikā with Nyāsa identifying both kyac and kyaṅ under kya. No independent taddhita requirement. | Bha, current sound locus, derivational history and following affix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactExtension : RuleExact "6.4.152" extended
    (fun x => RemovedY x ∧ x.prior ∈ cons ∧ x.origin = .descendant ∧
      (x.following.tag = .kya ∨ x.following.tag = .cvi)) := by
  refine ⟨?_,⟨imitate,by decide⟩,⟨{imitate with origin := .otherTad},by decide⟩⟩
  intro x
  simp [extended,postHal,removeY_iff,and_assoc]

/-- Naḍādi membership and position come from the gaṇapāṭha used for
4.2.91. The bilva section begins after naḍa and plakṣa. This uses an
external gaṇa rather than inferring membership from a spelling in k.
The base is supplied after any internal shortening, e.g. of kruñcā.
See https://sanskritvidya.com/panini/4/2/91 . -/
inductive NadaGroup where
  | nada | plaksa | bilvaSection | outside
  deriving DecidableEq
inductive Fate where
  | kept | ordinaryLopa | luk
  deriving DecidableEq
structure Kuk where
  bha : Bool
  group : NadaGroup
  base : Text
  augmented : Bool
  inner : Affix
  outer : Next
  out : Text
  innerFate : Fate

def surviving (x : Kuk) := if x.augmented then x.base ++ ['k'] else x.base
def dropCha (x : Kuk) :=
  x.bha && x.group == .bilvaSection && x.augmented &&
    x.inner == .cha && x.outer.taddhita &&
    (x.out,x.innerFate) == (surviving x,.luk)
private def bilva : Kuk :=
  ⟨true,.bilvaSection,w "bilva",true,.cha,{tag := .an},w "bilvak",.luk⟩

-- coverage: 6.4.153 | exactCha | Apply luk to the entire inner cha after kuk-augmented bilvakādi before another taddhita, leaving k in place.
-- reading: 6.4.153 | exactCha | Kāśikā identification by the bilva section of the naḍādi list, retaining kuk even when cha disappears. | Bha, external gaṇa position, base after any internal edits, kuk, both suffixes and proposed sounds and fate. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactCha : RuleExact "6.4.153" dropCha
    (fun x => x.bha ∧ x.group = .bilvaSection ∧ x.augmented ∧
      x.inner = .cha ∧ x.outer.taddhita ∧ x.out = x.base ++ ['k'] ∧ x.innerFate = .luk) := by
  refine ⟨?_,⟨bilva,by decide⟩,⟨{bilva with out := w "bilva"},by decide⟩⟩
  intro x
  cases h : x.augmented <;> simp [dropCha,surviving,h,and_assoc]


/-! ## Iṣṭhan, imanic and īyasun

These are suffix-conditioned operations. The ending is already licensed.
In particular, the Vedic domain of 5.3.59 supplies iṣṭhan or īyasun for
tṛ, and imanic requires its own source (e.g. the pṛthvādi group).
In 154 the reference to imanic is prospective according to the Kāśikā,
so the tṛ operation itself takes just those first two possibilities.
Nyāsa recognizes both tṛn and tṛc
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.154.htm .
-/
inductive DegreeSuffix where
  | istha | iman | iyas | other
  deriving DecidableEq
structure Form where
  bha : Bool := true
  stem : Text
  suffix : DegreeSuffix
  vedic : Bool := false
  out : Text
def degree (x : Form) := x.bha && x.suffix != .other
def Degree (x : Form) := x.bha ∧
    (x.suffix = .istha ∨ x.suffix = .iman ∨ x.suffix = .iyas)
private theorem degree_iff (x : Form) : degree x ↔ Degree x := by
  cases h : x.suffix <;> simp [degree,Degree,h]

inductive Agent where
  | trn | trc | other
  deriving DecidableEq
structure AgentQuery where
  form : Form
  inner : Agent
  fate : Fate

def agentCut (x : AgentQuery) :=
  degree x.form && x.form.suffix != .iman && x.form.vedic &&
    x.inner != .other && x.fate == .ordinaryLopa &&
    x.form.stem.reverse == 'f' :: 't' :: x.form.out.reverse
private def doer : AgentQuery :=
  ⟨{stem := w "kartf", suffix := .istha, vedic := true, out := w "kar"},.trn,.ordinaryLopa⟩

-- coverage: 6.4.154 | exactAgent | Delete the entire tṛ of tṛn and tṛc by ordinary lopa before Vedic iṣṭhan and īyasun.
-- reading: 6.4.154 | exactAgent | Kāśikā and Nyāsa. Iṣṭhan and īyasun are supplied under 5.3.59. Imanic is mentioned for later rules and luk does not carry forward. | Bha, stem at the tṛ boundary, agent suffix, register and selected outer suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactAgent : RuleExact "6.4.154" agentCut
    (fun x => x.form.bha ∧ (x.form.suffix = .istha ∨ x.form.suffix = .iyas) ∧
      x.form.vedic ∧ (x.inner = .trn ∨ x.inner = .trc) ∧ x.fate = .ordinaryLopa ∧
      x.form.stem = x.form.out ++ ['t','f']) := by
  refine ⟨?_,⟨doer,by decide⟩,⟨{doer with fate := .luk},by decide⟩⟩
  intro x
  have rev : x.form.stem.reverse = 'f' :: 't' :: x.form.out.reverse ↔
      x.form.stem = x.form.out ++ ['t','f'] := by
    constructor
    · intro h
      simpa using congrArg List.reverse h
    · intro h
      simp [h]
  cases hs : x.form.suffix <;> cases hi : x.inner <;>
    simp [agentCut,degree,hs,hi,rev,and_assoc]

def ordinary (x : Form) := degree x && trimTi x.stem x.out
private def light : Form := {stem := w "laGu",suffix := .iman,out := w "laG"}

-- coverage: 6.4.155 | exactDegree | Remove the last vowel and its following material of a bha stem before iṣṭhan, imanic or īyasun.
-- reading: 6.4.155 | exactDegree | Kāśikā default ṭi rule prior to the special forms. Separate extension by analogy to ṇi is outside this prescription. | Current bha, stem and selected suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactDegree : RuleExact "6.4.155" ordinary
    (fun x => Degree x ∧ RemovedTi x.stem x.out) := by
  refine ⟨?_,⟨light,by decide⟩,⟨{light with out := w "la"},by decide⟩⟩
  intro x
  simp [ordinary,degree_iff,trimTi_iff]

/-- Prove an algorithm on the specified full set of bases by comparing its
graph to the independently listed results. Applies to arbitrary proposed
bases and results, including rejection outside the set. -/
def onGroup (names : List Text) (op : Text → Text) (x : Form) :=
  degree x && names.contains x.stem && x.out == op x.stem

private theorem graph (names : List Text) (op : Text → Text)
    (answers : List (Text × Text))
    (correct : names.map (fun s => (s,op s)) = answers) (x : Form) :
    onGroup names op x ↔ Degree x ∧ (x.stem,x.out) ∈ answers := by
  rw [← correct]
  simp [onGroup,degree_iff,List.mem_map,and_assoc]
  intro _
  constructor
  · rintro ⟨h,k⟩
    exact ⟨x.stem,h,rfl,k.symm⟩
  · rintro ⟨a,h,e,k⟩
    subst a
    exact ⟨h,k.symm⟩

def glideResults : List (Text × Text) :=
  [(w "sTUla",w "sTo"), (w "dUra",w "do"), (w "yuvan",w "yo"),
   (w "hrasva",w "hras"), (w "kzipra",w "kzep"), (w "kzudra",w "kzod")]
private def youth : Form := {stem := w "yuvan",suffix := .iyas,out := w "yo"}

-- coverage: 6.4.156 | exactGlides | Cut from the last semivowel and grade the preceding vowel for all six bases from sthūla through kṣudra.
-- reading: 6.4.156 | exactGlides | Kāśikā taking para as the later glide in yuvan and hrasva, with o still visible before sandhi. | Bha stem and already licensed member of the three suffixes. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactGlides : RuleExact "6.4.156" (onGroup B158.glideBases B158.glideEdit)
    (fun x => Degree x ∧ (x.stem,x.out) ∈ glideResults) := by
  refine ⟨?_,⟨youth,by decide⟩,⟨{youth with out := w "yu"},by decide⟩⟩
  exact graph _ _ _ (by decide)

/-- The lists in the sūtra are paired by position. Effective forms without
the pronunciation vowels of baṃhi, varṣi, drāghi and vṛnda follow
Bālamanoramā on 157
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.157.htm . -/
def originals := ["priya","sTira","sPira","uru","bahula","guru","vfdDa","tfpra",
  "dIrGa","vfndAraka"].map w
def substitutes := ["pra","sTa","sPa","var","baMh","gar","varz","trap",
  "drAG","vfnd"].map w
def listed (x : Form) := degree x && B158.replacements.lookup x.stem == some x.out
private def dear : Form := {stem := w "priya",suffix := .istha,out := w "pra"}

private theorem lookup_iff (pairs : List (Text × Text)) (s t : Text)
    (unique : (pairs.map Prod.fst).Nodup) :
    pairs.lookup s = some t ↔ (s,t) ∈ pairs := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp only [List.map_cons,List.nodup_cons] at unique
    by_cases h : s = a
    · subst s
      have h' : (a,t) ∉ ps := fun hp => unique.1 (List.mem_map.mpr ⟨(a,t),hp,rfl⟩)
      simp [h']
      exact eq_comm
    · simp [List.lookup_cons,h,ih unique.2,show (s == a) = false by simp [h]]

-- coverage: 6.4.157 | exactTen | Apply the ten substitutions from priya through vṛndāraka with the result determined by position in the two lists.
-- reading: 6.4.157 | exactTen | Kāśikā and Bālamanoramā effective substitutions before the three affixes, prior to sandhi. | Current bha stem with an already licensed suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactTen : RuleExact "6.4.157" listed
    (fun x => Degree x ∧ (x.stem,x.out) ∈ originals.zip substitutes) := by
  refine ⟨?_,⟨dear,by decide⟩,⟨{dear with out := w "sTa"},by decide⟩⟩
  intro x
  have h : B158.replacements = originals.zip substitutes := by decide
  simp only [listed,Bool.and_eq_true,degree_iff,beq_iff_eq,
    lookup_iff B158.replacements x.stem x.out (by decide)]
  rw [h]


/-- The two output pieces are kept separate to record whose initial
sound is changed. Following the Nyāsa and Bālamanoramā on 158, iṣṭhan
is treated by 159 instead, and 160 concerns the initial ī after jya.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.158.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.160.htm -/
structure Pair where
  bha : Bool := true
  stem : Text
  suffix : DegreeSuffix
  left : Text
  right : Text
def material : DegreeSuffix → Text
  | .iman => w "iman"
  | .istha => w "izWa"
  | .iyas => w "Iyas"
  | .other => []
def abundance (x : Pair) :=
  x.bha && x.stem == w "bahu" && [DegreeSuffix.iman,.iyas].contains x.suffix &&
    (x.left,x.right) == (w "BU",(material x.suffix).tail)
private def bulk : Pair :=
  {stem := w "bahu", suffix := .iman, left := w "BU", right := w "man"}

-- coverage: 6.4.158 | exactAbundance | Replace bahu by bhū and remove the initial of imanic or īyasun.
-- reading: 6.4.158 | exactAbundance | Kāśikā with Nyāsa on initial deletion and Bālamanoramā reserving iṣṭhan to 159. | Bha stem, selected suffix and proposed two output pieces. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactAbundance : RuleExact "6.4.158" abundance
    (fun x => x.bha ∧ x.stem = w "bahu" ∧ x.left = w "BU" ∧
      ((x.suffix = .iman ∧ x.right = w "man") ∨ (x.suffix = .iyas ∧ x.right = w "yas"))) := by
  refine ⟨?_,⟨bulk,by decide⟩,⟨{bulk with right := []},by decide⟩⟩
  intro x
  cases h : x.suffix <;> simp [abundance,h,and_assoc,material,
    show (w "iman").tail = w "man" by decide, show (w "Iyas").tail = w "yas" by decide]

def augmentY (x : Pair) :=
  x.bha && x.stem == w "bahu" && x.suffix == .istha &&
    (x.left,x.right) == (w "BU",'y' :: material x.suffix)
private def most := {bulk with suffix := .istha,right := w "yizWa"}

-- coverage: 6.4.159 | exactMost | Replace bahu by bhū and prefix y to intact iṣṭhan.
-- reading: 6.4.159 | exactMost | Kāśikā treats yiṭ as an exception to initial deletion with i for pronunciation only. | Bha, stem, suffix and proposed sounds at both sides. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactMost : RuleExact "6.4.159" augmentY
    (fun x => x.bha ∧ x.stem = w "bahu" ∧ x.suffix = .istha ∧
      x.left = w "BU" ∧ x.right = w "yizWa") := by
  refine ⟨?_,⟨most,by decide⟩,⟨{most with right := w "yzWa"},by decide⟩⟩
  intro x
  cases h : x.suffix <;> simp [augmentY,h,and_assoc,material,
    show 'y' :: w "izWa" = w "yizWa" by decide]

def growA (x : Pair) :=
  x.bha && x.stem == w "jya" && x.suffix == .iyas &&
    (x.left,x.right) == (x.stem,'A' :: (material x.suffix).tail)
private def better : Pair :=
  {stem := w "jya",suffix := .iyas,left := w "jya",right := w "Ayas"}

-- coverage: 6.4.160 | exactJya | Change initial ī of īyasun to ā after jya, leaving the stem unchanged at this step.
-- reading: 6.4.160 | exactJya | Kāśikā and Bālamanoramā initial substitute before vowel sandhi. | Bha with the already selected jya substitute and degree suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactJya : RuleExact "6.4.160" growA
    (fun x => x.bha ∧ x.stem = w "jya" ∧ x.suffix = .iyas ∧
      x.left = w "jya" ∧ x.right = w "Ayas") := by
  refine ⟨?_,⟨better,by decide⟩,⟨{better with right := w "yas"},by decide⟩⟩
  intro x
  by_cases hs : x.stem = w "jya" <;> by_cases h : x.suffix = .iyas <;>
    simp [growA,h,hs,and_assoc,material,
      show 'A' :: (w "Iyas").tail = w "Ayas" by decide]

/-- The Kāśikā restricts the apparent general rule by enumeration.
Each stem has a consonant onset and the ṛ is light. Bālamanoramā
explicitly takes the substitute to be the sequence r and a
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.161.htm .
The forms here retain the ṭi for the distinct operation of 155. -/
def raResults : List (Text × Text) :=
  [(w "pfTu",w "praTu"), (w "mfdu",w "mradu"), (w "BfSa",w "BraSa"),
   (w "kfSa",w "kraSa"), (w "dfQa",w "draQa"), (w "parivfQa",w "parivraQa")]
private def broad : Form := {stem := w "pfTu", suffix := .iman, out := w "praTu"}

-- coverage: 6.4.161 | exactLight | Replace light ṛ with ra in the six consonant-initial bases from pṛthu to parivṛḍha before the three suffixes.
-- reading: 6.4.161 | exactLight | Kāśikā exhaustive parigaṇana, Bālamanoramā on the ra sequence. The separate ṭi rule is not performed here. | Bha and current stem, with independently licensed suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactLight : RuleExact "6.4.161" (onGroup B159.raGroup B159.lightRa)
    (fun x => Degree x ∧ (x.stem,x.out) ∈ raResults) := by
  refine ⟨?_,⟨broad,by decide⟩,
    ⟨{broad with stem := w "kfta", out := w "krata"},by decide⟩⟩
  exact graph _ _ _ (by decide)

def straight (x : Form) :=
  degree x && x.vedic && x.stem == w "fju" &&
    [x.stem, w "ra" ++ x.stem.tail].contains x.out
private def path : Form :=
  {stem := w "fju",suffix := .istha,vedic := true,out := w "raju"}

-- coverage: 6.4.162 | exactStraight | Give Vedic ṛju the additional ra reading beside retention before the three suffixes.
-- reading: 6.4.162 | exactStraight | Kāśikā's rajiṣṭha and ṛjiṣṭha reflect optional inherited ra, here shown before ṭi loss. | Register, current bha stem and licensed suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactStraight : RuleExact "6.4.162" straight
    (fun x => Degree x ∧ x.vedic ∧ x.stem = w "fju" ∧
      (x.out = w "fju" ∨ x.out = w "raju")) := by
  refine ⟨?_,⟨path,by decide⟩,⟨{path with vedic := false},by decide⟩⟩
  intro x
  by_cases h : x.stem = w "fju" <;> simp [straight,h,degree_iff,and_assoc,
    show w "ra" ++ (w "fju").tail = w "raju" by decide]

def protect (x : Form) :=
  degree x && x.stem.countP ac == 1 && x.out == x.stem
private def garland : Form := {stem := w "sraj",suffix := .istha,out := w "sraj"}

-- coverage: 6.4.163 | exactOneVowel | Retain a bha stem containing exactly one vowel before any of the three suffixes.
-- reading: 6.4.163 | exactOneVowel | Kāśikā prakṛtibhāva against local losses, including a one-vowel residue after prior luk of vin or mat. | Current stem after earlier changes, bha and licensed suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactOneVowel : RuleExact "6.4.163" protect
    (fun x => Degree x ∧ (∃ c, x.stem.filter ac = [c]) ∧ x.out = x.stem) := by
  refine ⟨?_,⟨garland,by decide⟩,⟨{garland with out := w "sr"},by decide⟩⟩
  intro x
  simp [protect,degree_iff,List.countP_eq_length_filter,List.length_eq_one_iff,and_assoc]


/-! ## Retention of -in and -an

The following rules deal with preservation in the face of 144. The
output is the entire stem immediately after this choice, so retention
does not rule out separate strengthening, ṇatva etc. The final member
is supplied as an independent segment to distinguish compounds in
varman. For 165 and 166 the grant is stated with aṇ generally. What
these rules add to 164 is the patronymic use, as the Nyāsa explains
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.165.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.166.htm .
-/
inductive Meaning where
  | descent | state | activity | other
  deriving DecidableEq
structure Nominal where
  bha : Bool := true
  prior : Text := []
  last : Text
  following : Next := {tag := .an, exposed := ['a']}
  sense : Meaning
  out : Text

def Nominal.stem (x : Nominal) := x.prior ++ x.last
def Nominal.keep (x : Nominal) := x.bha && x.following.taddhita && x.out == x.stem
def Nominal.anKeep (x : Nominal) := x.keep && x.following.tag == .an
def Uncut (x : Nominal) := x.bha ∧ x.following.taddhita ∧ x.out = x.prior ++ x.last
def AnKeep (x : Nominal) := Uncut x ∧ x.following.tag = .an
private theorem keep_iff (x : Nominal) : x.keep ↔ Uncut x := by
  simp [Nominal.keep,Nominal.stem,Uncut,and_assoc]
private theorem anKeep_iff (x : Nominal) : x.anKeep ↔ AnKeep x := by
  simp [Nominal.anKeep,AnKeep,keep_iff]

def finalPair (v : Char) (s : Text) :=
  match s.reverse with
  | 'n' :: c :: _ => c == v
  | _ => false

private theorem finalPair_iff (v : Char) (s : Text) :
    finalPair v s ↔ ∃ p, s = p ++ [v,'n'] := by
  constructor
  · unfold finalPair
    split
    · next c t h =>
      simp only [beq_iff_eq]
      rintro rfl
      exact ⟨t.reverse,by simpa using congrArg List.reverse h⟩
    · simp
  · rintro ⟨p,rfl⟩
    simp [finalPair]

def nonDescent (x : Nominal) :=
  x.anKeep && finalPair 'i' x.stem && x.sense != .descent
private def owner : Nominal := {last := w "sragvin",sense := .other,out := w "sragvin"}

-- coverage: 6.4.164 | exactNonDescent | Keep the whole in-final bha stem before aṇ outside the offspring sense.
-- reading: 6.4.164 | exactNonDescent | Kāśikā prakṛtibhāva against ṭi loss, before separate supplements. | Stem, bha status, identity of taddhita, sense and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactNonDescent : RuleExact "6.4.164" nonDescent
    (fun x => AnKeep x ∧ (∃ p, x.stem = p ++ ['i','n']) ∧ x.sense ≠ .descent) := by
  refine ⟨?_,⟨owner,by decide⟩,⟨{owner with sense := .descent},by decide⟩⟩
  intro x
  simp [nonDescent,anKeep_iff,finalPair_iff,and_assoc]

def five (x : Nominal) :=
  x.anKeep && [w "gATin",w "vidaTin",w "keSin",w "gaRin",w "paRin"].contains x.stem
private def panin : Nominal := {last := w "paRin",sense := .descent,out := w "paRin"}

-- coverage: 6.4.165 | exactFive | Preserve gāthin, vidathin, keśin, gaṇin and paṇin before aṇ even in the offspring sense.
-- reading: 6.4.165 | exactFive | Kāśikā on the five bases extending retention to patronymics. | Bha stem and following taddhita. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactFive : RuleExact "6.4.165" five
    (fun x => AnKeep x ∧ (x.stem = w "gATin" ∨ x.stem = w "vidaTin" ∨
      x.stem = w "keSin" ∨ x.stem = w "gaRin" ∨ x.stem = w "paRin")) := by
  refine ⟨?_,⟨panin,by decide⟩,⟨{panin with out := w "paR"},by decide⟩⟩
  intro x
  simp [five,anKeep_iff]

def cluster (s : Text) :=
  match s.reverse with
  | 'n' :: 'i' :: d :: c :: _ => cons.contains c && cons.contains d
  | _ => false
def ClusterIn (s : Text) :=
  ∃ p c d, s = p ++ [c,d,'i','n'] ∧ c ∈ cons ∧ d ∈ cons
private theorem cluster_iff (s : Text) : cluster s ↔ ClusterIn s := by
  constructor
  · unfold cluster
    split
    · next d c t h =>
      intro ok
      exact ⟨t.reverse,c,d,by simpa using congrArg List.reverse h,
        by simpa using ok⟩
    · simp
  · rintro ⟨p,c,d,rfl,hc,hd⟩
    simp [cluster,hc,hd]
private def conch : Nominal := {last := w "SaNKin",sense := .descent,out := w "SaNKin"}

-- coverage: 6.4.166 | exactCluster | Preserve -in after a consonant cluster before aṇ, including patronymics.
-- reading: 6.4.166 | exactCluster | Kāśikā saṃyoga immediately before in, as in śaṅkhin, madrin and vajrin. Earlier sounds unrestricted. | Current bha stem and following taddhita. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactCluster : RuleExact "6.4.166" (fun x : Nominal => x.anKeep && cluster x.stem)
    (fun x => AnKeep x ∧ ClusterIn x.stem) := by
  refine ⟨?_,⟨conch,by decide⟩,⟨panin,by decide⟩⟩
  intro x
  simp [anKeep_iff,cluster_iff]

private def song : Nominal := {last := w "sAman",sense := .other,out := w "sAman"}

-- coverage: 6.4.167 | exactAn | Preserve an-final bha stems before aṇ whether or not descent is meant.
-- reading: 6.4.167 | exactAn | Kāśikā default prakṛtibhāva before 170 and lexical exceptions. | Stem segmentation, bha and following taddhita. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactAn : RuleExact "6.4.167" (fun x : Nominal => x.anKeep && finalPair 'a' x.stem)
    (fun x => AnKeep x ∧ ∃ p, x.stem = p ++ ['a','n']) := by
  refine ⟨?_,⟨song,by decide⟩,⟨panin,by decide⟩⟩
  intro x
  simp [anKeep_iff,finalPair_iff]

def withY (x : Nominal) :=
  x.keep && finalPair 'a' x.stem && x.following.exposed.head? == some 'y' &&
    ![Meaning.state,.activity].contains x.sense
private def skill := {song with following := {exposed := w "ya"}}

-- coverage: 6.4.168 | exactWithY | Preserve final an before a y-initial taddhita outside bhāva and karman.
-- reading: 6.4.168 | exactWithY | Kāśikā extends prakṛtibhāva to y-initial suffixes but excludes the two designated meanings. | Stem, bha and taddhita, visible initial and intended sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactWithY : RuleExact "6.4.168" withY
    (fun x => Uncut x ∧ (∃ p, x.stem = p ++ ['a','n']) ∧
      x.following.exposed.head? = some 'y' ∧ x.sense ≠ .state ∧ x.sense ≠ .activity) := by
  refine ⟨?_,⟨skill,by decide⟩,⟨{skill with sense := .activity},by decide⟩⟩
  intro x
  simp [withY,keep_iff,finalPair_iff,and_assoc]

def withKha (x : Nominal) :=
  x.keep && x.following.tag == .kha && [w "Atman",w "aDvan"].contains x.stem
private def self : Nominal :=
  {last := w "Atman",out := w "Atman",sense := .other,following := {tag := .kha}}

-- coverage: 6.4.169 | exactWithKha | Preserve ātman and adhvan before kha.
-- reading: 6.4.169 | exactWithKha | Kāśikā on the two stems and kha specifically, before expansion to īna. | Bha base and following suffix identity. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactWithKha : RuleExact "6.4.169" withKha
    (fun x => Uncut x ∧ x.following.tag = .kha ∧
      (x.stem = w "Atman" ∨ x.stem = w "aDvan")) := by
  refine ⟨?_,⟨self,by decide⟩,⟨{self with following := {tag := .tac}},by decide⟩⟩
  intro x
  simp [withKha,keep_iff,and_assoc]

/-- Here we compose the prohibition with the general deletion it
restores. The optional supplementary reading of hitanāman belongs
to this same contrast according to the Nyāsa
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.170.htm . -/
def manCut (x : Nominal) :=
  x.bha && x.following.taddhita && x.following.tag == .an && x.sense == .descent &&
    x.last != w "varman" &&
    match x.stem.reverse with
    | 'n' :: 'a' :: 'm' :: t =>
      x.out == t.reverse ++ ['m'] || (x.stem == w "hitanAman" && x.out == x.stem)
    | _ => false
def ManSite (x : Nominal) :=
  ∃ p, x.stem = p ++ ['m','a','n'] ∧
    (x.out = p ++ ['m'] ∨ (x.stem = w "hitanAman" ∧ x.out = x.stem))
private def patronymic := {song with prior := w "candra", sense := .descent, out := w "candrasAm"}
private def armour : Nominal :=
  {prior := w "cakra",last := w "varman",sense := .descent,out := w "cakravarm"}

-- coverage: 6.4.170 | exactMan | In patronymic aṇ formations undo retention of an after m except in varman, with the optional supplement for hitanāman.
-- reading: 6.4.170 | exactMan | Kāśikā and Nyāsa, composed with the restored ṭi loss of 144 before the special brahman provision. | Final member including compounds in varman, bha, meaning and following taddhita. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactMan : RuleExact "6.4.170" manCut
    (fun x => x.bha ∧ x.following.taddhita ∧ x.following.tag = .an ∧
      x.sense = .descent ∧ x.last ≠ w "varman" ∧ ManSite x) := by
  refine ⟨?_,⟨patronymic,by decide⟩,⟨armour,by decide⟩⟩
  intro x
  simp only [manCut,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc]
  repeat' apply and_congr_right <;> intro
  constructor
  · split
    · next t h =>
      intro k
      exact ⟨t.reverse,by simpa using congrArg List.reverse h,by simpa using k⟩
    · simp
  · rintro ⟨p,h,k⟩
    simp [h] at k ⊢
    exact k


/-! ## Exceptional nominal derivatives

These last operations give complete derived stems before case endings.
The output therefore also shows regular first-vowel vṛddhi and, where
noted, ṇatva. Only the vowel cases found among the designated inputs
are needed for this helper. -/
def strengthen : Text → Text
  | [] => []
  | 'a' :: t | 'A' :: t => 'A' :: t
  | 'i' :: t | 'I' :: t => 'E' :: t
  | 'u' :: t | 'U' :: t => 'O' :: t
  | c :: t => c :: strengthen t

inductive Derivative where
  | an | na | other
  deriving DecidableEq
structure ExceptionForm where
  bha : Bool := true
  base : Text
  suffix : Derivative := .an
  descent : Bool := false
  jati : Bool := false
  disposition : Bool := false
  out : Text

/-- For the three lexical bases under consideration, deletion of ṭi
removes the last an. -/
def cutAndJoin (x : ExceptionForm) :=
  strengthen x.base.dropLast.dropLast ++ ['a']

def brahma (x : ExceptionForm) :=
  x.bha && x.base == w "brahman" && x.suffix == .an &&
    x.out == (if x.descent && x.jati then strengthen x.base.dropLast ++ ['R','a']
              else cutAndJoin x)
private def missile : ExceptionForm := {base := w "brahman",out := w "brAhma"}
private def brahmin := {missile with descent := true, jati := true, out := w "brAhmaRa"}

-- coverage: 6.4.171 | exactBrahma | Give brāhma from brahman with aṇ except in jāti-denoting descent, where retention yields brāhmaṇa.
-- reading: 6.4.171 | exactBrahma | Kāśikā yogavibhāga. Jāti restricts only the patronymic branch, so even a species outside descent can have ṭi loss. | Base, bha, selected suffix and independent analysis of apatyārtha and jāti. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactBrahma : RuleExact "6.4.171" brahma
    (fun x => x.bha ∧ x.base = w "brahman" ∧ x.suffix = .an ∧
      ((x.descent ∧ x.jati ∧ x.out = w "brAhmaRa") ∨
       ((x.descent = false ∨ x.jati = false) ∧ x.out = w "brAhma"))) := by
  refine ⟨?_,⟨brahmin,by decide⟩,⟨{brahmin with out := w "brAhma"},by decide⟩⟩
  intro x
  by_cases h : x.base = w "brahman"
  · cases hd : x.descent <;> cases hj : x.jati <;>
      simp [brahma,cutAndJoin,h,hd,hj,and_assoc,
        show strengthen (w "brahman").dropLast ++ ['R','a'] = w "brAhmaRa" by decide,
        show strengthen (w "brahman").dropLast.dropLast ++ ['a'] = w "brAhma" by decide]
  · simp [brahma,h]

def habit (x : ExceptionForm) :=
  x.bha && x.base == w "karman" && x.suffix == .na && x.disposition &&
    x.out == cutAndJoin x
private def worker : ExceptionForm :=
  {base := w "karman",suffix := .na,disposition := true,out := w "kArma"}

-- coverage: 6.4.172 | exactHabit | Form kārma by loss of ṭi with ṇa denoting habitual disposition.
-- reading: 6.4.172 | exactHabit | Kāśikā on karman with ṇa under 4.4.61–62. The separate jñāpaka inference concerning other bases is outside the nipātana. | Nominal base, bha, licensed taddhita and intended disposition sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactHabit : RuleExact "6.4.172" habit
    (fun x => x.bha ∧ x.base = w "karman" ∧ x.suffix = .na ∧ x.disposition ∧
      x.out = w "kArma") := by
  refine ⟨?_,⟨worker,by decide⟩,⟨{worker with suffix := .an},by decide⟩⟩
  intro x
  by_cases h : x.base = w "karman" <;> simp [habit,h,cutAndJoin,and_assoc,
    show strengthen (w "karman").dropLast.dropLast ++ ['a'] = w "kArma" by decide]

def ox (x : ExceptionForm) :=
  x.bha && x.base == w "ukzan" && x.suffix == .an && !x.descent &&
    x.out == cutAndJoin x
private def footprint : ExceptionForm := {base := w "ukzan",out := w "Okza"}

-- coverage: 6.4.173 | exactOx | Derive aukṣa by loss of the ṭi of ukṣan with aṇ outside descent.
-- reading: 6.4.173 | exactOx | Kāśikā on the stipulated whole ṭi loss, distinct from patronymic loss of a alone. | Base, bha, suffix and patronymic analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactOx : RuleExact "6.4.173" ox
    (fun x => x.bha ∧ x.base = w "ukzan" ∧ x.suffix = .an ∧ x.descent = false ∧
      x.out = w "Okza") := by
  refine ⟨?_,⟨footprint,by decide⟩,⟨{footprint with descent := true},by decide⟩⟩
  intro x
  by_cases h : x.base = w "ukzan" <;> simp [ox,h,cutAndJoin,and_assoc,
    show strengthen (w "ukzan").dropLast.dropLast ++ ['a'] = w "Okza" by decide]


/-! ### Fixed derivatives

For 174 the pinned running text has vāśināyani. Its own padaccheda
reads vāsināyani, as does the Kāśikā prose identifying vāsin and phiñ.
We follow the latter consistently. Compare the headline and the prose
at https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.174.htm .
We follow the gaṇa reading including hastin. The two derivations of
aikṣvāka are distinguished by origin and by accent. The first is
patronymic añ, the second regional aṇ. 'regular' leaves accent to the
ordinary rules where this local reading adds no accent instruction.

Each formation describes the preceding derivation independent of
these stem rules. 'anPlace' denotes occurrence in the named place
or substance. 'anFeminine' includes formation of the final feminine ī.
'studies' takes the name of the text and ṭhak. 'material' is mayaṭ
in the sense of material or product. Vṛddhi, contraction and changes
to the end of the stem are computed here at these particular joins.
-/

inductive Formation where
  | phakDescent | studies | dhakDescent | phinDescent | syanState
  | anPlace | anjDescent | dhanjDescent | material
  | yatOccurrence | anFeminine | other
  deriving DecidableEq
inductive Accent where
  | regular | initial | final
  deriving DecidableEq
abbrev Key := String × Formation
abbrev Realization := Text × Accent
structure Citation where
  bha : Bool := true
  vedic : Bool := false
  key : Key
  result : Realization

def finish (stem : Text) (s : String) : Realization := (stem ++ w s,.regular)

/-- Effective suffixes and local joins in this set of derivations.
The first derivatives retain in before āyana, eya or āyani and an
before ika. In the two ṣyañ forms final n gives t. In sarayū + aṇ
the loss of ay leaves ū, giving ava in the joined stem. The two
ikṣvāku readings lose u. Loss of yu in mitrayu precedes the ordinary
loss of final a at eya. Hiraṇya loses ya with ordinary mayaṭ, but
in the Vedic citation it keeps ya and the suffix loses ma. -/
def join (vedicList : Bool) (k : Key) : Realization :=
  let b := w k.1
  let v := strengthen b
  match k.2 with
  | .phakDescent => finish v "Ayana"
  | .studies => finish v.dropLast "Rika"
  | .dhakDescent => finish v "eya"
  | .phinDescent => finish v "Ayani"
  | .syanState => finish v.dropLast "tya"
  | .anPlace | .anjDescent =>
    if k.1 == "ikzvAku" then
      (v.dropLast ++ ['a'],if k.2 == .anjDescent then .initial else .final)
    else if vedicList then finish v.dropLast "va"
    else finish v.dropLast.dropLast.dropLast "ava"
  | .dhanjDescent => finish v.dropLast.dropLast.dropLast "eya"
  | .material =>
    if vedicList then finish b "ya"
    else finish b.dropLast.dropLast "maya"
  | .yatOccurrence => finish b.dropLast "vya"
  | .anFeminine => finish v.dropLast "vI"
  | .other => ([],.regular)

def fixed (vedicList : Bool) (keys : List Key) (x : Citation) :=
  x.bha && (!vedicList || x.vedic) && keys.contains x.key &&
    x.result == join vedicList x.key

private theorem fixed_iff (v : Bool) (keys : List Key)
    (answers : List (Key × Realization))
    (correct : keys.map (fun k => (k,join v k)) = answers) (x : Citation) :
    fixed v keys x ↔ x.bha ∧ (v = false ∨ x.vedic) ∧ (x.key,x.result) ∈ answers := by
  rw [← correct]
  simp [fixed,List.mem_map,and_assoc]
  intro _ _
  constructor
  · rintro ⟨h,k⟩
    exact ⟨x.key.1,x.key.2,h,rfl,k.symm⟩
  · rintro ⟨a,b,h,e,k⟩
    rw [← e]
    exact ⟨h,k.symm⟩

def mainKeys : List Key :=
  [("daRqin",.phakDescent),("hastin",.phakDescent),("aTarvan",.studies),
   ("jihmASin",.dhakDescent),("vAsin",.phinDescent),("BrURahan",.syanState),
   ("DIvan",.syanState),("sarayU",.anPlace),("ikzvAku",.anjDescent),
   ("ikzvAku",.anPlace),("mitrayu",.dhanjDescent),("hiraRya",.material)]

def mainReadings : List (Key × Realization) :=
  [(("daRqin",.phakDescent),w "dARqinAyana",.regular),
   (("hastin",.phakDescent),w "hAstinAyana",.regular),
   (("aTarvan",.studies),w "ATarvaRika",.regular),
   (("jihmASin",.dhakDescent),w "jEhmASineya",.regular),
   (("vAsin",.phinDescent),w "vAsinAyani",.regular),
   (("BrURahan",.syanState),w "BrORahatya",.regular),
   (("DIvan",.syanState),w "DEvatya",.regular),
   (("sarayU",.anPlace),w "sArava",.regular),
   (("ikzvAku",.anjDescent),w "EkzvAka",.initial),
   (("ikzvAku",.anPlace),w "EkzvAka",.final),
   (("mitrayu",.dhanjDescent),w "mEtreya",.regular),
   (("hiraRya",.material),w "hiraRmaya",.regular)]

private def lineage : Citation :=
  {key := ("ikzvAku",.anjDescent),result := (w "EkzvAka",.initial)}

-- coverage: 6.4.174 | exactCitations | Form the eleven fixed stems from dāṇḍināyana to hiraṇmaya including both derivations and accents of aikṣvāka.
-- reading: 6.4.174 | exactCitations | Kāśikā including hastin in naḍādi and vāsināyani with s as in the pinned padaccheda, in contrast to ś in the running text. | Bha, unrestricted base spelling, licensed suffix with meaning, proposed stem and any special accent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactCitations : RuleExact "6.4.174" (fixed false mainKeys)
    (fun x => x.bha ∧ (x.key,x.result) ∈ mainReadings) := by
  refine ⟨?_,⟨lineage,by decide⟩,⟨{lineage with key := ("ikzvAku",.anPlace)},by decide⟩⟩
  intro x
  simpa using fixed_iff false mainKeys mainReadings (by decide) x

def verseKeys : List Key :=
  [("ftu",.yatOccurrence),("vAstu",.yatOccurrence),("vastu",.anPlace),
   ("maDu",.anFeminine),("hiraRya",.material)]
def verseReadings : List (Key × Realization) :=
  [(("ftu",.yatOccurrence),w "ftvya",.regular),
   (("vAstu",.yatOccurrence),w "vAstvya",.regular),
   (("vastu",.anPlace),w "vAstva",.regular),
   (("maDu",.anFeminine),w "mADvI",.regular),
   (("hiraRya",.material),w "hiraRyaya",.regular)]
private def gold : Citation :=
  {vedic := true,key := ("hiraRya",.material),result := (w "hiraRyaya",.regular)}

-- coverage: 6.4.175 | exactVerse | Form all five Vedic derivatives ṛtvya, vāstvya, vāstva, mādhvī and hiraṇyaya.
-- reading: 6.4.175 | exactVerse | Kāśikā on ṛtu and vāstu with yat, vastu and feminine madhu with aṇ, and loss of ma from mayaṭ with hiraṇya in chandas. | Register, bha, lexical base and licensed derivation, including feminine analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactVerse : RuleExact "6.4.175" (fixed true verseKeys)
    (fun x => x.bha ∧ x.vedic ∧ (x.key,x.result) ∈ verseReadings) := by
  refine ⟨?_,⟨gold,by decide⟩,⟨{gold with vedic := false},by decide⟩⟩
  intro x
  simpa using fixed_iff true verseKeys verseReadings (by decide) x


/-! ## Checks at interacting provisions -/

/-- The grade of tṝ blocks the general route but receives a separate
grant. For a two-consonant onset only the explicit trap provision
fires. A change independent of liṭ allows the ordinary route. -/
theorem perfectRoutes :
    let trap := {tar with entry := "trap", left := w "tr", right := ['p'],
                          fromGuna := false, out := w "trep"}
    let nam := {pac with entry := "nam", initial := 'n', copy := w "na", left := ['n'],
                         right := ['m'], out := w "nem"}
    perfectE nam ∧ ¬ perfectE trap ∧
    special ["tF","Pal","Baj","trap"] false false trap ∧
    inhibition {tar with out := w "tatar"} ∧
    special ["tF","Pal","Baj","trap"] false false tar ∧
    perfectE vam = false ∧ perfectE {vam with out := w "vem"} ∧ inhibition vam := by
  decide

/-- The y edit and final a edit together remove ya in gārgya's
feminine in ī. With kya only the patronymic y provision
is called on here. The change to the surviving vowel is independent. -/
theorem feminineJoin :
    feminine gargya ∧ gargya.out = w "gArga" ∧
    elideAI ⟨true,gargya.out.dropLast,'a',gargya.following,w "gArg"⟩ ∧
    w "gArg" ++ gargya.following.exposed = w "gArgI" ∧
    extended imitate ∧ ¬ feminine imitate ∧
    dropCha bilva ∧ ¬ dropCha {bilva with innerFate := .ordinaryLopa} := by
  decide

/-- Compare a default cut with the competing preservation and
exceptional deletion. The different outputs are at the same stage. -/
theorem retentionChain :
    nasalCut ⟨true,w "candrasAma",'n',patronymic.following,patronymic.out⟩ ∧
    (Nominal.anKeep {patronymic with out := patronymic.stem} &&
       finalPair 'a' patronymic.stem) ∧ manCut patronymic ∧ ¬ manCut armour ∧
    manCut {patronymic with prior := w "hita", last := w "nAman", out := w "hitanAman"} ∧
    manCut {patronymic with prior := w "hita", last := w "nAman", out := w "hitanAm"} := by
  decide

/-- Same material and affix, different loci of loss. -/
theorem goldReadings :
    fixed true verseKeys gold ∧ ¬ fixed false mainKeys gold ∧
    fixed false mainKeys {gold with vedic := false, result := (w "hiraRmaya",.regular)} ∧
    ¬ fixed true verseKeys {gold with result := (w "hiraRmaya",.regular)} := by
  decide

/-- Structural probes on the consonant slots, without a lexical claim. -/
theorem retroflex_nasal_slots :
    cons.length = 33 ∧ cons.Nodup ∧ oneHal ['R'] = true ∧
    oneHal ['R','w'] = false ∧ cluster (w "Rwin") = true ∧
    cluster (w "Rain") = false := by decide +kernel

end Panini.Certified.StemEndings

