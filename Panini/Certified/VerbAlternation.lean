import Panini.RuleExact
import Panini.Batch.B175
import Panini.Batch.B170

/-!
# Local alternations of aṅga and pratyaya

Follow the Kāśikāvṛtti on the numbered rules. The two sides of a
boundary have already been identified. All spellings use one SLP1
character per segment, before independent vowel junctions, accent
and tripādī. Each query proposes the full new spelling of the side
the rule operates on. Other material, for example a separate preverb,
is outside this site and remains unchanged.

We use the actual grammatical analyses at that step. Class, markers,
root identity (excluding homonyms), abhyasta status and the history
of elided affixes are independent facts supplied by earlier rules.
A conditioning ending is represented as recognized at the time of
the operation, including by pratyayalakṣaṇa where applicable. Its
text excludes markers. A missing affix has no such identity. The
basic grade proposals are tested before more specific lexical rules.
-/
namespace Panini.Certified.VerbAlternation
open Panini.Batch

abbrev Text := List Char

inductive Class where
  | sarva | ardha | taddhita | other
  deriving DecidableEq

inductive Name where
  | jus | cin | nal | other
  deriving DecidableEq

/-- Distinguish a ṅit analysis due to yāsuṭ from that of an ordinary
non-pit sārvadhātuka. The marker assignments include any transfer
or cancellation upstream. -/
inductive Mark where
  | k | g | ng | yasNg | p | ny | nn
  deriving DecidableEq

structure Suffix where
  cls : Class
  text : Text
  marks : List Mark := []
  tin : Bool := false
  tag : Name := .other

def verbal (a : Suffix) := [Class.sarva,.ardha].contains a.cls
def Verbal (a : Suffix) := a.cls = .sarva ∨ a.cls = .ardha

theorem verbal_iff (a : Suffix) : verbal a ↔ Verbal a := by
  cases h : a.cls <;> simp [verbal, Verbal, h]

def free (a : Suffix) := verbal a &&
  ![Mark.k, .g, .ng, .yasNg].any (fun m => a.marks.contains m)

def Free (a : Suffix) :=
  Verbal a ∧ .k ∉ a.marks ∧ .g ∉ a.marks ∧ .ng ∉ a.marks ∧ .yasNg ∉ a.marks

theorem free_iff (a : Suffix) : free a ↔ Free a := by
  simp [free, Free, verbal_iff, List.any_cons, ← Bool.not_eq_true]

def starts (inventory : Text) (a : Suffix) := a.text.head?.any inventory.contains
def Starts (inventory : Text) (a : Suffix) :=
  ∃ c ∈ inventory, ∃ u, a.text = c :: u

theorem starts_iff (t : Text) (a : Suffix) : starts t a ↔ Starts t a := by
  cases h : a.text <;> simp [starts, Starts, h, Option.any]

private def ti : Suffix := ⟨.sarva, ['t','i'], [.p], true, .other⟩
private def endingT : Suffix := { ti with text := ['t'] }
private def am : Suffix := { ti with text := ['a','m'] }
private def jus : Suffix := { ti with text := ['u','s'], tag := .jus, marks := [.ng] }
private def trc : Suffix := { cls := .ardha, text := ['t','f'] }

/-! ## Final or internal guṇa

The input marks a trial segment, not necessarily a vowel. The
operative tests for ik, position and the extent of the substitution
are performed here. The specific grade of ṛ and ḷ includes r and l.
-/

structure Site where
  left : Text
  trial : Char
  right : Text
  a : Suffix
  out : Text
  puk : Bool := false
  abhyasta : Bool := false

def ik : Text := ['i','I','u','U','f','F','x']

def Guna (c : Char) (g : Text) : Prop :=
  ((c = 'i' ∨ c = 'I') ∧ g = ['e']) ∨
  ((c = 'u' ∨ c = 'U') ∧ g = ['o']) ∨
  ((c = 'f' ∨ c = 'F') ∧ g = ['a','r']) ∨
  (c = 'x' ∧ g = ['a','l'])

def applyGrade (q : Site) :=
  ik.contains q.trial && q.out == q.left ++ B175.guna q.trial ++ q.right

def Graded (q : Site) : Prop :=
  ∃ g, Guna q.trial g ∧ q.out = q.left ++ (g ++ q.right)

theorem applyGrade_iff (q : Site) : applyGrade q ↔ Graded q := by
  simp only [applyGrade, Bool.and_eq_true, beq_iff_eq, List.append_assoc,
    List.contains_iff_mem, ik, List.mem_cons, List.not_mem_nil, or_false, Graded, Guna]
  constructor
  · rintro ⟨(h|h|h|h|h|h|h),ho⟩ <;>
      exact ⟨_, by rw [h]; decide, ho⟩
  · rintro ⟨g, (⟨(h|h),rfl⟩|⟨(h|h),rfl⟩|⟨(h|h),rfl⟩|⟨h,rfl⟩), ho⟩ <;>
      rw [h] <;> exact ⟨by decide,ho⟩

def jusRun (q : Site) :=
  q.a.tag == .jus && !q.a.marks.contains .yasNg && q.right.isEmpty && applyGrade q

def JusGrade (q : Site) : Prop :=
  q.a.tag = .jus ∧ Mark.yasNg ∉ q.a.marks ∧ q.right = [] ∧ Graded q

-- coverage: 7.3.83 | exactJus | Replace final ik by guṇa before jus despite ordinary ṅit status, retaining the separate yāsuṭ obstacle.
-- reading: 7.3.83 | exactJus | Kāśikā on the two independent causes of ṅit in cinuyuḥ and sunuyuḥ | Current affix identity, effective marker sources and segmented stem | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.83.htm
theorem exactJus : RuleExact "7.3.83" jusRun JusGrade := by
  refine ⟨?_, ⟨⟨"juh".toList,'u',[],jus,"juho".toList,false,false⟩, by decide⟩,
    ⟨⟨"cin".toList,'u',[],{jus with marks := [.ng,.yasNg]},"cino".toList,false,false⟩, by decide⟩⟩
  intro q
  simp [jusRun, JusGrade, applyGrade_iff, ← Bool.not_eq_true, and_assoc]

def regularRun (q : Site) := free q.a && q.right.isEmpty && applyGrade q

def Regular (q : Site) : Prop := Free q.a ∧ q.right = [] ∧ Graded q

-- coverage: 7.3.84 | exactRegular | Grade final ik before a sārvadhātuka or ārdhadhātuka where the k, g and ṅ restrictions do not intervene.
-- reading: 7.3.84 | exactRegular | Kāśikā with the general 1.1.5 restriction, before special grants and prohibitions | Affix class and effective markers including assigned ṅit, trial site and surrounding sounds | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
theorem exactRegular : RuleExact "7.3.84" regularRun Regular := by
  refine ⟨?_, ⟨⟨['k'],'f',[],trc,"kar".toList,false,false⟩, by decide⟩,
    ⟨⟨['k'],'f',[],{trc with marks := [.k]},"kar".toList,false,false⟩, by decide⟩⟩
  intro q
  simp [regularRun, Regular, free_iff, applyGrade_iff, and_assoc]

/-- Take the interpretation taking i as a pronunciation vowel of
vi, hence excluding v-initial kvasu as well. This exceptional grant
does not cancel independent guṇa licenses for jus or unmarked ṇal.
The root citation is segmented after any external material. -/
def awakeRun (q : Site) :=
  verbal q.a && !starts ['v'] q.a && ![Name.cin,.nal].contains q.a.tag &&
  !q.a.marks.contains .ng && !q.a.marks.contains .yasNg &&
  q.left == "jAg".toList && q.trial == 'f' && q.right.isEmpty && applyGrade q

def Awake (q : Site) : Prop :=
  Verbal q.a ∧ ¬ Starts ['v'] q.a ∧ q.a.tag ≠ .cin ∧ q.a.tag ≠ .nal ∧
  .ng ∉ q.a.marks ∧ .yasNg ∉ q.a.marks ∧
  q.left = "jAg".toList ∧ q.trial = 'f' ∧ q.right = [] ∧ q.out = "jAgar".toList

-- coverage: 7.3.85 | exactAwake | Give jāgṛ the special jāgar grade even before kit, excluding v-initial affixes, ciṇ, ṇal and ṅit.
-- reading: 7.3.85 | exactAwake | Kāśikā's reported v-initial reading and paryudāsa, excluding only this special license | Root citation, effective affix onset, class, identity and markers including transferred ones | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.85.htm
theorem exactAwake : RuleExact "7.3.85" awakeRun Awake := by
  refine ⟨?_, ⟨⟨"jAg".toList,'f',[],{trc with marks := [.k]},"jAgar".toList,false,false⟩, by decide⟩,
    ⟨⟨"jAg".toList,'f',[],{trc with text := "vas".toList},"jAgar".toList,false,false⟩, by decide⟩⟩
  intro q
  by_cases u : q.left = ['j','A','g'] <;> by_cases v : q.trial = 'f' <;> by_cases t : q.right = [] <;>
    simp [awakeRun, Awake, applyGrade, u, v, t, ← Bool.not_eq_true, starts_iff, verbal_iff, and_assoc]
  intros
  exact and_iff_right (by decide : 'f' ∈ ik)



def light (q : Site) :=
  B175.shortIk.contains q.trial && q.right.length == 1 && q.right.all B175.consonants.contains

def Light (q : Site) : Prop :=
  (q.trial = 'i' ∨ q.trial = 'u' ∨ q.trial = 'f' ∨ q.trial = 'x') ∧
  ∃ c ∈ B175.consonants, q.right = [c]

theorem light_iff (q : Site) : light q ↔ Light q := by
  cases h : q.right with
  | nil => simp [light, Light, h]
  | cons c cs => cases cs <;> simp [light, Light, B175.shortIk, h, and_assoc]

def internalRun (q : Site) :=
  free q.a && (light q || (q.puk && q.right == ['p'])) && applyGrade q

def Internal (q : Site) : Prop :=
  Free q.a ∧ (Light q ∨ (q.puk ∧ q.right = ['p'])) ∧ Graded q

-- coverage: 7.3.86 | exactInternal | Give guṇa to a light penultimate ik or an ik immediately before final puk, long vowels included at the latter site.
-- reading: 7.3.86 | exactInternal | Kāśikā on laghu within the aṅga, unaffected by the initial consonant of the affix, with 1.1.5 and before 7.3.87 | Actual augment history, effective markers and segmented stem | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
theorem exactInternal : RuleExact "7.3.86" internalRun Internal := by
  refine ⟨?_, ⟨⟨['h','r'],'I',['p'],{trc with text := ['i']},"hrep".toList,true,false⟩, by decide⟩,
    ⟨⟨['h','r'],'I',['p'],{trc with text := ['i']},"hrep".toList,false,false⟩, by decide⟩⟩
  intro q
  simp [internalRun, Internal, light_iff, applyGrade_iff, free_iff, and_assoc]

def repeatedRun (q : Site) :=
  q.abhyasta && light q && q.a.cls == .sarva && q.a.marks.contains .p &&
  starts B175.vowels q.a && q.out == q.left ++ [q.trial] ++ q.right

def Repeated (q : Site) : Prop :=
  q.abhyasta ∧ Light q ∧ q.a.cls = .sarva ∧ .p ∈ q.a.marks ∧
  Starts B175.vowels q.a ∧ q.out = q.left ++ q.trial :: q.right

-- coverage: 7.3.87 | exactRepeated | Preserve the light penultimate of an abhyasta before a vowel-initial pit sārvadhātuka in place of guṇa.
-- reading: 7.3.87 | exactRepeated | Kāśikā targets only the light penultimate proposal and leaves the separate Vedic bahulam supplement aside | Abhyasta designation, trial segment, onset, class and pit status | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.87.htm
theorem exactRepeated : RuleExact "7.3.87" repeatedRun Repeated := by
  refine ⟨?_, ⟨⟨"nen".toList,'i',['j'],am,"nenij".toList,false,true⟩, by decide⟩,
    ⟨⟨"juh".toList,'u',[],am,"juhu".toList,false,true⟩, by decide⟩⟩
  intro q
  simp [repeatedRun, Repeated, light_iff, starts_iff, and_assoc]

/-! ## Directly following suffix and the special u grades

Here the spelling is that of the focused aṅga itself, excluding
any preverbs and tense augment. Thus an intensive such as bobhū
cannot satisfy the simple bhū test. Adādi sū, as 'be' and ad 'eat'
are identified in their own lexical entries, as are all other
specified roots. The derivation flags record independent prior steps.
-/

inductive Teacher where
  | common | gargya | galava
  deriving DecidableEq

structure Boundary where
  word : String
  a : Suffix
  out : Text
  vikLuk : Bool := false
  repeated : Bool := false
  yanLuk : Bool := false
  snam : Bool := false
  sic : Bool := false
  vedic : Bool := false
  teacher : Teacher := .common

def directRun (q : Boundary) :=
  q.a.cls == .sarva && q.a.tin &&
  (q.word == "BU" || (q.word == "sU" && q.vikLuk)) && q.out == q.word.toList

def Direct (q : Boundary) : Prop :=
  q.a.cls = .sarva ∧ q.a.tin ∧
    ((q.word = "BU" ∧ q.out = ['B','U']) ∨
     (q.word = "sU" ∧ q.vikLuk ∧ q.out = ['s','U']))

-- coverage: 7.3.88 | exactDirect | Retain ū for bhū and the luk-vikaraṇa sū directly before a sārvadhātuka tiṅ.
-- reading: 7.3.88 | exactDirect | Kāśikā distinguishes the adādi sū and excludes the intensive bobhū, naming tiṅ and sārvadhātuka without a separate pit requirement | Focused aṅga citation, vikaraṇa history and directly recognized ending | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.88.htm
theorem exactDirect : RuleExact "7.3.88" directRun Direct := by
  refine ⟨?_, ⟨{word := "sU", a := am, vikLuk := true, out := "sU".toList}, by decide⟩,
    ⟨{word := "boBU", a := ti, yanLuk := true, out := "boBU".toList}, by decide⟩⟩
  intro q
  by_cases h : q.word = "BU" <;> by_cases g : q.word = "sU" <;>
    simp [directRun, Direct, h, g, and_assoc]
  all_goals first | contradiction | simp_all

def hal (a : Suffix) := a.cls == .sarva && starts B175.consonants a
def Hal (a : Suffix) := a.cls = .sarva ∧ Starts B175.consonants a

def strong (a : Suffix) := hal a && a.marks.contains .p
def Strong (a : Suffix) := Hal a ∧ .p ∈ a.marks

theorem hal_iff (a : Suffix) : hal a ↔ Hal a := by
  simp [hal, Hal, starts_iff]
theorem strong_iff (a : Suffix) : strong a ↔ Strong a := by
  simp [strong, Strong, hal_iff]

def single (a : Suffix) := hal a && a.text.length == 1
def Single (a : Suffix) : Prop :=
  a.cls = .sarva ∧ ∃ c ∈ B175.consonants, a.text = [c]

theorem single_iff (a : Suffix) : single a ↔ Single a := by
  cases h : a.text with
  | nil => simp [single, hal_iff, Hal, Single, Starts, h]
  | cons c cs => cases cs <;> simp [single, hal_iff, Hal, Single, Starts, h]

def shortURun (q : Boundary) :=
  strong q.a && q.vikLuk && !q.repeated && q.word.toList.getLast? == some 'u' &&
  q.out == q.word.toList.dropLast ++ ['O']

def ShortU (q : Boundary) : Prop :=
  Strong q.a ∧ q.vikLuk ∧ q.repeated = false ∧
  ∃ l, q.word.toList = l ++ ['u'] ∧ q.out = l ++ ['O']

-- coverage: 7.3.89 | exactShortU | Replace final short u by au in a non-abhyasta aṅga with vikaraṇa-luk before a consonant-initial pit sārvadhātuka.
-- reading: 7.3.89 | exactShortU | Kāśikā carrying nābhyastasya, general grant before the ūrṇu option and its single-consonant exception | Aṅga and independent abhyasta and luk history, effective suffix class, markers and onset | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.89.htm
theorem exactShortU : RuleExact "7.3.89" shortURun ShortU := by
  refine ⟨?_, ⟨{word := "yu", a := ti, vikLuk := true, out := "yO".toList}, by decide⟩,
    ⟨{word := "roru", a := ti, vikLuk := true, repeated := true, out := "rorO".toList}, by decide⟩⟩
  intro q
  simp [shortURun, ShortU, strong_iff, List.getLast?_eq_some_iff, and_assoc]
  intros
  constructor
  · rintro ⟨⟨l,hl⟩,ho⟩
    exact ⟨l,hl,by simpa [hl] using ho⟩
  · rintro ⟨l,hl,ho⟩
    exact ⟨⟨l,hl⟩,by simp [hl,ho]⟩

def urnuRun (q : Boundary) :=
  q.word == "UrRu" && strong q.a && !single q.a &&
    (['O','o'].map (fun v => q.word.toList.dropLast ++ [v])).contains q.out

def Urnu (q : Boundary) : Prop :=
  q.word = "UrRu" ∧ Strong q.a ∧ ¬ Single q.a ∧
  (q.out = "UrRO".toList ∨ q.out = "UrRo".toList)

-- coverage: 7.3.90 | exactUrnu | For ūrṇu permit either au or o before a consonant-initial pit sārvadhātuka of more than one sound.
-- reading: 7.3.90 | exactUrnu | Kāśikā on optional vṛddhi in place of the obligatory grant, after reserving apṛkta for 7.3.91 | Current ūrṇu root and suffix markers, class and effective spelling | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.90.htm
theorem exactUrnu : RuleExact "7.3.90" urnuRun Urnu := by
  refine ⟨?_, ⟨{word := "UrRu", a := ti, out := "UrRO".toList}, by decide⟩,
    ⟨{word := "UrRu", a := endingT, out := "UrRO".toList}, by decide⟩⟩
  intro q
  by_cases h : q.word = "UrRu" <;>
    simp [urnuRun, Urnu, h, strong_iff, ← Bool.not_eq_true, single_iff, and_assoc]

def oneRun (q : Boundary) :=
  q.word == "UrRu" && single q.a && q.a.marks.contains .p &&
  q.out == q.word.toList.dropLast ++ B175.guna 'u'

def One (q : Boundary) : Prop :=
  q.word = "UrRu" ∧ Single q.a ∧ .p ∈ q.a.marks ∧ q.out = "UrRo".toList

-- coverage: 7.3.91 | exactOne | Require o alone for ūrṇu when the pit sārvadhātuka is a single consonant.
-- reading: 7.3.91 | exactOne | Kāśikā on apṛkta as the guṇa exception to both alternatives being available | Focused root and the ending at the time of the test | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.91.htm
theorem exactOne : RuleExact "7.3.91" oneRun One := by
  refine ⟨?_, ⟨{word := "UrRu", a := endingT, out := "UrRo".toList}, by decide⟩,
    ⟨{word := "UrRu", a := endingT, out := "UrRO".toList}, by decide⟩⟩
  intro q
  by_cases h : q.word = "UrRu" <;>
    simp [oneRun, One, h, single_iff, and_assoc, B175.guna]



/-! ## Insertion in the stem and at the head of the ending -/

/-- Here tṛṇah already includes śnam. Insert i after its last
vowel as prescribed for a mit augment. The last h and any later
coalescence of a and i are separate matters. -/
def infixRun (q : Boundary) :=
  strong q.a && q.snam && q.word == "tfRah" &&
    q.out == q.word.toList.dropLast ++ 'i' :: q.word.toList.getLast?.toList

def Infix (q : Boundary) : Prop :=
  Strong q.a ∧ q.snam ∧ q.word = "tfRah" ∧ q.out = "tfRaih".toList

-- coverage: 7.3.92 | exactInfix | Insert i inside tṛṇah after the vowel of śnam before a consonant-initial pit sārvadhātuka.
-- reading: 7.3.92 | exactInfix | Kāśikā identifies the śnam-bearing form including cases with pratyayalakṣaṇa | Effective suffix including recognized onset, actual affix history and stem after śnam | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.92.htm
theorem exactInfix : RuleExact "7.3.92" infixRun Infix := by
  refine ⟨?_, ⟨{word := "tfRah", snam := true, a := ti, out := "tfRaih".toList}, by decide⟩,
    ⟨{word := "tfRah", snam := true, a := am, out := "tfRaih".toList}, by decide⟩⟩
  intro q
  by_cases h : q.word = "tfRah" <;> simp [infixRun, Infix, h, strong_iff, and_assoc]

/-- The following operations target the ending, so the result field
represents that ending including any augment. This analysis uses
the actually present root, not a former occupant of its place. In
particular āh and bhū are not identified with brū and as in this
series (see the Kāśikā and Nyāsa on 7.3.96). -/
def prefixRun (q : Boundary) (test : Bool) (choices : List Text) :=
  test && (choices.map (fun c => c ++ q.a.text)).contains q.out

def Adds (q : Boundary) (c : Char) := q.out = c :: q.a.text
def EitherI (q : Boundary) := Adds q 'I' ∨ q.out = q.a.text

theorem prefix_iff (q : Boundary) (test : Bool) (c : Char) :
    prefixRun q test [[c]] ↔ test = true ∧ Adds q c := by
  simp [prefixRun, Adds]

theorem optional_iff (q : Boundary) (test : Bool) :
    prefixRun q test [['I'], []] ↔ test = true ∧ EitherI q := by
  simp [prefixRun, EitherI, Adds]

def speechRun (q : Boundary) := prefixRun q (strong q.a && q.word == "brU") [['I']]

def Speech (q : Boundary) : Prop := Strong q.a ∧ q.word = "brU" ∧ Adds q 'I'

-- coverage: 7.3.93 | exactSpeech | Prefix ī to a consonant-initial pit sārvadhātuka following brū.
-- reading: 7.3.93 | exactSpeech | Kāśikā on the actual brū root, excluding āh by the restriction on substitution discussed at 7.3.96 | Current root and affix before the augment and ensuing grade | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.93.htm
theorem exactSpeech : RuleExact "7.3.93" speechRun Speech := by
  refine ⟨?_, ⟨{word := "brU", a := ti, out := "Iti".toList}, by decide⟩,
    ⟨{word := "Ah", a := {ti with text := ['T','a']}, out := "ITa".toList}, by decide⟩⟩
  intro q
  simp [speechRun, Speech, prefix_iff, strong_iff, and_assoc]

def intensiveRun (q : Boundary) :=
  prefixRun q (strong q.a && q.yanLuk) [['I'], []]

def Intensive (q : Boundary) : Prop := Strong q.a ∧ q.yanLuk ∧ EitherI q

-- coverage: 7.3.94 | exactIntensive | For a yaṅ-luk intensive offer the consonant-initial pit sārvadhātuka with or without initial ī.
-- reading: 7.3.94 | exactIntensive | Kāśikā locates the direct boundary in yaṅ-luk since ordinary overt yaṅ does not present the necessary following suffix | Intensive history through luk and effective suffix with onset and pit status | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.94.htm
theorem exactIntensive : RuleExact "7.3.94" intensiveRun Intensive := by
  refine ⟨?_, ⟨{word := "lAlap", yanLuk := true, a := ti, out := "Iti".toList}, by decide⟩,
    ⟨{word := "lAlap", yanLuk := true, a := am, out := "Iam".toList}, by decide⟩⟩
  intro q
  simp [intensiveRun, Intensive, optional_iff, strong_iff, and_assoc]

/-- The cited entries are sūtra tu, ru in sound, stu in praise,
śam in pacification, and am in movement and related meanings.
Only the last two depend on specifically Vedic vikaraṇa deletion.
All five require immediate contact with the conditioning ending. -/
def fiveRun (q : Boundary) :=
  prefixRun q (hal q.a && (["tu","ru","stu"].contains q.word ||
    (q.vedic && q.vikLuk && ["Sam","am"].contains q.word))) [['I'], []]

def Five (q : Boundary) : Prop :=
  Hal q.a ∧
    ((q.word = "tu" ∨ q.word = "ru" ∨ q.word = "stu") ∨
     (q.vedic ∧ q.vikLuk ∧ (q.word = "Sam" ∨ q.word = "am"))) ∧
    EitherI q

-- coverage: 7.3.95 | exactFive | Permit ī or no augment after tu, ru, stu and Vedic śam and am with vikaraṇa-luk, even before a non-pit consonant-initial sārvadhātuka.
-- reading: 7.3.95 | exactFive | Kāśikā's main reading drops pit by repetition of sārvadhātuka. The separate Āpiśala Vedic-only restriction is not used | Cited root identities, actual immediate affix, register and vikaraṇa history | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.95.htm
theorem exactFive : RuleExact "7.3.95" fiveRun Five := by
  refine ⟨?_, ⟨{word := "Sam", a := {ti with text := "Dvam".toList, marks := [.ng]},
                   vedic := true, vikLuk := true, out := "IDvam".toList}, by decide⟩,
    ⟨{word := "am", vikLuk := true, a := ti, out := "Iti".toList}, by decide⟩⟩
  intro q
  simp [fiveRun, Five, optional_iff, hal_iff, and_assoc]

/-- When 95 supplies ī to an ending after stu, the resulting
onset cannot trigger the short-u vṛddhi of 89. Preserve the
unaugmented branch for comparison. -/
theorem insertedBlocks (q : Boundary) (h : Adds q 'I') :
    shortURun {q with a := {q.a with text := q.out}} = false := by
  unfold Adds at h
  have hi : 'I' ∉ B175.consonants := by decide
  simp [shortURun, strong, hal, starts, h, hi]

example :
    let q : Boundary := {word := "stu", vikLuk := true, a := ti, out := "ti".toList}
    fiveRun q ∧ fiveRun {q with out := "Iti".toList} ∧
    shortURun {q with out := "stO".toList} ∧
    ¬ shortURun {q with a := {ti with text := "Iti".toList}, out := "stO".toList} := by decide

def asRun (q : Boundary) :=
  prefixRun q (!q.vedic && single q.a && (q.word == "as" || q.sic)) [['I']]

def AsEnding (q : Boundary) : Prop :=
  q.vedic = false ∧ Single q.a ∧ (q.word = "as" ∨ q.sic) ∧ Adds q 'I'

-- coverage: 7.3.96 | exactAs | Insert ī before a one-consonant sārvadhātuka after as or a sic-final aṅga in ordinary usage.
-- reading: 7.3.96 | exactAs | Kāśikā with 7.3.97 carving out the separate Vedic distribution. Bhū standing for as does not inherit this rule | Actual root as meaning be or terminal sic analysis, register and effective suffix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.96.htm
theorem exactAs : RuleExact "7.3.96" asRun AsEnding := by
  refine ⟨?_, ⟨{word := "as", a := endingT, out := "It".toList}, by decide⟩,
    ⟨{word := "BU", a := endingT, out := "It".toList}, by decide⟩⟩
  intro q
  simp [asRun, AsEnding, prefix_iff, single_iff, and_assoc]

def rudGroup (q : Boundary) :=
  single q.a && ["rud","svap","Svas","an","jakz"].contains q.word

def RudGroup (q : Boundary) : Prop :=
  Single q.a ∧ (q.word = "rud" ∨ q.word = "svap" ∨ q.word = "Svas" ∨
    q.word = "an" ∨ q.word = "jakz")

theorem rudGroup_iff (q : Boundary) : rudGroup q ↔ RudGroup q := by
  simp [rudGroup, RudGroup, single_iff]

def rudRun (q : Boundary) :=
  prefixRun q (rudGroup q && q.teacher == .common) [['I']]

def Rud (q : Boundary) := RudGroup q ∧ q.teacher = .common ∧ Adds q 'I'

-- coverage: 7.3.98 | exactRud | Prefix ī to a single consonantal sārvadhātuka after rud, svap, śvas, an or jakṣ on the default analysis.
-- reading: 7.3.98 | exactRud | Kāśikā on the five consecutive roots, paired with the alternative expressly attributed in 7.3.99 | Canonical root key before independent grade, suffix spelling and selected grammatical account | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.98.htm
theorem exactRud : RuleExact "7.3.98" rudRun Rud := by
  refine ⟨?_, ⟨{word := "rud", a := endingT, out := "It".toList}, by decide⟩,
    ⟨{word := "jAgf", a := endingT, out := "It".toList}, by decide⟩⟩
  intro q
  simp [rudRun, Rud, prefix_iff, rudGroup_iff, and_assoc]

def namedRun (q : Boundary) :=
  prefixRun q (rudGroup q && q.teacher != .common) [['a']]

def Named (q : Boundary) :=
  RudGroup q ∧ (q.teacher = .gargya ∨ q.teacher = .galava) ∧ Adds q 'a'

-- coverage: 7.3.99 | exactNamed | For Gārgya and Gālava prefix a to the same single-consonant ending after all five rudādi roots.
-- reading: 7.3.99 | exactNamed | Kāśikā on aṭ as the attributed alternative, before ordinary further phonological changes | Root identity, teacher's account and single-consonant sārvadhātuka analysis | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.99.htm
theorem exactNamed : RuleExact "7.3.99" namedRun Named := by
  refine ⟨?_, ⟨{word := "svap", a := endingT, teacher := .galava, out := "at".toList}, by decide⟩,
    ⟨{word := "svap", a := endingT, teacher := .gargya, out := "It".toList}, by decide⟩⟩
  intro q
  cases h : q.teacher <;> simp [namedRun, Named, prefix_iff, rudGroup_iff, h]

def eatRun (q : Boundary) := prefixRun q (single q.a && q.word == "ad") [['a']]

def Eat (q : Boundary) := Single q.a ∧ q.word = "ad" ∧ Adds q 'a'

-- coverage: 7.3.100 | exactEat | Prefix a before a one-consonant sārvadhātuka after ad in all the grammatical accounts.
-- reading: 7.3.100 | exactEat | Kāśikā on ad in eating, making aṭ independent of the preceding teacher restriction | Immediate root and the actual ending after marker loss | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.100.htm
theorem exactEat : RuleExact "7.3.100" eatRun Eat := by
  refine ⟨?_, ⟨{word := "ad", a := endingT, out := "at".toList}, by decide⟩,
    ⟨{word := "ad", a := ti, out := "ati".toList}, by decide⟩⟩
  intro q
  simp [eatRun, Eat, prefix_iff, single_iff, and_assoc]


/-! ## The vṛddhi prescriptions closing 7.2

The spelling on the left is the complete part of the aṅga preceding
the trial segment. In particular any earlier vowel inside that aṅga
prevents the site from being the first nucleus. These are the general
operations before exceptional placements and exclusions in 7.3.
-/

/-- The root here is mṛj in purification, not a nominal stem ending
in the same letters. Take the additional vowel-initial kṅit option
recorded in Bālamanoramā. Where a consonant-initial suffix is blocked
by 1.1.5 this prescription contributes no grade. -/
def cleanRun (q : Boundary) :=
  q.word == "mfj" && verbal q.a &&
    (if free q.a then ["mArj".toList] else if starts B175.vowels q.a then
      ["mArj".toList, q.word.toList] else []).contains q.out

def Clean (q : Boundary) : Prop :=
  q.word = "mfj" ∧ Verbal q.a ∧
    ((Free q.a ∧ q.out = "mArj".toList) ∨
     (¬ Free q.a ∧ Starts B175.vowels q.a ∧
       (q.out = "mArj".toList ∨ q.out = "mfj".toList)))

-- coverage: 7.2.114 | exactClean | Replace mṛj by mārj before a root suffix, retaining the mṛj alternative for vowel-initial kṅit and the prohibition before other kṅit.
-- reading: 7.2.114 | exactClean | Kāśikā on dhātupratyaya with Bālamanoramā on optional vṛddhi before vowel-initial kṅit under the Bhāṣya reading | Root entry at this step, directly conditioning verbal suffix with effective marks and onset | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.114.htm
theorem exactClean : RuleExact "7.2.114" cleanRun Clean := by
  refine ⟨?_, ⟨{word := "mfj", a := {ti with text := "anti".toList, marks := [.ng]},
                out := "mArj".toList}, by decide⟩,
    ⟨{word := "mfj", a := {cls := .other, text := "ByAm".toList}, out := "mArj".toList}, by decide⟩⟩
  intro q
  by_cases word : q.word = "mfj" <;> cases h : free q.a <;> cases t : starts B175.vowels q.a <;>
    simp [cleanRun, Clean, word, ← free_iff, ← starts_iff, h, t, verbal_iff, and_assoc]

def vrddhi (c : Char) : Text :=
  match c with
  | 'a' | 'A' => ['A']
  | 'i' | 'I' | 'e' | 'E' => ['E']
  | 'u' | 'U' | 'o' | 'O' => ['O']
  | 'f' | 'F' => ['A','r']
  | 'x' => ['A','l']
  | _ => []

def Raised (c : Char) (v : Text) : Prop :=
  (c ∈ ['a','A'] ∧ v = ['A']) ∨
  (c ∈ ['i','I','e','E'] ∧ v = ['E']) ∨
  (c ∈ ['u','U','o','O'] ∧ v = ['O']) ∨
  (c ∈ ['f','F'] ∧ v = ['A','r']) ∨
  (c = 'x' ∧ v = ['A','l'])

def raiseSite (q : Site) :=
  B175.vowels.contains q.trial && q.out == q.left ++ vrddhi q.trial ++ q.right

def RaisedSite (q : Site) : Prop :=
  ∃ g, Raised q.trial g ∧ q.out = q.left ++ (g ++ q.right)

theorem raiseSite_iff (q : Site) : raiseSite q ↔ RaisedSite q := by
  have all : B175.vowels = ['a','i','u','f','x','e','o','E','O','A','I','U','F'] := rfl
  simp only [raiseSite, Bool.and_eq_true, beq_iff_eq, List.append_assoc,
    List.contains_iff_mem, all, List.mem_cons, List.not_mem_nil, or_false, RaisedSite, Raised]
  constructor
  · rintro ⟨(h|h|h|h|h|h|h|h|h|h|h|h|h),ho⟩ <;>
      exact ⟨_, by rw [h]; decide, ho⟩
  · rintro ⟨g, (⟨(h|h),rfl⟩|⟨(h|h|h|h),rfl⟩|⟨(h|h|h|h),rfl⟩|⟨(h|h),rfl⟩|⟨h,rfl⟩), ho⟩ <;>
      rw [h] <;> exact ⟨by decide,ho⟩

def marked (a : Suffix) := [Mark.ny,.nn].any a.marks.contains
def Marked (a : Suffix) : Prop := .ny ∈ a.marks ∨ .nn ∈ a.marks

theorem marked_iff (a : Suffix) : marked a ↔ Marked a := by
  simp [marked, Marked, List.any_cons]

private def ghan : Suffix := {cls := .ardha, marks := [.ny], text := ['a']}
private def an : Suffix := {cls := .taddhita, marks := [.nn], text := ['a']}

def lastRun (q : Site) := marked q.a && q.right.isEmpty && raiseSite q

def Last (q : Site) : Prop := Marked q.a ∧ q.right = [] ∧ RaisedSite q

-- coverage: 7.2.115 | exactLast | Apply vṛddhi to a final vowel of the aṅga before either a ñit or a ṇit suffix.
-- reading: 7.2.115 | exactLast | Kāśikā on all final vowels and both primary and transferred marker assignments, prior to the more specific taddhita rule | Current stem boundary, candidate vowel and all suffix markers including secondary designations | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactLast : RuleExact "7.2.115" lastRun Last := by
  refine ⟨?_, ⟨⟨['k'],'f',[],ghan,"kAr".toList,false,false⟩, by decide⟩,
    ⟨⟨['k'],'f',[],trc,"kAr".toList,false,false⟩, by decide⟩⟩
  intro q
  simp [lastRun, Last, marked_iff, raiseSite_iff, and_assoc]

def penultRun (q : Site) :=
  marked q.a && q.right.length == 1 && q.trial == 'a' &&
    q.out == q.left ++ vrddhi q.trial ++ q.right

def Penult (q : Site) : Prop :=
  Marked q.a ∧ q.trial = 'a' ∧
    ∃ c, q.right = [c] ∧ q.out = q.left ++ ['A',c]

-- coverage: 7.2.116 | exactPenult | Lengthen only short a immediately before the last segment under the same ñit or ṇit condition.
-- reading: 7.2.116 | exactPenult | Kāśikā's upadhā test, before the distinct taddhita placement rule | Segmented aṅga and effective suffix markers | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactPenult : RuleExact "7.2.116" penultRun Penult := by
  refine ⟨?_, ⟨⟨['p'],'a',['c'],ghan,"pAc".toList,false,false⟩, by decide⟩,
    ⟨⟨['t'],'a',['k','z'],ghan,"tAkz".toList,false,false⟩, by decide⟩⟩
  intro q
  cases h : q.right with
  | nil => simp [penultRun, Penult, h]
  | cons c cs =>
    cases cs <;> by_cases v : q.trial = 'a' <;>
      simp [penultRun, Penult, h, v, marked_iff, vrddhi]

def firstRun (q : Site) (mark : Bool) :=
  q.a.cls == .taddhita && mark && !q.left.any B175.vowels.contains && raiseSite q

def First (q : Site) : Prop :=
  (∀ c ∈ q.left, c ∉ B175.vowels) ∧ RaisedSite q

theorem first_iff (q : Site) (b : Bool) :
    firstRun q b ↔ q.a.cls = .taddhita ∧ b ∧ First q := by
  simp [firstRun, First, raiseSite_iff, List.any_eq_true, ← Bool.not_eq_true, and_assoc]

def initialRun (q : Site) := firstRun q (marked q.a)

def Initial (q : Site) : Prop := q.a.cls = .taddhita ∧ Marked q.a ∧ First q

-- coverage: 7.2.117 | exactInitial | Select the first vowel for vṛddhi in the aṅga of a ñit or ṇit taddhita, displacing final and penultimate placement.
-- reading: 7.2.117 | exactInitial | Kāśikā on first-vowel precedence in jāgata and tvāṣṭra, prior to the special placement rules of 7.3 | Taddhita analysis, effective marker and complete text of the aṅga around the trial sound | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactInitial : RuleExact "7.2.117" initialRun Initial := by
  refine ⟨?_, ⟨⟨['j'],'a',"gat".toList,an,"jAgat".toList,false,false⟩, by decide⟩,
    ⟨⟨"jag".toList,'a',['t'],an,"jagAt".toList,false,false⟩, by decide⟩⟩
  intro q
  simp [initialRun, Initial, first_iff, marked_iff]

def kitRun (q : Site) := firstRun q (q.a.marks.contains .k)
def Kit (q : Site) : Prop := q.a.cls = .taddhita ∧ .k ∈ q.a.marks ∧ First q

-- coverage: 7.2.118 | exactKit | Extend the same first-vowel vṛddhi to every kit taddhita.
-- reading: 7.2.118 | exactKit | Kāśikā includes phak and ṭhak. The position is explicitly specified, so this provision is independent of ik | Current secondary suffix and k marker, with the whole aṅga around the trial site | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactKit : RuleExact "7.2.118" kitRun Kit := by
  refine ⟨?_, ⟨⟨['n'],'a',['q','a'],{an with marks := [.k]},"nAqa".toList,false,false⟩, by decide⟩,
    ⟨⟨['n'],'a',['q','a'],{trc with marks := [.k]},"nAqa".toList,false,false⟩, by decide⟩⟩
  intro q
  simp [kitRun, Kit, first_iff]

def preferred (q : Site) :=
  if q.a.cls == .taddhita then initialRun q || kitRun q else lastRun q || penultRun q

theorem firstHasPriority (q : Site) (h : q.a.cls = .taddhita) :
    preferred q ↔ (Marked q.a ∨ .k ∈ q.a.marks) ∧ First q := by
  simp [preferred, h, exactInitial.iff_spec, exactKit.iff_spec, Initial, Kit, or_and_right]

example : let q : Site := ⟨"jag".toList,'a',['t'],an,"jagAt".toList,false,false⟩
          penultRun q ∧ ¬ preferred q := by decide


/-! ## The demonstratives

At the aṅga boundary the ending is the grammatical vibhakti,
which need not be a sup. An ending removed by luk is absent. A
subsequent loss with pratyayalakṣaṇa leaves the slot identifiable.
In particular distinguish neuter su-luk from eventual loss of s
in iyam and ayam. Upstream segmentation is prior to sandhi across
the boundary of a compound, as stipulated in the Kāśikā on 7.2.107.
-/

inductive Inflection where
  | sup (slot : B170.Slot)
  | otherVibhakti
  | absent
  deriving DecidableEq

def su : Inflection → Bool
  | .sup s => s.su
  | _ => false

def first : Inflection := .sup ⟨.nom,.sg⟩

theorem su_iff (i : Inflection) : su i ↔ i = first := by
  cases i with
  | sup s => cases s; simp [su, first, B170.Slot.su]
  | _ => simp [su, first]

def ap : Inflection → Bool
  | .sup s => s.ap
  | _ => false

def Ap (i : Inflection) : Prop :=
  ∃ s : B170.Slot, i = .sup s ∧
    (s.cas = .ins ∨ s.cas = .dat ∨ s.cas = .abl ∨ s.cas = .gen ∨ s.cas = .loc)

theorem ap_iff (i : Inflection) : ap i ↔ Ap i := by
  cases i with
  | sup s => cases h : s.cas <;> simp [ap, Ap, B170.Slot.ap, h]
  | _ => simp [ap, Ap]

/-- The candidate segment belongs to the tyadādi element itself.
Any prior non-tyadādi constituent has its own field. This is the
dental proposal before more specific idam substitutions or ṣatva. -/
structure Dental where
  key : String
  reading : B170.Reading
  inf : Inflection
  left : Text
  trial : Char
  right : Text
  out : Text
  earlier : Text := []

def dentalRun (q : Dental) :=
  su q.inf && q.reading == .principal &&
  ["tyad","tad","yad","etad","idam","adas","dvi"].contains q.key &&
  !q.right.isEmpty && B170.sForDental q.trial != q.trial &&
  q.out == q.earlier ++ q.left ++ B170.sForDental q.trial :: q.right

def DentalS (q : Dental) : Prop :=
  q.inf = first ∧ q.reading = .principal ∧
    (q.key = "tyad" ∨ q.key = "tad" ∨ q.key = "yad" ∨ q.key = "etad" ∨
     q.key = "idam" ∨ q.key = "adas" ∨ q.key = "dvi") ∧
    q.right ≠ [] ∧ (q.trial = 't' ∨ q.trial = 'd') ∧
    q.out = q.earlier ++ (q.left ++ 's' :: q.right)

-- coverage: 7.2.106 | exactDental | Replace a nonfinal t or d within principal tyadādi through dvi by s before nominative singular su.
-- reading: 7.2.106 | exactDental | Kāśikā with Bālamanoramā on the dvi endpoint and compounds, before the specific idam overrides | Underlying pronoun identity, principal role, su after any luk and actual trial site before ṣatva | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.106.htm
theorem exactDental : RuleExact "7.2.106" dentalRun DentalS := by
  refine ⟨?_, ⟨⟨"tad",.principal,first,[],'t',['a'],"paramasa".toList,"parama".toList⟩, by decide⟩,
    ⟨⟨"tad",.principal,first,['t','a'],'d',[],"tas".toList,[]⟩, by decide⟩⟩
  intro q
  by_cases t : q.trial = 't'
  · simp [dentalRun, DentalS, su_iff, B170.sForDental, t, and_assoc]
  by_cases d : q.trial = 'd' <;>
    simp [dentalRun, DentalS, su_iff, B170.sForDental, t, d, and_assoc]

/-- The two outputs carry both the stem and the remaining ending.
Apply dental substitution and vowel coalescence here for comparison
of the two alternatives. On suppression of au, ordinary a replaces
final s, and u follows the new s in asuka. The surviving ending
is still s, before pause processing. -/
structure Distal where
  key : String
  inf : Inflection
  akac : Bool
  out : Text × Text
  earlier : Text := []

def distalRun (q : Distal) :=
  let w := if q.akac then "adakas".toList else q.key.toList
  let normal := B170.nonfinalS (B170.setFinal w 'O')
  let short := B170.nonfinalS (B170.setFinal w 'a')
  let u := short.take 2 ++ 'u' :: short.drop 3
  q.key == "adas" && su q.inf &&
    ((q.earlier ++ normal, []) ::
      (if q.akac then [(q.earlier ++ u, ['s'])] else [])).contains q.out

def DistalCase (q : Distal) : Prop :=
  q.key = "adas" ∧ q.inf = first ∧
    ((q.akac = false ∧ q.out = (q.earlier ++ "asO".toList, [])) ∨
     (q.akac ∧ (q.out = (q.earlier ++ "asakO".toList, []) ∨
                q.out = (q.earlier ++ "asuka".toList, ['s']))))

-- coverage: 7.2.107 | exactDistal | Replace the final of adas by au and drop su, including the stated akac variant retaining su with u after s.
-- reading: 7.2.107 | exactDistal | Kāśikā including the akac vārttika, showing asau, asakau or asuka with 7.2.106 and vowel junction applied | Effective su, adas as lexical identity before final substitution, akac history and any prior compound member | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactDistal : RuleExact "7.2.107" distalRun DistalCase := by
  refine ⟨?_, ⟨⟨"adas",first,true,("asuka".toList,['s']),[]⟩, by decide⟩,
    ⟨⟨"adas",first,false,("asO".toList,['s']),[]⟩, by decide⟩⟩
  intro q
  by_cases w : q.key = "adas" <;> cases h : q.akac <;>
    simp [distalRun, DistalCase, su_iff, h, w, and_assoc]
  all_goals intros; rfl

/-- A separate step for retaining final m of idam. The result
replaces the last sound by m even though the input already has m.
Its exact role is to preclude the ordinary replacement by a. -/
structure Retain where
  key : String
  inf : Inflection
  akac : Bool
  out : Text
  earlier : Text := []

def retainRun (q : Retain) :=
  let w := if q.akac then "idakam".toList else q.key.toList
  q.key == "idam" && su q.inf && q.out == q.earlier ++ w.dropLast ++ ['m']

def RetainM (q : Retain) : Prop :=
  q.key = "idam" ∧ q.inf = first ∧
  q.out = q.earlier ++ (if q.akac then "idakam".toList else "idam".toList)

-- coverage: 7.2.108 | exactRetain | Require final m of idam before effective su rather than the ordinary tyadādi a substitution.
-- reading: 7.2.108 | exactRetain | Kāśikā treats m replacing m as blocking the ordinary a operation, independent of the following changes to id | Original lexical identity, akac, effective inflection after luk and external compound material | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactRetain : RuleExact "7.2.108" retainRun RetainM := by
  refine ⟨?_, ⟨⟨"idam",first,false,"idam".toList,[]⟩, by decide⟩,
    ⟨⟨"idam",first,false,"ida".toList,[]⟩, by decide⟩⟩
  intro q
  by_cases w : q.key = "idam" <;> cases h : q.akac <;>
    simp [retainRun, RetainM, su_iff, w, h]


/-- The relevant pronominal constituent is presented independently
of earlier compound members. Its tail can reflect prior substitution
and sandhi, or akac inside the original idam. In 112–113 the lack
of k is tested on this constituent, not on the whole compound. -/
structure Proximal where
  key : String
  inf : Inflection
  word : Text
  out : Text
  sex : B170.Gender := .masc
  ending : Text := []
  earlier : Text := []

def rewriteId (q : Proximal) (b : Bool) (new : Text) :=
  q.key == "idam" && b && match q.word with
    | 'i' :: 'd' :: tail => q.out == q.earlier ++ new ++ tail
    | _ => false

def Changes (q : Proximal) (new : Text) : Prop :=
  ∃ tail, q.word = ['i','d'] ++ tail ∧ q.out = q.earlier ++ (new ++ tail)

theorem rewriteId_iff (q : Proximal) (b : Bool) (new : Text) :
    rewriteId q b new ↔ q.key = "idam" ∧ b ∧ Changes q new := by
  cases h : q.word with
  | nil => simp [rewriteId, Changes,h]
  | cons x xs =>
    cases xs with
    | nil => simp [rewriteId, Changes,h]
    | cons y ys =>
      by_cases hx : x = 'i' <;> by_cases hy : y = 'd' <;>
        simp [rewriteId, Changes,h,hx,hy,and_assoc]

def dentalMRun (q : Proximal) :=
  rewriteId q (q.inf != .absent) ['i','m']

def DentalM (q : Proximal) : Prop :=
  q.key = "idam" ∧ q.inf ≠ .absent ∧ Changes q ['i','m']

-- coverage: 7.2.109 | exactDentalM | Replace d of idam by m before a vibhakti as the general operation, preserving preceding i and the residual stem.
-- reading: 7.2.109 | exactDentalM | Kāśikā drops the su restriction, before 7.2.110–113 take priority. An internal k does not block this general proposal | Pronominal identity, present portion of the aṅga and grammatical vibhakti status | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactDentalM : RuleExact "7.2.109" dentalMRun DentalM := by
  refine ⟨?_, ⟨{key := "idam", inf := .sup ⟨.acc,.sg⟩, word := "ida".toList, out := "ima".toList}, by decide⟩,
    ⟨{key := "idam", inf := .absent, word := "idam".toList, out := "imam".toList}, by decide⟩⟩
  intro q
  simp [dentalMRun, DentalM, rewriteId_iff]

def femRun (q : Proximal) :=
  rewriteId q (su q.inf && q.sex == .fem) ['i','y']

def Fem (q : Proximal) : Prop :=
  q.key = "idam" ∧ q.inf = first ∧ q.sex = .fem ∧ Changes q ['i','y']

-- coverage: 7.2.110 | exactFem | Replace only the d of idam by y before feminine su, leaving i and final m intact.
-- reading: 7.2.110 | exactFem | Kāśikā takes the residuum after the masculine substitution and loss of neuter su | Effective su after any luk, gender and aṅga before eventual s loss | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactFem : RuleExact "7.2.110" femRun Fem := by
  refine ⟨?_, ⟨{key := "idam", inf := first, sex := .fem, word := "idam".toList, out := "iyam".toList}, by decide⟩,
    ⟨{key := "idam", inf := first, sex := .masc, word := "idam".toList, out := "iyam".toList}, by decide⟩⟩
  intro q
  simp [femRun, Fem, rewriteId_iff, su_iff, and_assoc]

def mascRun (q : Proximal) :=
  rewriteId q (su q.inf && q.sex == .masc) ['a','y']

def Masc (q : Proximal) : Prop :=
  q.key = "idam" ∧ q.inf = first ∧ q.sex = .masc ∧ Changes q ['a','y']

-- coverage: 7.2.111 | exactMasc | Replace the whole id of idam by ay before masculine su, preserving the remainder of the form.
-- reading: 7.2.111 | exactMasc | Kāśikā on the two-segment substitute, including an isolated last compound member before external sandhi | Current shape and identity of the pronoun, gender, surviving inflection and preceding material | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactMasc : RuleExact "7.2.111" mascRun Masc := by
  refine ⟨?_, ⟨{key := "idam", inf := first, word := "idam".toList, out := "ayam".toList}, by decide⟩,
    ⟨{key := "idam", inf := first, sex := .fem, word := "idam".toList, out := "ayam".toList}, by decide⟩⟩
  intro q
  simp [mascRun, Masc, rewriteId_iff, su_iff, and_assoc]

def obliqueSite (q : Proximal) (inventory : Text) :=
  ap q.inf && !q.word.contains 'k' && q.ending.head?.any inventory.contains

def ObliqueSite (q : Proximal) (inventory : Text) : Prop :=
  Ap q.inf ∧ 'k' ∉ q.word ∧ ∃ c ∈ inventory, ∃ u, q.ending = c :: u

theorem obliqueSite_iff (q : Proximal) (inventory : Text) :
    obliqueSite q inventory ↔ ObliqueSite q inventory := by
  cases h : q.ending <;>
    simp [obliqueSite, ObliqueSite, ap_iff, ← Bool.not_eq_true, h, and_assoc]

def anRun (q : Proximal) :=
  rewriteId q (obliqueSite q B175.vowels) ['a','n']

def AnStem (q : Proximal) : Prop :=
  q.key = "idam" ∧ ObliqueSite q B175.vowels ∧ Changes q ['a','n']

-- coverage: 7.2.112 | exactAn | Substitute an for id of k-less idam before vowel-initial oblique sup, excluding the consonant cases of 7.2.113.
-- reading: 7.2.112 | exactAn | Kāśikā and Bālamanoramā take āp as the pratyāhāra beginning with instrumental singular, after the hal exception | Actual onset after intervening operations, case identity, current form including any akac | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.112.htm
theorem exactAn : RuleExact "7.2.112" anRun AnStem := by
  refine ⟨?_, ⟨{key := "idam", inf := .sup ⟨.ins,.sg⟩, word := "ida".toList,
                 ending := "ina".toList, out := "ana".toList}, by decide⟩,
    ⟨{key := "idam", inf := .sup ⟨.ins,.sg⟩, word := "idaka".toList,
      ending := "ina".toList, out := "anaka".toList}, by decide⟩⟩
  intro q
  simp [anRun, AnStem, rewriteId_iff, obliqueSite_iff]

def lossRun (q : Proximal) :=
  rewriteId q (obliqueSite q B175.consonants) []

def Loss (q : Proximal) : Prop :=
  q.key = "idam" ∧ ObliqueSite q B175.consonants ∧
    ∃ u, q.word = 'i' :: 'd' :: u ∧ q.out = q.earlier ++ u

-- coverage: 7.2.113 | exactLoss | Delete the whole id of k-less idam before a consonant-initial inflection from the instrumental onwards.
-- reading: 7.2.113 | exactLoss | Laghu-Siddhāntakaumudī on hali lopaḥ explicitly retains āpi and applies deletion to both segments | Current form before id substitution, case position, onset and compound boundary | https://sa.wikisource.org/wiki/लघुसिद्धान्तकौमुदी/हलन्तपुंलिङ्गप्रकरणम्
theorem exactLoss : RuleExact "7.2.113" lossRun Loss := by
  refine ⟨?_, ⟨{key := "idam", inf := .sup ⟨.ins,.du⟩, word := "ida".toList,
                 ending := "ByAm".toList, out := "a".toList}, by decide⟩,
    ⟨{key := "idam", inf := .sup ⟨.ins,.du⟩, word := "ida".toList,
      ending := "ByAm".toList, out := "ia".toList}, by decide⟩⟩
  intro q
  simp [lossRun, Loss, rewriteId_iff, obliqueSite_iff, Changes]

/-- Select the specific operation by the inflectional context,
independently of whether the proposed output would pass its test. -/
def proximalRun (q : Proximal) :=
  if su q.inf then femRun q || mascRun q
  else if obliqueSite q B175.consonants then lossRun q
  else if obliqueSite q B175.vowels then anRun q
  else dentalMRun q

theorem akacOblique (q : Proximal) (k : 'k' ∈ q.word) (h : Ap q.inf) :
    proximalRun q ↔ DentalM q := by
  have ns : ¬ q.inf = first := by
    rintro e
    rw [e, ← ap_iff] at h
    contradiction
  simp [proximalRun, su_iff, ns, obliqueSite, k, exactDentalM.iff_spec]

example :
    let q : Proximal := {key := "idam", inf := .sup ⟨.ins,.sg⟩, word := "ida".toList, ending := "ina".toList, out := "ana".toList}
    proximalRun q ∧ ¬ proximalRun {q with out := "ima".toList} ∧
      proximalRun {q with word := "idaka".toList, out := "imaka".toList} := by decide


/-! ## Singular address

In the mother-term channel the final member is an āp stem
denoting a mother. Bālamanoramā includes compound-final members.
Nyāsa on 107 restricts the ḍ, l, k exception to non-cluster
consonants, so akkā and allā undergo shortening. For these three
exceptions compare the usual e of 106 and the Vedic option to
shorten. The independent vārttikas on tal and a laudable son's
designation by his mother are separate prescriptions.
-/
structure Address where
  left : Text
  vowel : Char
  inf : Inflection
  addressed : Bool
  out : Text
  motherAp : Bool := false
  nadi : Bool := false
  vedic : Bool := false

def special (xs : Text) :=
  xs.getLast?.any (['q','l','k'].contains ·) &&
  !xs.dropLast.getLast?.any B175.consonants.contains

def Special (xs : Text) : Prop :=
  ∃ p c, xs = p ++ [c] ∧ (c = 'q' ∨ c = 'l' ∨ c = 'k') ∧
    ¬ ∃ s t, p = s ++ [t] ∧ t ∈ B175.consonants

theorem special_iff (xs : Text) : special xs ↔ Special xs := by
  have onset (p : Text) : p.getLast?.any B175.consonants.contains ↔
      ∃ s t, p = s ++ [t] ∧ t ∈ B175.consonants := by
    have equiv : p.getLast?.any B175.consonants.contains ↔
        ∃ t, p.getLast? = some t ∧ t ∈ B175.consonants := by
      cases p.getLast? <;> simp
    rw [equiv]
    simp only [List.getLast?_eq_some_iff]
    constructor
    · rintro ⟨t, ⟨s,h⟩, ht⟩; exact ⟨s,t,h,ht⟩
    · rintro ⟨s,t,h,ht⟩; exact ⟨t,⟨s,h⟩,ht⟩
  constructor
  · simp only [special, Bool.and_eq_true, ← Bool.not_eq_true, onset]
    cases last : xs.getLast? with
    | none => simp
    | some c =>
      obtain ⟨p,e⟩ := List.getLast?_eq_some_iff.mp last
      rintro ⟨h,g⟩
      exact ⟨p,c,e, by simpa using h, by
        simp [e] at g
        intro hx
        have ht := (onset p).mpr hx
        rw [g] at ht
        contradiction⟩
  · rintro ⟨p,c,rfl,h,g⟩
    simp [special, ← Bool.not_eq_true, onset, g, h]

def callRun (q : Address) :=
  let mother := if q.motherAp && q.vowel == 'A' then
      if special q.left then (if q.vedic then ['a','e'] else ['e']) else ['a']
    else []
  let river := if q.nadi then
      match q.vowel with
      | 'I' => ['i']
      | 'U' => ['u']
      | _ => []
    else []
  q.addressed && su q.inf && (mother ++ river).any (fun c => q.out == q.left ++ [c])

def Call (q : Address) : Prop :=
  q.addressed ∧ q.inf = first ∧
    ((q.motherAp ∧ q.vowel = 'A' ∧
       (((¬ Special q.left ∨ q.vedic) ∧ q.out = q.left ++ ['a']) ∨
        (Special q.left ∧ q.out = q.left ++ ['e']))) ∨
     (q.nadi ∧ ((q.vowel = 'I' ∧ q.out = q.left ++ ['i']) ∨
                (q.vowel = 'U' ∧ q.out = q.left ++ ['u']))))

private def ambika : Address :=
  {left := "ambik".toList, vowel := 'A', inf := first, addressed := true,
   motherAp := true, out := "ambika".toList}

-- coverage: 7.3.107 | exactCall | Shorten maternal ā and nadī ī or ū in singular address, retaining e after unclustered ḍ, l or k with Vedic variation.
-- reading: 7.3.107 | exactCall | Kāśikā with Nyāsa on the ḍ, l, k veto, Vedic option and 7.3.106 fallback. The separate tal and mātac extensions are excluded | Final āp mother term or nadī status at the right edge, address, effective su, preceding segments and register | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.107.htm
theorem exactCall : RuleExact "7.3.107" callRun Call := by
  refine ⟨?_, ⟨{ambika with vedic := true}, by decide⟩, ⟨ambika, by decide⟩⟩
  intro q
  by_cases a : q.vowel = 'A'
  · cases h : q.motherAp <;> cases s : special q.left <;> cases v : q.vedic <;>
      simp [callRun, Call, a, h, s, v, su_iff, ← special_iff, and_assoc]
  by_cases i : q.vowel = 'I'
  · cases n : q.nadi <;> simp [callRun, Call, a, i, n, su_iff, and_assoc]
  by_cases u : q.vowel = 'U' <;> cases n : q.nadi <;>
    simp [callRun, Call, a, i, u, n, su_iff, and_assoc]

example :
    callRun {ambika with left := "akk".toList, out := "akka".toList} ∧
    callRun {ambika with left := "all".toList, out := "alla".toList} ∧
    callRun {ambika with out := "ambike".toList} ∧
    callRun {left := "nad".toList, vowel := 'I', inf := first, addressed := true,
             nadi := true, out := "nadi".toList} := by decide

end Panini.Certified.VerbAlternation
