import Panini.RuleExact
import Panini.Batch.B126
import Panini.Batch.B015
import Panini.Batch.B149

/-!
# Substitutions, augment and length at a junction

The text and numbers are those in tools/sutras.tsv. Readings follow
the [Kāśikā](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/)
unless a more specific reference is given. On Sanskrit Documents the
heading inside a commentary can differ by one from the URL. Entries
are aligned by sūtra text.

Each operation observes one analysed junction. Lexical keys are citation
forms in IAST, distinguishing grammatical items even when the later spoken
forms coincide. A member stands immediately after the focused constituent
of the compound. An affix is directly attached to the focus. The formation
of the compound, its semantics and the availability of its affixes are
prior analyses. Outputs cover the entire affected constituent or, for
segment operations, precisely the indicated segment. Unchanged material
is outside the edit. Sandhi, including yaṇ before añc, and later accent
rules are separate. A failed query gives no instruction from the rule.

Positive prescriptions give the local contribution, before subsequent
exceptions except as stated. Explicit alternatives include preservation
when licensed. A listed supplement belongs to the reading only where
specified.
-/

namespace Panini.Certified.FirstMembers

inductive Kind where | tatpurusa | bahuvrihi | other
  deriving DecidableEq

inductive Site where
  | member (kind : Kind)
  | affix (key : String)
  | outside
  deriving DecidableEq

def inside : Site → Bool
  | .member _ => true
  | _ => false

def Inside (s : Site) : Prop := ∃ k, s = .member k

private theorem inside_iff (s : Site) : inside s = true ↔ Inside s := by
  cases s <;> simp [inside,Inside]

/-- A suffix on the *compound* is recorded separately from the affix
of the second member, and both are separate from direct attachment.
A śākhā is the Vedic tradition studied under the common vow in 86. -/
structure Frame where
  left : String
  site : Site := .member .tatpurusa
  right : String := ""
  outer : String := ""
  suffix : String := ""
  intrinsicallyZero : Bool := false
  vedic : Bool := false
  commonStudy : Bool := false
  lostA : Bool := false
  slight : Bool := false
  species : Bool := false
  onset : Option Batch.B126.Phone := none

structure Query where
  f : Frame
  out : String

def form (key : String) (test : Frame → Bool) (sub : String) (opt : Bool) (q : Query) :=
  let results := if opt then [sub,q.f.left] else [sub]
  q.f.left == key && test q.f && results.contains q.out

def Takes (q : Query) (key sub : String) := q.f.left = key ∧ q.out = sub

def Allows (q : Query) (key sub : String) :=
  q.f.left = key ∧ (q.out = sub ∨ q.out = key)

private theorem form_iff (key : String) (test : Frame → Bool) (sub : String) (q : Query) :
    form key test sub false q = true ↔ Takes q key sub ∧ test q.f := by
  simp [form,Takes,and_assoc,and_left_comm,and_comm]

private theorem option_iff (key : String) (test : Frame → Bool) (sub : String) (q : Query) :
    form key test sub true q = true ↔ Allows q key sub ∧ test q.f := by
  by_cases h : q.f.left = key <;> simp [form,Allows,h,and_assoc,and_left_comm,and_comm]

def before (xs : List String) (f : Frame) :=
  inside f.site && xs.contains f.right

private def join (l r o : String) : Query := ⟨{left := l,right := r},o⟩

/-! ## Samāna and the demonstratives
In 84 the three prohibited members are separate words. The additional
yogavibhāga producing forms such as sapakṣa is a different analysis.
In 87–88 we take yat in the two derivations cited by the Kāśikā, e.g.
samāna + udara under the yat of 4.4.108. -/

def hymn (f : Frame) :=
  f.vedic && inside f.site && !["mūrdhan","prabhṛti","udarka"].contains f.right

private def sama (r : String) : Query :=
  ⟨{left := "samāna",right := r,vedic := true},"sa"⟩

def Hymn (q : Query) :=
  Takes q "samāna" "sa" ∧ q.f.vedic = true ∧ Inside q.f.site ∧
  q.f.right ≠ "mūrdhan" ∧ q.f.right ≠ "prabhṛti" ∧ q.f.right ≠ "udarka"

-- coverage: 6.3.84 | exactHymn | Use sa for Vedic samāna except before mūrdhan, prabhṛti and udarka.
-- reading: 6.3.84 | exactHymn | Kāśikā's continuous Vedic rule, separate from the additional split reading. | Adjacent members, lexical keys and register. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactHymn : RuleExact "6.3.84" (form "samāna" hymn "sa" false) Hymn := by
  constructor
  · intro q
    simp [form_iff,Hymn,hymn,inside_iff,and_assoc]
  · exact ⟨sama "garbha",by decide⟩
  · exact ⟨sama "prabhṛti",by decide⟩


def twelve := before ["jyotis","janapada","rātri","nābhi","nāman","gotra",
    "rūpa","sthāna","varṇa","vayas","vacana","bandhu"]

def Twelve (q : Query) :=
  Takes q "samāna" "sa" ∧ Inside q.f.site ∧
  (q.f.right = "jyotis" ∨ q.f.right = "janapada" ∨ q.f.right = "rātri" ∨
   q.f.right = "nābhi" ∨ q.f.right = "nāman" ∨ q.f.right = "gotra" ∨
   q.f.right = "rūpa" ∨ q.f.right = "sthāna" ∨ q.f.right = "varṇa" ∨
   q.f.right = "vayas" ∨ q.f.right = "vacana" ∨ q.f.right = "bandhu")

-- coverage: 6.3.85 | exactTwelve | Replace samāna by sa before the twelve specified members in either register.
-- reading: 6.3.85 | exactTwelve | Kāśikā lists the twelve lexical heads and ends the preceding Vedic restriction. | First and second lexical members and compound analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactTwelve : RuleExact "6.3.85" (form "samāna" twelve "sa" false) Twelve := by
  constructor
  · intro q
    simp [form_iff,Twelve,twelve,before,inside_iff,and_assoc]
  · exact ⟨join "samāna" "gotra" "sa",by decide⟩
  · exact ⟨join "samāna" "udara" "sa",by decide⟩


def students (f : Frame) := before ["brahmacārin"] f && f.commonStudy

def Students (q : Query) :=
  Takes q "samāna" "sa" ∧ Inside q.f.site ∧
  q.f.right = "brahmacārin" ∧ q.f.commonStudy = true

-- coverage: 6.3.86 | exactStudents | Replace samāna by sa before brahmacārin in the shared caraṇa reading.
-- reading: 6.3.86 | exactStudents | Kāśikā relates sameness to the study vow and Vedic tradition. | Lexical pair and analysis of what the students have in common. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactStudents : RuleExact "6.3.86" (form "samāna" students "sa" false) Students := by
  constructor
  · intro q
    simp [form_iff,Students,students,before,inside_iff,and_assoc]
  · exact ⟨⟨{left := "samāna",right := "brahmacārin",commonStudy := true},"sa"⟩,by decide⟩
  · exact ⟨join "samāna" "brahmacārin" "sa",by decide⟩


def inYat (key : String) (f : Frame) := f.outer == "yat" && before [key] f

private def derivative (r s : String) : Query :=
  ⟨{left := "samāna",right := r,outer := "yat"},s⟩

def School (q : Query) :=
  Takes q "samāna" "sa" ∧ q.f.outer = "yat" ∧
  Inside q.f.site ∧ q.f.right = "tīrtha"

-- coverage: 6.3.87 | exactSchool | Replace samāna by sa before tīrtha in the yat derivative.
-- reading: 6.3.87 | exactSchool | Kāśikā takes the suffix to be yat as at 4.4.107. | Members of the base compound and the outer suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactSchool : RuleExact "6.3.87" (form "samāna" (inYat "tīrtha") "sa" false) School := by
  constructor
  · intro q
    simp [form_iff,School,inYat,before,inside_iff,and_assoc]
  · exact ⟨derivative "tīrtha" "sa",by decide⟩
  · exact ⟨join "samāna" "tīrtha" "sa",by decide⟩


def Womb (q : Query) :=
  Allows q "samāna" "sa" ∧ q.f.outer = "yat" ∧
  Inside q.f.site ∧ q.f.right = "udara"

-- coverage: 6.3.88 | exactWomb | Allow sa or retained samāna before udara in the yat derivative.
-- reading: 6.3.88 | exactWomb | Kāśikā carries yat from 87 to the formation of 4.4.108, allowing both alternatives before sandhi. | Members of the base compound, outer suffix and first-member proposal. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactWomb : RuleExact "6.3.88" (form "samāna" (inYat "udara") "sa" true) Womb := by
  constructor
  · intro q
    simp [option_iff,Womb,inYat,before,inside_iff,and_assoc]
  · exact ⟨derivative "udara" "samāna",by decide⟩
  · exact ⟨join "samāna" "udara" "sa",by decide⟩


def likeness := before ["dṛk","dṛśa","dṛkṣa"]

def Likeness (f : Frame) :=
  Inside f.site ∧ (f.right = "dṛk" ∨ f.right = "dṛśa" ∨ f.right = "dṛkṣa")

private theorem likeness_iff (f : Frame) : likeness f = true ↔ Likeness f := by
  simp [likeness,Likeness,before,inside_iff]

def LikenessChange (q : Query) :=
  Takes q "samāna" "sa" ∧ Likeness q.f

-- coverage: 6.3.89 | exactLikenessChange | Substitute sa for samāna before dṛk and dṛśa and the supplementary dṛkṣa.
-- reading: 6.3.89 | exactLikenessChange | Kāśikā and Nyāsa take vatu as prospective for the next rules, with no vatup on samāna. | Citation keys of the derived second member and first word, junction type. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.89.htm
theorem exactLikenessChange : RuleExact "6.3.89" (form "samāna" likeness "sa" false) LikenessChange := by
  constructor
  · intro q
    simp [form_iff,LikenessChange,likeness_iff,and_assoc]
  · exact ⟨join "samāna" "dṛkṣa" "sa",by decide⟩
  · exact ⟨⟨{left := "samāna",site := .affix "vatup"},"sa"⟩,by decide⟩

def extent (f : Frame) := likeness f || f.site == .affix "vatup"
def Extent (f : Frame) := Likeness f ∨ f.site = .affix "vatup"

private theorem extent_iff (f : Frame) : extent f = true ↔ Extent f := by
  simp [extent,Extent,likeness_iff]

def interrogatives (q : Query) := extent q.f &&
  [("idam","ī"),("kim","kī")].contains (q.f.left,q.out)

def Interrogatives (q : Query) :=
  Extent q.f ∧ (Takes q "idam" "ī" ∨ Takes q "kim" "kī")

-- coverage: 6.3.90 | exactPairs | Substitute ī for idam and kī for kim before the likeness members and vatup.
-- reading: 6.3.90 | exactPairs | Kāśikā and Nyāsa use the corresponding whole substitutes, including the dṛkṣa supplement. Later loss of ī before iya is separate. | Lexical base and actual derived head or direct suffix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.90.htm
theorem exactPairs : RuleExact "6.3.90" interrogatives Interrogatives := by
  refine ⟨?_,⟨join "kim" "dṛk" "kī",by decide⟩,⟨join "idam" "dṛk" "kī",by decide⟩⟩
  intro q
  simp [interrogatives,Interrogatives,Takes,extent_iff]

open Batch.B126 (Phone)

structure Pronoun where
  f : Frame
  sarvanaman : Bool
  sounds : List Phone
  out : List Phone

def pronounA (q : Pronoun) :=
  q.sarvanaman && !["idam","kim"].contains q.f.left && extent q.f &&
  !q.sounds.isEmpty && q.out == (Phone.aa :: q.sounds.reverse.tail).reverse

def PronounA (q : Pronoun) :=
  q.sarvanaman = true ∧ q.f.left ≠ "idam" ∧ q.f.left ≠ "kim" ∧ Extent q.f ∧
  ∃ xs x, q.sounds = xs ++ [x] ∧ q.out = xs ++ [.aa]

private def tad : Pronoun :=
  ⟨{left := "tad",site := .affix "vatup"},true,[.p .t,.p .a,.p .d],[.p .t,.p .a,.aa]⟩

-- coverage: 6.3.91 | exactPronounA | Give remaining pronominals final ā before the three likeness members or vatup.
-- reading: 6.3.91 | exactPronounA | Kāśikā with Nyāsa and Laghu on replacement of the last sound. The two special bases of 90 take priority. Adjacent vowels have yet to coalesce. | Pronominal designation, lexical key, junction, full pre-edit phoneme span and proposed result. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.91.htm
theorem exactPronounA : RuleExact "6.3.91" pronounA PronounA := by
  refine ⟨?_,⟨tad,by decide⟩,⟨{tad with sarvanaman := false},by decide⟩⟩
  intro q
  have h : (¬q.sounds = [] ∧ q.out = (Phone.aa :: q.sounds.reverse.tail).reverse) ↔
      ∃ xs x, q.sounds = xs ++ [x] ∧ q.out = xs ++ [.aa] := by
    constructor
    · rintro ⟨hn,e⟩
      cases k : q.sounds.reverse with
      | nil => simp [hn] at k
      | cons x xs =>
        exact ⟨xs.reverse,x,by simpa using congrArg List.reverse k,by simp [e,k]⟩
    · rintro ⟨xs,x,e,v⟩
      simp [e,v]
  unfold PronounA
  rw [← h]
  simp [pronounA,extent_iff,and_assoc]

/-! ## Añc
We follow the pinned apratyaye, explained by Bālamanoramā on 92 as
a suffix silent by its nature (kvin, kvip and the like). An accidental
deletion does not suffice. The Kāśikā's variant vapratyaye gives the
familiar kvin examples. The distinction here is between
lexical añc and the current availability of its a, tested only in 94.

https://www.sanskritam.world/vyakaranam/sutraani/6/3/92
-/

def direction (f : Frame) := before ["añc"] f && f.intrinsicallyZero
def Direction (f : Frame) :=
  Inside f.site ∧ f.right = "añc" ∧ f.intrinsicallyZero = true

private theorem direction_iff (f : Frame) : direction f = true ↔ Direction f := by
  simp [direction,before,Direction,inside_iff,and_assoc]

private def anc (key : String) (loss : Bool := false) : Frame :=
  {left := key,right := "añc",suffix := "kvin",intrinsicallyZero := true,lostA := loss}

def Sami (q : Query) :=
  Takes q "sam" "sami" ∧ Direction q.f

-- coverage: 6.3.93 | exactSami | Replace sam by sami before añc with an intrinsically silent suffix.
-- reading: 6.3.93 | exactSami | Bālamanoramā carries apratyaye. The change also feeds lengthening with a absent. | First member, añc and the inherent realization of its suffix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.93.htm
theorem exactSami : RuleExact "6.3.93" (form "sam" direction "sami" false) Sami := by
  constructor
  · intro q
    simp [form_iff,Sami,direction_iff,and_assoc]
  · exact ⟨⟨anc "sam" true,"sami"⟩,by decide⟩
  · exact ⟨⟨{left := "sam",right := "añc",suffix := "lyuṭ"},"sami"⟩,by decide⟩

def withA (f : Frame) := direction f && !f.lostA

def Tiri (q : Query) :=
  Takes q "tiras" "tiri" ∧ Direction q.f ∧ q.f.lostA = false

-- coverage: 6.3.94 | exactTiri | Replace tiras by tiri before silent-suffix añc only while its a survives.
-- reading: 6.3.94 | exactTiri | Kāśikā distinguishes tiryaṅ from tiraścā through a-lopa. The zero suffix is read as in 93. | Lexical pair, suffix realization class and a-lopa history. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactTiri : RuleExact "6.3.94" (form "tiras" withA "tiri" false) Tiri := by
  constructor
  · intro q
    simp [form_iff,Tiri,withA,direction_iff,and_assoc]
  · exact ⟨⟨anc "tiras","tiri"⟩,by decide⟩
  · exact ⟨⟨anc "tiras" true,"tiri"⟩,by decide⟩


def Sadhri (q : Query) :=
  Takes q "saha" "sadhrí" ∧ Direction q.f

-- coverage: 6.3.95 | exactSadhri | Replace saha by sadhrí before silent-suffix añc whether its a survives or not.
-- reading: 6.3.95 | exactSadhri | Bālamanoramā on apratyaye, with the local final accent of the substitute noted in Kāśikā on 92. The special alope in 94 ceases. | Analysed compound, lexical members and inherent suffix realization. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.95.htm
theorem exactSadhri : RuleExact "6.3.95" (form "saha" direction "sadhrí" false) Sadhri := by
  constructor
  · intro q
    simp [form_iff,Sadhri,direction_iff,and_assoc]
  · exact ⟨⟨anc "saha" true,"sadhrí"⟩,by decide⟩
  · exact ⟨⟨anc "saha","sami"⟩,by decide⟩


def sadh (f : Frame) := f.vedic && before ["māda","stha"] f

def VedicSaha (q : Query) :=
  Takes q "saha" "sadha" ∧ q.f.vedic = true ∧ Inside q.f.site ∧
  (q.f.right = "māda" ∨ q.f.right = "stha")

-- coverage: 6.3.96 | exactVedicSaha | Substitute sadha for Vedic saha before māda and stha.
-- reading: 6.3.96 | exactVedicSaha | Kāśikā restricts this shorter substitute to these two heads in chandas. | Lexical pair, register and compound status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactVedicSaha : RuleExact "6.3.96" (form "saha" sadh "sadha" false) VedicSaha := by
  constructor
  · intro q
    simp [form_iff,VedicSaha,sadh,before,inside_iff,and_assoc]
  · exact ⟨⟨{left := "saha",right := "stha",vedic := true},"sadha"⟩,by decide⟩
  · exact ⟨join "saha" "stha" "sadha",by decide⟩

/-! ## Ap and anya

The edit in 97 and 98 is on the *right*, initially ap. We use the
second qualification in the Kāśikā, excluding a-class final prefixes,
and also distinguish the named sacrificial site samāpa. The same sam
otherwise gives samīpa. We recognize the prādi lexemes even without
a governing verb. The base is given before general vowel sandhi.
-/

structure Water where
  f : Frame
  locality : Bool := false
  namedSacrificialSite : Bool := false
  out : String

def ap (q : Water) (test : Bool) (v : String) :=
  before ["ap"] q.f && test && q.out == v ++ "p"

def Ap (q : Water) :=
  Inside q.f.site ∧ q.f.right = "ap"

def waterKeys :=
  ["dvi","antar"] ++ Batch.B015.pradi.filter
    (fun s => ![some 'a',some 'ā'].contains s.toList.getLast?)

def waterI (q : Water) := ap q
  (waterKeys.contains q.f.left &&
   !(q.f.left == "sam" && q.namedSacrificialSite) &&
   !(q.f.left == "anu" && q.locality)) "ī"

def WaterI (q : Water) :=
  Ap q ∧ q.f.left ∈ ["dvi","antar","sam","anu","nis","nir","dus","dur","vi",
    "ni","adhi","api","ati","su","ud","abhi","prati","pari"] ∧
  (q.f.left = "sam" → q.namedSacrificialSite = false) ∧
  (q.f.left = "anu" → q.locality = false) ∧ q.out = "īp"

private def water (l s : String) : Water := {f := {left := l,right := "ap"},out := s}

-- coverage: 6.3.97 | exactWaterI | Change initial a of ap to ī after dvi, antar or a non-a-class-final prādi except in samāpa and the locality case of 98.
-- reading: 6.3.97 | exactWaterI | Kāśikā and Nyāsa, using the anavarṇa qualification plus the named ritual exception. Prādi is lexical here. | Adjacent lexical keys, locality sense, named sacrificial site and proposed second member. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.97.htm
theorem exactWaterI : RuleExact "6.3.97" waterI WaterI := by
  refine ⟨?_,⟨water "sam" "īp",by decide⟩,
    ⟨{water "sam" "īp" with namedSacrificialSite := true},by decide⟩⟩
  intro q
  have h : waterKeys = ["dvi","antar","sam","anu","nis","nir","dus","dur","vi",
      "ni","adhi","api","ati","su","ud","abhi","prati","pari"] := by decide
  have k (w : String) (b : Bool) : (q.f.left = w → b = false) ↔
      (q.f.left ≠ w ∨ b = false) := by
    by_cases e : q.f.left = w <;> simp [e]
  simp [waterI,WaterI,Ap,ap,before,inside_iff,h,and_assoc,k] <;> rfl

def waterU (q : Water) := ap q (q.f.left == "anu" && q.locality) "ū"

def WaterU (q : Water) :=
  Ap q ∧ q.f.left = "anu" ∧ q.locality = true ∧ q.out = "ūp"

-- coverage: 6.3.98 | exactWaterU | Change ap to ūp after anu when a region is denoted.
-- reading: 6.3.98 | exactWaterU | Kāśikā prescribes long ū even in the divided form and distinguishes anvīpa. | Adjacent lexical keys, locality sense and proposed second member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactWaterU : RuleExact "6.3.98" waterU WaterU := by
  refine ⟨?_,⟨{water "anu" "ūp" with locality := true},by decide⟩,
    ⟨water "anu" "ūp",by decide⟩⟩
  intro q
  simp [waterU,WaterU,Ap,ap,before,inside_iff,and_assoc] <;> rfl

theorem waterContrast :
    waterI (water "pra" "īp") = false ∧ waterI (water "anu" "īp") = true ∧
    waterI {water "anu" "īp" with locality := true} = false ∧
    waterU {water "anu" "ūp" with locality := true} = true := by decide

open Batch.B149 (Role)

structure Anya where
  f : Frame
  relation : Role
  out : String

def permitted (q : Anya) :=
  ![Role.instrumental,.genitive].contains q.relation

def Permitted (q : Anya) :=
  q.relation = .dative ∨ q.relation = .other

private theorem permitted_iff (q : Anya) : permitted q = true ↔ Permitted q := by
  cases h : q.relation <;> simp [permitted,Permitted,h]

def insertD (q : Anya) (test opt : Bool) :=
  q.f.left == "anya" && test &&
  (q.out == q.f.left ++ "d" || (opt && q.out == q.f.left))

def augment (q : Anya) := insertD q
  (q.f.site == .affix "cha" || before ["kāraka"] q.f ||
   (permitted q && before Batch.B149.ordinaryDuk q.f)) false

def Augment (q : Anya) :=
  q.f.left = "anya" ∧
  (q.f.site = .affix "cha" ∨ (Inside q.f.site ∧ q.f.right = "kāraka") ∨
   (Permitted q ∧ Inside q.f.site ∧
     (q.f.right = "āśis" ∨ q.f.right = "āśā" ∨ q.f.right = "āsthā" ∨
      q.f.right = "āsthita" ∨ q.f.right = "utsuka" ∨ q.f.right = "ūti" ∨
      q.f.right = "rāga"))) ∧ q.out = "anyad"

private def anya (r : String) (c : Role) : Anya :=
  ⟨{left := "anya",right := r},c,"anyad"⟩

-- coverage: 6.3.99 | exactAugment | Append d to anya before seven heads outside genitive and instrumental, with unrestricted kāraka and cha.
-- reading: 6.3.99 | exactAugment | Kāśikā incorporates the verse distinguishing two exceptions to the case barrier. The affix cha is distinct from a second member. | Role of anya in the analysis, immediate suffix or compound member and proposed augmented stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactAugment : RuleExact "6.3.99" augment Augment := by
  refine ⟨?_,⟨anya "kāraka" .genitive,by decide⟩,
    ⟨anya "āsthita" .instrumental,by decide⟩⟩
  intro q
  by_cases e : q.f.left = "anya" <;>
    simp [augment,insertD,Augment,e,before,inside_iff,permitted_iff,
      Batch.B149.ordinaryDuk,and_assoc,or_assoc] <;> rfl

def purpose (q : Anya) := insertD q
  (permitted q && before ["artha"] q.f) true

def Purpose (q : Anya) :=
  q.f.left = "anya" ∧ Permitted q ∧ Inside q.f.site ∧ q.f.right = "artha" ∧
  (q.out = "anyad" ∨ q.out = "anya")

-- coverage: 6.3.100 | exactPurpose | Allow anyad and anya before artha outside genitive and instrumental.
-- reading: 6.3.100 | exactPurpose | Pinned anuvṛtti of both case exclusions and the dative construction illustrated by Nyāsa. The proposal precedes vowel sandhi. | Role of anya, actual compound members and proposed first stem. | https://vedicreader.com/v/s/6.3.100
theorem exactPurpose : RuleExact "6.3.100" purpose Purpose := by
  refine ⟨?_,⟨anya "artha" .dative,by decide⟩,
    ⟨anya "artha" .genitive,by decide⟩⟩
  intro q
  by_cases e : q.f.left = "anya" <;>
    simp [purpose,insertD,Purpose,e,before,inside_iff,permitted_iff,and_assoc] <;> rfl

/-! ## Ku

Here kat is the cited substitution before voicing, including before a
vowel. The first rule makes its general proposal before the special
cases. In 102 we follow Bālamanoramā's explicit continuation of the
tatpuruṣa restriction. In 103 we follow the lexical species reading.
For 104 the head is identified at this step, e.g. akṣa also covers the
akṣi derivative with ṣac as in the Nyāsa. The key pathin denotes the
road member, including its compound form patha. -/

def Vowel (x : Phone) :=
  x.radical ∈ [Sound.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au]

private theorem vowel_iff (x : Phone) : x.vowel = true ↔ Vowel x := by
  have h : decode .a 4 = [.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au] := by decide
  simp [Phone.vowel,Vowel,h]

def ordinaryKat (f : Frame) :=
  f.site == .member .tatpurusa && (f.onset.any Phone.vowel || f.right == "tri")

private theorem onset_iff (x : Option Phone) :
    x.any Phone.vowel = true ↔ ∃ v, x = some v ∧ Vowel v := by
  cases x <;> simp [vowel_iff]

private def camel : Frame := {left := "ku",right := "uṣṭra",onset := some (.p .u)}

def OrdinaryKat (q : Query) :=
  Takes q "ku" "kat" ∧ q.f.site = .member .tatpurusa ∧
  ((∃ v, q.f.onset = some v ∧ Vowel v) ∨ q.f.right = "tri")

-- coverage: 6.3.101 | exactOrdinaryKat | Substitute kat for ku before a vowel-initial tatpuruṣa member and before tri by supplement.
-- reading: 6.3.101 | exactOrdinaryKat | Kāśikā includes the tri addition. This is the ordinary proposal before narrower rules. | Compound type, second member and actual initial sound. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactOrdinaryKat : RuleExact "6.3.101" (form "ku" ordinaryKat "kat" false) OrdinaryKat := by
  constructor
  · intro q
    simp [form_iff,OrdinaryKat,ordinaryKat,onset_iff,and_assoc]
  · exact ⟨⟨camel,"kat"⟩,by decide⟩
  · exact ⟨⟨{camel with site := .member .bahuvrihi},"kat"⟩,by decide⟩


def ride (f : Frame) :=
  f.site == .member .tatpurusa && ["ratha","vada"].contains f.right

def Ride (q : Query) :=
  Takes q "ku" "kat" ∧ q.f.site = .member .tatpurusa ∧
  (q.f.right = "ratha" ∨ q.f.right = "vada")

-- coverage: 6.3.102 | exactRide | Extend kat for ku to ratha and vada in tatpuruṣas independently of vowel onset.
-- reading: 6.3.102 | exactRide | Bālamanoramā explicitly carries tatpuruṣe for these two heads. | Lexical keys, compound classification and proposed first member. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.102.htm
theorem exactRide : RuleExact "6.3.102" (form "ku" ride "kat" false) Ride := by
  constructor
  · intro q
    simp [form_iff,Ride,ride,and_assoc]
  · exact ⟨join "ku" "ratha" "kat",by decide⟩
  · exact ⟨⟨{left := "ku",right := "vada",site := .member .bahuvrihi},"kat"⟩,by decide⟩


def grass (f : Frame) := before ["tṛṇa"] f && f.species

def Grass (q : Query) :=
  Takes q "ku" "kat" ∧ Inside q.f.site ∧
  q.f.right = "tṛṇa" ∧ q.f.species = true

-- coverage: 6.3.103 | exactGrass | Replace ku by kat before tṛṇa denoting a particular species.
-- reading: 6.3.103 | exactGrass | Kāśikā takes the head and jāti as the operative qualifications, excluding mere disparagement of grass. | Immediate members, compound status and species denotation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactGrass : RuleExact "6.3.103" (form "ku" grass "kat" false) Grass := by
  constructor
  · intro q
    simp [form_iff,Grass,grass,before,inside_iff,and_assoc]
  · exact ⟨⟨{left := "ku",right := "tṛṇa",species := true},"kat"⟩,by decide⟩
  · exact ⟨join "ku" "tṛṇa" "kat",by decide⟩


def twoHeads := before ["pathin","akṣa"]

def TwoHeads (q : Query) :=
  Takes q "ku" "kā" ∧ Inside q.f.site ∧
  (q.f.right = "pathin" ∨ q.f.right = "akṣa")

-- coverage: 6.3.104 | exactTwoHeads | Give ku the kā substitute before pathin or akṣa.
-- reading: 6.3.104 | exactTwoHeads | Nyāsa includes an akṣa reading in bahuvrīhi. This prescription precedes the Vedic road option. | Compound membership and grammatical keys of the two members, with akṣa identified after any ṣac formation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.104.htm
theorem exactTwoHeads : RuleExact "6.3.104" (form "ku" twoHeads "kā" false) TwoHeads := by
  constructor
  · intro q
    simp [form_iff,TwoHeads,twoHeads,before,inside_iff,and_assoc]
  · exact ⟨⟨{left := "ku",right := "akṣa",site := .member .bahuvrihi},"kā"⟩,by decide⟩
  · exact ⟨join "ku" "akṣa" "kat",by decide⟩


def slight (f : Frame) := f.slight && inside f.site

private def person : Frame := {left := "ku",right := "puruṣa",slight := true}

def Slight (q : Query) :=
  Takes q "ku" "kā" ∧ q.f.slight = true ∧ Inside q.f.site

-- coverage: 6.3.105 | exactSlight | Substitute kā when ku denotes slight degree, including before a vowel.
-- reading: 6.3.105 | exactSlight | Kāśikā's īṣad sense takes precedence over the general kat proposal and over the option in 106. | Meaning of ku, compound junction and proposed first member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactSlight : RuleExact "6.3.105" (form "ku" slight "kā" false) Slight := by
  constructor
  · intro q
    simp [form_iff,Slight,slight,inside_iff,and_assoc]
  · exact ⟨⟨person,"kā"⟩,by decide⟩
  · exact ⟨⟨person,"ku"⟩,by decide⟩


def man (f : Frame) := before ["puruṣa"] f && !f.slight

def Man (q : Query) :=
  Allows q "ku" "kā" ∧ Inside q.f.site ∧
  q.f.right = "puruṣa" ∧ q.f.slight = false

-- coverage: 6.3.106 | exactMan | Allow kā or retention of ku before puruṣa outside the slight-degree sense.
-- reading: 6.3.106 | exactMan | Kāśikā's aprāptavibhāṣā leaves obligatory kā in the domain of 105. | Meaning of ku, lexical head puruṣa and compound status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactMan : RuleExact "6.3.106" (form "ku" man "kā" true) Man := by
  constructor
  · intro q
    simp [option_iff,Man,man,before,inside_iff,and_assoc]
  · exact ⟨join "ku" "puruṣa" "ku",by decide⟩
  · exact ⟨⟨person,"ku"⟩,by decide⟩


/-- The two optional substitutes plus the result of declining them.
For the Vedic road the Kāśikā gives retention explicitly. -/
def twoOptions (q : Query) (test : Bool) (fallback : String) :=
  q.f.left == "ku" && test && ["kava","kā",fallback].contains q.out

def road (q : Query) := twoOptions q (q.f.vedic && before ["pathin"] q.f) "ku"

def Road (q : Query) :=
  q.f.left = "ku" ∧ q.f.vedic = true ∧ Inside q.f.site ∧ q.f.right = "pathin" ∧
  (q.out = "kava" ∨ q.out = "kā" ∨ q.out = "ku")

private def path : Frame := {left := "ku",right := "pathin",vedic := true}

-- coverage: 6.3.108 | exactRoad | Allow kava, kā and retained ku before the Vedic road member.
-- reading: 6.3.108 | exactRoad | Kāśikā's three path forms with the two optional substitutes from 107. This is the Vedic exception to 104. | Road lexeme normalized to pathin, register, junction and first-member proposal. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactRoad : RuleExact "6.3.108" road Road := by
  refine ⟨?_,⟨⟨path,"kava"⟩,by decide⟩,⟨⟨{path with vedic := false},"kava"⟩,by decide⟩⟩
  intro q
  simp [road,Road,twoOptions,before,inside_iff,and_assoc]

theorem optionalContrasts :
    form "ku" ordinaryKat "kat" false (join "ku" "tri" "kat") = true ∧
    form "ku" man "kā" true (join "ku" "puruṣa" "kā") = true ∧
    form "ku" man "kā" true ⟨person,"ku"⟩ = false ∧
    road ⟨path,"kā"⟩ = true ∧ road ⟨path,"ku"⟩ = true ∧ road ⟨path,"kat"⟩ = false := by decide

/-! ## Ahna and junctions after consonant loss -/

structure Day where
  f : Frame
  numeral : Bool
  out : String

def day (q : Day) :=
  before ["ahna"] q.f && q.f.outer == "ṅi" &&
  (q.numeral || ["vi","sāya"].contains q.f.left) &&
  ["ahan",q.f.right].contains q.out

def DaySpec (q : Day) :=
  Inside q.f.site ∧ q.f.right = "ahna" ∧ q.f.outer = "ṅi" ∧
  (q.numeral = true ∨ q.f.left = "vi" ∨ q.f.left = "sāya") ∧
  (q.out = "ahan" ∨ q.out = "ahna")

private def days : Day :=
  ⟨{left := "dvi",right := "ahna",outer := "ṅi"},true,"ahan"⟩

-- coverage: 6.3.110 | exactDay | Offer ahan or retained ahna before ṅi after any numeral, vi or sāya.
-- reading: 6.3.110 | exactDay | Kāśikā, with sāya the first member as used in sāyāhna. Later optional a-lopa of ahan is separate. | Numeral designation, adjacent members already including ahna, outer inflection and proposed day stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactDay : RuleExact "6.3.110" day DaySpec := by
  refine ⟨?_,⟨days,by decide⟩,⟨{days with f := {days.f with outer := "su"}},by decide⟩⟩
  intro q
  by_cases h : q.f.right = "ahna" <;>
    simp [day,DaySpec,before,inside_iff,h,and_assoc,or_assoc]

/-- The immediately preceding phone and a deletion event. The field
survivor identifies the following segment that *conditioned* deletion.
An it marker disappearing without this conditioning has no survivor.
This is the bahuvrīhi interpretation in Nyāsa, avoiding false application
to the r of anīyar. Only the preceding vowel is the output of this step. -/
structure Loss where
  root : String := ""
  prev : Phone
  lost : Sound
  survivor : Option Sound
  out : Phone

def followsLoss (q : Loss) :=
  [Sound.«ḍh»,.r].contains q.lost && q.survivor == some q.lost

def FollowsLoss (q : Loss) :=
  (q.lost = .«ḍh» ∧ q.survivor = some .«ḍh») ∨
  (q.lost = .r ∧ q.survivor = some .r)

private theorem loss_iff (q : Loss) : followsLoss q = true ↔ FollowsLoss q := by
  by_cases a : q.lost = .«ḍh» <;> by_cases b : q.lost = .r <;>
    simp [followsLoss,FollowsLoss,a,b]

def lengthAn (q : Loss) :=
  followsLoss q && [(Sound.a,Phone.aa),(.i,.ii),(.u,.uu)].contains (q.prev.radical,q.out)

def LongAn (q : Loss) :=
  FollowsLoss q ∧
  (((q.prev = .p .a ∨ q.prev = .aa) ∧ q.out = .aa) ∨
   ((q.prev = .p .i ∨ q.prev = .ii) ∧ q.out = .ii) ∨
   ((q.prev = .p .u ∨ q.prev = .uu) ∧ q.out = .uu))

private def lick : Loss :=
  {root := "lih",prev := .p .i,lost := .«ḍh»,survivor := some .«ḍh»,out := .ii}

-- coverage: 6.3.111 | exactAn | Give aṇ its long counterpart before the survivor of ḍh or r loss even outside compounds.
-- reading: 6.3.111 | exactAn | Nyāsa's conditioning analysis of ḍhralope, before the specific vowel treatment of sah and vah. | Adjacent phone, actual deletion, survivor conditioning it and proposed phone. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.111.htm
theorem exactAn : RuleExact "6.3.111" lengthAn LongAn := by
  refine ⟨?_,⟨lick,by decide⟩,⟨{lick with prev := .p .«ṛ»,out := .rr},by decide⟩⟩
  intro q
  cases h : q.prev <;> simp [lengthAn,LongAn,loss_iff,h,Phone.radical]

def changeO (q : Loss) :=
  followsLoss q && ["sah","vah"].contains q.root && q.prev.radical == .a &&
    q.out == .p .o

def ChangeO (q : Loss) :=
  FollowsLoss q ∧ (q.root = "sah" ∨ q.root = "vah") ∧
  (q.prev = .p .a ∨ q.prev = .aa) ∧ q.out = .p .o

private def carry : Loss := {lick with root := "vah",prev := .aa,out := .p .o}

-- coverage: 6.3.112 | exactChangeO | Give the a-class vowel of sah and vah the o substitute in the ḍhralopa environment.
-- reading: 6.3.112 | exactChangeO | Kāśikā includes an ā already produced by vṛddhi and excludes a u-class samprasāraṇa. Vedic nipātanas follow separately. | Root owning the vowel, actual preceding vowel, conditioned consonant loss and proposed vowel. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactChangeO : RuleExact "6.3.112" changeO ChangeO := by
  refine ⟨?_,⟨carry,by decide⟩,⟨{carry with prev := .uu},by decide⟩⟩
  intro q
  cases h : q.prev <;> simp [changeO,ChangeO,loss_iff,h,Phone.radical,and_assoc]

/-- In the third cited expression the suffix analysis is tṛc and
the word is in the citation case. Kāśikā reads the final vowel as ā.
The reading with a different affix in the third example is separate. -/
inductive Ending where | ktva | trcCitation | other
  deriving DecidableEq

structure Sacred where
  root : String
  nigama : Bool
  ending : Ending
  word : String

def sacred (q : Sacred) :=
  let tails := match q.ending with
    | .ktva => ["yai","vā"]
    | .trcCitation => ["ā"]
    | .other => []
  q.nigama && q.root == "sah" && tails.any (fun s => q.word == "sāḍh" ++ s)

def SacredSpec (q : Sacred) :=
  q.nigama = true ∧ q.root = "sah" ∧
  ((q.ending = .ktva ∧ (q.word = "sāḍhyai" ∨ q.word = "sāḍhvā")) ∨
   (q.ending = .trcCitation ∧ q.word = "sāḍhā"))

-- coverage: 6.3.113 | exactSacred | License sāḍhyai and sāḍhvā from sah with ktvā and the citation sāḍhā with tṛc in nigama.
-- reading: 6.3.113 | exactSacred | Kāśikā's tṛc interpretation of the third item, with optional dhyai for ktvā and no o in any item. | Root, cited suffix analysis, Vedic textual context and proposed local form without subsequent phonetics. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactSacred : RuleExact "6.3.113" sacred SacredSpec := by
  refine ⟨?_,⟨⟨"sah",true,.ktva,"sāḍhyai"⟩,by decide⟩,
    ⟨⟨"sah",false,.ktva,"sāḍhvā"⟩,by decide⟩⟩
  intro q
  cases h : q.ending <;> simp [sacred,SacredSpec,h,and_assoc] <;> rfl

/-! ## Length in connected speech

All remaining steps carry saṃhitā from 114. The input span is split
at its very last phone, so a final consonant cannot be passed over.
The earlier phones may include earlier compound members, as for citi
before kap. The key of the grammatical item occupying the focus is
independent of the full sound span: aṣṭan, for instance, can surface
as aṣṭa. Register is nested, with an ṛc a mantra and a mantra Vedic.
The output is the entire span with its last phone in long grade.

The representation follows ordinary Sanskrit quantity with ṛ and ḷ
in one savarṇa class and ṝ its two-mora member. A vowel already long
is stable. See the savarṇa discussion at
https://www.sanskritam.world/vyakaranam/sutraani/1/1/9?tab=vyakhya
and https://www.arshavidyacenter.org/wp-content/uploads/Sanskrit/SanskritGrammar2Sandhi.pdf#page=51 .
This layer works before pluta and leaves accent untouched.
-/

inductive Register where
  | ordinary | vedicProse | otherMantra | rc
  deriving DecidableEq

inductive Nominal where
  | nominative | accusative | instrumental | dative | ablative | genitive | locative
  deriving DecidableEq

inductive Neighbor where
  | member (lexeme : String)
  | suffix (id : String)
  | ending (row : Nominal)
  | particle (id : String)
  | other
  deriving DecidableEq

inductive Origin where
  | preverb | finite | particle | other
  deriving DecidableEq

structure Focus where
  key : String
  front : List Phone := []
  last : Phone := .p .a
  following : Neighbor := .other
  connected : Bool := true
  role : Origin := .other
  register : Register := .ordinary
  name : Bool := false
  identifiesOwner : Bool := false
  derivedWith : String := ""
  replacementOf : String := ""
  initial : Option Phone := none
  yoke : Bool := false
  sage : Bool := false
  headEndsPada : Bool := false
  lostN : Bool := false
  lostA : Bool := false
  samprasaranaOf : Option Sound := none

structure Stretch where
  s : Focus
  out : List Phone

def longVowel (v : Phone) : Option Phone :=
  match v.radical with
  | .a => some .aa
  | .i => some .ii
  | .u => some .uu
  | .«ṛ» | .«ḷ» => some .rr
  | .e | .o | .ai | .au => some v
  | _ => none

def Grade (x y : Phone) :=
  ((x = .p .a ∨ x = .aa) ∧ y = .aa) ∨
  ((x = .p .i ∨ x = .ii) ∧ y = .ii) ∨
  ((x = .p .u ∨ x = .uu) ∧ y = .uu) ∨
  ((x = .p .«ṛ» ∨ x = .rr ∨ x = .p .«ḷ») ∧ y = .rr) ∨
  (x ∈ [Phone.p .e,.p .o,.p .ai,.p .au] ∧ y = x)

private theorem grade_iff (x y : Phone) :
    longVowel x = some y ↔ Grade x y := by
  cases x with
  | p radical => cases radical <;> simp [longVowel,Phone.radical,Grade,eq_comm]
  | _ => simp [longVowel,Phone.radical,Grade,eq_comm]

def lengthen (test : Focus → Bool) (q : Stretch) :=
  q.s.connected && test q.s &&
  (longVowel q.s.last).any (fun v => q.out == q.s.front ++ [v])

def Long (q : Stretch) :=
  q.s.connected = true ∧
  ∃ v, q.out = q.s.front ++ [v] ∧ Grade q.s.last v

private theorem lengthen_iff (test : Focus → Bool) (q : Stretch) :
    lengthen test q = true ↔ Long q ∧ test q.s = true := by
  unfold Long
  simp only [← grade_iff]
  cases h : longVowel q.s.last <;> simp [lengthen,h,and_assoc,and_comm,and_left_comm]

def compound : Neighbor → Bool
  | .member _ => true
  | _ => false

def Compound (s : Focus) := ∃ head, s.following = .member head

private theorem compound_iff (s : Focus) : compound s.following = true ↔ Compound s := by
  cases k : s.following <;> simp [compound,Compound,k]

def ikEnd (s : Focus) := (decode .i 2).contains s.last.radical

def Ik (s : Focus) :=
  s.last.radical ∈ [Sound.i,.u,.«ṛ»,.«ḷ»]

private theorem ik_iff (s : Focus) : ikEnd s = true ↔ Ik s := by
  have h : decode .i 2 = [.i,.u,.«ṛ»,.«ḷ»] := by decide
  simp [ikEnd,Ik,h]

private def give (s : Focus) (x : Phone := .aa) : Stretch :=
  ⟨s,s.front ++ [x]⟩

def ear (s : Focus) :=
  s.following == .member "karṇa" && s.identifiesOwner &&
  !["viṣṭa","aṣṭan","pañcan","maṇi","bhinna","chinna","chidra","sruva","svastika"].contains s.key

private def mark (w : String) : Focus :=
  {key := w,following := .member "karṇa",identifiesOwner := true}

def Ear (q : Stretch) :=
  Long q ∧ q.s.following = .member "karṇa" ∧ q.s.identifiesOwner = true ∧
  q.s.key ≠ "viṣṭa" ∧ q.s.key ≠ "aṣṭan" ∧ q.s.key ≠ "pañcan" ∧
  q.s.key ≠ "maṇi" ∧ q.s.key ≠ "bhinna" ∧ q.s.key ≠ "chinna" ∧
  q.s.key ≠ "chidra" ∧ q.s.key ≠ "sruva" ∧ q.s.key ≠ "svastika"

-- coverage: 6.3.115 | exactEar | Lengthen an owner-identifying animal mark before karṇa outside the nine exclusions.
-- reading: 6.3.115 | exactEar | Kāśikā's particular sense of lakṣaṇa, with the complete viṣṭa list. | Connectedness, phonemes through the final segment, proposed span, mark denotation and adjacent member keys. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactEar : RuleExact "6.3.115" (lengthen ear) Ear := by
  refine ⟨?_,⟨give (mark "dātra"),by decide⟩,⟨give (mark "svastika"),by decide⟩⟩
  intro q
  simp [lengthen_iff,Ear,ear,and_assoc]


def seven (s : Focus) :=
  s.derivedWith == "kvip" && Batch.B149.kvipRoots.any (fun key => s.following == .member key)

private def cover : Focus :=
  {key := "upa",front := [.p .u,.p .p],following := .member "nah",derivedWith := "kvip"}

def Seven (q : Stretch) :=
  Long q ∧ q.s.derivedWith = "kvip" ∧
  (q.s.following = .member "nah" ∨ q.s.following = .member "vṛt" ∨
   q.s.following = .member "vṛṣ" ∨ q.s.following = .member "vyadh" ∨
   q.s.following = .member "ruc" ∨ q.s.following = .member "sah" ∨
   q.s.following = .member "tan")

-- coverage: 6.3.116 | exactSeven | Lengthen the first member before kvip derivatives of seven roots.
-- reading: 6.3.116 | exactSeven | Kāśikā and Nyāsa take kvau as kvip and name nah, vṛt, vṛṣ, vyadh, ruc, sah and tan. | Connectedness, phonemes through the final segment, proposed span, root identity and suffix of the next member. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.116.htm
theorem exactSeven : RuleExact "6.3.116" (lengthen seven) Seven := by
  refine ⟨?_,⟨give cover,by decide⟩,⟨give {cover with derivedWith := "lyuṭ"},by decide⟩⟩
  intro q
  simp [lengthen_iff,Seven,seven,Batch.B149.kvipRoots,and_assoc]


/-- Citations follow the Puṣpā edition including puraga, sidhraka,
kiṃśulaka and kukkuṭa. The two lists are paired by order. -/
def geographic (s : Focus) :=
  let groups := [("vana",["koṭara","miśraka","puraga","sidhraka","sārika"]),
                 ("giri",["kiṃśulaka","śālvaka","añjana","bhañjana","lohita","kukkuṭa"])]
  s.name && groups.any (fun g => s.following == .member g.1 && g.2.contains s.key)

private def place (first second : String) : Focus :=
  {key := first,following := .member second,name := true}

def Geographic (q : Stretch) :=
  Long q ∧ q.s.name = true ∧
  ((q.s.following = .member "vana" ∧
    (q.s.key = "koṭara" ∨ q.s.key = "miśraka" ∨ q.s.key = "puraga" ∨
     q.s.key = "sidhraka" ∨ q.s.key = "sārika")) ∨
   (q.s.following = .member "giri" ∧
    (q.s.key = "kiṃśulaka" ∨ q.s.key = "śālvaka" ∨ q.s.key = "añjana" ∨
     q.s.key = "bhañjana" ∨ q.s.key = "lohita" ∨ q.s.key = "kukkuṭa")))

-- coverage: 6.3.117 | exactGeographic | Lengthen the koṭara class before vana and the kiṃśulaka class before giri in names.
-- reading: 6.3.117 | exactGeographic | Puṣpā Kāśikā's ordered groups of five and six respectively, with the spelling variants confined to that edition. | Connectedness, phonemes through the final segment, proposed span, lexical pair and name use. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactGeographic : RuleExact "6.3.117" (lengthen geographic) Geographic := by
  refine ⟨?_,⟨give (place "añjana" "giri"),by decide⟩,⟨give (place "añjana" "vana"),by decide⟩⟩
  intro q
  simp [lengthen_iff,Geographic,geographic,and_assoc]


def valac (s : Focus) :=
  s.following == .suffix "valac" && !["utsāha","bhrātṛ","pitṛ"].contains s.key

private def plough : Focus :=
  {key := "kṛṣi",front := [.p .k,.p .«ṛ»,.p .«ṣ»],last := .p .i,following := .suffix "valac"}

def Valac (q : Stretch) :=
  Long q ∧ q.s.following = .suffix "valac" ∧
  q.s.key ≠ "utsāha" ∧ q.s.key ≠ "bhrātṛ" ∧ q.s.key ≠ "pitṛ"

-- coverage: 6.3.118 | exactValac | Lengthen before the affix valac excluding utsāha, bhrātṛ and pitṛ.
-- reading: 6.3.118 | exactValac | Kāśikā's suffix reading excludes nominal vala and all three exceptions. The name condition is absent. | Connectedness, phonemes through the final segment, proposed span, base key and immediate affix identity. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactValac : RuleExact "6.3.118" (lengthen valac) Valac := by
  refine ⟨?_,⟨give plough .ii,by decide⟩,⟨give {plough with following := .member "vala"} .ii,by decide⟩⟩
  intro q
  simp [lengthen_iff,Valac,valac,and_assoc]


def namedMat (s : Focus) := s.following == .suffix "matup" && s.name

def count (s : Focus) :=
  ((s.front ++ [s.last]).filter Phone.vowel).length

def Count (s : Focus) (k : Nat) :=
  ((s.front ++ [s.last]).filter (fun p => [Sound.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au].contains
    p.radical)).length = k

private theorem count_iff (s : Focus) (k : Nat) : count s = k ↔ Count s k := by
  have h : decode .a 4 = [.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au] := by decide
  unfold count Count Phone.vowel
  rw [h]

def many (s : Focus) :=
  namedMat s && count s > 2 &&
    !["ajira","khadira","pulina","haṃsakāraṇḍava","cakravāka"].contains s.key

private def amara : Focus :=
  {key := "amara",following := .suffix "matup",name := true,
   front := [.p .a,.p .m,.p .a,.p .r]}

def Many (q : Stretch) :=
  Long q ∧ q.s.following = .suffix "matup" ∧ q.s.name = true ∧
  (∃ n, Count q.s (n + 3)) ∧ q.s.key ≠ "ajira" ∧ q.s.key ≠ "khadira" ∧
  q.s.key ≠ "pulina" ∧ q.s.key ≠ "haṃsakāraṇḍava" ∧ q.s.key ≠ "cakravāka"

-- coverage: 6.3.119 | exactMany | Lengthen bases with at least three vowels before naming matup outside ajirādi.
-- reading: 6.3.119 | exactMany | Kāśikā's five exceptions and the bahvac threshold illustrated by vrīhi. Later matup changes are separate. | Saṃhitā, whole phoneme span, base key, name use, suffix and proposed span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactMany : RuleExact "6.3.119" (lengthen many) Many := by
  refine ⟨?_,⟨give amara,by decide⟩,⟨give {amara with name := false},by decide⟩⟩
  intro q
  have h : count q.s > 2 ↔ ∃ n, Count q.s (n + 3) := by
    simp only [← count_iff]
    constructor
    · intro he
      exact ⟨count q.s - 3,by omega⟩
    · rintro ⟨n,hn⟩
      omega
  simp [lengthen_iff,Many,many,namedMat,h,and_assoc]

def reeds (s : Focus) :=
  namedMat s && ["śara","vaṃśa","dhūma","ahi","kapi","maṇi","muni","śuci","hanu"].contains s.key

private def reed : Focus :=
  {amara with key := "śara",front := [.p .«ś»,.p .a,.p .r]}

def Reeds (q : Stretch) :=
  Long q ∧ q.s.following = .suffix "matup" ∧ q.s.name = true ∧
  (q.s.key = "śara" ∨ q.s.key = "vaṃśa" ∨ q.s.key = "dhūma" ∨ q.s.key = "ahi" ∨
   q.s.key = "kapi" ∨ q.s.key = "maṇi" ∨ q.s.key = "muni" ∨ q.s.key = "śuci" ∨
   q.s.key = "hanu")

-- coverage: 6.3.120 | exactReeds | Extend lengthening before naming matup to all nine members of śarādi.
-- reading: 6.3.120 | exactReeds | Puṣpā Kāśikā's list operates independently of the three-vowel threshold. | Connectedness, phonemes through the final segment, proposed span, lexical key, name use and matup identity. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactReeds : RuleExact "6.3.120" (lengthen reeds) Reeds := by
  refine ⟨?_,⟨give reed,by decide⟩,⟨give amara,by decide⟩⟩
  intro q
  simp [lengthen_iff,Reeds,reeds,namedMat,and_assoc]

/-! ## Preverbs and specified members -/

def ikPrefix (s : Focus) := ikEnd s && s.role == .preverb

def shine (s : Focus) :=
  ikPrefix s && s.following == .member "kāśa" && s.derivedWith == "ac"

private def ni : Focus :=
  {key := "ni",front := [.p .n],last := .p .i,role := .preverb,
   following := .member "kāśa",derivedWith := "ac"}

def Shine (q : Stretch) :=
  Long q ∧ Ik q.s ∧ q.s.role = .preverb ∧
  q.s.following = .member "kāśa" ∧ q.s.derivedWith = "ac"

-- coverage: 6.3.123 | exactShine | Lengthen an ik-final preverb before kāśa derived with ac.
-- reading: 6.3.123 | exactShine | Kāśikā's pacādi derivative is distinct from the ghañ formation in 122. | Connectedness, phonemes through the final segment, proposed span, preverb status, head and its derivational suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactShine : RuleExact "6.3.123" (lengthen shine) Shine := by
  refine ⟨?_,⟨give ni .ii,by decide⟩,⟨give {ni with derivedWith := "ghañ"} .ii,by decide⟩⟩
  intro q
  simp [lengthen_iff,Shine,shine,ikPrefix,ik_iff,and_assoc]


def dental (s : Focus) :=
  ikPrefix s && compound s.following &&
  s.replacementOf == "dā" && s.initial == some (.p .t)

private def gift : Focus :=
  {ni with
    following := .member "tta",derivedWith := "kta",replacementOf := "dā",
    initial := some (.p .t)}

def Dental (q : Stretch) :=
  Long q ∧ Ik q.s ∧ q.s.role = .preverb ∧
  Compound q.s ∧ q.s.replacementOf = "dā" ∧ q.s.initial = some (.p .t)

-- coverage: 6.3.124 | exactDental | Lengthen an ik-final preverb before a t-initial replacement of dā.
-- reading: 6.3.124 | exactDental | Kāśikā counts the t visible through cartva. Mere t onset in another derivative is insufficient. | Connectedness, phonemes through the final segment, proposed span, preverb status, following member with its underlying root and actual initial sound. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactDental : RuleExact "6.3.124" (lengthen dental) Dental := by
  refine ⟨?_,⟨give gift .ii,by decide⟩,⟨give {gift with replacementOf := "tṝ"} .ii,by decide⟩⟩
  intro q
  simp [lengthen_iff,Dental,dental,ikPrefix,ik_iff,compound_iff,and_assoc]


def eight (s : Focus) :=
  s.key == "aṣṭan" && s.last == .p .a && compound s.following

def namedEight (s : Focus) := eight s && s.name

private def numeral (w : String) : Focus :=
  {key := "aṣṭan",front := [.p .a,.p .«ṣ»,.p .«ṭ»],following := .member w}

def NamedEight (q : Stretch) :=
  Long q ∧ q.s.key = "aṣṭan" ∧ q.s.last = .p .a ∧
  Compound q.s ∧ q.s.name = true

-- coverage: 6.3.125 | exactNamedEight | Lengthen the exposed a of aṣṭan before a further member in a name.
-- reading: 6.3.125 | exactNamedEight | Kāśikā's name reading with the numeral identified through n-lopa. | Connectedness, phonemes through the final segment, proposed span, numeral identity, remaining member and name use. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactNamedEight : RuleExact "6.3.125" (lengthen namedEight) NamedEight := by
  refine ⟨?_,⟨give {numeral "vakra" with name := true},by decide⟩,⟨give (numeral "putra"),by decide⟩⟩
  intro q
  simp [lengthen_iff,NamedEight,namedEight,eight,compound_iff,and_assoc]


def extendedEight (s : Focus) :=
  eight s && (s.register != .ordinary || (s.following == .member "go" && s.yoke))

def Vedic (s : Focus) :=
  s.register = .vedicProse ∨ s.register = .otherMantra ∨ s.register = .rc

private theorem vedic_iff (s : Focus) :
    s.register ≠ .ordinary ↔ Vedic s := by
  cases h : s.register <;> simp [Vedic,h]

def ExtendedEight (q : Stretch) :=
  Long q ∧ q.s.key = "aṣṭan" ∧ q.s.last = .p .a ∧ Compound q.s ∧
  (Vedic q.s ∨ (q.s.following = .member "go" ∧ q.s.yoke = true))

-- coverage: 6.3.126 | exactExtendedEight | Lengthen aṣṭa before another member in chandas and before go denoting harnessed cattle in ordinary speech.
-- reading: 6.3.126 | exactExtendedEight | Kāśikā includes the yoked go supplement and drops the name requirement. | Connectedness, phonemes through the final segment, proposed span, numeral identity, member, register and harnessing relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactExtendedEight : RuleExact "6.3.126" (lengthen extendedEight) ExtendedEight := by
  refine ⟨?_,⟨give {numeral "go" with yoke := true},by decide⟩,⟨give (numeral "go"),by decide⟩⟩
  intro q
  simp [lengthen_iff,ExtendedEight,extendedEight,eight,compound_iff,vedic_iff,and_assoc]


def fireAltar (s : Focus) :=
  s.following == .suffix "kap" && s.key == "citi" && s.last == .p .i

private def altar : Focus :=
  {key := "citi",following := .suffix "kap",last := .p .i,
   front := [.p .e,.p .k,.p .a,.p .c,.p .i,.p .t]}

def Altar (q : Stretch) :=
  Long q ∧ q.s.following = .suffix "kap" ∧
  q.s.key = "citi" ∧ q.s.last = .p .i

-- coverage: 6.3.127 | exactAltar | Lengthen the final i of citi before kap, including a compound ending in citi.
-- reading: 6.3.127 | exactAltar | Kāśikā's kap suffix illustrated by ekacitīka, with citi identified as the terminal constituent. | Connectedness, phonemes through the final segment, proposed span, terminal constituent and attached affix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactAltar : RuleExact "6.3.127" (lengthen fireAltar) Altar := by
  refine ⟨?_,⟨give altar .ii,by decide⟩,⟨give {altar with following := .suffix "ka"} .ii,by decide⟩⟩
  intro q
  simp [lengthen_iff,Altar,fireAltar,and_assoc]


/-- Kāśikā and Nyāsa take rāṭ to signal the form of rāj
at a pada end. The final alternation of ṭ and ḍ does not change
this structural test. We use the Kāśikā's unrestricted vasu
clause, apart from the later school drawing saṃjñā back from 129. -/
def universal (s : Focus) := s.key == "viśva" && s.last == .p .a

def ruleAll (s : Focus) :=
  universal s && (s.following == .member "vasu" ||
    (s.following == .member "rāj" && s.headEndsPada))

private def allBefore (w : String) : Focus :=
  {key := "viśva",front := [.p .v,.p .i,.p .«ś»,.p .v],following := .member w}

def RuleAll (q : Stretch) :=
  Long q ∧ q.s.key = "viśva" ∧ q.s.last = .p .a ∧
  (q.s.following = .member "vasu" ∨
    (q.s.following = .member "rāj" ∧ q.s.headEndsPada = true))

-- coverage: 6.3.128 | exactRuleAll | Lengthen viśva before vasu or pada-final rāj in the rāṭ realization.
-- reading: 6.3.128 | exactRuleAll | Nyāsa identifies pada status as the reason for the contrast with viśvarājau, following Kāśikā on the two heads. | Connectedness, phonemes through the final segment, proposed span, lexical member identities and pada status of rāj. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.128.htm
theorem exactRuleAll : RuleExact "6.3.128" (lengthen ruleAll) RuleAll := by
  refine ⟨?_,⟨give {allBefore "rāj" with headEndsPada := true},by decide⟩,⟨give (allBefore "rāj"),by decide⟩⟩
  intro q
  simp [lengthen_iff,RuleAll,ruleAll,universal,and_assoc]


def nara (s : Focus) := universal s && s.name && s.following == .member "nara"

def Nara (q : Stretch) :=
  Long q ∧ q.s.key = "viśva" ∧ q.s.last = .p .a ∧
  q.s.name = true ∧ q.s.following = .member "nara"

-- coverage: 6.3.129 | exactNara | Lengthen viśva before nara in a name.
-- reading: 6.3.129 | exactNara | Kāśikā contrasts the proper name with a general descriptive bahuvrīhi. | Connectedness, phonemes through the final segment, proposed span, lexical members and naming use. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactNara : RuleExact "6.3.129" (lengthen nara) Nara := by
  refine ⟨?_,⟨give {allBefore "nara" with name := true},by decide⟩,⟨give (allBefore "nara"),by decide⟩⟩
  intro q
  simp [lengthen_iff,Nara,nara,universal,and_assoc]


def sage (s : Focus) := universal s && s.sage && s.following == .member "mitra"

def Sage (q : Stretch) :=
  Long q ∧ q.s.key = "viśva" ∧ q.s.last = .p .a ∧
  q.s.sage = true ∧ q.s.following = .member "mitra"

-- coverage: 6.3.130 | exactSage | Lengthen viśva before mitra when a sage is denoted.
-- reading: 6.3.130 | exactSage | Kāśikā uses the ṛṣi restriction to exclude a student of the same name. | Connectedness, phonemes through the final segment, proposed span, lexical members and referent class. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactSage : RuleExact "6.3.130" (lengthen sage) Sage := by
  refine ⟨?_,⟨give {allBefore "mitra" with sage := true},by decide⟩,⟨give {allBefore "mitra" with name := true},by decide⟩⟩
  intro q
  simp [lengthen_iff,Sage,sage,universal,and_assoc]

/-! ## Mantra and ṛc -/

def mantra (s : Focus) := [Register.rc,.otherMantra].contains s.register
def Mantra (s : Focus) := s.register = .rc ∨ s.register = .otherMantra

private theorem mantra_iff (s : Focus) : mantra s = true ↔ Mantra s := by
  simp [mantra,Mantra]

def mantraMat (s : Focus) :=
  mantra s && s.following == .suffix "matup" &&
  ["soma","aśva","indriya","viśvadevya"].contains s.key && s.last == .p .a

private def soma : Focus :=
  {key := "soma",front := [.p .s,.p .o,.p .m],following := .suffix "matup",register := .rc}

def MantraMat (q : Stretch) :=
  Long q ∧ Mantra q.s ∧ q.s.following = .suffix "matup" ∧
  (q.s.key = "soma" ∨ q.s.key = "aśva" ∨ q.s.key = "indriya" ∨
   q.s.key = "viśvadevya") ∧ q.s.last = .p .a

-- coverage: 6.3.131 | exactMantraMat | Lengthen soma, aśva, indriya and viśvadevya before matup in a mantra.
-- reading: 6.3.131 | exactMantraMat | Kāśikā's four bases without the general name restriction. The separate v substitution on the suffix comes later. | Connectedness, phonemes through the final segment, proposed span, register, lexical base and direct suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactMantraMat : RuleExact "6.3.131" (lengthen mantraMat) MantraMat := by
  refine ⟨?_,⟨give soma,by decide⟩,⟨give {soma with register := .vedicProse},by decide⟩⟩
  intro q
  simp [lengthen_iff,MantraMat,mantraMat,mantra_iff,and_assoc]


def oblique : Neighbor → Bool
  | .ending c => c != .nominative
  | _ => false

def Oblique (x : Neighbor) := ∃ c, x = .ending c ∧ c ≠ .nominative

private theorem oblique_iff (x : Neighbor) : oblique x = true ↔ Oblique x := by
  cases x <;> simp [oblique,Oblique]

def herb (s : Focus) :=
  mantra s && s.key == "oṣadhi" && s.last == .p .i && oblique s.following

private def drug : Focus :=
  {key := "oṣadhi",front := [.p .o,.p .«ṣ»,.p .a,.p .dh],last := .p .i,
   following := .ending .instrumental,register := .rc}

def Herb (q : Stretch) :=
  Long q ∧ Mantra q.s ∧ q.s.key = "oṣadhi" ∧ q.s.last = .p .i ∧
  Oblique q.s.following

-- coverage: 6.3.132 | exactHerb | Lengthen the final i of oṣadhi before a non-prathamā case ending in a mantra.
-- reading: 6.3.132 | exactHerb | Kāśikā carries mantra, excluding a following member and all forms of the first case. | Connectedness, phonemes through the final segment, proposed span, lexeme, register and nominal case row of the following ending. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactHerb : RuleExact "6.3.132" (lengthen herb) Herb := by
  refine ⟨?_,⟨give drug .ii,by decide⟩,⟨give {drug with following := .ending .nominative} .ii,by decide⟩⟩
  intro q
  simp [lengthen_iff,Herb,herb,oblique_iff,mantra_iff,and_assoc]


/-- On 134 the Kāśikā explicitly says mantraviṣaye. We adopt that
wording. On 135 the commentary again states the ṛc restriction. -/
def suParticle (s : Focus) :=
  mantra s && ikEnd s && s.following == .particle "suñ"

private def abhi : Focus :=
  {key := "abhi",front := [.p .a,.p .bh],last := .p .i,
   register := .rc,following := .particle "suñ"}

def SuParticle (q : Stretch) :=
  Long q ∧ Mantra q.s ∧ Ik q.s ∧ q.s.following = .particle "suñ"

-- coverage: 6.3.134 | exactSuParticle | Lengthen ik before the particle suñ in a mantra.
-- reading: 6.3.134 | exactSuParticle | Kāśikā's explicit mantra reading in place of a narrower ṛc-only construal. The lexical particle is distinguished from an affix. | Connectedness, phonemes through the final segment, proposed span, register and identity of the following particle. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactSuParticle : RuleExact "6.3.134" (lengthen suParticle) SuParticle := by
  refine ⟨?_,⟨give abhi .ii,by decide⟩,⟨give {abhi with following := .suffix "su"} .ii,by decide⟩⟩
  intro q
  simp [lengthen_iff,SuParticle,suParticle,mantra_iff,ik_iff,and_assoc]


def disyllable (s : Focus) :=
  s.register == .rc && s.role == .finite && s.last == .p .a && count s == 2

private def know : Focus :=
  {key := "vidma",front := [.p .v,.p .i,.p .d,.p .m],register := .rc,role := .finite}

def Disyllable (q : Stretch) :=
  Long q ∧ q.s.register = .rc ∧ q.s.role = .finite ∧
  q.s.last = .p .a ∧ Count q.s 2

-- coverage: 6.3.135 | exactDisyllable | Lengthen final short a in an ṛc when the whole finite form has exactly two vowels.
-- reading: 6.3.135 | exactDisyllable | Kāśikā counts the complete tiṅanta and excludes longer forms as well as other vowel finals. | Connectedness, phonemes through the final segment, proposed span, register and finite status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactDisyllable : RuleExact "6.3.135" (lengthen disyllable) Disyllable := by
  refine ⟨?_,⟨give know,by decide⟩,⟨give {know with connected := false},by decide⟩⟩
  intro q
  simp [lengthen_iff,Disyllable,disyllable,count_iff,and_assoc]


def verseParticle (s : Focus) := s.register == .rc && s.role == .particle

private def eva : Focus :=
  {key := "eva",front := [.p .e,.p .v],register := .rc,role := .particle}

def VerseParticle (q : Stretch) :=
  Long q ∧ q.s.register = .rc ∧ q.s.role = .particle

-- coverage: 6.3.136 | exactVerseParticle | Give the final vowel of a nipāta long grade in an ṛc.
-- reading: 6.3.136 | exactVerseParticle | Kāśikā retains ṛci. The finite-verb, final a and syllable constraints are absent. | Connectedness, phonemes through the final segment, proposed span, register and nipāta designation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactVerseParticle : RuleExact "6.3.136" (lengthen verseParticle) VerseParticle := by
  refine ⟨?_,⟨give eva,by decide⟩,⟨give {eva with register := .otherMantra},by decide⟩⟩
  intro q
  simp [lengthen_iff,VerseParticle,verseParticle,and_assoc]

/-! ## Residual c and samprasāraṇa

For 138 the member is identified by its root. Its actual onset must
be c after loss of both original segments a and ñ. We follow Laghu
on the continued aṇ restriction. In 139 samprasaranaOf records the
sound actually replaced in deriving the final vowel. In particular
an inherited final i without such a predecessor does not qualify.
-/

def residual (s : Focus) :=
  s.following == .member "añc" && s.lostN && s.lostA &&
  s.initial == some (.p .c) && (decode .a 1).contains s.last.radical

def An (x : Phone) :=
  x.radical = .a ∨ x.radical = .i ∨ x.radical = .u

private def dadhi : Focus :=
  {key := "dadhi",front := [.p .d,.p .a,.p .dh],last := .p .i,
   following := .member "añc",lostN := true,lostA := true,initial := some (.p .c)}

def Residual (q : Stretch) :=
  Long q ∧ q.s.following = .member "añc" ∧ q.s.lostN = true ∧ q.s.lostA = true ∧
  q.s.initial = some (.p .c) ∧ An q.s.last

-- coverage: 6.3.138 | exactResidual | Lengthen preceding aṇ before the residual c of añc after loss of both its nasal and its vowel.
-- reading: 6.3.138 | exactResidual | Laghu on the aṇ restriction with Kāśikā and Nyāsa on adjacency before any yaṇ substitution. | Saṃhitā, first-member sounds and proposed span, second root, deletion history and surviving onset. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.138.htm
theorem exactResidual : RuleExact "6.3.138" (lengthen residual) Residual := by
  refine ⟨?_,⟨give dadhi .ii,by decide⟩,⟨give {dadhi with lostA := false} .ii,by decide⟩⟩
  intro q
  have h : decode .a 1 = [.a,.i,.u] := by decide
  simp [lengthen_iff,residual,Residual,An,h,and_assoc]

def replacement (s : Focus) :=
  compound s.following &&
    ([(Sound.y,Sound.i),(.v,.u),(.r,.«ṛ»),(.l,.«ḷ»)]).any
      (fun edge => s.samprasaranaOf == some edge.1 && s.last.radical == edge.2)

private def son : Focus :=
  {key := "kārīṣagandhyā",last := .p .i,following := .member "putra",
   samprasaranaOf := some .y,front := [.p .k,.aa,.p .r,.ii,.p .«ṣ»,.p .a,.p .g,.p .a,.p .n,.p .dh]}

def Replacement (q : Stretch) :=
  Long q ∧ Compound q.s ∧
  ((q.s.samprasaranaOf = some .y ∧ q.s.last.radical = .i) ∨
   (q.s.samprasaranaOf = some .v ∧ q.s.last.radical = .u) ∨
   (q.s.samprasaranaOf = some .r ∧ q.s.last.radical = .«ṛ») ∨
   (q.s.samprasaranaOf = some .l ∧ q.s.last.radical = .«ḷ»))

-- coverage: 6.3.139 | exactReplacement | Lengthen a first member's terminal samprasāraṇa before a further compound member.
-- reading: 6.3.139 | exactReplacement | Kāśikā's uttarapada reading, with length prevailing over the Gālava shortening. The prior yaṇ to ik replacement is checked by sound pair. | Connectedness, phonemes through the final segment, proposed span, following member and source sound replaced in deriving the final vowel. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactReplacement : RuleExact "6.3.139" (lengthen replacement) Replacement := by
  refine ⟨?_,⟨give son .ii,by decide⟩,⟨give {son with samprasaranaOf := none} .ii,by decide⟩⟩
  intro q
  simp [lengthen_iff,Replacement,replacement,compound_iff,and_assoc]


/-- With no saṃhitā there is no licensed stretch at any of these sites. -/
theorem separate (test : Focus → Bool) (q : Stretch) (h : q.s.connected = false) :
    lengthen test q = false := by
  simp [lengthen,h]

theorem gradeControls :
    lengthen many (give reed) = false ∧ lengthen reeds (give reed) = true ∧
    lengthen many (give {amara with key := "ajira",front := [.p .a,.p .j,.p .i,.p .r]}) = false ∧
    lengthen extendedEight (give {numeral "kapāla" with register := .rc}) = true ∧
    lengthen herb (give {drug with following := .member "pati"} .ii) = false ∧
    lengthen disyllable (give {know with front := [.p .bh,.p .a,.p .v,.p .a,.p .t]}) = false ∧
    lengthen residual ⟨dadhi,[.p .d,.p .a,.p .dh,.p .y]⟩ = false ∧
    lengthen replacement (give {son with following := .suffix "kap"} .ii) = false ∧
    lengthen replacement (give {son with samprasaranaOf := some .v} .ii) = false := by decide

end Panini.Certified.FirstMembers
