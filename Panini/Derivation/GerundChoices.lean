import Panini.Derivation.CompoundReadings
import Panini.Derivation.MotionLabels
import Panini.Derivation.Gerund
import Panini.Derivation.Particles
import Panini.Batch.B154
import Panini.Batch.B166
import Panini.Batch.B170
import Panini.Batch.B175
import Panini.Batch.B200

/-!
# Three endings in related upapada environments, 3.4.53–66

The selections below are local to the constructions specified. Absence of a
special ktvā license leaves the general earlier-action route open. No Vedic
variants, accent or external sandhi with a *following* word. We print an
IAST phrase with spaces for free words. With adverbs we use the conventional
connected pronunciation at the seam, keeping a space for a syntactic break.
We also retain the grammatical analysis before removing spaces.

The examples follow the Kāśikā on 3.4.18, 53–66 and the explanation at 59
of why naming ktvā matters for optional compounding
https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/चतुर्थः_पादः
On optional compounds, ordinary lyap and tuk
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.22.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.37.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm
On dhā alternatives and sufficient capacity
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.62.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.66.htm
-/

namespace Panini.Derivation.GerundChoices

open Panini.Batch
open CompoundReadings (Structure Report)
open B060 (Affix Adverb Use)

inductive Verb where
  | kr | bhu
  deriving DecidableEq, Repr

def Verb.key : Verb → B060.Root
  | .kr => .kr
  | .bhu => .bhu

def Verb.slp : Verb → String
  | .kr => "kf"
  | .bhu => "BU"

/-- Restricted SLP1 inventory of the roots and affixes used below. -/
def text (cs : List Char) : String :=
  String.join (cs.map fun
    | 'B' => "bh" | 'A' => "ā" | 'U' => "ū" | 'S' => "ś" | 'z' => "ṣ"
    | 'f' => "ṛ" | c => String.singleton c)

/-- Consonant-initial tum or vowel-initial am or itum. Only two ec
expansions can arise. Keep the long vowel of āv in the au case. -/
def attach (stem suffix : List Char) : String :=
  match stem.reverse, suffix with
  | o :: rev, c :: _ =>
    if B175.vowels.contains c && (o == 'o' || o == 'O') then
      let sound := if o = 'O' then Panini.Sound.au else .o
      text rev.reverse ++ String.join ((B126.ecExpansion sound).map MotionLabels.spell)
        ++ text suffix
    else text (stem ++ suffix)
  | _, _ => text (stem ++ suffix)

/-- Ṇamul gives am. Its nasal marker licenses vṛddhi before the
ordinary guṇa test for the other light penultimate vowels. -/
def namul (root : String) : String :=
  let base := B170.strengthen (.ordinary .nit) root.toList
  let am : B175.Affix := { kind := .ardha, first := 'a', rest := ['m'] }
  attach (B175.regular base .simple am) am.text

/-- Supply seṭ bhū and aniṭ kṛ for this particular infinitive. -/
def tum (v : Verb) : String :=
  let aug := if v = .bhu then B166.usualIt .ardha ["t","u","m"] else .zero
  let a : B175.Affix := { kind := .ardha, first := 't', rest := ['u','m'] }
  let suffix := if aug = .i then a.prepend 'i' else a
  attach (B175.regular v.slp.toList .simple suffix) suffix.text

/-- All first members in the adverb compounds are overt and non-negative.
For the two absolutive suffixes use the same marker analysis as for gati.
The long vowel of bhū is not a site for tuk. -/
def absolute (v : Verb) (mode : Structure) : String :=
  let a := (MotionLabels.affix (MotionLabels.replacement (mode == .compound))).get
    (by cases mode <;> rfl)
  let base : B126.Form × B126.Phone := match v with
    | .kr => ([.p .k], .p .«ṛ»)
    | .bhu => ([.p .bh], .uu)
  String.join ((B126.beforeKrt base.1 base.2 a ++ a.body).map MotionLabels.spell)

def head (v : Verb) (e : Affix) (m : Structure) : String :=
  match e with
  | .ktva => absolute v m
  | .namul => namul v.slp
  | .tumun => tum v

-- coverage: 6.1.71 | head_words | The short ṛ and long ū give opposite tuk outcomes before lyap.
-- coverage: 7.2.115 | head_words | Ordinary ṇamul strengthens the final vowels of kṛ and bhū before am.
-- connects: Panini.Batch.B170 | Panini.Batch.B126 | head_words | The au from vṛddhi expands to āv in bhāvam. The guṇa o expands to av in bhavitum.
-- connects: Panini.Batch.B166 | Panini.Batch.B175 | head_words | The iṭ insertion in bhū exposes a vowel after its graded root where kṛ has direct t.
theorem head_words (m : Structure) :
    head .kr .ktva m = (if m = .compound then "kṛtya" else "kṛtvā") ∧
    head .bhu .ktva m = (if m = .compound then "bhūya" else "bhūtvā") ∧
    head .kr .namul m = "kāram" ∧ head .bhu .namul m = "bhāvam" ∧
    head .kr .tumun m = "kartum" ∧ head .bhu .tumun m = "bhavitum" := by
  cases m <;> decide

theorem head_eq_iff (v w : Verb) (e f : Affix) (m n : Structure) :
    head v e m = head w f n ↔ v = w ∧ e = f ∧ (e = .ktva → m = n) := by
  cases v <;> cases w <;> cases e <;> cases f <;> cases m <;> cases n <;> decide

/-! ## Pair selection with indeclinables -/

inductive Site where
  | face | back | all
  deriving DecidableEq, Repr

inductive Change where
  | vina | nana | dvidha | dvaidham
  deriving DecidableEq, Repr

inductive Cue where
  | voice (v : B060.Volume)
  | across
  | tas (site : Site) (genuine : Bool)
  | change (how : Change)
  | silent
  | along
  deriving DecidableEq, Repr

def Site.base : Site → B060.Base
  | .face => .mukha
  | .back => .prstha
  | .all => .sarva

def Cue.key : Cue → Adverb
  | .voice x => .voice x
  | .across => .tiryak
  | .tas s g => .derived s.base (if g then .tas else .apparentTas)
  | .change .vina => .derived .vi .naa
  | .change .nana => .derived .nan .naan
  | .change .dvidha => .derived .dvi .dha
  | .change .dvaidham => .derived .dvi .dhamun
  | .silent => .tusnim
  | .along => .anvak

def Cue.source : Cue → Nat
  | .voice _ => 59 | .across => 60 | .tas .. => 61
  | .change _ => 62 | .silent => 63 | .along => 64

def finalVelar (v : Verb) : String :=
  let next : Panini.Sound := if v = .kr then .k else .bh
  Grammar.Visarga.iast (B200.before .velar false false next)

/-- Local spelling conventions at -as and -m, selecting anusvāra
before a stop. Compute the stop of tiryak and anvak from the next onset. -/
def Cue.modifier (v : Verb) : Cue → String
  | .voice x => CompoundReadings.volumeWord x
  | .across => "tirya" ++ finalVelar v
  | .along => "anva" ++ finalVelar v
  | .tas s _ =>
    let stem := match s with
      | .face => "mukhata" | .back => "pṛṣṭhata" | .all => "sarvata"
    if v = .kr then stem ++ "ḥ" else stem.dropRight 1 ++ "o"
  | .change .vina => "vinā"
  | .change .nana => "nānā"
  | .change .dvidha => "dvidhā"
  | .change .dvaidham => "dvaidhaṃ"
  | .silent => "tūṣṇīṃ"

def modes (source : Nat) (xs : List Affix) (e : Affix) : List Structure :=
  CompoundReadings.structures (.upapada (.indecl source
    (xs.map CompoundReadings.upapadaEnding) (CompoundReadings.upapadaEnding e)))

def report (v : Verb) (c : Cue) (e : Affix) (m : Structure) : Report :=
  ⟨e,m,c.modifier v,head v e m⟩

def reports (v : Verb) (c : Cue) (u : Use) : List Report :=
  let xs := B060.paired v.key c.key u
  xs.flatMap fun e => (modes c.source xs e).map (report v c e)

def four (v : Verb) (c : Cue) : List Report :=
  [report v c .ktva .compound, report v c .ktva .free,
   report v c .namul .compound, report v c .namul .free]

-- coverage: 2.2.21 | pair_structure | For each jointly prescribed ṇamul both free and compound structures survive.
-- coverage: 2.2.22 | pair_structure | The special prescription of ktvā in each of the six environments licenses compounding too.
-- coverage: 7.1.37 | pair_structure | Overt non-negative adverbs change the ktvā branch to lyap only in the ordinary compound.
-- connects: Panini.Batch.B060 | Panini.Batch.B023 | pair_structure | The same set of offered affixes feeds both upapada decisions.
theorem pair_structure (v : Verb) (c : Cue) (u : Use) :
    reports v c u = if B060.pairEnabled v.key c.key u then four v c else [] := by
  simp only [reports, B060.paired]
  split
  · cases c <;> rfl
  · rfl

-- coverage: 3.4.59 | announcement | With either volume the generated words and analyses agree with the specialized announcement model.
-- connects: Panini.Derivation.CompoundReadings | Panini.Derivation.MotionLabels | announcement | Derive the absolutive words from shared affix markers and compare every report field.
theorem announcement (v : Verb) (x y : B060.Volume) :
    reports v (.voice x) (.announcement y) = CompoundReadings.reports v.key x y := by
  cases v <;> cases x <;> cases y <;> rfl

/-- Independent description in terms of situational and lexical facts. -/
def admits (v : Verb) : Cue → Use → Bool
  | .voice x, .announcement y => decide (v = .kr ∧ x ≠ y)
  | .across, u => decide (v = .kr ∧ u = .completion)
  | .tas s g, _ => g && decide (s ≠ .all)
  | .change _, u => decide (u = .transition false true)
  | .silent, _ => decide (v = .bhu)
  | .along, .response x y => decide (v = .bhu ∧ x = y)
  | _, _ => false

theorem admits_eq (v : Verb) (c : Cue) (u : Use) :
    B060.pairEnabled v.key c.key u = admits v c u := by
  cases c with
  | voice x => cases u <;> cases v <;> simp [B060.pairEnabled, Cue.key, Verb.key, admits]
  | tas s g => cases s <;> cases g <;> cases v <;> rfl
  | change x => cases x <;> cases v <;> rfl
  | _ => cases u <;> cases v <;> simp [B060.pairEnabled, Cue.key, Verb.key, admits]

def continuous (r : Report) : String := r.modifier ++ r.headWord

def tokens (r : Report) : List String :=
  if r.mode = .compound then [continuous r] else [r.modifier,r.headWord]

def phrases (v : Verb) (c : Cue) (u : Use) : List (List String) :=
  (reports v c u).map tokens

def read (v : Verb) (c : Cue) (u : Use) (heard : String) : List (Affix × Structure) :=
  ((reports v c u).filter fun r => continuous r == heard).map fun r => (r.source,r.mode)

private theorem cancel (s a b : String) : s ++ a = s ++ b ↔ a = b := by
  constructor
  · intro h
    exact congrArg String.mk (List.append_cancel_left (as := s.toList)
      (bs := a.toList) (cs := b.toList) (congrArg String.toList h))
  · rintro rfl
    rfl

-- coverage: 3.4.60 | read_iff | With tiryak only completion with kṛ licenses either special form. Free temporal ktvā is independent.
-- coverage: 3.4.61 | read_iff | For both roots the genuine body-part tas admits the pair, and neither the homonym nor sarvatas does.
-- coverage: 3.4.62 | read_iff | With vinā, nānā, dvidhā or dvaidham the new property must hold after but not before.
-- coverage: 3.4.63 | read_iff | With tūṣṇīm only bhū admits these choices.
-- coverage: 3.4.64 | read_iff | With anvak both bhū and agreement of the desired and actual actions are necessary.
theorem read_iff (v : Verb) (c : Cue) (u : Use) (w : String) (e : Affix) (m : Structure) :
    (e,m) ∈ read v c u w ↔
      admits v c u = true ∧ e ≠ .tumun ∧ c.modifier v ++ head v e m = w := by
  rw [read, pair_structure, admits_eq]
  cases h : admits v c u <;> cases e <;> cases m <;>
    simp [four, report, continuous, h, or_and_right, exists_or, and_assoc]

/-- The boundary disappears in continuous speech. A heard head can be
tested against either root, including the infinitive negative control. -/
theorem recover (v z : Verb) (c : Cue) (u : Use) (e f : Affix) (m n : Structure) :
    (e,m) ∈ read v c u (c.modifier v ++ head z f n) ↔
      admits v c u = true ∧ e ≠ .tumun ∧ v = z ∧ e = f ∧ (e = .ktva → m = n) := by
  rw [read_iff, cancel, head_eq_iff]

theorem shared (v : Verb) (c : Cue) (u : Use) (e : Affix) (w : String) :
    (e,.compound) ∈ read v c u w ∧ (e,.free) ∈ read v c u w ↔
      admits v c u = true ∧ e = .namul ∧ w = c.modifier v ++ namul v.slp := by
  rw [read_iff, read_iff]
  constructor
  · rintro ⟨⟨h,he,hc⟩,_,_,hf⟩
    have hsame := (head_eq_iff _ _ _ _ _ _).mp
      ((cancel _ _ _).mp (hc.trans hf.symm))
    cases e with
    | ktva => cases hsame.2.2 rfl
    | namul => exact ⟨h,rfl,hc.symm⟩
    | tumun => contradiction
  · rintro ⟨h,rfl,rfl⟩
    exact ⟨⟨h,by decide,rfl⟩,⟨h,by decide,rfl⟩⟩

-- connects: Panini.Batch.B060 | Panini.Batch.B200 | stops | The two roots admitted with tiryak and anvak expose opposite voicing environments at the adverb boundary.
theorem stops (i : Nat) :
    phrases .bhu .along (.response i i) =
      [["anvagbhūya"],["anvag","bhūtvā"],["anvagbhāvam"],["anvag","bhāvam"]] ∧
    phrases .kr .across .completion =
      [["tiryakkṛtya"],["tiryak","kṛtvā"],["tiryakkāram"],["tiryak","kāram"]] := by
  simp only [phrases,pair_structure,admits_eq,admits,ne_eq,decide_true]
  constructor <;> rfl

/-! ## Infinitives and the divergent readings of alam

The governing expression is context. Output just the dependent verb
in isolation, retaining the target identity. The alam comparison includes
the governor and uses connected spelling. The prohibition uses the
eastern view of 3.4.18. Ornament is a temporal gati analysis under
1.4.64 and 3.4.21. Capacity needs a sufficiency judgment under 3.4.66.
-/

def infinitives (v : Verb) (g : B060.Governor) (s : B060.Reading) (enough : Bool) :
    List String :=
  (B060.infinitive v.key g s enough).toList.map fun p => head v p.2 .free

-- coverage: 3.4.65 | infinitive_iff | A named verbal governor or the existential use of the three specified verbs licenses the target's infinitive independently of sufficiency.
-- coverage: 3.4.66 | infinitive_iff | Alam, paryāpta and pārayati require the additional sufficient-capacity reading.
theorem infinitive_iff (v : Verb) (g : B060.Governor) (s : B060.Reading)
    (enough : Bool) (w : String) :
    w ∈ infinitives v g s enough ↔
      w = tum v ∧
      (g ∈ [.sak,.dhrs,.jna,.gla,.ghat,.rabh,.labh,.kram,.sah,.arh] ∨
       (s = .existence ∧ g ∈ [.asRoot,.bhu,.vid]) ∨
       (g ∈ [.alam,.paryapta,.parayati] ∧ s = .capacity ∧ enough = true)) := by
  simp only [infinitives, B060.infinitive, B060.verbal, B060.sufficient,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc, or_assoc]
  split <;> simp_all [head, eq_comm]

theorem target_iff (v z : Verb) (g : B060.Governor) (s : B060.Reading) (b : Bool) :
    tum z ∈ infinitives v g s b ↔
      z = v ∧ (B060.verbal g s = true ∨ B060.sufficient g s b = true) := by
  have uniq : tum z = tum v ↔ z = v := by cases z <;> cases v <;> decide
  simp only [infinitives, B060.infinitive, Bool.or_eq_true]
  split <;> simp_all [head]

inductive Alam where
  | forbid | adorn | able (enough : Bool)
  deriving DecidableEq, Repr

def Alam.sense : Alam → B060.Reading
  | .forbid => .other
  | .adorn => .ornament
  | .able _ => .capacity

def alam (x : Alam) (a b : B058.Event) : List String :=
  let special := B058.exceptional (.particle "अलम्" (x == .forbid))
  let gerund := if special = some .ktva then ["alaṃ " ++ head .kr .ktva .free] else []
  let compound := if x = .adorn then Particles.Reading.alam.forms .adornment a b else []
  let verbal := infinitives .kr .alam x.sense (x == .able true)
  gerund ++ compound ++ verbal.map ("alaṃ " ++ ·)

-- coverage: 3.4.18 | alam_readings | Eastern prohibitive alam leads to free kṛtvā even without an earlier event.
-- coverage: 1.4.64 | alam_readings | The adornment reading requires strict same-agent anteriority to give the temporal gati compound here.
-- coverage: 3.4.66 | alam_readings | The alam reading selecting kartum is both capable and sufficient, distinct from the two gerunds.
-- connects: Panini.Batch.B058 | Panini.Batch.B060 | alam_readings | The same target kṛ with prohibitive versus sufficient alam receives a different non-finite affix.
-- connects: Panini.Derivation.Particles | Panini.Batch.B060 | alam_readings | The ornament reading excluded by the capacity rule can receive the gati gerund exactly under the temporal condition.
theorem alam_readings (x : Alam) (a b : B058.Event) :
    ("alaṃ kṛtvā" ∈ alam x a b ↔ x = .forbid) ∧
    ("alaṅkṛtya" ∈ alam x a b ↔ x = .adorn ∧ B058.prior a b) ∧
    ("alaṃ kartum" ∈ alam x a b ↔ x = .able true) := by
  cases x with
  | forbid => simp only [alam, reduceCtorEq, if_false, false_and]; decide
  | able b' => cases b' <;> simp only [alam, reduceCtorEq, if_false, false_and] <;> decide
  | adorn =>
    simp only [alam, if_true, Particles.Reading.exact_forms]
    by_cases h : B058.prior a b <;> simp only [h, if_false, if_true] <;> decide

/-! ## Accusative ṇamul with and without compounding

Each frame selects one of the examples at 53–58 before the case test.
They are alternative analyses, with no additional haste, source, injury,
contact, or other competing license. The gap endpoints are identifiers
for relevant activities, including their participants. Both are present.
A unit of two days is held fixed. The supplied lexical spellings are
śiraḥ before p and nāma after final n loss. The noun in the brow example
is the singular, cf. https://sanskritkalp.com/samskrit-shabdroop/bhroo .
For the free words we display the separate citation forms without
word-external anusvāra. The preverbs in the examples are held fixed.
-/

inductive Focus where
  | distribution | iteration | once
  deriving DecidableEq, Repr

inductive Frame where
  | clod (haste : Bool)
  | brow
  | head (painThroughout : Bool)
  | house (focus : Focus)
  | days (thirst : Bool) (before after : Nat)
  | name (point prefixed : Bool)
  deriving DecidableEq, Repr

def Frame.input (c : B060.CaseForm) : Frame → B060.Nominal
  | .clod h => {form := c, root := .grah, scene := if h then .haste else .ordinary}
  | .brow => {form := c, noun := .brow, preverb := .other}
  | .head p => {form := c, noun := .head, scene := if p then .painThroughout else .ordinary}
  | .house f => {form := c, root := .pat, preverb := .anuPra, scene := match f with
      | .distribution => .allTargets | .iteration => .repeatedAction | .once => .ordinary}
  | .days t i j => {
      form := c, noun := .days 1, root := if t then .trs else .asThrow,
      preverb := if t then .bare else .ati, beforeGap := some i, afterGap := some j}
  | .name d p => {
      form := c, noun := .nameWord, root := if d then .dis else .grah,
      preverb := if p then .aa else .bare}

def Frame.required : Frame → Bool
  | .clod h => h
  | .brow => true
  | .head p => p
  | .house f => f != .once
  | .days _ i j => i == j
  | .name d p => d == p

def Frame.source : Frame → Nat
  | .clod _ => 53 | .brow => 54 | .head _ => 55
  | .house _ => 56 | .days .. => 57 | .name .. => 58

def Frame.root : Frame → String
  | .clod _ | .name false _ => "grah"
  | .brow => "kzip"
  | .head _ => "piz"
  | .house _ => "pat"
  | .days true .. => "tfz"
  | .days false .. => "as"
  | .name true _ => "diS"

def Frame.action (f : Frame) : String :=
  let w := namul f.root
  match f with
  | .brow => "vi" ++ w
  | .house _ => "anupra" ++ w
  | .days false .. =>
    "at" ++ String.join ((B126.beforeVowel (.p .i)).map MotionLabels.spell) ++ w
  | .name _ true => "ā" ++ w
  | _ => w

def Frame.left (m : Structure) : Frame → String
  | .clod _ => if m = .compound then "loṣṭa" else Grammar.Paradigm.form "loṣṭ" .masc .acc .sg
  | .brow => if m = .compound then "bhrū" else text (B154.glide .nominal ['B','r'] 'U' 'a' ['m'])
  | .head _ => "śiraḥ"
  | .house _ => if m = .compound then "geha" else Gerund.house
  | .days .. => if m = .compound then "dvyaha" else Integration.Direct.form "dvyah" .acc .singular
  | .name .. => "nāma"

/-- Only the a + a and a + ā contacts of this inventory. -/
def join (left right : String) : String :=
  match left.toList.reverse, right.toList with
  | 'a' :: xs, 'a' :: ys => Gerund.joinAtA (String.mk xs.reverse) (String.mk ys)
  | 'a' :: xs, 'ā' :: ys =>
    String.mk xs.reverse ++ text (B128.homogeneous [] .a .short .a .long []) ++ String.mk ys
  | _, _ => left ++ right

def together (f : Frame) : List String := [join (f.left .compound) f.action]

def apart (f : Frame) (c : B060.CaseForm) : List String :=
  let w := f.action
  let n := f.left .free
  match B060.repetition (f.input c) false with
  | some .noun => Gerund.nounTokens.map Gerund.spell ++ [w]
  | some .verb => [n,w,w]
  | _ => [n,w]

def nominal (f : Frame) (c : B060.CaseForm) : List (List String) :=
  let xs := B060.nominalChoices (f.input c)
  (modes f.source xs .namul).map fun m => if m = .compound then together f else apart f c

theorem license (f : Frame) (c : B060.CaseForm) :
    B060.nominalChoices (f.input c) =
      if c = .acc ∧ f.required then [.namul] else [] := by
  cases f with
  | clod b | head b => cases b <;> cases c <;> rfl
  | brow => cases c <;> rfl
  | house q => cases q <;> cases c <;> rfl
  | name d p => cases d <;> cases p <;> cases c <;> rfl
  | days t i j =>
    cases t <;> cases c <;> by_cases h : i = j <;>
      simp [B060.nominalChoices, B060.reasons, B060.enabled, B060.nonVital,
        B060.bodyPart, B060.shared, B060.dayMeasure, Frame.input, Frame.required, h]

theorem nominal_cases (f : Frame) (c : B060.CaseForm) :
    nominal f c =
      if c = .acc ∧ f.required then [together f,apart f c] else [] := by
  simp only [nominal, license]
  split <;> cases f <;> rfl

/-- Independent check spellings in compound-first order. -/
def sample : Frame → List (List String)
  | .clod true => [["loṣṭagrāham"], ["loṣṭam","grāham"]]
  | .brow => [["bhrūvikṣepam"], ["bhruvam","vikṣepam"]]
  | .head true => [["śiraḥpeṣam"], ["śiraḥ","peṣam"]]
  | .house .distribution => [["gehānuprapātam"], ["geham","geham","anuprapātam"]]
  | .house .iteration => [["gehānuprapātam"], ["geham","anuprapātam","anuprapātam"]]
  | .days t i j =>
    if i ≠ j then [] else
      if t then [["dvyahatarṣam"], ["dvyaham","tarṣam"]]
      else [["dvyahātyāsam"], ["dvyaham","atyāsam"]]
  | .name true true => [["nāmādeśam"], ["nāma","ādeśam"]]
  | .name false false => [["nāmagrāham"], ["nāma","grāham"]]
  | _ => []

-- coverage: 3.4.53 | nominal_exact | Hurried grasping of a clod licenses loṣṭagrāham or loṣṭam grāham in the accusative even without a source reading.
-- coverage: 3.4.54 | nominal_exact | Raising the brow without pain yields both bhrūvikṣepam and the free accusative bhruvam with vikṣepam.
-- coverage: 3.4.55 | nominal_exact | In the śiras example the head must be afflicted throughout to obtain peṣam by this route.
-- coverage: 3.4.56 | nominal_exact | The two pat readings share a compound and differ in which free word doubles.
-- coverage: 3.4.57 | nominal_exact | A two-day accusative interval with ati-as or tṛṣ requires identical activity identifiers on both sides.
-- coverage: 3.4.58 | nominal_exact | Nāman licenses ā-diś or bare grah here and excludes the two exchanges of preverb.
-- connects: Panini.Batch.B060 | Panini.Batch.B154 | nominal_exact | Free accusative bhrū requires the uv alternant absent from the compound.
-- connects: Panini.Batch.B170 | Panini.Batch.B175 | nominal_exact | Ordinary ṇamul yields lengthened ā in grāham and pātam but guṇa in peṣam, deśam and tarṣam.
-- connects: Panini.Derivation.Gerund | Panini.Batch.B060 | nominal_exact | The geha distribution test and the independently inflected doubled noun apply to anu-pra-pat.
theorem nominal_exact (f : Frame) (c : B060.CaseForm) :
    nominal f c = if c = .acc then sample f else [] := by
  rw [nominal_cases]
  by_cases hc : c = .acc
  · subst c
    cases f with
    | clod b | head b => cases b <;> rfl
    | brow => rfl
    | name d p => cases d <;> cases p <;> rfl
    | house k => cases k <;> rfl
    | days t i j =>
      by_cases h : i = j
      · subst j
        simp only [Frame.required, beq_self_eq_true, and_self, sample, ne_eq,
          not_true_eq_false, if_false, if_true]
        have hi : B060.repetition ((Frame.days t i i).input .acc) false = none := by
          simp [B060.repetition, B060.distribution_iff, Frame.input]
        simp only [apart,hi]
        cases t <;> rfl
      · simp [Frame.required,sample,h]
  · simp [hc]

theorem case_recovery (f : Frame) (c : B060.CaseForm) (words : List String) :
    words ∈ nominal f c ↔
      c = .acc ∧ f.required = true ∧ (words = together f ∨ words = apart f .acc) := by
  rw [nominal_cases]
  by_cases h : c = .acc <;> cases e : f.required <;> simp [h,e]

/-- Hearing the final free word grāham leaves exactly two constructions
open in this sample. Its left neighbor resolves the ambiguity. -/
theorem graham (f : Frame) (c : B060.CaseForm) (left : String) :
    [left,"grāham"] ∈ nominal f c ↔ c = .acc ∧
      ((f = .clod true ∧ left = "loṣṭam") ∨ (f = .name false false ∧ left = "nāma")) := by
  rw [nominal_exact]
  by_cases h : c = .acc
  · cases f with
    | clod b | head b => cases b <;> simp [sample,h]
    | brow => simp [sample,h]
    | name d p => cases d <;> cases p <;> simp [sample,h]
    | house k => cases k <;> simp [sample,h]
    | days t i j => by_cases ij : i = j <;> cases t <;> simp [sample,h,ij]
  · simp [h]

theorem contrasts :
    read .bhu .silent .other "tūṣṇīṃbhāvam" =
      [(.namul,.compound),(.namul,.free)] ∧
    read .bhu .silent .other "tūṣṇīṃbhūya" = [(.ktva,.compound)] ∧
    read .kr .silent .other "tūṣṇīṃkāram" = [] ∧
    phrases .bhu .along (.response 2 1) = [] ∧
    phrases .kr .across .other = [] ∧
    read .kr (.change .dvidha) (.transition false true) "dvidhākṛtya" =
      [(.ktva,.compound)] ∧
    phrases .kr (.change .dvidha) (.transition true true) = [] ∧
    read .bhu (.tas .face true) .other "mukhatobhūtvā" = [(.ktva,.free)] ∧
    phrases .bhu (.tas .face false) .other = [] ∧
    infinitives .bhu .vid .existence false = ["bhavitum"] ∧
    infinitives .bhu .vid .other true = [] ∧
    infinitives .kr .paryapta .quantity true = [] ∧
    infinitives .kr .paryapta .capacity true = ["kartum"] ∧
    nominal (.days false 3 4) .acc = [] ∧
    nominal (.days true 3 3) .loc = [] ∧
    nominal (.name true false) .acc = [] := by
  decide

end Panini.Derivation.GerundChoices
