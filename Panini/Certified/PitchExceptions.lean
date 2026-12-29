import Panini.RuleExact
import Panini.Batch.B130
import Panini.Batch.B131
import Panini.Batch.B132
import Panini.Batch.B143

/-!
# Accent on the second member and its exceptions

The local readings follow the Kāśikāvṛtti, Puṣpā edition
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
The numbering is the project's pinned numbering. The running text at
6.2.111 supplies the final member through the end of the pāda, and
6.2.143 shifts the prescribed high vowel to its end. The bahuvrīhi
condition from 6.2.162 ends at 6.2.178, as the commentary explicitly
states. Some later rules restore a specific compound type.

Queries give an analysis and a candidate complete accent contour. The
stems are SLP1 lexical keys at the stage in question, before joining the
members by vowel sandhi. Thus naY denotes nañ whether realized as a or an,
and ud can emerge as ut. A left or right allomorph with a different vowel
count can be supplied separately. A samāsānta has a separate tier because
some rules accent the second member and others the whole compound.
Ordinary sup, glide formation and dependent svarita are subsequent steps.
Each test concerns this rule's positive instruction or its express
prohibition. Failure leaves unrelated instructions undetermined.
-/

namespace Panini.Certified.PitchExceptions
open Panini.Batch
open B132 (Pattern)

inductive Kind where
  | tat | bahu | avyaya | dvandva | otherCompound | free
  deriving DecidableEq

inductive Ending where
  | none | kap | sac | other (sound : String)
  deriving DecidableEq

def Ending.sound : Ending → String
  | .none => ""
  | .kap => "ka"
  | .sac => "a"
  | .other s => s

/-- Identity of the last formative in the second member.
The two taddhita markers here are exact, excluding homophonous
kṛtyas and differently marked secondary suffixes. -/
inductive Formation where
  | secondaryYa | secondaryYat | ac | ka | krtya | uka | isnuc | khisnuc
  | trn | ordinal | kta | otherKrt | other
  deriving DecidableEq

inductive Negation where
  | property | difference | inability | restraint | other
  deriving DecidableEq

inductive Naming where
  | descriptive | sage | otherName
  deriving DecidableEq

inductive Counting where
  | acts | things | none
  deriving DecidableEq

inductive Mention where
  | subsidiary | relatedAfter | ordinary
  deriving DecidableEq

/-- Morphological, denotational and contextual features are supplied
by the analysis, independently of any proposed pitch. A name referred
to in the second member and use of the compound itself as a name are
separate. The first member's natural contour is needed only on branches
preserving it. It may include a svarita and is checked for length
and an independent accent, as the Kāśikā on 6.2.1 denies an event
of retention for a wholly low first member. -/
structure Form where
  left : String
  right : String
  kind : Kind := .tat
  first : String := left
  second : String := right
  ending : Ending := .none
  old : Pattern := []
  formation : Formation := .other
  negation : Negation := .other
  purpose : Bool := false
  reproach : Bool := false
  rightName : Bool := false
  naming : Naming := .descriptive
  vedic : Bool := false
  count : Counting := .none
  numeral : Bool := false
  barrier : Bool := false
  ownLimb : Bool := false
  indeclinable : Bool := false
  direction : Bool := false
  firstNistha : Bool := false
  firstPrefixed : Bool := false
  comparison : Bool := false
  species : Bool := false
  covering : Bool := false
  timeWord : Bool := false
  manyOfRight : Bool := false
  fixed : Bool := false
  bilateral : Bool := false
  plough : Bool := false
  superposed : Bool := false
  subordinate : Bool := false
  mention : Mention := .ordinary
  implicitVerb : Bool := false
  hidden : Bool := false
  censure : Bool := false

structure Ask where
  f : Form
  out : Pattern

/-! ## Operations on the vowel tier

Positions are one-based. The executable path first finds the actual
vowels, applies the clearing and marking operation to them and projects
their tones. The specification gives the two flank lengths of an acute.
-/

def seats (s : String) : List B130.Seat :=
  (B131.nuclei s).map fun c => (c, .anudatta)

def tier (f : Form) := seats f.first ++ seats f.second ++ seats f.ending.sound

def front (f : Form) := B143.vowels f.first
def middle (f : Form) := B143.vowels f.second
def stem (f : Form) := front f + middle f
def total (f : Form) := stem f + B143.vowels f.ending.sound

theorem lengthSeats (s : String) : (seats s).length = B143.vowels s := by
  rw [seats,List.length_map]
  rfl

theorem lengthTier (f : Form) : (tier f).length = total f := by
  simp [tier, lengthSeats, total, stem, front, middle, Nat.add_assoc]

def tone (v : B130.Seat) : B132.Tone :=
  match v.2 with
  | .udatta => .udatta
  | .svarita => .svarita
  | .anudatta => .low

theorem project (xs : List B130.Seat) (i : Nat) (h : i < xs.length) :
    (B130.place .acute i xs).map tone = B132.acute i (xs.length - (i+1)) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons v vs ih =>
    cases i with
    | zero =>
      have low (ys : List B130.Seat) :
          (ys.map B130.lower).map tone = List.replicate ys.length .low := by
        induction ys with
        | nil => rfl
        | cons y ys hys =>
          simp only [List.map_cons, List.length_cons, List.replicate_succ, hys]
          rfl
      simp only [B130.place, List.map_cons, low, List.length_cons, Nat.add_sub_cancel]
      rfl
    | succ i =>
      have hi : i < vs.length := Nat.lt_of_succ_lt_succ h
      simp only [B130.place, List.map_cons, ih _ hi, List.length_cons,
        Nat.add_sub_add_right, B132.acute, B132.lows, List.replicate_succ]
      rfl

def mark (q : Ask) (n : Nat) :=
  match n with
  | 0 => false
  | i + 1 => decide (i < (tier q.f).length) &&
      q.out == (B130.place .acute i (tier q.f)).map tone

def High (q : Ask) (n : Nat) : Prop :=
  0 < n ∧ n ≤ total q.f ∧ q.out = B132.acute (n - 1) (total q.f - n)

theorem mark_iff (q : Ask) (n : Nat) : mark q n = true ↔ High q n := by
  cases n with
  | zero => simp [mark, High]
  | succ i =>
    by_cases h : i < (tier q.f).length
    · simp [mark, h, project _ _ h, High, ← lengthTier]
      exact fun _ => h
    · simp [mark, h, High, ← lengthTier]
      exact fun h' => (h h').elim

def leftEdge (q : Ask) := mark q (seats q.f.first).length
def endMember (q : Ask) :=
  !(seats q.f.second).isEmpty &&
  mark q (seats q.f.first ++ seats q.f.second).length
def endCompound (q : Ask) := mark q (tier q.f).length

def LeftEdge (q : Ask) := High q (front q.f)
def EndMember (q : Ask) := middle q.f ≠ 0 ∧ High q (stem q.f)
def EndCompound (q : Ask) := High q (total q.f)

theorem left_iff (q : Ask) : leftEdge q = true ↔ LeftEdge q := by
  simp [leftEdge, LeftEdge, mark_iff, front, lengthSeats]

theorem member_iff (q : Ask) : endMember q = true ↔ EndMember q := by
  simp [endMember, EndMember, mark_iff, stem, front, middle, ← lengthSeats]

theorem compound_iff (q : Ask) : endCompound q = true ↔ EndCompound q := by
  rw [endCompound, lengthTier, mark_iff]
  rfl

def keep (q : Ask) :=
  q.f.old.length == (seats q.f.first).length &&
  q.f.old.any (· != .low) &&
  q.out == q.f.old ++ B132.lows (seats q.f.second ++ seats q.f.ending.sound).length

def Keep (q : Ask) : Prop :=
  q.f.old.length = front q.f ∧ (∃ t ∈ q.f.old, t ≠ .low) ∧
  ∃ tail : Pattern, q.out = q.f.old ++ tail ∧
    tail.length = middle q.f + B143.vowels q.f.ending.sound ∧ ∀ t ∈ tail, t = .low

theorem keep_iff (q : Ask) : keep q = true ↔ Keep q := by
  simp [keep, Keep, front, middle, lengthSeats, B132.lows, ← List.eq_replicate_iff,
    List.any_eq_true, and_assoc]

def joined (f : Form) := f.kind != .free
def Joined (f : Form) := f.kind ≠ .free
theorem joined_iff (f : Form) : joined f = true ↔ Joined f := by
  simp [joined, Joined]

def neg (f : Form) := joined f && f.left == "naY"
def Neg (f : Form) := Joined f ∧ f.left = "naY"
theorem neg_iff (f : Form) : neg f = true ↔ Neg f := by simp [neg, Neg, joined_iff]

def bh (f : Form) := f.kind == .bahu
def tp (f : Form) := f.kind == .tat
theorem bh_iff (f : Form) : bh f = true ↔ f.kind = .bahu := by simp [bh]
theorem tp_iff (f : Form) : tp f = true ↔ f.kind = .tat := by simp [tp]

/-! ## Nañ as first member -/


def negativeYa (q : Ask) :=
  neg q.f && q.f.negation == .property && !q.f.purpose &&
  [Formation.secondaryYa, .secondaryYat].contains q.f.formation && endMember q

def NegativeYa (q : Ask) : Prop :=
  Neg q.f ∧ q.f.negation = .property ∧ q.f.purpose = false ∧
    (q.f.formation = .secondaryYa ∨ q.f.formation = .secondaryYat) ∧ EndMember q

-- coverage: 6.2.156 | exactYa | Give secondary ya and yat final udātta after nañ denying the property unless the secondary sense is purpose.
-- reading: 6.2.156 | exactYa | Kāśikā carries guṇapratiṣedha and taddhita, distinguishing pādya and the differently marked Vāmadevya. | Lexical members, exact suffix, purpose relation and the scope of negation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactYa : RuleExact "6.2.156" negativeYa NegativeYa := by
  refine ⟨?_, ⟨⟨{left := "naY", right := "dantya", formation := .secondaryYat, negation := .property}, [.low,.low,.udatta]⟩, rfl⟩,
    ⟨⟨{left := "naY", right := "pAdya", formation := .secondaryYat, negation := .property, purpose := true}, [.low,.low,.udatta]⟩, rfl⟩⟩
  intro q
  simp [negativeYa, NegativeYa, neg_iff, member_iff, and_assoc]

def acKa (f : Form) :=
  neg f && [Formation.ac,.ka].contains f.formation

def AcKa (f : Form) : Prop :=
  Neg f ∧ (f.formation = .ac ∨ f.formation = .ka)

theorem acKa_iff (f : Form) : acKa f = true ↔ AcKa f := by
  simp [acKa, AcKa, neg_iff]

def inability (q : Ask) :=
  acKa q.f && q.f.negation == .inability && endMember q

def Inability (q : Ask) : Prop :=
  AcKa q.f ∧ q.f.negation = .inability ∧ EndMember q

-- coverage: 6.2.157 | exactUnable | Give final accent to ac and ka derivatives after nañ expressing incapacity.
-- reading: 6.2.157 | exactUnable | Kāśikā and Nyāsa contrast inability to cook with abstention under a vow. | Compound analysis, affix identity and semantic interpretation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactUnable : RuleExact "6.2.157" inability Inability := by
  refine ⟨?_, ⟨⟨{left := "naY", right := "paca", formation := .ac, negation := .inability}, [.low,.low,.udatta]⟩, rfl⟩,
    ⟨⟨{left := "naY", right := "paca", formation := .ac, negation := .restraint}, [.low,.low,.udatta]⟩, rfl⟩⟩
  intro q
  simp [inability, Inability, acKa_iff, member_iff, and_assoc]

def abuse (q : Ask) := acKa q.f && q.f.reproach && endMember q

def Abuse (q : Ask) : Prop := AcKa q.f ∧ q.f.reproach = true ∧ EndMember q

-- coverage: 6.2.158 | exactAbuse | Give final accent to ac and ka derivatives after nañ used in reproach even when the person is capable.
-- reading: 6.2.158 | exactAbuse | Kāśikā retains both affix classes while changing the semantic condition to ākrośa. | Compound analysis, actual suffix and pragmatic use. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactAbuse : RuleExact "6.2.158" abuse Abuse := by
  refine ⟨?_, ⟨⟨{left := "naY", right := "vikzipa", formation := .ka, reproach := true}, B132.acute 3 0⟩, rfl⟩,
    ⟨⟨{left := "naY", right := "paca", formation := .ac, negation := .inability}, B132.acute 2 0⟩, rfl⟩⟩
  intro q
  simp [abuse, Abuse, acKa_iff, member_iff, and_assoc]

def insultName (q : Ask) :=
  neg q.f && q.f.reproach && q.f.rightName && endMember q

def InsultName (q : Ask) : Prop :=
  Neg q.f ∧ q.f.reproach = true ∧ q.f.rightName = true ∧ EndMember q

-- coverage: 6.2.159 | exactName | Accent the final vowel of a name following nañ in reproach.
-- reading: 6.2.159 | exactName | Kāśikā retains ākrośa and allows names such as Devadatta independently of ac and ka. | Name use of the second member and the speaker's reproach. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactName : RuleExact "6.2.159" insultName InsultName := by
  refine ⟨?_, ⟨⟨{left := "naY", right := "devadatta", rightName := true, reproach := true}, B132.acute 4 0⟩, rfl⟩,
    ⟨⟨{left := "naY", right := "devadatta", rightName := true}, B132.acute 4 0⟩, rfl⟩⟩
  intro q
  simp [insultName, InsultName, neg_iff, member_iff, and_assoc]

/-- The Puṣpā cārvādi list includes kriyamāṇa in its name group.
Anaṅgamejaya and akasmāt are themselves second members, so the
outer negative is a second nañ. For uka the affix class includes
ukañ as in āgāmuka, as explained by the Nyāsa.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.160.htm -/
def alwaysCaru :=
  ["cAru","sADu","yODika","anaNgamejaya","vadAnya","akasmAt",
   "vikAra","sadfSa","vikArasadfSa","gfhapati","gfhapatika"]

def namedCaru :=
  ["vartamAna","varDamAna","tvaramARa","DriyamARa","kriyamARa",
   "rocamAna","SoBamAna"]

def charu (f : Form) :=
  [Formation.krtya,.uka,.isnuc,.khisnuc].contains f.formation ||
    alwaysCaru.contains f.right || (f.rightName && namedCaru.contains f.right) ||
    (f.vedic && ["rAjan","ahan"].contains f.right)

def Charu (f : Form) : Prop :=
  (f.formation = .krtya ∨ f.formation = .uka ∨ f.formation = .isnuc ∨
    f.formation = .khisnuc) ∨ f.right ∈ alwaysCaru ∨
    (f.rightName = true ∧ f.right ∈ namedCaru) ∨
    (f.vedic = true ∧ (f.right = "rAjan" ∨ f.right = "ahan"))

theorem charu_iff (f : Form) : charu f = true ↔ Charu f := by
  simp [charu, Charu, or_assoc]

def negativeCaru (q : Ask) := neg q.f && charu q.f && endMember q

def NegativeCaru (q : Ask) : Prop := Neg q.f ∧ Charu q.f ∧ EndMember q

-- coverage: 6.2.160 | exactCaru | Give final accent after nañ to kṛtya, uka, iṣṇuc including khiṣṇuc, and the cārvādi class with its name and Vedic restrictions.
-- reading: 6.2.160 | exactCaru | Puṣpā Kāśikā includes separate and joined vikāra and sadṛśa, seven names, Vedic rājan and ahan and the two nested negatives. | Analyzed suffix or lexical key, name status of the second member and register. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactCaru : RuleExact "6.2.160" negativeCaru NegativeCaru := by
  refine ⟨?_, ⟨⟨{left := "naY", right := "rAjan", vedic := true}, B132.acute 2 0⟩, rfl⟩,
    ⟨⟨{left := "naY", right := "rAjan"}, B132.acute 2 0⟩, rfl⟩⟩
  intro q
  simp [negativeCaru, NegativeCaru, neg_iff, charu_iff, member_iff, and_assoc]

example : negativeCaru ⟨{left := "naY", right := "akasmAt"}, B132.acute 3 0⟩ = true ∧
    negativeCaru ⟨{left := "naY", right := "kasmAt"}, B132.acute 2 0⟩ = false ∧
    negativeCaru ⟨{left := "naY", right := "kriyamARa", rightName := true}, B132.acute 4 0⟩ = true :=
  ⟨rfl,rfl,rfl⟩

def negativeChoice (q : Ask) :=
  neg q.f && (q.f.formation == .trn || ["anna","tIkzRa","Suci"].contains q.f.right) &&
    (endMember q || leftEdge q)

def NegativeChoice (q : Ask) : Prop :=
  Neg q.f ∧ (q.f.formation = .trn ∨ q.f.right = "anna" ∨ q.f.right = "tIkzRa" ∨
    q.f.right = "Suci") ∧ (EndMember q ∨ LeftEdge q)

-- coverage: 6.2.161 | exactTrn | Offer final accent or the accent of nañ with tṛn derivatives, anna, tīkṣṇa and śuci.
-- reading: 6.2.161 | exactTrn | Kāśikā gives the indeclinable accent on the monosyllabic first member in the alternative. | Actual derivational suffix, lexical head and pre-sandhi members. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactTrn : RuleExact "6.2.161" negativeChoice NegativeChoice := by
  refine ⟨?_, ⟨⟨{left := "naY", right := "Suci"}, [.udatta,.low,.low]⟩, rfl⟩,
    ⟨⟨{left := "naY", right := "Suci"}, [.low,.udatta,.low]⟩, rfl⟩⟩
  intro q
  simp [negativeChoice, NegativeChoice, neg_iff, member_iff, left_iff, and_assoc]

/-! ## Bahuvrīhi -/


def orderActs (q : Ask) :=
  bh q.f && ["idam","etad","tad"].contains q.f.left &&
    (q.f.right == "praTama" || q.f.formation == .ordinal) &&
    q.f.count == .acts && endMember q

def OrderActs (q : Ask) : Prop :=
  q.f.kind = .bahu ∧ (q.f.left = "idam" ∨ q.f.left = "etad" ∨ q.f.left = "tad") ∧
    (q.f.right = "praTama" ∨ q.f.formation = .ordinal) ∧ q.f.count = .acts ∧ EndMember q

-- coverage: 6.2.162 | exactCount | In bahuvrīhi counting acts after idam, etad or tad give final accent to prathama or any pūraṇa derivative, before any kap.
-- reading: 6.2.162 | exactCount | Kāśikā excludes counts of things and qualitative primacy and locates accent on the member even before kap. | Compound class, demonstrative identity, ordinal derivation and interpretation of the count. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactCount : RuleExact "6.2.162" orderActs OrderActs := by
  refine ⟨?_, ⟨⟨{left := "idam", right := "praTama", kind := .bahu, count := .acts, ending := .kap}, B132.acute 4 1⟩, rfl⟩,
    ⟨⟨{left := "idam", right := "praTama", kind := .bahu, count := .things}, B132.acute 4 0⟩, rfl⟩⟩
  intro q
  simp [orderActs, OrderActs, bh_iff, member_iff, and_assoc]

def breast (f : Form) := bh f && f.numeral && f.right == "stana"

def Breast (f : Form) : Prop := f.kind = .bahu ∧ f.numeral = true ∧ f.right = "stana"

theorem breast_iff (f : Form) : breast f = true ↔ Breast f := by
  simp [breast, Breast, bh_iff, and_assoc]

def numeralStana (q : Ask) := breast q.f && endMember q

def NumeralStana (q : Ask) : Prop := Breast q.f ∧ EndMember q

-- coverage: 6.2.163 | exactStana | Accent the end of stana after a numeral in a bahuvrīhi.
-- reading: 6.2.163 | exactStana | Kāśikā supplies the general prescription before the Vedic variant in 6.2.164. | The independent saṃkhyā designation, compound class and second member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactStana : RuleExact "6.2.163" numeralStana NumeralStana := by
  refine ⟨?_, ⟨⟨{left := "dvi", right := "stana", kind := .bahu, numeral := true}, B132.acute 2 0⟩, rfl⟩,
    ⟨⟨{left := "dvi", right := "Siras", kind := .bahu, numeral := true}, B132.acute 2 0⟩, rfl⟩⟩
  intro q
  simp [numeralStana, NumeralStana, breast_iff, member_iff]

def vedicStana (q : Ask) :=
  q.f.vedic && breast q.f && (endMember q || keep q)

def VedicStana (q : Ask) : Prop :=
  q.f.vedic = true ∧ Breast q.f ∧ (EndMember q ∨ Keep q)

-- coverage: 6.2.164 | exactVedicStana | Add a first-member retention option to numeral plus stana in a Vedic bahuvrīhi.
-- reading: 6.2.164 | exactVedicStana | Kāśikā preserves the construction of 6.2.163 and illustrates both contours on dvi and catur. | Numeral designation, compound structure, register and the first member's lexical contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactVedicStana : RuleExact "6.2.164" vedicStana VedicStana := by
  refine ⟨?_, ⟨⟨{left := "dvi", right := "stana", kind := .bahu, numeral := true, vedic := true, old := [.udatta]}, B132.acute 0 2⟩, rfl⟩,
    ⟨⟨{left := "dvi", right := "stana", kind := .bahu, numeral := true, old := [.udatta]}, B132.acute 0 2⟩, rfl⟩⟩
  intro q
  simp [vedicStana, VedicStana, breast_iff, member_iff, keep_iff, and_assoc]

def namePair (q : Ask) :=
  bh q.f && q.f.naming != .descriptive &&
    ((q.f.right == "mitra" && q.f.naming != .sage) || q.f.right == "ajina") &&
    endMember q

def NamePair (q : Ask) : Prop :=
  q.f.kind = .bahu ∧
    ((q.f.right = "mitra" ∧ q.f.naming = .otherName) ∨
     (q.f.right = "ajina" ∧ (q.f.naming = .sage ∨ q.f.naming = .otherName))) ∧ EndMember q

-- coverage: 6.2.165 | exactNamePair | Give final udātta to mitra and ajina in bahuvrīhi names, excluding mitra in names of seers.
-- reading: 6.2.165 | exactNamePair | Kāśikā incorporates the ṛṣi exception only for mitra, illustrated by Viśvāmitra. | Compound category and use as a description, seer's name or other name. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactNamePair : RuleExact "6.2.165" namePair NamePair := by
  refine ⟨?_, ⟨⟨{left := "deva", right := "mitra", kind := .bahu, naming := .otherName}, B132.acute 3 0⟩, rfl⟩,
    ⟨⟨{left := "viSvA", right := "mitra", kind := .bahu, naming := .sage}, B132.acute 3 0⟩, rfl⟩⟩
  intro q
  cases h : q.f.naming <;> simp [namePair, NamePair, h, bh_iff, member_iff, and_assoc]

def separator (q : Ask) :=
  bh q.f && q.f.barrier && q.f.right == "antara" && endMember q

def Separator (q : Ask) : Prop :=
  q.f.kind = .bahu ∧ q.f.barrier = true ∧ q.f.right = "antara" ∧ EndMember q

-- coverage: 6.2.166 | exactSeparator | Accent the last vowel of antara in a bahuvrīhi when its first member is an intervening object.
-- reading: 6.2.166 | exactSeparator | Kāśikā contrasts a cloth separating things with antara denoting mere difference. | Compound type, lexical second member and semantic role as separator. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactSeparator : RuleExact "6.2.166" separator Separator := by
  refine ⟨?_, ⟨⟨{left := "vastra", right := "antara", kind := .bahu, barrier := true}, B132.acute 4 0⟩, rfl⟩,
    ⟨⟨{left := "Atman", right := "antara", kind := .bahu}, B132.acute 4 0⟩, rfl⟩⟩
  intro q
  simp [separator, Separator, bh_iff, member_iff, and_assoc]

/-! The body-part classification uses the technical adravādi sense
of svāṅga, as the Kāśikā on 6.2.167 specifies. The special rules
operate inside that domain. -/

def face (f : Form) := bh f && f.right == "muKa" && f.ownLimb
def Face (f : Form) := f.kind = .bahu ∧ f.right = "muKa" ∧ f.ownLimb = true

theorem face_iff (f : Form) : face f = true ↔ Face f := by
  simp [face, Face, bh_iff, and_assoc]

def faceHigh (q : Ask) := face q.f && endMember q
def FaceHigh (q : Ask) := Face q.f ∧ EndMember q

-- coverage: 6.2.167 | exactFace | Accent the final vowel of anatomical mukha in a bahuvrīhi.
-- reading: 6.2.167 | exactFace | Kāśikā uses the adravādi definition of svāṅga, prior to the following exceptions. | Compound analysis and the classification independently assigned under the svāṅga definition. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactFace : RuleExact "6.2.167" faceHigh FaceHigh := by
  refine ⟨?_, ⟨⟨{left := "gOra", right := "muKa", kind := .bahu, ownLimb := true}, B132.acute 3 0⟩, rfl⟩,
    ⟨⟨{left := "dIrGa", right := "muKa", kind := .bahu}, B132.acute 3 0⟩, rfl⟩⟩
  intro q
  simp [faceHigh, FaceHigh, face_iff, member_iff]

def excludes (f : Form) :=
  f.indeclinable || f.direction ||
    ["go","mahat","sTUla","muzwi","pfTu","vatsa"].contains f.left

def Excludes (f : Form) : Prop :=
  f.indeclinable = true ∨ f.direction = true ∨ f.left = "go" ∨ f.left = "mahat" ∨
  f.left = "sTUla" ∨ f.left = "muzwi" ∨ f.left = "pfTu" ∨ f.left = "vatsa"

theorem excludes_iff (f : Form) : excludes f = true ↔ Excludes f := by
  simp [excludes, Excludes, or_assoc]

def prohibitedFace (q : Ask) := face q.f && excludes q.f && keep q
def ProhibitedFace (q : Ask) := Face q.f ∧ Excludes q.f ∧ Keep q

-- coverage: 6.2.168 | exactBlocked | Preserve first-member accent instead of assigning final accent to anatomical mukha after indeclinables, direction words and six specified bases.
-- reading: 6.2.168 | exactBlocked | Kāśikā gives this prohibition priority even for go, muṣṭi and vatsa as standards of comparison. | Anatomical use, indeclinability, direction sense, first-member identity and lexical tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactBlocked : RuleExact "6.2.168" prohibitedFace ProhibitedFace := by
  refine ⟨?_, ⟨⟨{left := "go", right := "muKa", kind := .bahu, ownLimb := true, comparison := true, old := [.udatta]}, B132.acute 0 2⟩, rfl⟩,
    ⟨⟨{left := "go", right := "muKa", kind := .bahu, ownLimb := true, comparison := true, old := [.udatta]}, B132.acute 2 0⟩, rfl⟩⟩
  intro q
  simp [prohibitedFace, ProhibitedFace, face_iff, excludes_iff, keep_iff, and_assoc]

/-- Restoration of first-member accent can itself give two choices
under 6.2.110 for a prefixed niṣṭhā. Thus a single switch between
final and inherited accent would lose a contour of prakṣālitamukha. -/
def choices (q : Ask) :=
  face q.f && !excludes q.f && (q.f.firstNistha || q.f.comparison) &&
    (endMember q || keep q || (q.f.firstNistha && q.f.firstPrefixed && leftEdge q))

def Choices (q : Ask) : Prop :=
  Face q.f ∧ ¬Excludes q.f ∧ (q.f.firstNistha = true ∨ q.f.comparison = true) ∧
    (EndMember q ∨ Keep q ∨
      (q.f.firstNistha = true ∧ q.f.firstPrefixed = true ∧ LeftEdge q))

-- coverage: 6.2.169 | exactFaces | After niṣṭhā or a comparison standard allow final and inherited accent on a mukha bahuvrīhi, including the additional first-member option for prefixed niṣṭhā.
-- reading: 6.2.169 | exactFaces | Kāśikā combines 6.2.110 with the priority of 6.2.168 and explicitly gives three readings of prakṣālitamukha. | Technical niṣṭhā, preverb history, comparison, body-part use, lexical tones and exclusion features. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactFaces : RuleExact "6.2.169" choices Choices := by
  refine ⟨?_, ⟨⟨{left := "siMha", right := "muKa", kind := .bahu, ownLimb := true, comparison := true}, B132.acute 3 0⟩, rfl⟩,
    ⟨⟨{left := "go", right := "muKa", kind := .bahu, ownLimb := true, comparison := true}, B132.acute 2 0⟩, rfl⟩⟩
  intro q
  have h : excludes q.f = false ↔ ¬Excludes q.f := by rw [← excludes_iff]; simp
  simp [choices, Choices, face_iff, h, member_iff, keep_iff, left_iff, and_assoc, or_assoc]

def washed : Form :=
  {left := "prakzAlita", right := "muKa", kind := .bahu, ownLimb := true,
   firstNistha := true, firstPrefixed := true, old := B132.acute 0 3}

example : choices ⟨washed, B132.acute 0 5⟩ = true ∧
    choices ⟨washed, B132.acute 3 2⟩ = true ∧
    choices ⟨washed, B132.acute 5 0⟩ = true ∧
    choices ⟨washed, B132.acute 2 3⟩ = false := ⟨rfl,rfl,rfl,rfl⟩


/-- The Kāśikā on 6.2.170 explicitly refers back to the third
chapter. We take the eleven lexical keys printed at 3.1.18, with tṛpta
as the key for the third entry. The illustrative compound in the gloss
on 6.2.170 reads tṛpra-jāta. That variant can be recorded in first,
while keeping the list's reading for left.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/ -/
def sukhaGroup := ["suKa","duHKa","tfpta","gahana","kfcCra","asra",
  "alIka","pratIpa","karuRa","kfpaRa","soQa"]

def ktaSource (f : Form) :=
  bh f && f.formation == .kta &&
  ((f.species && !f.covering) || f.timeWord || sukhaGroup.contains f.left)

def KtaSource (f : Form) : Prop :=
  f.kind = .bahu ∧ f.formation = .kta ∧
    ((f.species = true ∧ f.covering = false) ∨ f.timeWord = true ∨ f.left ∈ sukhaGroup)

theorem ktaSource_iff (f : Form) : ktaSource f = true ↔ KtaSource f := by
  simp [ktaSource, KtaSource, bh_iff, and_assoc, or_assoc]

def ktaEnd (q : Ask) :=
  ktaSource q.f && !["kfta","mita","pratipanna"].contains q.f.right && endMember q

def KtaEnd (q : Ask) : Prop :=
  KtaSource q.f ∧ q.f.right ≠ "kfta" ∧ q.f.right ≠ "mita" ∧
    q.f.right ≠ "pratipanna" ∧ EndMember q

-- coverage: 6.2.170 | exactKta | In bahuvrīhi accent the end of kta after a non-covering class term, time term or sukhādi member, excluding kṛta, mita and pratipanna.
-- reading: 6.2.170 | exactKta | Kāśikā restricts the covering exclusion to jāti and refers to the eleven sukhādi keys of 3.1.18, prior to the jāta option. | Compound kind, first member's denotation and lexical identity, kta analysis and participial key. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactKta : RuleExact "6.2.170" ktaEnd KtaEnd := by
  refine ⟨?_, ⟨⟨{left := "surA", right := "pIta", kind := .bahu, formation := .kta, species := true}, B132.acute 3 0⟩, rfl⟩,
    ⟨⟨{left := "vastra", right := "Canna", kind := .bahu, formation := .kta, species := true, covering := true}, B132.acute 3 0⟩, rfl⟩⟩
  intro q
  simp [ktaEnd, KtaEnd, ktaSource_iff, member_iff, and_assoc]

def born (q : Ask) :=
  ktaSource q.f && q.f.right == "jAta" && (endMember q || keep q)

def Born (q : Ask) : Prop :=
  KtaSource q.f ∧ q.f.right = "jAta" ∧ (EndMember q ∨ Keep q)

-- coverage: 6.2.171 | exactBorn | Offer retention alongside final accent in the jāta subcase of the preceding kta rule.
-- reading: 6.2.171 | exactBorn | Kāśikā and Nyāsa vary the previously obligatory accent in the three inherited environments. | The same kta and first-member analyses with the lexical first-member tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactBorn : RuleExact "6.2.171" born Born := by
  refine ⟨?_, ⟨⟨{left := "danta", right := "jAta", kind := .bahu, formation := .kta, species := true, old := [.udatta,.low]}, B132.acute 0 3⟩, rfl⟩,
    ⟨⟨{left := "putra", right := "jAta", kind := .bahu, formation := .kta}, B132.acute 3 0⟩, rfl⟩⟩
  intro q
  simp [born, Born, ktaSource_iff, member_iff, keep_iff, and_assoc]

example : born ⟨{left := "tfpta", first := "tfpra", right := "jAta", kind := .bahu, formation := .kta}, B132.acute 3 0⟩ = true := rfl

/-! ## Compound-final affixes and bahu

In these rules the right member and its samāsānta are separate in the
input. The first operation includes the latter. The next two intervene
specifically for kap. The case of a monosyllabic short-final second
member is decisive for distinguishing the two pre-kap operations.
-/

def aSu (f : Form) := bh f && ["naY","su"].contains f.left
def ASu (f : Form) := f.kind = .bahu ∧ (f.left = "naY" ∨ f.left = "su")

theorem aSu_iff (f : Form) : aSu f = true ↔ ASu f := by
  simp [aSu, ASu, bh_iff]

def lastWithEnding (q : Ask) := aSu q.f && endCompound q
def LastWithEnding (q : Ask) := ASu q.f ∧ EndCompound q

-- coverage: 6.2.172 | exactWithEnding | Give the whole bahuvrīhi final udātta after nañ or su, including any samāsānta.
-- reading: 6.2.172 | exactWithEnding | Kāśikā makes the compound the target, including anṛca, before special member and kap overrides. | Analysis of both members and any actual compound-final suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactWithEnding : RuleExact "6.2.172" lastWithEnding LastWithEnding := by
  refine ⟨?_, ⟨⟨{left := "naY", first := "an", right := "fc", kind := .bahu, ending := .other "a"}, B132.acute 2 0⟩, rfl⟩,
    ⟨⟨{left := "naY", first := "an", right := "fc", kind := .bahu, ending := .other "a"}, B132.acute 1 1⟩, rfl⟩⟩
  intro q
  simp [lastWithEnding, LastWithEnding, aSu_iff, compound_iff]

def beforeKap (q : Ask) :=
  aSu q.f && q.f.ending == .kap && endMember q

def BeforeKap (q : Ask) : Prop :=
  ASu q.f ∧ q.f.ending = .kap ∧ EndMember q

-- coverage: 6.2.173 | exactKap | Move the accent to the last vowel before kap in a nañ or su bahuvrīhi.
-- reading: 6.2.173 | exactKap | Kāśikā selects the second member before kap, prior to the short-final override. | Technical kap identity and both members before that suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactKap : RuleExact "6.2.173" beforeKap BeforeKap := by
  refine ⟨?_, ⟨⟨{left := "su", right := "kumArI", kind := .bahu, ending := .kap}, B132.acute 3 1⟩, rfl⟩,
    ⟨⟨{left := "su", right := "kumArI", kind := .bahu, ending := .kap}, B132.acute 4 0⟩, rfl⟩⟩
  intro q
  simp [beforeKap, BeforeKap, aSu_iff, member_iff, and_assoc]

def shortEnd (f : Form) := f.second.toList.getLast?.any B131.isShort

def ShortEnd (f : Form) : Prop :=
  ∃ xs v, f.second.toList = xs ++ [v] ∧ v ∈ "aiufx".toList

theorem short_iff (f : Form) : shortEnd f = true ↔ ShortEnd f := by
  have h : shortEnd f = true ↔
      ∃ v, f.second.toList.getLast? = some v ∧ v ∈ "aiufx".toList := by
    unfold shortEnd
    cases f.second.toList.getLast? <;> simp [B131.isShort]
  rw [h]
  simp only [List.getLast?_eq_some_iff, ShortEnd]
  constructor
  · rintro ⟨v,⟨xs,e⟩,hv⟩
    exact ⟨xs,v,e,hv⟩
  · rintro ⟨xs,v,e,hv⟩
    exact ⟨v,⟨xs,e⟩,hv⟩

/-- A short-final second member necessarily has at least one vowel.
The Nyāsa specifies the final vowel of kap in ajñaka and sujñaka
when the second member has no preceding vowel of its own.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.174.htm -/
def retreat (q : Ask) :=
  if 1 < (seats q.f.second).length then
    mark q ((seats q.f.first ++ seats q.f.second).length - 1)
  else endCompound q

def Retreat (q : Ask) : Prop :=
  (1 < middle q.f ∧ High q (stem q.f - 1)) ∨
  (middle q.f ≤ 1 ∧ EndCompound q)

theorem retreat_iff (q : Ask) : retreat q = true ↔ Retreat q := by
  by_cases h : 1 < middle q.f
  · have e : 1 < (seats q.f.second).length := by rw [lengthSeats]; exact h
    rw [retreat,if_pos e,mark_iff]
    simp only [Retreat, h, Nat.not_le.mpr h, stem, true_and,
      false_and, or_false, List.length_append, lengthSeats]
    rfl
  · have e : ¬ 1 < (seats q.f.second).length := by rw [lengthSeats]; exact h
    simp [retreat, e, Retreat, h, Nat.le_of_not_lt h, compound_iff]

def shortKap (q : Ask) :=
  aSu q.f && q.f.ending == .kap && shortEnd q.f && retreat q

def ShortKap (q : Ask) : Prop :=
  ASu q.f ∧ q.f.ending = .kap ∧ ShortEnd q.f ∧ Retreat q

-- coverage: 6.2.174 | exactShort | For a short-final second member before kap after nañ or su accent its penult, falling back to the compound end for a monosyllable.
-- reading: 6.2.174 | exactShort | Kāśikā and Nyāsa take repeated pūrva as excluding the 6.2.173 site even in ajñaka and sujñaka. | Bahuvrīhi analysis, kap identity and actual sound sequence of the member preceding kap. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactShort : RuleExact "6.2.174" shortKap ShortKap := by
  refine ⟨?_, ⟨⟨{left := "su", right := "yava", kind := .bahu, ending := .kap}, B132.acute 1 2⟩, rfl⟩,
    ⟨⟨{left := "su", right := "jYa", kind := .bahu, ending := .kap}, B132.acute 1 1⟩, rfl⟩⟩
  intro q
  simp [shortKap, ShortKap, aSu_iff, short_iff, retreat_iff, and_assoc]

example : shortKap ⟨{left := "naY", right := "jYa", kind := .bahu, ending := .kap}, B132.acute 2 0⟩ = true := rfl


/-- The transfer concerns four instructions. Test each instruction
before external conflicts, including the guṇādi prohibition. The query
identifies which prescription's extension is being tested, not whether
that prescription applies or which accent will result. For instance
the base prescription can be copied even when the special kap rule
will subsequently defeat it. The Nyāsa expressly includes 6.2.116.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.175.htm -/
inductive Prescription where
  | jara | general | kap | shortKap
  deriving DecidableEq

structure Transfer where
  rule : Prescription
  q : Ask

def jara (q : Ask) :=
  bh q.f && q.f.left == "naY" && ["jara","mara","mitra","mfta"].contains q.f.right &&
    !(seats q.f.second).isEmpty && mark q ((seats q.f.first).length + 1)

def asNegative (q : Ask) : Ask := {q with f := {q.f with left := "naY"}}

def copyRule (t : Transfer) :=
  t.q.f.left == "bahu" && t.q.f.manyOfRight &&
  match t.rule with
  | .jara => jara (asNegative t.q)
  | .general => lastWithEnding (asNegative t.q)
  | .kap => beforeKap (asNegative t.q)
  | .shortKap => shortKap (asNegative t.q)

def CopyRule (t : Transfer) : Prop :=
  let q := t.q
  q.f.left = "bahu" ∧ q.f.manyOfRight = true ∧ q.f.kind = .bahu ∧
  match t.rule with
  | .jara => (q.f.right = "jara" ∨ q.f.right = "mara" ∨ q.f.right = "mitra" ∨ q.f.right = "mfta") ∧
      middle q.f ≠ 0 ∧ High q (front q.f + 1)
  | .general => EndCompound q
  | .kap => q.f.ending = .kap ∧ EndMember q
  | .shortKap => q.f.ending = .kap ∧ ShortEnd q.f ∧ Retreat q

-- coverage: 6.2.175 | exactTransfer | Transfer the four nañ prescriptions to bahu expressing multiplicity of the second member, preserving the actual vowel offset of bahu.
-- reading: 6.2.175 | exactTransfer | Kāśikā and Nyāsa extend 6.2.116 and 6.2.172–174 separately before their competition and the independent prohibition in 6.2.176. | Prescription under test, bahuvrīhi members, scope of multiplicity and suffix history. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactTransfer : RuleExact "6.2.175" copyRule CopyRule := by
  refine ⟨?_, ⟨⟨.jara,⟨{left := "bahu", right := "mitra", kind := .bahu, manyOfRight := true}, B132.acute 2 1⟩⟩, rfl⟩,
    ⟨⟨.general,⟨{left := "bahu", right := "manas", kind := .bahu}, B132.acute 3 0⟩⟩, rfl⟩⟩
  intro t
  cases h : t.rule <;>
    simp [copyRule, CopyRule, h, exactWithEnding.iff_spec, LastWithEnding, exactKap.iff_spec,
      BeforeKap, exactShort.iff_spec, ShortKap, jara, bh_iff, mark_iff, ASu,
      asNegative, and_assoc, middle, front, ← lengthSeats] <;> intros <;> rfl

example : copyRule ⟨.shortKap,⟨{left := "bahu", right := "yava", kind := .bahu, manyOfRight := true, ending := .kap}, B132.acute 2 2⟩⟩ = true := rfl

/-! ## Prādi and allied first members

Nyāsa on 6.2.177 expressly reads upasarga as indicating the prādi
list, since there is no need for an actual verb in a body-part compound.
The keys are canonical SLP1, with āṅ represented by A and ut by ud.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.177.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
-/

def pradi := ["pra","parA","apa","sam","anu","ava","nis","nir","dus","dur","vi",
  "A","ni","aDi","api","ati","su","ud","aBi","prati","pari","upa"]

def withPreverb (f : Form) := joined f && pradi.contains f.left
def WithPreverb (f : Form) := Joined f ∧ f.left ∈ pradi

theorem withPreverb_iff (f : Form) : withPreverb f = true ↔ WithPreverb f := by
  simp [withPreverb, WithPreverb, joined_iff]

def stable (q : Ask) :=
  bh q.f && pradi.contains q.f.left && q.f.ownLimb &&
  q.f.fixed && q.f.right != "parSu" && endMember q

def Stable (q : Ask) : Prop :=
  q.f.kind = .bahu ∧ q.f.left ∈ pradi ∧ q.f.ownLimb = true ∧ q.f.fixed = true ∧
    q.f.right ≠ "parSu" ∧ EndMember q

-- coverage: 6.2.177 | exactStable | In bahuvrīhi after a prādi member accent a body part in a permanent configuration, excluding parśu.
-- reading: 6.2.177 | exactStable | Kāśikā takes dhruva as constant configuration and Nyāsa takes upasarga here as prādi. | Canonical first-member key, svāṅga status, permanence of the described disposition and second-member key. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactStable : RuleExact "6.2.177" stable Stable := by
  refine ⟨?_, ⟨⟨{left := "pra", right := "pfzWa", kind := .bahu, ownLimb := true, fixed := true}, B132.acute 2 0⟩, rfl⟩,
    ⟨⟨{left := "ud", right := "parSu", kind := .bahu, ownLimb := true, fixed := true}, B132.acute 2 0⟩, rfl⟩⟩
  intro q
  simp [stable, Stable, bh_iff, member_iff, and_assoc]

def afterPradi (s : String) (q : Ask) :=
  withPreverb q.f && q.f.right == s && endMember q

def Forest (q : Ask) : Prop :=
  WithPreverb q.f ∧ q.f.right = "vana" ∧ EndMember q

-- coverage: 6.2.178 | exactForest | Give final udātta to vana after any prādi first member in any compound.
-- reading: 6.2.178 | exactForest | Kāśikā ends the bahuvrīhi-only restriction by samāse, before the separate retroflexion in 8.4.5. | Canonical keys of both members and compound status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactForest : RuleExact "6.2.178" (afterPradi "vana") Forest := by
  refine ⟨?_, ⟨⟨{left := "nir", right := "vana"}, B132.acute 2 0⟩, rfl⟩,
    ⟨⟨{left := "nir", right := "vana", kind := .free}, B132.acute 2 0⟩, rfl⟩⟩
  intro q
  simp [afterPradi, Forest, withPreverb_iff, member_iff, and_assoc]

def firstIs (s : String) (f : Form) := joined f && f.left == s
def At (s : String) (f : Form) := Joined f ∧ f.left = s
theorem firstIs_iff (s : String) (f : Form) : firstIs s f = true ↔ At s f := by
  simp [firstIs, At, joined_iff]

def pair (l r : String) (q : Ask) :=
  firstIs l q.f && q.f.right == r && endMember q

def Between (q : Ask) : Prop :=
  At "antar" q.f ∧ q.f.right = "vana" ∧ EndMember q

-- coverage: 6.2.179 | exactBetween | Extend the final accent of vana to compounds with antar.
-- reading: 6.2.179 | exactBetween | Kāśikā takes antar as a separate indeclinable outside prādi and retains vana. | Analyzed compound boundary before retroflexion. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactBetween : RuleExact "6.2.179" (pair "antar" "vana") Between := by
  refine ⟨?_, ⟨⟨{left := "antar", right := "vana", kind := .bahu}, B132.acute 3 0⟩, rfl⟩,
    ⟨⟨{left := "anta", right := "vana", kind := .bahu}, B132.acute 3 0⟩, rfl⟩⟩
  intro q
  simp [pair, Between, firstIs_iff, member_iff, and_assoc]

def Limit (q : Ask) : Prop :=
  WithPreverb q.f ∧ q.f.right = "anta" ∧ EndMember q

-- coverage: 6.2.180 | exactLimit | Assign final udātta to the member anta following a prādi item in a compound.
-- reading: 6.2.180 | exactLimit | Kāśikā again uses the prādi first member, before the special exclusion of ni and vi. | Compound boundary and the nominal second member anta, distinguished from antar. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactLimit : RuleExact "6.2.180" (afterPradi "anta") Limit := by
  refine ⟨?_, ⟨⟨{left := "pari", right := "anta"}, B132.acute 3 0⟩, rfl⟩,
    ⟨⟨{left := "antar", right := "anta"}, B132.acute 3 0⟩, rfl⟩⟩
  intro q
  simp [afterPradi, Limit, withPreverb_iff, member_iff, and_assoc]

def blockedLimit (q : Ask) :=
  joined q.f && ["ni","vi"].contains q.f.left && q.f.right == "anta" && leftEdge q

def BlockedLimit (q : Ask) : Prop :=
  Joined q.f ∧ (q.f.left = "ni" ∨ q.f.left = "vi") ∧ q.f.right = "anta" ∧ LeftEdge q

-- coverage: 6.2.181 | exactLimitBlock | Suppress the final accent of anta after ni and vi and restore the first member's sole high vowel.
-- reading: 6.2.181 | exactLimitBlock | Kāśikā gives first-member natural accent here, before subsequent yaṇ and svarita under 8.2.4. | Analyzed uncontracted ni or vi and anta in compound. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactLimitBlock : RuleExact "6.2.181" blockedLimit BlockedLimit := by
  refine ⟨?_, ⟨⟨{left := "ni", right := "anta"}, B132.acute 0 2⟩, rfl⟩,
    ⟨⟨{left := "vi", right := "anta"}, B132.acute 2 0⟩, rfl⟩⟩
  intro q
  simp [blockedLimit, BlockedLimit, joined_iff, left_iff, and_assoc]


theorem distinctSites (q : Ask) {i j : Nat} (hi : High q i) (hj : High q j) : i = j := by
  obtain ⟨pi,_,ei⟩ := hi
  obtain ⟨pj,_,ej⟩ := hj
  by_cases h : i = j
  · exact h
  · exact (B132.different_sites (by omega : i - 1 ≠ j - 1) (ei.symm.trans ej)).elim

theorem prohibitionChangesSite (q : Ask) (b : blockedLimit q = true) :
    afterPradi "anta" q = false := by
  obtain ⟨_,_,_,hl⟩ := exactLimitBlock.iff_spec q |>.mp b
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨_,_,hm,hr⟩ := exactLimit.iff_spec q |>.mp e
  have eq : front q.f = stem q.f := distinctSites q hl hr
  unfold stem at eq
  omega

def bilateral (q : Ask) :=
  firstIs "pari" q.f && (q.f.bilateral || q.f.right == "maRqala") && endMember q

def Bilateral (q : Ask) : Prop :=
  At "pari" q.f ∧ (q.f.bilateral = true ∨ q.f.right = "maRqala") ∧ EndMember q

-- coverage: 6.2.182 | exactBilateral | Give final accent after pari to things characteristically present on both sides and separately to maṇḍala.
-- reading: 6.2.182 | exactBilateral | Kāśikā includes bank terms and expressly includes avyayībhāva despite the preceding retention rule. | First member and natural bilateral distribution of the second member's referent, independent of its lexical key. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactBilateral : RuleExact "6.2.182" bilateral Bilateral := by
  refine ⟨?_, ⟨⟨{left := "pari", right := "kUla", kind := .avyaya, bilateral := true}, B132.acute 3 0⟩, rfl⟩,
    ⟨⟨{left := "pari", right := "maRqala"}, B132.acute 1 3⟩, rfl⟩⟩
  intro q
  simp [bilateral, Bilateral, firstIs_iff, member_iff, and_assoc]

def praName (q : Ask) :=
  firstIs "pra" q.f && !q.f.ownLimb && q.f.naming != .descriptive && endMember q

def PraName (q : Ask) : Prop :=
  At "pra" q.f ∧ q.f.ownLimb = false ∧
    (q.f.naming = .sage ∨ q.f.naming = .otherName) ∧ EndMember q

-- coverage: 6.2.183 | exactPraName | Assign final udātta in a name after pra when the second member does not denote a body part.
-- reading: 6.2.183 | exactPraName | Kāśikā excludes prahasta by svāṅga and a descriptive prapīṭha by absence of name use. | Compound naming context, actual prefix and technical svāṅga classification. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactPraName : RuleExact "6.2.183" praName PraName := by
  refine ⟨?_, ⟨⟨{left := "pra", right := "gfha", naming := .otherName}, B132.acute 2 0⟩, rfl⟩,
    ⟨⟨{left := "pra", right := "hasta", naming := .otherName, ownLimb := true}, B132.acute 2 0⟩, rfl⟩⟩
  intro q
  cases h : q.f.naming <;> simp [praName, PraName, firstIs_iff, member_iff, h, and_assoc]

def AbhiFace (q : Ask) : Prop :=
  At "aBi" q.f ∧ q.f.right = "muKa" ∧ EndMember q

-- coverage: 6.2.185 | exactAbhi | Give final udātta to mukha after abhi even for a building.
-- reading: 6.2.185 | exactAbhi | Kāśikā expressly dispenses with the three requirements of bahuvrīhi, permanent disposition and svāṅga. | Actual abhi and mukha as members of a compound. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactAbhi : RuleExact "6.2.185" (pair "aBi" "muKa") AbhiFace := by
  refine ⟨?_, ⟨⟨{left := "aBi", right := "muKa"}, B132.acute 3 0⟩, rfl⟩,
    ⟨⟨{left := "aBi", right := "muKa", kind := .free}, B132.acute 3 0⟩, rfl⟩⟩
  intro q
  simp [pair, AbhiFace, firstIs_iff, member_iff, and_assoc]

def ApaFace (q : Ask) : Prop :=
  At "apa" q.f ∧ q.f.right = "muKa" ∧ EndMember q

-- coverage: 6.2.186 | exactApa | Extend the final accent of mukha to apa compounds including avyayībhāva.
-- reading: 6.2.186 | exactApa | Kāśikā overrides 6.2.33 and separates apa from abhi for the following extension. | Actual apa and mukha as members of a compound. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactApa : RuleExact "6.2.186" (pair "apa" "muKa") ApaFace := by
  refine ⟨?_, ⟨⟨{left := "apa", right := "muKa", kind := .avyaya}, B132.acute 3 0⟩, rfl⟩,
    ⟨⟨{left := "apa", right := "muKa", kind := .avyaya}, B132.acute 1 2⟩, rfl⟩⟩
  intro q
  simp [pair, ApaFace, firstIs_iff, member_iff, and_assoc]

/-- For adhvan the membership test applies to the pre-suffix member.
The Kāśikā points out why this matters particularly without ac. Where
ac is added, its c marker independently prescribes the end of the whole
formation, a separate 6.1.163 step. Plough terms form a semantic class. -/
def moreApa (q : Ask) :=
  firstIs "apa" q.f && (B143.apaWords.contains q.f.right || q.f.plough) && endMember q

def MoreApa (q : Ask) : Prop :=
  At "apa" q.f ∧ (q.f.right = "sPiga" ∨ q.f.right = "pUta" ∨ q.f.right = "vIRA" ∨
    q.f.right = "aYjas" ∨ q.f.right = "aDvan" ∨ q.f.right = "kukzi" ∨
    q.f.right = "nAman" ∨ q.f.plough = true) ∧ EndMember q

-- coverage: 6.2.187 | exactMoreApa | Give final udātta after apa to sphiga, pūta, vīṇā, añjas, adhvan, kukṣi, nāman and all terms for a plough.
-- reading: 6.2.187 | exactMoreApa | Kāśikā carries apa alone and takes sīranāma semantically, affirming the adhvan case even without samāsānta. | Compound membership, nominal lexical key before any subsequent ac and reference to a plough. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactMoreApa : RuleExact "6.2.187" moreApa MoreApa := by
  refine ⟨?_, ⟨⟨{left := "apa", right := "lANgala", plough := true}, B132.acute 4 0⟩, rfl⟩,
    ⟨⟨{left := "aBi", right := "lANgala", plough := true}, B132.acute 4 0⟩, rfl⟩⟩
  intro q
  simp [moreApa, MoreApa, firstIs_iff, B143.apaWords, member_iff, or_assoc, and_assoc]

def above (q : Ask) :=
  firstIs "aDi" q.f && q.f.superposed && endMember q

def Above (q : Ask) : Prop :=
  At "aDi" q.f ∧ q.f.superposed = true ∧ EndMember q

-- coverage: 6.2.188 | exactAbove | Accent the end of the second member after adhi if its referent lies on top.
-- reading: 6.2.188 | exactAbove | Kāśikā includes the additional tooth over another and excludes a non-spatial adhikaraṇa. | Analyzed compound and spatial relation of the second member's referent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactAbove : RuleExact "6.2.188" above Above := by
  refine ⟨?_, ⟨⟨{left := "aDi", right := "danta", superposed := true}, B132.acute 3 0⟩, rfl⟩,
    ⟨⟨{left := "aDi", right := "karaRa"}, B132.acute 4 0⟩, rfl⟩⟩
  intro q
  simp [above, Above, firstIs_iff, member_iff, and_assoc]

def following (q : Ask) :=
  firstIs "anu" q.f && (q.f.subordinate || q.f.right == "kanIyas") && endMember q

def Following (q : Ask) : Prop :=
  At "anu" q.f ∧ (q.f.subordinate = true ∨ q.f.right = "kanIyas") ∧ EndMember q

-- coverage: 6.2.189 | exactFollowing | Give final accent after anu to a subordinate second-member meaning and also to kanīyas even when principal.
-- reading: 6.2.189 | exactFollowing | Kāśikā distinguishes following the eldest from the eldest who follows, with a separate inclusion of kanīyas. | Lexical key, compound status and which member's meaning is principal. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactFollowing : RuleExact "6.2.189" following Following := by
  refine ⟨?_, ⟨⟨{left := "anu", right := "jyezWa", subordinate := true}, B132.acute 3 0⟩, rfl⟩,
    ⟨⟨{left := "anu", right := "jyezWa"}, B132.acute 3 0⟩, rfl⟩⟩
  intro q
  simp [following, Following, firstIs_iff, member_iff, and_assoc]

def mentioned (q : Ask) :=
  firstIs "anu" q.f && q.f.right == "puruza" && q.f.mention != .ordinary && endMember q

def Mentioned (q : Ask) : Prop :=
  At "anu" q.f ∧ q.f.right = "puruza" ∧
    (q.f.mention = .subsidiary ∨ q.f.mention = .relatedAfter) ∧ EndMember q

-- coverage: 6.2.190 | exactMention | Give final udātta to puruṣa after anu in a subsidiary or subsequent mention.
-- reading: 6.2.190 | exactMention | Kāśikā and Nyāsa distinguish both senses of anvādiṣṭa from a man who follows. | Compound members and discourse status of the mention, independently of compound headedness. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactMention : RuleExact "6.2.190" mentioned Mentioned := by
  refine ⟨?_, ⟨⟨{left := "anu", right := "puruza", mention := .relatedAfter}, B132.acute 4 0⟩, rfl⟩,
    ⟨⟨{left := "anu", right := "puruza"}, B132.acute 4 0⟩, rfl⟩⟩
  intro q
  cases h : q.f.mention <;> simp [mentioned, Mentioned, firstIs_iff, member_iff, h, and_assoc]


/-- The unamended wording of 6.2.191 and the commentary's emendation
are distinguished explicitly. The latter asks if a verbal meaning
understood in the expansion has been suppressed in compounding. This
both excludes laudatory ati-gārgya and allows ati-kāraka when kram
is so understood. It does not merely add a further conjunct to the
printed non-kṛt or pada condition.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.191.htm -/
inductive AtiReading where
  | wording | dhatuLopa
  deriving DecidableEq

structure AtiQuery where
  reading : AtiReading
  q : Ask

def isKrt (f : Formation) :=
  [Formation.ac,.ka,.krtya,.uka,.isnuc,.khisnuc,.trn,.kta,.otherKrt].contains f

def NonKrt (f : Formation) : Prop :=
  f = .secondaryYa ∨ f = .secondaryYat ∨ f = .ordinal ∨ f = .other

theorem nonKrt_iff (f : Formation) : isKrt f = false ↔ NonKrt f := by
  cases f <;> simp [isKrt, NonKrt]

def beyond (t : AtiQuery) :=
  let f := t.q.f
  let test := match t.reading with
    | .wording => !isKrt f.formation || f.right == "pada"
    | .dhatuLopa => f.implicitVerb
  firstIs "ati" f && test && endMember t.q

def Beyond (t : AtiQuery) : Prop :=
  At "ati" t.q.f ∧
  ((t.reading = .wording ∧ (NonKrt t.q.f.formation ∨ t.q.f.right = "pada")) ∨
   (t.reading = .dhatuLopa ∧ t.q.f.implicitVerb = true)) ∧ EndMember t.q

-- coverage: 6.2.191 | exactBeyond | Accent the end after ati under the non-kṛt or pada wording and separately under the dhātulopa amendment.
-- reading: 6.2.191 | exactBeyond | Kāśikā gives both the text and a vārttika. Nyāsa explains the change in extension in both directions. | Reading under test, lexical members, kṛt derivation and suppression of an understood verb in the compound. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactBeyond : RuleExact "6.2.191" beyond Beyond := by
  refine ⟨?_, ⟨⟨.dhatuLopa, ⟨{left := "ati", right := "kAraka", formation := .otherKrt, implicitVerb := true}, B132.acute 4 0⟩⟩, rfl⟩,
    ⟨⟨.wording, ⟨{left := "ati", right := "kAraka", formation := .otherKrt, implicitVerb := true}, B132.acute 4 0⟩⟩, rfl⟩⟩
  intro t
  cases h : t.reading <;>
    simp [beyond, Beyond, firstIs_iff, h, nonKrt_iff, member_iff, and_assoc]

example :
    let praise : Ask := ⟨{left := "ati", right := "gArgya"}, B132.acute 3 0⟩
    let pada : Ask := ⟨{left := "ati", right := "pada", formation := .otherKrt}, B132.acute 3 0⟩
    beyond ⟨.wording,praise⟩ = true ∧ beyond ⟨.dhatuLopa,praise⟩ = false ∧
      beyond ⟨.wording,pada⟩ = true := ⟨rfl,rfl,rfl⟩

def openNi (q : Ask) := firstIs "ni" q.f && !q.f.hidden && endMember q

def OpenNi (q : Ask) : Prop :=
  At "ni" q.f ∧ q.f.hidden = false ∧ EndMember q

-- coverage: 6.2.192 | exactNi | Assign final udātta to the member after ni outside the sense of concealment.
-- reading: 6.2.192 | exactNi | Kāśikā glosses nidhāna as nonmanifestation, exemplified by suppressed speech or a put-away stick. | Compound status and the semantic contribution of ni. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactNi : RuleExact "6.2.192" openNi OpenNi := by
  refine ⟨?_, ⟨⟨{left := "ni", right := "mUla", kind := .bahu}, B132.acute 2 0⟩, rfl⟩,
    ⟨⟨{left := "ni", right := "daRqa", kind := .bahu, hidden := true}, B132.acute 2 0⟩, rfl⟩⟩
  intro q
  simp [openNi, OpenNi, firstIs_iff, member_iff, and_assoc]

/-! ## The tatpuruṣa restriction and the final choices -/

def against (q : Ask) :=
  tp q.f && q.f.left == "prati" && B143.amsuGroup.contains q.f.right && endMember q

def Amsu (s : String) : Prop :=
  s = "aMSu" ∨ s = "jana" ∨ s = "rAjan" ∨ s = "uzwra" ∨ s = "Kewaka" ∨
  s = "ajira" ∨ s = "ArdrA" ∨ s = "SravaRa" ∨ s = "kfttikA" ∨
  s = "arDa" ∨ s = "pura"

def Against (q : Ask) : Prop :=
  q.f.kind = .tat ∧ q.f.left = "prati" ∧ Amsu q.f.right ∧ EndMember q

-- coverage: 6.2.193 | exactAgainst | After prati in a tatpuruṣa give final udātta to each of the eleven aṃśvādi members.
-- reading: 6.2.193 | exactAgainst | Kāśikā includes rājan even when ṭac is absent and rules out the bahuvrīhi interpretation of pratyaṃśu. | Analyzed prefix and lexical second member before any separate c-marked suffix accent, with compound class. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactAgainst : RuleExact "6.2.193" against Against := by
  refine ⟨?_, ⟨⟨{left := "prati", right := "aMSu"}, B132.acute 3 0⟩, rfl⟩,
    ⟨⟨{left := "prati", right := "aMSu", kind := .bahu}, B132.acute 3 0⟩, rfl⟩⟩
  intro q
  simp [against, Against, Amsu, B143.amsuGroup, tp_iff, member_iff, and_assoc]

/-- The Puṣpā list has kalpa and no naiṣa. Another transcription
prints naiṣa and kalya. We use the former consistently with B143.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.194.htm -/
def Gaura (s : String) : Prop :=
  s = "gOra" ∨ s = "tEza" ∨ s = "tEwa" ∨ s = "lawa" ∨ s = "lowa" ∨
  s = "jihvA" ∨ s = "kfzRA" ∨ s = "kanyA" ∨ s = "guqa" ∨ s = "kalpa" ∨ s = "pAda"

def UpHead (s : String) : Prop :=
  ((∃ x y, B131.nuclei s = [x,y]) ∨ s = "ajina") ∧ ¬Gaura s

theorem upHead_iff (s : String) : B143.upaEligible s = true ↔ UpHead s := by
  have two : B143.vowels s = 2 ↔ ∃ x y, B131.nuclei s = [x,y] := by
    change (B131.nuclei s).length = 2 ↔ _
    match B131.nuclei s with
    | [] | [_] | [_,_] | _ :: _ :: _ :: _ => simp
  have except : B143.gauraGroup.contains s = false ↔ ¬Gaura s := by
    simp [B143.gauraGroup, Gaura]
  simp only [B143.upaEligible, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', UpHead, two, except]

def near (q : Ask) :=
  tp q.f && q.f.left == "upa" && B143.upaEligible q.f.right && endMember q

def Near (q : Ask) : Prop :=
  q.f.kind = .tat ∧ q.f.left = "upa" ∧ UpHead q.f.right ∧ EndMember q

-- coverage: 6.2.194 | exactNear | After upa in a tatpuruṣa give final accent to a disyllable or ajina outside the eleven Puṣpā gaurādi exclusions.
-- reading: 6.2.194 | exactNear | Kāśikā Puṣpā counts vowels before contraction and explicitly adds trisyllabic ajina. | Original second-member sounds and lexical key, prefix and compound class. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactNear : RuleExact "6.2.194" near Near := by
  refine ⟨?_, ⟨⟨{left := "upa", right := "ajina"}, B132.acute 4 0⟩, rfl⟩,
    ⟨⟨{left := "upa", right := "gOra"}, B132.acute 3 0⟩, rfl⟩⟩
  intro q
  simp [near, Near, tp_iff, upHead_iff, member_iff, and_assoc]

def irony (q : Ask) :=
  tp q.f && q.f.left == "su" && q.f.censure && endMember q

def Irony (q : Ask) : Prop :=
  q.f.kind = .tat ∧ q.f.left = "su" ∧ q.f.censure = true ∧ EndMember q

-- coverage: 6.2.195 | exactIrony | Give final accent in a su tatpuruṣa conveying censure.
-- reading: 6.2.195 | exactIrony | Kāśikā locates censure at sentence level even though su itself expresses praise. | Compound class, prefix identity and pragmatic import of the utterance. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactIrony : RuleExact "6.2.195" irony Irony := by
  refine ⟨?_, ⟨⟨{left := "su", right := "pratyavasita", censure := true}, B132.acute 5 0⟩, rfl⟩,
    ⟨⟨{left := "su", right := "tfRa"}, B132.acute 2 0⟩, rfl⟩⟩
  intro q
  simp [irony, Irony, tp_iff, member_iff, and_assoc]


/-- Utpuccha is analyzed with ud and the puccha head in both the
prādi expansion and the ac derivative from the denominative. Any
contrast in affix history between those analyses does not alter the
choice. The possessive construction is excluded.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.196.htm -/
def tailChoice (q : Ask) :=
  tp q.f && q.f.left == "ud" && q.f.right == "pucCa" &&
    (endMember q || leftEdge q)

def TailChoice (q : Ask) : Prop :=
  q.f.kind = .tat ∧ q.f.left = "ud" ∧ q.f.right = "pucCa" ∧
  (EndMember q ∨ LeftEdge q)

-- coverage: 6.2.196 | exactTail | Allow udātta on the final vowel or the first member of utpuccha in tatpuruṣa.
-- reading: 6.2.196 | exactTail | Kāśikā takes ubhayatravibhāṣā to cover both derivations including the ac derivative normally governed by 6.2.144. | Compound class and underlying ud and puccha, independent of the choice of derivation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactTail : RuleExact "6.2.196" tailChoice TailChoice := by
  refine ⟨?_, ⟨⟨{left := "ud", right := "pucCa", formation := .ac}, B132.acute 0 2⟩, rfl⟩,
    ⟨⟨{left := "ud", right := "pucCa", kind := .bahu}, B132.acute 2 0⟩, rfl⟩⟩
  intro q
  simp [tailChoice, TailChoice, tp_iff, member_iff, left_iff, and_assoc]

example (a : Formation) :
    tailChoice ⟨{left := "ud", right := "pucCa", formation := a}, B132.acute 0 2⟩ = true ∧
    tailChoice ⟨{left := "ud", right := "pucCa", formation := a}, B132.acute 2 0⟩ = true :=
  ⟨rfl,rfl⟩

/-- In 6.2.197 take pād after loss of the final a of pāda and dat
after the replacement of danta. Mūrdhan is the source key whether or
not a samāsānta follows. In contrast to 6.2.162 the compound itself
is the bearer of the optional final accent. -/
def twoThree (q : Ask) :=
  bh q.f && ["dvi","tri"].contains q.f.left &&
    ["pAd","dat","mUrDan"].contains q.f.right &&
    (endCompound q || leftEdge q)

def TwoThree (q : Ask) : Prop :=
  q.f.kind = .bahu ∧ (q.f.left = "dvi" ∨ q.f.left = "tri") ∧
    (q.f.right = "pAd" ∨ q.f.right = "dat" ∨ q.f.right = "mUrDan") ∧
    (EndCompound q ∨ LeftEdge q)

-- coverage: 6.2.197 | exactTwoThree | In a bahuvrīhi with dvi or tri and pād, dat or mūrdhan allow the high vowel on the first member or at the end of the complete compound.
-- reading: 6.2.197 | exactTwoThree | Kāśikā specifies the two transformed heads and includes mūrdhan with and without the compound-final suffix. | Numeral key, effective second member and the realized sounds including any samāsānta. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactTwoThree : RuleExact "6.2.197" twoThree TwoThree := by
  refine ⟨?_, ⟨⟨{left := "tri", right := "mUrDan", kind := .bahu, second := "mUrD", ending := .other "a"}, B132.acute 2 0⟩, rfl⟩,
    ⟨⟨{left := "tri", right := "mUrDan"}, B132.acute 0 2⟩, rfl⟩⟩
  intro q
  simp [twoThree, TwoThree, bh_iff, left_iff, compound_iff, and_assoc]

example :
    twoThree ⟨{left := "dvi", right := "mUrDan", kind := .bahu}, B132.acute 2 0⟩ = true ∧
    twoThree ⟨{left := "tri", right := "dat", kind := .bahu}, B132.acute 0 1⟩ = true ∧
    twoThree ⟨{left := "dvi", right := "danta", kind := .bahu}, B132.acute 0 2⟩ = false ∧
    twoThree ⟨{left := "dvi", right := "pAda", kind := .bahu}, B132.acute 0 2⟩ = false :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Nyāsa parses a-krānta as excluding a first member ending in
the sequence kra, as in cakra. Saktha is the resulting sakthi with
ṣac, represented by the remaining sakth and suffix a.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.198.htm -/
def kra (s : String) := s.toList.reverse.take 3 == ['a','r','k']
def Kra (s : String) := ∃ pre, s.toList = pre ++ ['k','r','a']

theorem kra_iff (s : String) : kra s = true ↔ Kra s := by
  have aux (xs : List Char) :
      xs.take 3 = ['a','r','k'] ↔ ∃ ys, xs = ['a','r','k'] ++ ys := by
    match xs with
    | [] | [_] | [_,_] | _ :: _ :: _ :: _ => simp
  rw [kra, beq_iff_eq, aux]
  constructor
  · rintro ⟨ys,h⟩
    have e := congrArg List.reverse h
    rw [List.reverse_reverse, List.reverse_append] at e
    exact ⟨ys.reverse,e⟩
  · rintro ⟨ys,h⟩
    exact ⟨ys.reverse,by rw [h,List.reverse_append]; rfl⟩

def saktha (f : Form) :=
  bh f && f.right == "sakTi" && f.second == "sakT" && f.ending == .sac

def Saktha (f : Form) : Prop :=
  f.kind = .bahu ∧ f.right = "sakTi" ∧ f.second = "sakT" ∧ f.ending = .sac

theorem saktha_iff (f : Form) : saktha f = true ↔ Saktha f := by
  simp [saktha, Saktha, bh_iff, and_assoc]

def thigh (q : Ask) :=
  saktha q.f && !kra q.f.first && (endCompound q || keep q)

def Thigh (q : Ask) : Prop :=
  Saktha q.f ∧ ¬ Kra q.f.first ∧ (EndCompound q ∨ Keep q)

-- coverage: 6.2.198 | exactThigh | Offer final and retained accent on a ṣac bahuvrīhi ending in saktha only after a member that does not end in kra.
-- reading: 6.2.198 | exactThigh | Kāśikā with Nyāsa's a-krānta analysis leaves cakra-saktha to the obligatory c-marker accent. | Realized sounds of the first member, lexical sakthi after loss of i, ṣac history and incoming first-member tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactThigh : RuleExact "6.2.198" thigh Thigh := by
  refine ⟨?_, ⟨⟨{left := "gOra", right := "sakTi", kind := .bahu, second := "sakT", ending := .sac, old := [.low,.udatta]}, B132.acute 1 2⟩, rfl⟩,
    ⟨⟨{left := "cakra", right := "sakTi", kind := .bahu, second := "sakT", ending := .sac, old := [.udatta,.low]}, B132.acute 0 3⟩, rfl⟩⟩
  intro q
  have e : kra q.f.first = false ↔ ¬ Kra q.f.first := by rw [← kra_iff]; simp
  simp [thigh, Thigh, saktha_iff, e, compound_iff, keep_iff, and_assoc]

def withCit (q : Ask) := thigh q || (saktha q.f && endCompound q)

theorem cakraContrast (q : Ask) :
    withCit q = true ↔
      Saktha q.f ∧ (EndCompound q ∨ (¬ Kra q.f.first ∧ Keep q)) := by
  simp only [withCit, Bool.or_eq_true, exactThigh.iff_spec, Thigh, Bool.and_eq_true,
    saktha_iff, compound_iff]
  constructor
  · rintro (⟨s,n,h | h⟩ | ⟨s,h⟩)
    · exact ⟨s,Or.inl h⟩
    · exact ⟨s,Or.inr ⟨n,h⟩⟩
    · exact ⟨s,Or.inl h⟩
  · rintro ⟨s,h | ⟨n,h⟩⟩
    · exact Or.inr ⟨s,h⟩
    · exact Or.inl ⟨s,n,Or.inr h⟩

end Panini.Certified.PitchExceptions
