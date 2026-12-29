import Panini.RuleExact

/-!
# Primary accent on analyzed compounds, Aṣṭādhyāyī 6.2.110–155

Follow the [Kāśikā, Puṣpā edition](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/) in the project's numbering.
The adhikāra at 111 introduces the initial udātta of the second
member. At 137 this changes to retention of lexical pitch, and at
143 to final udātta. At 125 the repeated ādi points to the first
member instead. These scope changes are used in the operations.

The two input constituents can be complex. Each has one or more
vowel positions before junction sandhi, with the pitch appropriate to
that member in isolation and, where relevant, the pitch in the
independently analyzed alternative compound reading. Pitch is primary
udātta, anudātta or independent svarita. Dependent recitation tones
are later. Lexical keys are normalized IAST identifiers, retaining
the analyzed stem including any stem extensions, e.g. loman, pūṣan
and grīvā. The grammatical negative has the key nañ. The morphological
identities, prior contours, semantic relations, validity of the compound
and correspondence between its keys and its slots are upstream inputs.

These are local operations at a given boundary. Except for specified
interactions, their results precede the arbitration of competing rules.
In particular the kap rule at 173 is a separate operation. The profiles
used as witnesses are inputs for testing the local operations only.
-/
namespace Panini.Certified.FinalAccent

inductive Pitch where
  | low | high | svarita
  deriving DecidableEq

structure Slot where
  lexical : Pitch
  prior : Pitch := .low

structure Member where
  key : String
  first : Slot
  rest : List Slot

def Member.all (w : Member) := w.first :: w.rest

inductive Kind where
  | bahuvrihi | avyayibhava | dvandva | tatpurusa | other
  deriving DecidableEq

inductive CaseForm where
  | instrumental | genitive | locative | other
  deriving DecidableEq

inductive Gender where
  | masculine | feminine | neuter
  deriving DecidableEq

inductive Sense where
  | colour | livestockMark | shape | grove | bhagala | deficiency
  | deity | other
  deriving DecidableEq

inductive Comparison where
  | firstStandard | secondStandard | none
  deriving DecidableEq

inductive Designation where
  | teacher | ruler | officiant | kinByWife | parentalKin | other
  deriving DecidableEq

inductive Karaka where
  | agent | object | instrument | source | recipient | locus
  deriving DecidableEq

inductive Krt where
  | tha | atha | ghan | kta | ktavatu | ac | ap | itra | ka | ana
  | man | ktin | other (id : String)
  deriving DecidableEq

inductive Function where
  | action | object | other
  deriving DecidableEq

inductive TaddhitaMeaning where
  | sampadi | deserving | beneficial | sufficient | other
  deriving DecidableEq

inductive Negation where
  | property | distinctness | other
  deriving DecidableEq

/-- For a tatpuruṣa the case is that of its analyzed first member
before case ending deletion. Dvigu and karmadhāraya carry their
technical senses. The kāraka and upapada relations can coexist.
The two sets of preverbs are internal to the respective constituents.
The optional whole key distinguishes individual lexical compounds,
independently of their surface inflection. -/
structure Frame where
  left : Member
  right : Member
  kind : Kind
  whole : String := ""
  gender : Gender := .masculine
  firstGender : Gender := .masculine
  dvigu : Bool := false
  karmadharaya : Bool := false
  sourceCase : CaseForm := .other
  leftSense : Sense := .other
  rightSense : Sense := .other
  comparison : Comparison := .none
  named : Bool := false
  cow : Bool := false
  blessing : Bool := false
  hornGrowthStage : Bool := false
  censure : Bool := false
  mixture : Bool := false
  vedic : Bool := false
  living : Bool := false
  designations : List Designation := []
  leftAffix : Option Krt := none
  leftPreverbs : List String := []
  rightAffix : Option Krt := none
  rightPreverbs : List String := []
  rightFunction : Function := .other
  yatFormation : Option (String × String) := none
  otherStems : List Member := []
  gati : Bool := false
  karaka : Option Karaka := none
  upapada : Bool := false
  agentState : Bool := false
  compact : Bool := false
  taddhita : Option TaddhitaMeaning := none
  negation : Negation := .other

structure Query where
  b : Frame
  tones : List Pitch

inductive Mode where
  | leftFirst | leftLast | rightFirst | rightLast | natural | both | prior
  deriving DecidableEq

def mute (xs : List Slot) : List Pitch := xs.map fun _ => .low

def score (b : Frame) : Mode → List Pitch
  | .leftFirst => .high :: mute (b.left.rest ++ b.right.all)
  | .leftLast => mute b.left.rest ++ (.high :: mute b.right.all)
  | .rightFirst => mute b.left.all ++ (.high :: mute b.right.rest)
  | .rightLast => mute (b.left.all ++ b.right.rest) ++ [.high]
  | .natural => mute b.left.all ++ b.right.all.map Slot.lexical
  | .both => (b.left.all ++ b.right.all).map Slot.lexical
  | .prior => (b.left.all ++ b.right.all).map Slot.prior

/-- The specification splits the proposed contour at the boundary
and checks the required location of the peak, complete attenuation
elsewhere or slotwise correspondence. -/
def Low (n : Nat) (ys : List Pitch) := ys.length = n ∧ ∀ p ∈ ys, p = .low

def Initial (m : Member) (ys : List Pitch) :=
  ∃ ts, ys = .high :: ts ∧ Low m.rest.length ts

def Final (m : Member) (ys : List Pitch) :=
  ∃ ts, ys = ts ++ [.high] ∧ Low m.rest.length ts

def Matches (f : Slot → Pitch) : List Slot → List Pitch → Prop
  | [], [] => True
  | x :: xs, y :: ys => y = f x ∧ Matches f xs ys
  | _, _ => False

def Copies (f : Slot → Pitch) (m : Member) (ys : List Pitch) :=
  Matches f m.all ys

def Pattern (m : Mode) (b : Frame) (ys : List Pitch) := ∃ l r, ys = l ++ r ∧
  match m with
  | .leftFirst => Initial b.left l ∧ Low b.right.all.length r
  | .leftLast => Final b.left l ∧ Low b.right.all.length r
  | .rightFirst => Low b.left.all.length l ∧ Initial b.right r
  | .rightLast => Low b.left.all.length l ∧ Final b.right r
  | .natural => Low b.left.all.length l ∧ Copies Slot.lexical b.right r
  | .both => Copies Slot.lexical b.left l ∧ Copies Slot.lexical b.right r
  | .prior => Copies Slot.prior b.left l ∧ Copies Slot.prior b.right r

private theorem low_iff (xs : List Slot) (ys : List Pitch) :
    Low xs.length ys ↔ ys = mute xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Low,mute]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Low,mute]
    | cons y ys =>
      rw [show mute (x :: xs) = .low :: mute xs from rfl, List.cons.injEq, ← ih]
      simp [Low,and_left_comm]

private theorem copies_iff (f : Slot → Pitch) (m : Member) (ys : List Pitch) :
    Copies f m ys ↔ ys = m.all.map f := by
  unfold Copies
  generalize m.all = xs
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Matches]
  | cons x xs ih => cases ys <;> simp [Matches,ih]

theorem pattern_iff (m : Mode) (b : Frame) (ys : List Pitch) :
    Pattern m b ys ↔ ys = score b m := by
  cases m <;> simp [Pattern, Initial, Final, low_iff, copies_iff, score,
    show ∀ a b, mute (a ++ b) = mute a ++ mute b by simp [mute]]

/-- Generate complete primary pitch readings at a boundary. The
optional branch includes the independently supplied prior treatment,
which may e.g. depend on 167 for mukha or on 49 in the absence of that
special sense. -/
def readings (m : Mode) (optional : Bool) (gate : Frame → Bool) (b : Frame) :=
  if gate b then score b m :: (if optional then [score b .prior] else []) else []

def run (m : Mode) (gate : Frame → Bool) (q : Query) :=
  decide (q.tones ∈ readings m false gate q.b)

def Assign (m : Mode) (condition : Frame → Prop) (q : Query) :=
  condition q.b ∧ Pattern m q.b q.tones

private theorem check (m : Mode) (g : Frame → Bool) (c : Frame → Prop)
    (h : ∀ b, g b = true ↔ c b) (q : Query) : run m g q = true ↔ Assign m c q := by
  simp [run,Assign,readings,List.mem_ite_nil_right,h,pattern_iff]

private def word (key : String) (extra : Nat) : Member :=
  ⟨key,{lexical := .high},List.replicate extra {lexical := .low}⟩

private def pair (k : Kind) (x : String) (n : Nat) (y : String) (m : Nat) : Frame :=
  {left := word x n, right := word y m, kind := k}

private def atMode (b : Frame) (m : Mode := .rightFirst) : Query :=
  ⟨b,score b m⟩

def prefixed (b : Frame) :=
  b.kind == .bahuvrihi && !b.leftPreverbs.isEmpty &&
    [some Krt.kta,some Krt.ktavatu].contains b.leftAffix

def eitherEnd (q : Query) := decide (q.tones ∈ readings .leftLast true prefixed q.b)

def PrefixedChoice (q : Query) :=
  q.b.kind = .bahuvrihi ∧ q.b.leftPreverbs ≠ [] ∧
  (q.b.leftAffix = some .kta ∨ q.b.leftAffix = some .ktavatu) ∧
  (Pattern .leftLast q.b q.tones ∨ Pattern .prior q.b q.tones)

private def washed : Frame :=
  {pair .bahuvrihi "pradhauta" 1 "mukha" 1 with
    leftAffix := some .kta, leftPreverbs := ["pra"]}

-- coverage: 6.2.110 | exactPrefixed | A prefixed niṣṭhā first member of a bahuvrīhi optionally receives final udātta.
-- reading: 6.2.110 | exactPrefixed | Kāśikā on the two niṣṭhā suffixes and the independent accent available on declining the option. | Compound, first affix and preverbs, slotwise prior reading and proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactPrefixed : RuleExact "6.2.110" eitherEnd PrefixedChoice := by
  refine ⟨?_,⟨atMode washed .leftLast,by decide⟩,
    ⟨atMode {washed with leftPreverbs := []} .leftLast,by decide⟩⟩
  intro q
  simp [eitherEnd,readings,prefixed,List.mem_ite_nil_right,PrefixedChoice,
    List.contains_iff_mem,pattern_iff,and_assoc]

example : eitherEnd (atMode washed .prior) = true := by decide

/-! ## Bahuvrīhi with initial udātta on the second member -/

def earMark (b : Frame) :=
  b.kind == .bahuvrihi && b.right.key == "karṇa" &&
    [Sense.colour,.livestockMark].contains b.leftSense

/-- The mark identifies or distinguishes livestock, as with an
impressed sickle or peg. An ear's shape alone is insufficient. -/
-- coverage: 6.2.112 | exactEarMark | Give karṇa initial udātta after a colour or livestock identification mark in a bahuvrīhi.
-- reading: 6.2.112 | exactEarMark | Kāśikā on the restricted sense of lakṣaṇa under the heading at 111. | Compound, second stem, first meaning, vowel slots and proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactEarMark : RuleExact "6.2.112" (run .rightFirst earMark)
    (Assign .rightFirst fun b => b.kind = .bahuvrihi ∧ b.right.key = "karṇa" ∧
      (b.leftSense = .colour ∨ b.leftSense = .livestockMark)) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {pair .bahuvrihi "dātra" 1 "karṇa" 1 with leftSense := .livestockMark},by decide⟩,
    ⟨atMode {pair .bahuvrihi "sthūla" 1 "karṇa" 1 with leftSense := .shape},by decide⟩⟩
  intro b
  simp [earMark,List.contains_iff_mem,and_assoc]

def nameOrSimile (b : Frame) := b.named || b.comparison != .none

def asName (keys : List String) (b : Frame) :=
  b.kind == .bahuvrihi && keys.contains b.right.key && nameOrSimile b

-- coverage: 6.2.113 | exactEarName | Extend the karṇa initial udātta to names and comparisons in bahuvrīhi.
-- reading: 6.2.113 | exactEarName | Kāśikā with independent saṃjñā and aupamya grounds in addition to 112. | Compound, second stem, use as name, comparison relation, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactEarName : RuleExact "6.2.113" (run .rightFirst (asName ["karṇa"]))
    (Assign .rightFirst fun b => b.kind = .bahuvrihi ∧ b.right.key = "karṇa" ∧
      (b.named = true ∨ b.comparison ≠ .none)) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {pair .bahuvrihi "go" 0 "karṇa" 1 with comparison := .firstStandard},by decide⟩,
    ⟨atMode (pair .bahuvrihi "śobhana" 2 "karṇa" 1),by decide⟩⟩
  intro b
  simp [asName,nameOrSimile,List.contains_iff_mem,and_assoc]

-- coverage: 6.2.114 | exactNeck | Give initial udātta to the four named body terms in bahuvrīhi names and comparisons.
-- reading: 6.2.114 | exactNeck | Kāśikā continuing the two conditions of 113 for kaṇṭha, pṛṣṭha, grīvā and jaṅghā. | Compound and lexical identities, name, comparison, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactNeck : RuleExact "6.2.114"
    (run .rightFirst (asName ["kaṇṭha","pṛṣṭha","grīvā","jaṅghā"]))
    (Assign .rightFirst fun b => b.kind = .bahuvrihi ∧
      (b.right.key = "kaṇṭha" ∨ b.right.key = "pṛṣṭha" ∨
       b.right.key = "grīvā" ∨ b.right.key = "jaṅghā") ∧
      (b.named = true ∨ b.comparison ≠ .none)) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {pair .bahuvrihi "nīla" 1 "grīvā" 1 with named := true},by decide⟩,
    ⟨atMode {pair .bahuvrihi "śveta" 1 "pāda" 1 with named := true},by decide⟩⟩
  intro b
  simp [asName,nameOrSimile,List.contains_iff_mem,and_assoc]

def horn (b : Frame) := b.kind == .bahuvrihi && b.right.key == "śṛṅga" &&
  (b.hornGrowthStage || nameOrSimile b)

-- coverage: 6.2.115 | exactHorn | Give śṛṅga initial udātta in a bahuvrīhi name, comparison or indication of age by horn growth.
-- reading: 6.2.115 | exactHorn | Kāśikā on avasthā as the age of cattle and the like indicated by horn development, retaining both earlier senses. | Compound, lexical keys, age sense, name, comparison, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactHorn : RuleExact "6.2.115" (run .rightFirst horn)
    (Assign .rightFirst fun b => b.kind = .bahuvrihi ∧ b.right.key = "śṛṅga" ∧
      (b.hornGrowthStage = true ∨ b.named = true ∨ b.comparison ≠ .none)) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {pair .bahuvrihi "udgata" 2 "śṛṅga" 1 with hornGrowthStage := true},by decide⟩,
    ⟨atMode (pair .bahuvrihi "sthūla" 1 "śṛṅga" 1),by decide⟩⟩
  intro b
  simp [horn,nameOrSimile,and_assoc]

def after (x : String) (ys : List String) (b : Frame) :=
  b.kind == .bahuvrihi && b.left.key == x && ys.contains b.right.key

-- coverage: 6.2.116 | exactNegative | After nañ in bahuvrīhi give jara, mara, mitra and mṛta initial udātta.
-- reading: 6.2.116 | exactNegative | Kāśikā distinguishing these four stems from the wider nañ rule at 172. | Compound, grammatical identity of nañ, second stem, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactNegative : RuleExact "6.2.116" (run .rightFirst (after "nañ" ["jara","mara","mitra","mṛta"]))
    (Assign .rightFirst fun b => b.kind = .bahuvrihi ∧ b.left.key = "nañ" ∧
      (b.right.key = "jara" ∨ b.right.key = "mara" ∨
       b.right.key = "mitra" ∨ b.right.key = "mṛta")) := by
  refine ⟨check _ _ _ ?_,⟨atMode (pair .bahuvrihi "nañ" 0 "mitra" 1),by decide⟩,
    ⟨atMode (pair .bahuvrihi "nañ" 0 "śatru" 1),by decide⟩⟩
  intro b
  simp [after,List.contains_iff_mem,and_assoc]

def hasEnding (letters : List Char) (s : String) :=
  s.toList.reverse.take letters.length == letters.reverse

private theorem ending_iff (letters : List Char) (s : String) :
    hasEnding letters s = true ↔ ∃ stem, s.toList = stem ++ letters := by
  simp only [hasEnding,beq_iff_eq]
  constructor
  · intro h
    refine ⟨(s.toList.reverse.drop letters.length).reverse,?_⟩
    have he := List.take_append_drop letters.length s.toList.reverse
    rw [h] at he
    simpa using (congrArg List.reverse he).symm
  · rintro ⟨stem,h⟩
    rw [h,List.reverse_append,← List.length_reverse (as := letters),List.take_left]

def manAs (b : Frame) :=
  b.kind == .bahuvrihi && b.left.key == "su" &&
  (hasEnding ['m','a','n'] b.right.key || hasEnding ['a','s'] b.right.key) &&
  !["loman","uṣas"].contains b.right.key

-- coverage: 6.2.117 | exactManAs | In a su bahuvrīhi accent the initial vowel of any man or as ending second stem except loman and uṣas.
-- reading: 6.2.117 | exactManAs | Kāśikā including endings without independent meaning, as a local prescription before the later kap rule. | Compound, first key, complete second stem in IAST, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactManAs : RuleExact "6.2.117" (run .rightFirst manAs)
    (Assign .rightFirst fun b => b.kind = .bahuvrihi ∧ b.left.key = "su" ∧
      ((∃ x, b.right.key.toList = x ++ ['m','a','n']) ∨
       (∃ x, b.right.key.toList = x ++ ['a','s'])) ∧
       b.right.key ≠ "loman" ∧ b.right.key ≠ "uṣas") := by
  refine ⟨check _ _ _ ?_,⟨atMode (pair .bahuvrihi "su" 0 "karman" 1),by decide⟩,
    ⟨atMode (pair .bahuvrihi "su" 0 "uṣas" 1),by decide⟩⟩
  intro b
  simp [manAs,ending_iff,List.contains_iff_mem,and_assoc]

-- coverage: 6.2.118 | exactKratu | Give all six members of the kratu group initial udātta after su in bahuvrīhi.
-- reading: 6.2.118 | exactKratu | Kāśikā list, with su retained and no Vedic restriction yet. | Compound and lexical identities, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactKratu : RuleExact "6.2.118"
    (run .rightFirst (after "su" ["kratu","dṛśīka","pratīka","pratūrti","havya","bhaga"]))
    (Assign .rightFirst fun b => b.kind = .bahuvrihi ∧ b.left.key = "su" ∧
      (b.right.key = "kratu" ∨ b.right.key = "dṛśīka" ∨ b.right.key = "pratīka" ∨
       b.right.key = "pratūrti" ∨ b.right.key = "havya" ∨ b.right.key = "bhaga")) := by
  refine ⟨check _ _ _ ?_,⟨atMode (pair .bahuvrihi "su" 0 "pratūrti" 2),by decide⟩,
    ⟨atMode (pair .bahuvrihi "pra" 0 "pratūrti" 2),by decide⟩⟩
  intro b
  simp [after,List.contains_iff_mem,and_assoc]

def vedicSu (b : Frame) := b.vedic && b.kind == .bahuvrihi && b.left.key == "su"

def two (b : Frame) := vedicSu b && b.right.first.lexical == .high &&
  b.right.rest.length == 1

-- coverage: 6.2.119 | exactTwo | In a Vedic su bahuvrīhi give initial udātta to an initially high second member of exactly two vowels.
-- reading: 6.2.119 | exactTwo | Kāśikā on the lexical udātta and vowel count before the junction, as in su with aśva. | Register, compound identities, lexical vowels and pitch, proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactTwo : RuleExact "6.2.119" (run .rightFirst two)
    (Assign .rightFirst fun b => b.vedic = true ∧ b.kind = .bahuvrihi ∧ b.left.key = "su" ∧
      b.right.first.lexical = .high ∧ b.right.all.length = 2) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {pair .bahuvrihi "su" 0 "aśva" 1 with vedic := true},by decide⟩,
    ⟨atMode (pair .bahuvrihi "su" 0 "aśva" 1),by decide⟩⟩
  intro b
  simp [two,vedicSu,Member.all,and_assoc]


def strength (b : Frame) := vedicSu b && ["vīra","vīrya"].contains b.right.key

private def heroic : Frame :=
  {pair .bahuvrihi "su" 0 "vīrya" 1 with
    vedic := true, right := ⟨"vīrya",{lexical := .low},[{lexical := .high}]⟩}

-- coverage: 6.2.120 | exactStrength | Vedic vīra and vīrya receive initial udātta in a su bahuvrīhi independently of lexical accent.
-- reading: 6.2.120 | exactStrength | Kāśikā on the separate mention of vīrya, continuing the register of 119. | Register, compound, lexical identities, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactStrength : RuleExact "6.2.120" (run .rightFirst strength)
    (Assign .rightFirst fun b => b.vedic = true ∧ b.kind = .bahuvrihi ∧ b.left.key = "su" ∧
      (b.right.key = "vīra" ∨ b.right.key = "vīrya")) := by
  refine ⟨check _ _ _ ?_,⟨atMode heroic,by decide⟩,
    ⟨atMode {heroic with vedic := false},by decide⟩⟩
  intro b
  simp [strength,vedicSu,List.contains_iff_mem,and_assoc]

example : run .rightFirst two (atMode heroic) = false ∧
    run .rightFirst strength ⟨heroic,[.low,.high,.low]⟩ = true := by decide

/-! ## Avyayībhāva, dvigu and tatpuruṣa -/

def stems (k : Kind) (ys : List String) (b : Frame) :=
  b.kind == k && ys.contains b.right.key

-- coverage: 6.2.121 | exactAdverb | Accent the initial vowel of each of the seven specified second stems in avyayībhāva.
-- reading: 6.2.121 | exactAdverb | Kāśikā including sama, where the required analysis as avyayībhāva precedes this step. | Compound class, lexical keys, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactAdverb : RuleExact "6.2.121"
    (run .rightFirst (stems .avyayibhava ["kūla","tīra","tūla","mūla","śālā","akṣa","sama"]))
    (Assign .rightFirst fun b => b.kind = .avyayibhava ∧
      (b.right.key = "kūla" ∨ b.right.key = "tīra" ∨ b.right.key = "tūla" ∨
       b.right.key = "mūla" ∨ b.right.key = "śālā" ∨ b.right.key = "akṣa" ∨ b.right.key = "sama")) := by
  refine ⟨check _ _ _ ?_,⟨atMode (pair .avyayibhava "pari" 1 "kūla" 1),by decide⟩,
    ⟨atMode (pair .avyayibhava "upa" 1 "kumbha" 1),by decide⟩⟩
  intro b
  simp [stems,List.contains_iff_mem]

def measured (b : Frame) :=
  stems .tatpurusa ["kaṃsa","mantha","śūrpa","pāyya","kāṇḍa"] b && b.dvigu

-- coverage: 6.2.122 | exactDvigu | Give kaṃsa, mantha, śūrpa, pāyya and kāṇḍa initial udātta as the second member of a dvigu.
-- reading: 6.2.122 | exactDvigu | Kāśikā on the five stems under the dvigu designation within tatpuruṣa. | Compound and dvigu analysis, keys, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactDvigu : RuleExact "6.2.122" (run .rightFirst measured)
    (Assign .rightFirst fun b => b.kind = .tatpurusa ∧
      (b.right.key = "kaṃsa" ∨ b.right.key = "mantha" ∨ b.right.key = "śūrpa" ∨
       b.right.key = "pāyya" ∨ b.right.key = "kāṇḍa") ∧ b.dvigu = true) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {pair .tatpurusa "dvi" 0 "kaṃsa" 1 with dvigu := true},by decide⟩,
    ⟨atMode (pair .tatpurusa "parama" 2 "kaṃsa" 1),by decide⟩⟩
  intro b
  simp [measured,stems,List.contains_iff_mem,and_assoc]

def neuter (y : String) (b : Frame) := stems .tatpurusa [y] b && b.gender == .neuter

-- coverage: 6.2.123 | exactHall | Give śālā initial udātta as second member of a neuter tatpuruṣa.
-- reading: 6.2.123 | exactHall | Kāśikā with neuter on the compound after gender selection, local prescription prior to resolution against chātryādi at 86. | Compound, stem and gender analysis, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactHall : RuleExact "6.2.123" (run .rightFirst (neuter "śālā"))
    (Assign .rightFirst fun b => b.kind = .tatpurusa ∧
      b.right.key = "śālā" ∧ b.gender = .neuter) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {pair .tatpurusa "brāhmaṇa" 2 "śālā" 1 with gender := .neuter},by decide⟩,
    ⟨atMode {pair .tatpurusa "brāhmaṇa" 2 "śālā" 1 with gender := .feminine},by decide⟩⟩
  intro b
  simp [neuter,stems,List.contains_iff_mem,and_assoc]

private def township (x : String) (n : Nat) :=
  {pair .tatpurusa x n "kanthā" 1 with gender := .neuter, sourceCase := .genitive, named := true}

-- coverage: 6.2.124 | exactTown | Give kanthā initial udātta in a neuter tatpuruṣa before the exception in 125.
-- reading: 6.2.124 | exactTown | Kāśikā retaining both compound and gender restrictions from 123. | Compound, stem, gender, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactTown : RuleExact "6.2.124" (run .rightFirst (neuter "kanthā"))
    (Assign .rightFirst fun b => b.kind = .tatpurusa ∧
      b.right.key = "kanthā" ∧ b.gender = .neuter) := by
  refine ⟨check _ _ _ ?_,⟨atMode (township "cappa" 1),by decide⟩,
    ⟨atMode {township "dākṣi" 1 with gender := .feminine},by decide⟩⟩
  intro b
  simp [neuter,stems,List.contains_iff_mem,and_assoc]

def earlier (b : Frame) := neuter "kanthā" b &&
  ["cihaṇa","maḍara","maḍḍara","vaitula","paṭatka","caittālikarṇa","kukkuṭa","cikkaṇa"].contains b.left.key

/-- Use the main list in Puṣpā. The separately reported alternative
readings maḍura, caittālikarṇi and citkaṇa are outside this recension. -/
-- coverage: 6.2.125 | exactCihana | In a neuter kanthā tatpuruṣa shift the peak to the beginning of a cihaṇādi first member.
-- reading: 6.2.125 | exactCihana | Puṣpā Kāśikā main eight-entry list, treating the repeated ādi as referring to the first member. | Compound and gender, normalized stems, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactCihana : RuleExact "6.2.125" (run .leftFirst earlier)
    (Assign .leftFirst fun b => b.kind = .tatpurusa ∧ b.right.key = "kanthā" ∧ b.gender = .neuter ∧
      (b.left.key = "cihaṇa" ∨ b.left.key = "maḍara" ∨ b.left.key = "maḍḍara" ∨
       b.left.key = "vaitula" ∨ b.left.key = "paṭatka" ∨ b.left.key = "caittālikarṇa" ∨
       b.left.key = "kukkuṭa" ∨ b.left.key = "cikkaṇa")) := by
  refine ⟨check _ _ _ ?_,⟨atMode (township "cihaṇa" 2) .leftFirst,by decide⟩,
    ⟨atMode (township "cihaṇa" 2) .rightFirst,by decide⟩⟩
  intro b
  simp [earlier,neuter,stems,List.contains_iff_mem,and_assoc]

/-! Individual accent assignments on the readings at 126–130.
For ku-cela and ku-rājya, Kāśikā on 130 gives precedence to
the independent indeclinable rule by pūrvavipratiṣedha. These
functions give each rule's own proposal before that arbitration. -/

def disparage (b : Frame) :=
  stems .tatpurusa ["cela","kheṭa","kaṭuka","kāṇḍa"] b &&
  b.comparison == .secondStandard && b.censure

-- coverage: 6.2.126 | exactDisparage | Place initial udātta on one of four standards of disparaging comparison in a tatpuruṣa.
-- reading: 6.2.126 | exactDisparage | Kāśikā on censure by resemblance to the second member, assessed before competing indeclinable accent. | Compound, keys, direction of comparison, censure, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactDisparage : RuleExact "6.2.126" (run .rightFirst disparage)
    (Assign .rightFirst fun b => b.kind = .tatpurusa ∧
      (b.right.key = "cela" ∨ b.right.key = "kheṭa" ∨ b.right.key = "kaṭuka" ∨
       b.right.key = "kāṇḍa") ∧ b.comparison = .secondStandard ∧ b.censure = true) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {pair .tatpurusa "putra" 1 "cela" 1 with
      comparison := .secondStandard, censure := true},by decide⟩,
    ⟨atMode (pair .tatpurusa "parama" 2 "cela" 1),by decide⟩⟩
  intro b
  simp [disparage,stems,List.contains_iff_mem,and_assoc]

def cloth (b : Frame) := stems .tatpurusa ["cīra"] b && b.comparison == .secondStandard

-- coverage: 6.2.127 | exactCloth | In tatpuruṣa give cīra initial udātta when it supplies the standard of comparison.
-- reading: 6.2.127 | exactCloth | Kāśikā distinguishing comparison from mere modification, without inheriting censure. | Compound, second key, comparison relation, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactCloth : RuleExact "6.2.127" (run .rightFirst cloth)
    (Assign .rightFirst fun b => b.kind = .tatpurusa ∧ b.right.key = "cīra" ∧
      b.comparison = .secondStandard) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {pair .tatpurusa "vastra" 1 "cīra" 1 with comparison := .secondStandard},by decide⟩,
    ⟨atMode (pair .tatpurusa "parama" 2 "cīra" 1),by decide⟩⟩
  intro b
  simp [cloth,stems,List.contains_iff_mem,and_assoc]

def blend (b : Frame) := stems .tatpurusa ["palala","sūpa","śāka"] b && b.mixture

-- coverage: 6.2.128 | exactBlend | Give palala, sūpa and śāka initial udātta in a tatpuruṣa denoting a mixture.
-- reading: 6.2.128 | exactBlend | Kāśikā taking mixture as the sense of the whole, including the food compounds of 2.1.35. | Compound, second key, mixture sense, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactBlend : RuleExact "6.2.128" (run .rightFirst blend)
    (Assign .rightFirst fun b => b.kind = .tatpurusa ∧
      (b.right.key = "palala" ∨ b.right.key = "sūpa" ∨ b.right.key = "śāka") ∧
      b.mixture = true) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {pair .tatpurusa "guḍa" 1 "palala" 2 with mixture := true},by decide⟩,
    ⟨atMode (pair .tatpurusa "parama" 2 "palala" 2),by decide⟩⟩
  intro b
  simp [blend,stems,List.contains_iff_mem,and_assoc]

def places (b : Frame) :=
  stems .tatpurusa ["kūla","sūda","sthala","sthalī","karṣa"] b && b.named

-- coverage: 6.2.129 | exactPlaces | In tatpuruṣa names give initial udātta to kūla, sūda, sthala including sthalī, and karṣa.
-- reading: 6.2.129 | exactPlaces | Kāśikā including the gender derivative sthalī under sthala and taking the village names as examples. | Compound, lexical identities, use as name, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactPlaces : RuleExact "6.2.129" (run .rightFirst places)
    (Assign .rightFirst fun b => b.kind = .tatpurusa ∧
      (b.right.key = "kūla" ∨ b.right.key = "sūda" ∨ b.right.key = "sthala" ∨
       b.right.key = "sthalī" ∨ b.right.key = "karṣa") ∧ b.named = true) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {pair .tatpurusa "māhaki" 2 "sthalī" 1 with named := true},by decide⟩,
    ⟨atMode (pair .tatpurusa "parama" 2 "kūla" 1),by decide⟩⟩
  intro b
  simp [places,stems,List.contains_iff_mem,and_assoc]

def unequal (b : Frame) := b.kind == .tatpurusa && !b.karmadharaya

def kingdom (b : Frame) := unequal b && b.right.key == "rājya"

-- coverage: 6.2.130 | exactKingdom | Give rājya initial udātta in a tatpuruṣa excluding karmadhāraya.
-- reading: 6.2.130 | exactKingdom | Kāśikā on the subtype exclusion, local proposal before the separate indeclinable priority decision. | Tatpuruṣa and karmadhāraya analyses, lexical identities, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactKingdom : RuleExact "6.2.130" (run .rightFirst kingdom)
    (Assign .rightFirst fun b => b.kind = .tatpurusa ∧ b.karmadharaya = false ∧ b.right.key = "rājya") := by
  refine ⟨check _ _ _ ?_,⟨atMode (pair .tatpurusa "brāhmaṇa" 2 "rājya" 1),by decide⟩,
    ⟨atMode {pair .tatpurusa "parama" 2 "rājya" 1 with karmadharaya := true},by decide⟩⟩
  intro b
  simp [kingdom,unequal,and_assoc]

/-- The right member's yat analysis, when present, gives the sūtra
of origin and the base of the derivative. Take the list under
[4.3.54](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/)
from varga onward. That upstream analysis includes the sense
conditions on mukha, jaghana and udaka. Nyāsa explicitly includes
the items beyond pakṣa in the list. The Sanskrit Documents page
prints 130 in its internal numbering at this point. -/
def classDerived (b : Frame) :=
  unequal b && match b.yatFormation with
    | some (source,base) => source == "4.3.54" &&
        ["varga","pūga","gaṇa","pakṣa","dhāyyā","mitra","medhā","antara","pathin",
         "rahas","alīka","ukhā","sākṣin","ādi","anta","mukha","jaghana","megha",
         "yūtha","udaka","nyāya","vaṃśa","anuvaṃśa","viśa","kāla","ap","ākāśa"].contains base
    | none => false

def Vargya (b : Frame) := b.kind = .tatpurusa ∧ b.karmadharaya = false ∧
  ∃ base, b.yatFormation = some ("4.3.54",base) ∧
    base ∈ ["varga","pūga","gaṇa","pakṣa","dhāyyā","mitra","medhā","antara","pathin",
         "rahas","alīka","ukhā","sākṣin","ādi","anta","mukha","jaghana","megha",
         "yūtha","udaka","nyāya","vaṃśa","anuvaṃśa","viśa","kāla","ap","ākāśa"]

-- coverage: 6.2.131 | exactVargya | Give initial udātta to yat derivatives from varga onward in the digādi list in a non-karmadhāraya tatpuruṣa.
-- reading: 6.2.131 | exactVargya | Kāśikā read with Nyāsa including the entire remainder of the 4.3.54 list after pakṣa. | Compound analysis and the actual source and base of the second member's yat, slots and contour. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.131.htm
theorem exactVargya : RuleExact "6.2.131" (run .rightFirst classDerived)
    (Assign .rightFirst Vargya) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {pair .tatpurusa "arjuna" 2 "pakṣya" 1 with
      yatFormation := some ("4.3.54","pakṣa")},by decide⟩,
    ⟨atMode {pair .tatpurusa "arjuna" 2 "diśya" 1 with
      yatFormation := some ("4.3.54","diś")},by decide⟩⟩
  intro b
  rcases h : b.yatFormation with _ | ⟨rule,stem⟩ <;> simp [classDerived,Vargya,unequal,h,List.contains_iff_mem,and_assoc]

/-! ## Masculine designations before putra -/

def son (b : Frame) := stems .tatpurusa ["putra"] b && b.firstGender == .masculine

def SonSource (b : Frame) :=
  b.kind = .tatpurusa ∧ b.right.key = "putra" ∧ b.firstGender = .masculine

private theorem son_iff (b : Frame) : son b = true ↔ SonSource b := by
  simp [son,SonSource,stems,List.contains_iff_mem,and_assoc]

-- coverage: 6.2.132 | exactSon | Accent the first vowel of putra following a masculine word in a tatpuruṣa.
-- reading: 6.2.132 | exactSon | Kāśikā on gender of the first source before applying the prohibition of 133. | Compound type, first grammatical gender, second stem, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactSon : RuleExact "6.2.132" (run .rightFirst son) (Assign .rightFirst SonSource) := by
  refine ⟨check _ _ _ son_iff,⟨atMode (pair .tatpurusa "dāmaka" 2 "putra" 1),by decide⟩,
    ⟨atMode {pair .tatpurusa "gārgī" 1 "putra" 1 with firstGender := .feminine},by decide⟩⟩

/-- The first member's designations include the name of an individual,
a particular subtype or a synonym in each class. More than one class
may hold. Parental kin are those related through either parent. -/
def sonBlock (b : Frame) := son b &&
  b.designations.any fun d =>
    [Designation.teacher,.ruler,.officiant,.kinByWife,.parentalKin].contains d

def ExcludedParent (b : Frame) := SonSource b ∧ ∃ d ∈ b.designations,
  d = .teacher ∨ d = .ruler ∨ d = .officiant ∨ d = .kinByWife ∨ d = .parentalKin

private def teachersSon :=
  {pair .tatpurusa "śākaṭāyana" 4 "putra" 1 with designations := [.teacher]}

-- coverage: 6.2.133 | exactSonBlock | Block 132 after a teacher, ruler, officiant, relative through marriage to the wife or parental kin and restore compound-final udātta.
-- reading: 6.2.133 | exactSonBlock | Kāśikā including synonyms, specific kinds and individual names by ākhyā, with explicit compound-final reversion. | Masculine first member, its designations, compound and second stem, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactSonBlock : RuleExact "6.2.133" (run .rightLast sonBlock) (Assign .rightLast ExcludedParent) := by
  refine ⟨check _ _ _ ?_,⟨atMode teachersSon .rightLast,by decide⟩,
    ⟨atMode teachersSon .rightFirst,by decide⟩⟩
  intro b
  simp [sonBlock,son_iff,ExcludedParent,List.contains_iff_mem]

def sonAccent (b : Frame) :=
  if sonBlock b then readings .rightLast false son b else readings .rightFirst false son b

theorem priority (b : Frame) (h : ExcludedParent b) :
    sonAccent b = [score b .rightLast] := by
  have hs := (son_iff b).mpr h.1
  have hb : sonBlock b = true := by simpa [sonBlock,son_iff,List.contains_iff_mem,ExcludedParent] using h
  simp [sonAccent,hb,readings,hs]

def genitive (ys : List String) (b : Frame) :=
  b.kind == .tatpurusa && b.sourceCase == .genitive && !b.living && ys.contains b.right.key

def InanimateGenitive (b : Frame) :=
  b.kind = .tatpurusa ∧ b.sourceCase = .genitive ∧ b.living = false

private def material (x : String) (n : Nat) (y : String) (m : Nat) :=
  {pair .tatpurusa x n y m with sourceCase := .genitive}

-- coverage: 6.2.134 | exactPowder | In tatpuruṣa give initial udātta to all twelve cūrṇādi members following a non-prāṇin genitive.
-- reading: 6.2.134 | exactPowder | Puṣpā Kāśikā list, taking aprāṇin of the first member and requiring its genitive construction. | Compound, underlying case, first referent's prāṇin status, second key, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactPowder : RuleExact "6.2.134"
    (run .rightFirst (genitive ["cūrṇa","karipa","kariva","śākina","śākaṭa","drākṣā",
      "tūsta","kundama","dalapa","camasī","cakkana","caula"]))
    (Assign .rightFirst fun b => InanimateGenitive b ∧
      (b.right.key = "cūrṇa" ∨ b.right.key = "karipa" ∨ b.right.key = "kariva" ∨
       b.right.key = "śākina" ∨ b.right.key = "śākaṭa" ∨ b.right.key = "drākṣā" ∨
       b.right.key = "tūsta" ∨ b.right.key = "kundama" ∨ b.right.key = "dalapa" ∨
       b.right.key = "camasī" ∨ b.right.key = "cakkana" ∨ b.right.key = "caula")) := by
  refine ⟨check _ _ _ ?_,⟨atMode (material "mudga" 1 "cūrṇa" 1),by decide⟩,
    ⟨atMode {material "matsya" 1 "cūrṇa" 1 with living := true},by decide⟩⟩
  intro b
  simp [genitive,InanimateGenitive,List.contains_iff_mem,and_assoc]

def six := genitive ["kāṇḍa","cīra","palala","sūpa","śāka","kūla"]

-- coverage: 6.2.135 | exactSix | Give the six earlier stems from kāṇḍa through kūla initial udātta after a non-prāṇin genitive in tatpuruṣa.
-- reading: 6.2.135 | exactSix | Kāśikā lifting the censure, comparison, mixture and name restrictions for precisely these six. | Compound, underlying case, first prāṇin status, second key, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactSix : RuleExact "6.2.135" (run .rightFirst six)
    (Assign .rightFirst fun b => InanimateGenitive b ∧
      (b.right.key = "kāṇḍa" ∨ b.right.key = "cīra" ∨ b.right.key = "palala" ∨
       b.right.key = "sūpa" ∨ b.right.key = "śāka" ∨ b.right.key = "kūla")) := by
  refine ⟨check _ _ _ ?_,⟨atMode (material "nadī" 1 "kūla" 1),by decide⟩,
    ⟨atMode (material "samudra" 2 "sūda" 1),by decide⟩⟩
  intro b
  simp [six,genitive,InanimateGenitive,List.contains_iff_mem,and_assoc]

example : let q := atMode (material "darbha" 1 "cīra" 1)
    run .rightFirst six q = true ∧ run .rightFirst cloth q = false := by decide

def stand (b : Frame) := stems .tatpurusa ["kuṇḍa"] b && b.rightSense == .grove

-- coverage: 6.2.136 | exactGrove | Give initial udātta to kuṇḍa as a second member denoting a grove in tatpuruṣa.
-- reading: 6.2.136 | exactGrove | Kāśikā on the figurative vana sense, with the earlier genitive condition discharged. | Compound and stem, second lexical sense, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactGrove : RuleExact "6.2.136" (run .rightFirst stand)
    (Assign .rightFirst fun b => b.kind = .tatpurusa ∧ b.right.key = "kuṇḍa" ∧
      b.rightSense = .grove) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {material "darbha" 1 "kuṇḍa" 1 with rightSense := .grove},by decide⟩,
    ⟨atMode (material "mṛd" 0 "kuṇḍa" 1),by decide⟩⟩
  intro b
  simp [stand,stems,List.contains_iff_mem,and_assoc]

/-! ## Retention of lexical pitch -/

def synonym (b : Frame) := b.kind == .tatpurusa && b.rightSense == .bhagala

/-- Use bhagāla as a denotation following the Nyāsa. The input sense
is shared by bhagāla, kapāla, nadāla and other actual synonyms in
this use. The test supplies the medial udātta of kapāla. -/
private def fragment : Frame :=
  {pair .tatpurusa "kumbhī" 1 "kapāla" 2 with
    rightSense := .bhagala,
    right := ⟨"kapāla",{lexical := .low},[{lexical := .high},{lexical := .low}]⟩}

-- coverage: 6.2.137 | exactBhagala | Preserve the lexical pitch of the tatpuruṣa second member denoting bhagāla, including synonyms.
-- reading: 6.2.137 | exactBhagala | Kāśikā and Nyāsa take the designation as semantic, switching from initial udātta to retention. | Compound type, second denotation, lexical pitches of the constituents and proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactBhagala : RuleExact "6.2.137" (run .natural synonym)
    (Assign .natural fun b => b.kind = .tatpurusa ∧ b.rightSense = .bhagala) := by
  refine ⟨check _ _ _ ?_,
    ⟨⟨fragment,[.low,.low,.low,.high,.low]⟩,by decide⟩,⟨atMode fragment,by decide⟩⟩
  intro b
  simp [synonym]


/-- otherStems gives the complete remaining morphological forms
of the second stem at this level. For instance kakud from the
avasthā deletion still has kakuda in the wider paradigm. -/
def white (b : Frame) :=
  b.kind == .bahuvrihi && b.left.key == "śiti" && b.right.key != "bhasad" &&
  (b.right :: b.otherStems).all fun w => w.all.length ≤ 2

-- coverage: 6.2.138 | exactWhite | Retain second lexical pitch after śiti in bahuvrīhi when all relevant stem forms have at most two vowels, excluding bhasad.
-- reading: 6.2.138 | exactWhite | Kāśikā on nitya as a requirement across morphological variants including unshortened kakuda. | Compound, stems, complete set of second stem alternants, slot pitches and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactWhite : RuleExact "6.2.138" (run .natural white)
    (Assign .natural fun b => b.kind = .bahuvrihi ∧ b.left.key = "śiti" ∧
      b.right.key ≠ "bhasad" ∧ b.right.all.length ≤ 2 ∧
      ∀ w ∈ b.otherStems, w.all.length ≤ 2) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode (pair .bahuvrihi "śiti" 1 "pāda" 1) .natural,by decide⟩,
    ⟨atMode {pair .bahuvrihi "śiti" 1 "kakud" 1 with
      otherStems := [word "kakuda" 2]} .natural,by decide⟩⟩
  intro b
  simp [white,List.all_eq_true,and_assoc]

def connected (b : Frame) :=
  b.kind == .tatpurusa && (b.gati || b.karaka.isSome || b.upapada)

def Connected (b : Frame) := b.kind = .tatpurusa ∧
  (b.gati = true ∨ (∃ r, b.karaka = some r) ∨ b.upapada = true)

private theorem connected_iff (b : Frame) : connected b = true ↔ Connected b := by
  simp [connected,Connected,Option.isSome_iff_exists,or_assoc]

def derivative (b : Frame) := connected b && b.rightAffix.isSome

private def maker : Frame :=
  {pair .tatpurusa "pra" 0 "kāraka" 2 with
    gati := true, rightAffix := some (.other "ṇvul")}

-- coverage: 6.2.139 | exactDerivative | Preserve a kṛt second member after gati, kāraka or upapada in tatpuruṣa.
-- reading: 6.2.139 | exactDerivative | Kāśikā resuming tatpuruṣa after the intervening bahuvrīhi rule, before special final accent rules. | Compound, first member relations, second affix analysis, slot pitches and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactDerivative : RuleExact "6.2.139" (run .natural derivative)
    (Assign .natural fun b => Connected b ∧ ∃ k, b.rightAffix = some k) := by
  refine ⟨check _ _ _ ?_,⟨atMode maker .natural,by decide⟩,
    ⟨atMode {maker with
      gati := false, left := word "devadatta" 3,
      sourceCase := .genitive} .natural,by decide⟩⟩
  intro b
  simp [derivative,connected_iff,Option.isSome_iff_exists]

/-- Whole keys here are citation labels for the ten Puṣpā Kāśikā
entries. Use the dvandva citation forms where the list gives duals.
These denote the particular compounds, irrespective of the case and
number in which they later occur. This rule operates independently
of the low-initial restriction on deity dvandvas. -/
def paired (b : Frame) :=
  ["vanaspati","bṛhaspati","śacīpati","tanūnapāt","narāśaṃsa","śunaḥśepa",
   "śaṇḍāmarkau","tṛṣṇāvarūtrī","bambāviśvavayasau","marmṛtyu"].contains b.whole

private def tree : Frame := {pair .tatpurusa "vana" 1 "pati" 1 with whole := "vanaspati"}

-- coverage: 6.2.140 | exactPaired | Preserve both members' lexical contours simultaneously in vanaspati and the other nine specified compounds.
-- reading: 6.2.140 | exactPaired | Puṣpā Kāśikā enumeration including the listed dvandvas independently of deity status and second initial pitch. | Lexical compound identity, constituent pitch analyses and proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactPaired : RuleExact "6.2.140" (run .both paired)
    (Assign .both fun b => b.whole = "vanaspati" ∨ b.whole = "bṛhaspati" ∨
      b.whole = "śacīpati" ∨ b.whole = "tanūnapāt" ∨ b.whole = "narāśaṃsa" ∨
      b.whole = "śunaḥśepa" ∨ b.whole = "śaṇḍāmarkau" ∨ b.whole = "tṛṣṇāvarūtrī" ∨
      b.whole = "bambāviśvavayasau" ∨ b.whole = "marmṛtyu") := by
  refine ⟨check _ _ _ ?_,
    ⟨⟨tree,[.high,.low,.high,.low]⟩,by decide⟩,⟨atMode tree .natural,by decide⟩⟩
  intro b
  simp [paired,List.contains_iff_mem]

def divine (b : Frame) := b.kind == .dvandva && b.leftSense == .deity && b.rightSense == .deity

def Deities (b : Frame) := b.kind = .dvandva ∧ b.leftSense = .deity ∧ b.rightSense = .deity

private theorem divine_iff (b : Frame) : divine b = true ↔ Deities b := by
  simp [divine,Deities,and_assoc]

private def deities (x : String) (y : Member) : Frame :=
  {left := word x 1, right := y, kind := .dvandva, leftSense := .deity, rightSense := .deity}

/-- Use the initial-high variant of bṛhat recorded at 140. Thus
the second constituent already has two primary peaks and 142 will
leave this particular analysis alone. -/
private def triple := deities "indra"
  ⟨"bṛhaspati",{lexical := .high},[{lexical := .low},{lexical := .high},{lexical := .low}]⟩

-- coverage: 6.2.141 | exactDivine | In a deity dvandva copy both lexical contours simultaneously, including any multiple peaks.
-- reading: 6.2.141 | exactDivine | Kāśikā requiring deity reference on both sides, prior to the prohibition of 142. | Compound, both denotations, lexical contours including internal accent assignments and proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactDivine : RuleExact "6.2.141" (run .both divine) (Assign .both Deities) :=
  ⟨check _ _ _ divine_iff,
    ⟨⟨triple,[.high,.low,.high,.low,.high,.low]⟩,by decide⟩,
    ⟨atMode {triple with kind := .tatpurusa} .both,by decide⟩⟩

def suppress (b : Frame) :=
  divine b && b.right.first.lexical == .low &&
    !["pṛthivī","rudra","pūṣan","manthin"].contains b.right.key

def Suppressed (b : Frame) := Deities b ∧ b.right.first.lexical = .low ∧
  b.right.key ≠ "pṛthivī" ∧ b.right.key ≠ "rudra" ∧
  b.right.key ≠ "pūṣan" ∧ b.right.key ≠ "manthin"

private theorem suppress_iff (b : Frame) : suppress b = true ↔ Suppressed b := by
  simp [suppress,Suppressed,divine_iff,List.contains_iff_mem,and_assoc]

private def agni := deities "indra" ⟨"agni",{lexical := .low},[{lexical := .high}]⟩
private def rudra := deities "soma" ⟨"rudra",{lexical := .low},[{lexical := .high}]⟩

-- coverage: 6.2.142 | exactSuppress | Reverse the simultaneous retention of 141 to compound-final udātta if the second member begins low, with four lexical exceptions.
-- reading: 6.2.142 | exactSuppress | Kāśikā on anudātta of the second initial and the four exceptions. The prohibition targets 141 independently of the listed compounds in 140. | Deity dvandva analysis, second stem and initial pitch, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactSuppress : RuleExact "6.2.142" (run .rightLast suppress) (Assign .rightLast Suppressed) :=
  ⟨check _ _ _ suppress_iff,⟨atMode agni .rightLast,by decide⟩,
    ⟨atMode rudra .rightLast,by decide⟩⟩

/-- Resolve these three prescriptions. A lexical assignment from
140 survives independently of the prohibition of 141. -/
def combined (b : Frame) :=
  if paired b then [score b .both]
  else if suppress b then [score b .rightLast]
  else readings .both false divine b

theorem divine_result (b : Frame) (h : Deities b) :
    combined b = [score b (if paired b || !suppress b then .both else .rightLast)] := by
  have hd := (divine_iff b).mpr h
  cases hp : paired b <;> cases hs : suppress b <;> simp [combined,hp,hs,readings,hd]

example : combined agni = [[.low,.low,.low,.high]] ∧
    combined rudra = [[.high,.low,.low,.high]] ∧
    combined triple = [[.high,.low,.high,.low,.high,.low]] := by decide

/-! ## Final udātta of the second member

Kṛt keys identify the analyzed suffix family, including the
uṇādi kthan and athan under tha and atha, and ac in the joined
sequence aj-ap. Merely spelling an ending similarly is insufficient.
The first relation is the one available in this compound. For
instance su in the sense of praise is karmapravacanīya, giving
no gati relation here. The following prescriptions are each tested
before resolution against any more specific competing prescription. -/

def eight (b : Frame) := connected b &&
  [some Krt.tha,some .atha,some .ghan,some .kta,some .ac,some .ap,some .itra,some .ka].contains b.rightAffix

def Eight (b : Frame) := Connected b ∧
  (b.rightAffix = some .tha ∨ b.rightAffix = some .atha ∨
   b.rightAffix = some .ghan ∨ b.rightAffix = some .kta ∨
   b.rightAffix = some .ac ∨ b.rightAffix = some .ap ∨
   b.rightAffix = some .itra ∨ b.rightAffix = some .ka)

private def praised :=
  {pair .tatpurusa "su" 0 "stuta" 1 with rightAffix := some .kta}

-- coverage: 6.2.144 | exactEight | Assign final udātta to a second member in any of eight affix classes following gati, kāraka or upapada in tatpuruṣa.
-- reading: 6.2.144 | exactEight | Kāśikā including kthan, athan, ghañ, kta, ac, ap, itra and ka, excluding purely karmapravacanīya su. | Compound, first member relations and second suffix analysis, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactEight : RuleExact "6.2.144" (run .rightLast eight) (Assign .rightLast Eight) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {pair .tatpurusa "pra" 0 "bheda" 1 with
      gati := true, rightAffix := some .ghan} .rightLast,by decide⟩,
    ⟨atMode praised .rightLast,by decide⟩⟩
  intro b
  simp [eight,Eight,connected_iff,List.contains_iff_mem]

def specialKta (b : Frame) := connected b && b.rightAffix == some .kta &&
  (b.left.key == "su" || b.comparison == .firstStandard)

-- coverage: 6.2.145 | exactComparison | After su or a comparison standard assign final udātta to the kta second member in the inherited relational environment.
-- reading: 6.2.145 | exactComparison | Kāśikā on the two separate alternatives and the continued gati, kāraka or upapada requirement, overriding the earlier first-member treatments. | Compound and grammatical relations, first stem or comparison, second suffix, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactComparison : RuleExact "6.2.145" (run .rightLast specialKta)
    (Assign .rightLast fun b => Connected b ∧ b.rightAffix = some .kta ∧
      (b.left.key = "su" ∨ b.comparison = .firstStandard)) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {pair .tatpurusa "su" 0 "kṛta" 1 with
      gati := true, rightAffix := some .kta} .rightLast,by decide⟩,
    ⟨atMode praised .rightLast,by decide⟩⟩
  intro b
  simp [specialKta,connected_iff,and_assoc]

/-- Whole keys denote the listed lexical compound, before any
inflection. For saṃhitā the designation of a cow is decisive. -/
def namedKta (b : Frame) := connected b && b.rightAffix == some .kta && b.named &&
  !["ācita","paryācita","āsthāpita","parigṛhīta","nirukta","pratipanna",
    "praśliṣṭa","upahata","upasthita"].contains b.whole &&
  (b.whole != "saṃhitā" || b.cow)

def Name (b : Frame) := Connected b ∧ b.rightAffix = some .kta ∧ b.named = true ∧
  b.whole ≠ "ācita" ∧ b.whole ≠ "paryācita" ∧ b.whole ≠ "āsthāpita" ∧
  b.whole ≠ "parigṛhīta" ∧ b.whole ≠ "nirukta" ∧ b.whole ≠ "pratipanna" ∧
  b.whole ≠ "praśliṣṭa" ∧ b.whole ≠ "upahata" ∧ b.whole ≠ "upasthita" ∧
  (b.whole ≠ "saṃhitā" ∨ b.cow = true)

private theorem named_iff (b : Frame) : namedKta b = true ↔ Name b := by
  simp [namedKta,Name,connected_iff,List.contains_iff_mem,and_assoc]

private def joint : Frame :=
  {pair .tatpurusa "sam" 0 "hita" 1 with
    whole := "saṃhitā", named := true, gati := true, rightAffix := some .kta}

-- coverage: 6.2.146 | exactNames | In names assign final udātta to a kta second member after gati, kāraka or upapada, except ācitādi including saṃhitā away from cows.
-- reading: 6.2.146 | exactNames | Puṣpā Kāśikā list and its conditional exclusion of saṃhitā, before the further name restriction of 148. | Compound, whole lexical identity, naming and referent, grammatical relations, kta, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactNames : RuleExact "6.2.146" (run .rightLast namedKta) (Assign .rightLast Name) :=
  ⟨check _ _ _ named_iff,⟨atMode {joint with cow := true} .rightLast,by decide⟩,
    ⟨atMode joint .rightLast,by decide⟩⟩

/-- Apply the two directions of the niyama to 146. In the kāraka
case a blessing selects only datta and śruta, and conversely these
two receive this name accent only in the blessing use. Other kta
names without a blessing and the non-kāraka cases are undisturbed.
An empty result eliminates this name-based final accent only.
The earlier accent under 48 is a separate prescription. -/
def restrictedName (b : Frame) := namedKta b &&
  (!b.karaka.isSome || b.blessing == ["datta","śruta"].contains b.right.key)

def NameReading (b : Frame) := Name b ∧
  (b.karaka = none ∨ (b.blessing = true ↔ b.right.key = "datta" ∨ b.right.key = "śruta"))

private def given : Frame :=
  {pair .tatpurusa "deva" 1 "datta" 1 with
    whole := "devadatta", named := true, rightAffix := some .kta,
    karaka := some .agent, sourceCase := .instrumental}

-- coverage: 6.2.148 | exactBlessing | Filter the final accent of 146 after a kāraka so that use in a blessing and the two members datta or śruta coincide.
-- reading: 6.2.148 | exactBlessing | Kāśikā two-way restriction on the naming prescription, leaving non-kāraka cases and other unblessed kta names unaffected. | Full 146 analysis, first kāraka status, second key, blessing sense, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactBlessing : RuleExact "6.2.148" (run .rightLast restrictedName)
    (Assign .rightLast NameReading) := by
  refine ⟨check _ _ _ ?_,⟨atMode {given with blessing := true} .rightLast,by decide⟩,
    ⟨atMode given .rightLast,by decide⟩⟩
  intro b
  cases h : b.blessing <;>
    simp [restrictedName,NameReading,named_iff,h,List.contains_iff_mem]

example : run .rightLast restrictedName
    (atMode {given with
      whole := "devapālita", right := word "pālita" 2, blessing := true} .rightLast) = false ∧
    run .rightLast restrictedName
      (atMode {given with whole := "devakhātā", right := word "khāta" 1} .rightLast) = true := by decide

/-- agentState means that the first term predicates a state of
the actor at performance, including speech and other actions which
produce no new object. -/
def acting (b : Frame) :=
  b.kind == .tatpurusa && b.sourceCase == .instrumental && b.karaka == some .agent &&
  b.agentState && b.rightAffix == some .kta

private def muttering :=
  {pair .tatpurusa "supta" 1 "pralapita" 3 with
    sourceCase := .instrumental, karaka := some .agent, agentState := true,
    rightAffix := some .kta, rightFunction := .object}

-- coverage: 6.2.149 | exactActor | Give a kta second member final udātta when the instrumental first member denotes the state of the agent during the action.
-- reading: 6.2.149 | exactActor | Kāśikā on action generally including speaking, with the agent described as being in a particular condition. | Compound, first case and role, state predication, kta analysis, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactActor : RuleExact "6.2.149" (run .rightLast acting)
    (Assign .rightLast fun b => b.kind = .tatpurusa ∧ b.sourceCase = .instrumental ∧
      b.karaka = some .agent ∧ b.agentState = true ∧ b.rightAffix = some .kta) := by
  refine ⟨check _ _ _ ?_,⟨atMode muttering .rightLast,by decide⟩,
    ⟨atMode {muttering with agentState := false} .rightLast,by decide⟩⟩
  intro b
  simp [acting,and_assoc]

def participant (b : Frame) := b.kind == .tatpurusa && b.karaka.isSome

def Participant (b : Frame) := b.kind = .tatpurusa ∧ ∃ role, b.karaka = some role

private theorem participant_iff (b : Frame) : participant b = true ↔ Participant b := by
  simp [participant,Participant,Option.isSome_iff_exists]

/-- ana here is the affix designation, including lyuṭ. The role
of the derivative and the kāraka of its dependent are distinct. -/
def actionOrObject (b : Frame) :=
  participant b && b.rightAffix == some .ana &&
    [Function.action,.object].contains b.rightFunction

-- coverage: 6.2.150 | exactAna | Assign final udātta to a second member in ana denoting action or object after a kāraka.
-- reading: 6.2.150 | exactAna | Kāśikā accepting the two readings of lyuṭ and excluding instrumental denotation of the derivative. | Tatpuruṣa, first kāraka, second affix and its semantic function, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactAna : RuleExact "6.2.150" (run .rightLast actionOrObject)
    (Assign .rightLast fun b => Participant b ∧ b.rightAffix = some .ana ∧
      (b.rightFunction = .action ∨ b.rightFunction = .object)) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {pair .tatpurusa "odana" 2 "bhojana" 2 with
      karaka := some .object, rightAffix := some .ana, rightFunction := .action} .rightLast,by decide⟩,
    ⟨atMode {pair .tatpurusa "danta" 1 "dhāvana" 2 with
      karaka := some .object, rightAffix := some .ana, rightFunction := .other} .rightLast,by decide⟩⟩
  intro b
  simp [actionOrObject,participant_iff,List.contains_iff_mem,and_assoc]

/-- The two suffix classes use technical affix identity, including
manin under man. The yājakādi class is the same list as at
[2.2.9](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/),
using the Puṣpā text including pariṣecaka and snātaka. The four
named ana stems receive the treatment even outside the functions
in 150. A first member taking the genitive under the rules for kṛt
may still be a kāraka. -/
def otherParticipants (b : Frame) :=
  participant b &&
  (b.rightAffix == some .man || b.rightAffix == some .ktin ||
    ["vyākhyāna","śayana","āsana","sthāna","yājaka","pūjaka","paricāraka",
     "pariṣecaka","snātaka","adhyāpaka","utsādaka","udvartaka","hotṛ","potṛ",
     "bhartṛ","rathagaṇaka","pattigaṇaka","krīta"].contains b.right.key)

def NamedOrAffixed (b : Frame) := Participant b ∧
  (b.rightAffix = some .man ∨ b.rightAffix = some .ktin ∨
   b.right.key = "vyākhyāna" ∨ b.right.key = "śayana" ∨ b.right.key = "āsana" ∨
   b.right.key = "sthāna" ∨ b.right.key = "yājaka" ∨ b.right.key = "pūjaka" ∨
   b.right.key = "paricāraka" ∨ b.right.key = "pariṣecaka" ∨ b.right.key = "snātaka" ∨
   b.right.key = "adhyāpaka" ∨ b.right.key = "utsādaka" ∨ b.right.key = "udvartaka" ∨
   b.right.key = "hotṛ" ∨ b.right.key = "potṛ" ∨ b.right.key = "bhartṛ" ∨
   b.right.key = "rathagaṇaka" ∨ b.right.key = "pattigaṇaka" ∨ b.right.key = "krīta")

-- coverage: 6.2.151 | exactYajaka | Give final udātta after a kāraka to man and ktin derivatives, four listed stems, yājakādi and krīta.
-- reading: 6.2.151 | exactYajaka | Puṣpā Kāśikā on inherited kāraka and the complete yājakādi list of 2.2.9, independent of the sense restriction in 150. | Compound, first kāraka analysis, right technical affix and lexical stem, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactYajaka : RuleExact "6.2.151" (run .rightLast otherParticipants)
    (Assign .rightLast NamedOrAffixed) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {pair .tatpurusa "brāhmaṇa" 2 "yājaka" 2 with
      sourceCase := .genitive, karaka := some .object} .rightLast,by decide⟩,
    ⟨atMode {pair .tatpurusa "pra" 0 "kṛti" 1 with
      gati := true, rightAffix := some .ktin} .rightLast,by decide⟩⟩
  intro b
  simp [otherParticipants,NamedOrAffixed,participant_iff,List.contains_iff_mem,or_assoc]


def caseSource (c : CaseForm) (b : Frame) := b.kind == .tatpurusa && b.sourceCase == c

def merit (b : Frame) := caseSource .locative b && b.right.key == "puṇya"

-- coverage: 6.2.152 | exactMerit | Give puṇya final udātta after a locative first member.
-- reading: 6.2.152 | exactMerit | Kāśikā contrasting Veda in the locative with Veda in the instrumental in tatpuruṣa. | Compound, pre-deletion case, lexical stem, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactMerit : RuleExact "6.2.152" (run .rightLast merit)
    (Assign .rightLast fun b => b.kind = .tatpurusa ∧
      b.sourceCase = .locative ∧ b.right.key = "puṇya") := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {pair .tatpurusa "veda" 1 "puṇya" 1 with sourceCase := .locative} .rightLast,by decide⟩,
    ⟨atMode {pair .tatpurusa "veda" 1 "puṇya" 1 with sourceCase := .instrumental} .rightLast,by decide⟩⟩
  intro b
  simp [merit,caseSource,and_assoc]

def lack (b : Frame) := caseSource .instrumental b &&
  (b.rightSense == .deficiency || b.right.key == "kalaha")

private def instrument (x : String) (n : Nat) (y : String) (m : Nat) :=
  {pair .tatpurusa x n y m with sourceCase := .instrumental}

-- coverage: 6.2.153 | exactLack | Give final udātta to terms for deficiency or to kalaha after an instrumental first member.
-- reading: 6.2.153 | exactLack | Kāśikā main interpretation includes vikala and other ūna synonyms. The alternative adding the literal word artha is separate. | Compound, pre-deletion case, key and sense of the second term, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactLack : RuleExact "6.2.153" (run .rightLast lack)
    (Assign .rightLast fun b => b.kind = .tatpurusa ∧ b.sourceCase = .instrumental ∧
      (b.rightSense = .deficiency ∨ b.right.key = "kalaha")) := by
  refine ⟨check _ _ _ ?_,
    ⟨atMode {instrument "māṣa" 1 "vikala" 2 with rightSense := .deficiency} .rightLast,by decide⟩,
    ⟨atMode (instrument "dhānya" 1 "artha" 1) .rightLast,by decide⟩⟩
  intro b
  simp [lack,caseSource,and_assoc]

/-- For this analysis key identifies the underlying miśra lexeme.
Any accompanying preverbs are separately represented. A compact
is agreement to a common end by a pledge (paṇabandha). The alternate
explanation in terms of spatial proximity is a different reading. -/
def mixed (b : Frame) := caseSource .instrumental b && b.right.key == "miśra" &&
  b.rightPreverbs.isEmpty && !b.compact

-- coverage: 6.2.154 | exactMixed | Give unprefixed miśra final udātta after an instrumental outside the sense of compact.
-- reading: 6.2.154 | exactMixed | Kāśikā first reading of sandhi as pledged common purpose, retaining the instrumental condition from 153. | Compound, case, underlying lexeme, preverbs, sense of compact, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactMixed : RuleExact "6.2.154" (run .rightLast mixed)
    (Assign .rightLast fun b => b.kind = .tatpurusa ∧ b.sourceCase = .instrumental ∧
      b.right.key = "miśra" ∧ b.rightPreverbs = [] ∧ b.compact = false) := by
  refine ⟨check _ _ _ ?_,⟨atMode (instrument "guḍa" 1 "miśra" 1) .rightLast,by decide⟩,
    ⟨atMode {instrument "guḍa" 1 "miśra" 1 with rightPreverbs := ["sam"]} .rightLast,by decide⟩⟩
  intro b
  simp [mixed,caseSource,and_assoc]

example : run .rightLast mixed
    (atMode {instrument "brāhmaṇa" 2 "miśra" 1 with compact := true} .rightLast) = false := by decide

/-- The taddhita field records the meaning of an actual secondary
suffix on the second member. Property negation denies what warrants
the derivative's designation. Mere difference from the referent
of the corresponding positive noun is another analysis. -/
def denial (b : Frame) :=
  b.kind == .tatpurusa && b.left.key == "nañ" && b.negation == .property &&
  [some TaddhitaMeaning.sampadi,some .deserving,some .beneficial,some .sufficient].contains b.taddhita

private def calves :=
  {pair .tatpurusa "nañ" 0 "vatsīya" 2 with negation := .property, taddhita := some .beneficial}

-- coverage: 6.2.155 | exactDenial | Give the second member final udātta when nañ denies the property conveyed by a taddhita in one of four specified senses.
-- reading: 6.2.155 | exactDenial | Kāśikā on sampādi, arha, hita and alam, excluding mere otherness and homonymous meanings of non-taddhita formations. | Compound, nañ, negation scope and actual taddhita meaning, slots and contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactDenial : RuleExact "6.2.155" (run .rightLast denial)
    (Assign .rightLast fun b => b.kind = .tatpurusa ∧ b.left.key = "nañ" ∧
      b.negation = .property ∧ (b.taddhita = some .sampadi ∨ b.taddhita = some .deserving ∨
      b.taddhita = some .beneficial ∨ b.taddhita = some .sufficient)) := by
  refine ⟨check _ _ _ ?_,⟨atMode calves .rightLast,by decide⟩,
    ⟨atMode {calves with negation := .distinctness} .rightLast,by decide⟩⟩
  intro b
  simp [denial,List.contains_iff_mem,and_assoc]

end Panini.Certified.FinalAccent
