import Panini.RuleExact
import Panini.Batch.B084
import Panini.Batch.B110
import Panini.Batch.B111
import Panini.Batch.B112

/-!
# Local derivations from the end of the direction section onward

A proposal is a result of the specified local operation. Independent
alternatives and later changes do not count against that operation.
In particular a suffix query asks which derivative can be formed,
leaving use of an analytic expression under 4.1.82 external. Where
the sūtra itself offers a choice its alternatives are retained.
Lexical classes, senses, register and grammatical status are supplied
by earlier analysis. A residual class groups all inputs with the same
behavior at this step. The outputs are intermediate, before accent,
external sandhi and subsequent inflection.
-/

namespace Panini.Certified.Comparisons

open Batch
open B084 (Case)
open B111 (Direction Register)

structure Query (X Y : Type) where
  input : X
  proposed : Y

variable {X Y : Type}

def test [DecidableEq Y] (f : X → List Y) (q : Query X Y) : Bool :=
  decide (q.proposed ∈ f q.input)

@[simp] theorem test_iff [DecidableEq Y] (f : X → List Y) (q : Query X Y) :
    test f q = true ↔ q.proposed ∈ f q.input := by simp [test]

def gate (b : Bool) (ys : List Y) : List Y := if b then ys else []

@[simp] theorem mem_gate {y : Y} {b : Bool} {ys : List Y} :
    y ∈ gate b ys ↔ b = true ∧ y ∈ ys := by cases b <;> simp [gate]

/-! Only the specified primary direction words are distinguished.
None includes secondary uses of the same spelling. The strings retain
underlying final s and t. The preceding restriction against ablatives
has ended. -/

structure Orientation where
  stem : Option Direction
  source : Case
  sense : B110.Sense

def oriented (o : Orientation) : Bool :=
  [Case.nom, .abl, .loc].contains o.source && o.sense != .other

def context (o : Orientation) : Prop :=
  (o.source = .nom ∨ o.source = .abl ∨ o.source = .loc) ∧
  (o.sense = .direction ∨ o.sense = .place ∨ o.sense = .time)

theorem oriented_iff (o : Orientation) : oriented o = true ↔ context o := by
  unfold oriented context
  cases o.sense <;> simp

def asi (o : Orientation) : List (B110.Ending × String) :=
  gate (oriented o) (o.stem.toList.flatMap fun d =>
    (B111.directional d .asi).map fun w => (.asi, w))

def asiReading (q : Query Orientation (B110.Ending × String)) : Prop :=
  context q.input ∧
    ((q.input.stem = some .purva ∧ q.proposed = (.asi, "puras")) ∨
     (q.input.stem = some .adhara ∧ q.proposed = (.asi, "adhas")) ∨
     (q.input.stem = some .avara ∧ q.proposed = (.asi, "avas")))

-- coverage: 5.3.39 | exactAsi | Asi is paired with pur, adh and av for pūrva, adhara and avara respectively in the three cases and senses of astāti
-- reading: 5.3.39 | exactAsi | Kāśikā, The non-ablative restriction ends, asi adds a formation without removing astāti | Analysed primary direction word, meaning and case, output before final sound changes | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactAsi : RuleExact "5.3.39" (test asi) asiReading := by
  refine ⟨?_, ⟨⟨⟨some .avara, .abl, .place⟩, (.asi, "avas")⟩, rfl⟩,
    ⟨⟨⟨some .adhara, .acc, .place⟩, (.asi, "adhas")⟩, rfl⟩⟩
  intro q
  simp only [test_iff, asi, mem_gate, oriented_iff, asiReading]
  apply and_congr_right
  intro _
  cases q.input.stem with
  | none => simp
  | some d => cases d <;> simp [B111.directional, B111.offer] <;> rfl

/-- The default projects the first (shortened) form. The avara
exception permits the whole inventory. The affix itself is given. -/
def inAstati (optional : Bool) (p : Orientation × B110.Ending) : List String :=
  gate (oriented p.1 && p.2 == .astaati) (p.1.stem.toList.flatMap fun d =>
    let forms := B111.directional d .astati
    if optional then gate (d == .avara) forms else forms.take 1)

def astatiReading (q : Query (Orientation × B110.Ending) String) : Prop :=
  (context q.input.1 ∧ q.input.2 = .astaati) ∧
    ((q.input.1.stem = some .purva ∧ q.proposed = "purastāt") ∨
     (q.input.1.stem = some .adhara ∧ q.proposed = "adhastāt") ∨
     (q.input.1.stem = some .avara ∧ q.proposed = "avastāt"))

-- coverage: 5.3.40 | exactAstati | Before astāti the same stem replacements give purastāt, adhastāt and avastāt
-- reading: 5.3.40 | exactAstati | Kāśikā, General prescription before 5.3.41 adds the unshortened avara branch | Analysed direction term, source case, sense and following ending | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactAstati : RuleExact "5.3.40" (test (inAstati false)) astatiReading := by
  refine ⟨?_, ⟨⟨(⟨some .purva, .loc, .time⟩, .astaati), "purastāt"⟩, rfl⟩,
    ⟨⟨(⟨some .purva, .loc, .time⟩, .asi), "purastāt"⟩, rfl⟩⟩
  intro q
  simp only [test_iff, inAstati, mem_gate, Bool.and_eq_true, beq_iff_eq, oriented_iff, astatiReading]
  apply and_congr_right
  intro _
  cases q.input.1.stem with
  | none => simp
  | some d => cases d <;> simp [B111.directional, B111.offer] <;> rfl

def avaraReading (q : Query (Orientation × B110.Ending) String) : Prop :=
  (context q.input.1 ∧ q.input.2 = .astaati) ∧ q.input.1.stem = some .avara ∧
    (q.proposed = "avastāt" ∨ q.proposed = "avarastāt")

-- coverage: 5.3.41 | exactAvara | The option of avastāt or avarastāt is confined to avara with astāti
-- reading: 5.3.41 | exactAvara | Kāśikā, Both choices survive, no extension of the option to asi | Analysed direction term, source case, sense and following ending | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactAvara : RuleExact "5.3.41" (test (inAstati true)) avaraReading := by
  refine ⟨?_, ⟨⟨(⟨some .avara, .nom, .place⟩, .astaati), "avarastāt"⟩, rfl⟩,
    ⟨⟨(⟨some .avara, .nom, .place⟩, .asi), "avaras"⟩, rfl⟩⟩
  intro q
  simp only [test_iff, inAstati, mem_gate, Bool.and_eq_true, beq_iff_eq, oriented_iff, avaraReading]
  apply and_congr_right
  intro _
  cases q.input.1.stem with
  | none => simp
  | some d => cases d <;> simp [B111.directional, B111.offer] <;> rfl


/-! A count word describing the action is distinct from a count
describing its object. In the latter case the two counts are positive
group sizes before and after the operation on that object. The
general increasing or decreasing reading follows the Bālamanoramā
on 5.3.43. For further numerals the actual count denoted by a
particular expression is supplied by lexical analysis. -/

open B111 (FoldEnding Cardinal)

inductive CountWord where
  | eka | dvi | tri | furtherNumeral | nonNumeral
  deriving DecidableEq

inductive Counting where
  | actionManner | regroup (before after : Nat) | other

def numerical (w : CountWord) : Prop :=
  w = .eka ∨ w = .dvi ∨ w = .tri ∨ w = .furtherNumeral

theorem numerical_iff (w : CountWord) : (w != .nonNumeral) = true ↔ numerical w := by
  unfold numerical
  cases w <;> decide

def target : CountWord → Nat → Bool
  | .eka, n => n == 1
  | .dvi, n => n == 2
  | .tri, n => n == 3
  | .furtherNumeral, _ => true
  | .nonNumeral, _ => false

def matchesCount (w : CountWord) (n : Nat) : Prop :=
  (w = .eka ∧ n = 1) ∨ (w = .dvi ∧ n = 2) ∨ (w = .tri ∧ n = 3) ∨ w = .furtherNumeral

theorem target_iff (w : CountWord) (n : Nat) :
    target w n = true ↔ matchesCount w n := by cases w <;> simp [target, matchesCount]

def dha (objectChange : Bool) (p : CountWord × Counting) : List FoldEnding :=
  let ok := match p.2 with
    | .actionManner => !objectChange
    | .regroup i j => objectChange && target p.1 j && i != 0 && j != 0 && i != j
    | .other => false
  gate (p.1 != .nonNumeral && ok) [.dha]

def actionReading (q : Query (CountWord × Counting) FoldEnding) : Prop :=
  numerical q.input.1 ∧ q.input.2 = .actionManner ∧ q.proposed = .dha

-- coverage: 5.3.42 | exactActionDha | Dhā on a numeral expressing the manner of an action, excluding bare count and a change in the object
-- reading: 5.3.42 | exactActionDha | Kāśikā, Vidhā denotes a mode of action, the separate object extension follows in 5.3.43 | Analysed number word and its semantic relation to an action | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactActionDha : RuleExact "5.3.42" (test (dha false)) actionReading := by
  refine ⟨?_, ⟨⟨(.furtherNumeral, .actionManner), .dha⟩, rfl⟩,
    ⟨⟨(.eka, .other), .dha⟩, rfl⟩⟩
  rintro ⟨⟨w,u⟩,a⟩
  cases u <;> simp [dha, actionReading, ← numerical_iff]

def regroupReading (q : Query (CountWord × Counting) FoldEnding) : Prop :=
  numerical q.input.1 ∧
    (∃ i j, q.input.2 = .regroup i j ∧ matchesCount q.input.1 j ∧ ((0 < i ∧ i < j) ∨ (0 < j ∧ j < i))) ∧
    q.proposed = .dha

-- coverage: 5.3.43 | exactRegroup | The object extension of dhā on a numeral covers increases and decreases of a positive count
-- reading: 5.3.43 | exactRegroup | Bālamanoramā explains the Kāśikā examples of splitting and combining as changes from a smaller number to a larger one or the converse | Analysed numeral denoting the result and counts of the same substance before and after regrouping | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.43.htm
theorem exactRegroup : RuleExact "5.3.43" (test (dha true)) regroupReading := by
  refine ⟨?_, ⟨⟨(.eka, .regroup 7 1), .dha⟩, rfl⟩,
    ⟨⟨(.tri, .regroup 3 3), .dha⟩, rfl⟩⟩
  rintro ⟨⟨w,u⟩,a⟩
  cases u with
  | regroup i j =>
    have cmp : (i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j) ↔ (0 < i ∧ i < j) ∨ (0 < j ∧ j < i) := by omega
    have rel : (∃ x y, Counting.regroup i j = .regroup x y ∧ matchesCount w y ∧
        ((0 < x ∧ x < y) ∨ (0 < y ∧ y < x))) ↔
        matchesCount w j ∧ ((0 < i ∧ i < j) ∨ (0 < j ∧ j < i)) := by
      constructor
      · rintro ⟨x,y,h,e⟩
        cases h
        exact e
      · exact fun h => ⟨i,j,rfl,h⟩
    simp only [test_iff, dha, mem_gate, Bool.and_eq_true, regroupReading, rel]
    simp [← numerical_iff, target_iff, and_assoc, ← cmp]
  | _ => simp [dha, regroupReading]

/-- Replacement is a later step. Either source of dhā is admitted.
Any other ending (including a merely homophonous sequence) has the
residual tag. The first stage leaves edhāc for rule 46. -/
inductive Incoming where
  | actionDha | substanceDha | other
  deriving DecidableEq

inductive Stage where
  | first | pair | extended

def rank : CountWord → Option Cardinal
  | .eka => some .eka
  | .dvi => some .dvi
  | .tri => some .tri
  | _ => none

def replacements (stage : Stage) (p : CountWord × Incoming) : List FoldEnding :=
  gate (p.2 != .other) (p.1 |> rank |>.toList.flatMap fun n =>
    let xs := B111.alternatives n
    match stage with
    | .first => gate (xs.contains .dhyamun) xs
    | .pair => gate (xs.contains .dhamun) (xs.filter (· != .edhac))
    | .extended => gate (xs.contains .edhac) xs)

def fromDha (d : Incoming) : Prop := d = .actionDha ∨ d = .substanceDha

theorem replace_iff (s : Stage) (q : Query (CountWord × Incoming) FoldEnding) :
    test (replacements s) q = true ↔ fromDha q.input.2 ∧
      match s with
      | .first => q.input.1 = .eka ∧ (q.proposed = .dha ∨ q.proposed = .dhyamun)
      | .pair => (q.input.1 = .dvi ∨ q.input.1 = .tri) ∧
          (q.proposed = .dha ∨ q.proposed = .dhamun)
      | .extended => (q.input.1 = .dvi ∨ q.input.1 = .tri) ∧
          (q.proposed = .dha ∨ q.proposed = .dhamun ∨ q.proposed = .edhac) := by
  have i (d : Incoming) : d ≠ .other ↔ fromDha d := by unfold fromDha; cases d <;> decide
  rcases q with ⟨⟨w,d⟩,a⟩
  cases s <;> cases w <;>
    simp [replacements, i, rank, B111.alternatives, B111.offer]

-- coverage: 5.3.44 | exactEkaDha | After eka either source of dhā allows dhyamuñ or retention of dhā
-- reading: 5.3.44 | exactEkaDha | Kāśikā, Repetition of dhā includes both 5.3.42 and 5.3.43 | Numeral identity and incoming grammatical affix with its source | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactEkaDha : RuleExact "5.3.44" (test (replacements .first))
    (fun q => fromDha q.input.2 ∧ q.input.1 = .eka ∧
      (q.proposed = .dha ∨ q.proposed = .dhyamun)) := by
  exact ⟨replace_iff .first, ⟨⟨(.eka, .actionDha), .dhyamun⟩, rfl⟩,
    ⟨⟨(.dvi, .actionDha), .dhyamun⟩, rfl⟩⟩

-- coverage: 5.3.45 | exactPairDha | After dvi or tri, dhā can remain or become dhamuñ in both readings
-- reading: 5.3.45 | exactPairDha | Kāśikā, The option carries forward for both sources, before the further alternative of 5.3.46 | Numeral identity and incoming grammatical affix with its source | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactPairDha : RuleExact "5.3.45" (test (replacements .pair))
    (fun q => fromDha q.input.2 ∧ (q.input.1 = .dvi ∨ q.input.1 = .tri) ∧
      (q.proposed = .dha ∨ q.proposed = .dhamun)) := by
  exact ⟨replace_iff .pair, ⟨⟨(.dvi, .substanceDha), .dhamun⟩, rfl⟩,
    ⟨⟨(.dvi, .other), .dhamun⟩, rfl⟩⟩

-- coverage: 5.3.46 | exactEdhac | For dvi and tri edhāc joins dhamuñ and unchanged dhā
-- reading: 5.3.46 | exactEdhac | Kāśikā, Ca preserves the earlier option for either source of dhā | Numeral identity and incoming grammatical affix with its source | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactEdhac : RuleExact "5.3.46" (test (replacements .extended))
    (fun q => fromDha q.input.2 ∧ (q.input.1 = .dvi ∨ q.input.1 = .tri) ∧
      (q.proposed = .dha ∨ q.proposed = .dhamun ∨ q.proposed = .edhac)) := by
  exact ⟨replace_iff .extended, ⟨⟨(.tri, .actionDha), .edhac⟩, rfl⟩,
    ⟨⟨(.eka, .substanceDha), .edhac⟩, rfl⟩⟩


/-! A quality is identified by an arbitrary natural number. None
means that no nominal designation is being evaluated. An attack on
conduct alone cannot license pāśap for a grammarian whose competence
is admitted. -/
inductive PersonalEnding where
  | pashap | carat | rupya
  deriving DecidableEq

structure Critique where
  definingQuality : Option Nat
  censured : List Nat

def poorExample (c : Critique) : List PersonalEnding :=
  gate (c.definingQuality.toList.any c.censured.contains) [.pashap]

def yapya (q : Query Critique PersonalEnding) : Prop :=
  (∃ f, q.input.definingQuality = some f ∧ f ∈ q.input.censured) ∧ q.proposed = .pashap

-- coverage: 5.3.47 | exactPashap | Pāśap requires disparagement of the very quality that grounds the nominal designation
-- reading: 5.3.47 | exactPashap | Kāśikā, Criticism on an unrelated ground is insufficient | Defining property of the nominal and properties actually censured, represented by arbitrary identifiers | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactPashap : RuleExact "5.3.47" (test poorExample) yapya := by
  refine ⟨?_, ⟨⟨⟨some 2, [1,2]⟩, .pashap⟩, rfl⟩,
    ⟨⟨⟨some 2, [1]⟩, .pashap⟩, rfl⟩⟩
  rintro ⟨⟨f,xs⟩,a⟩
  cases f <;> simp [poorExample, yapya]

/-! The rank is that of a pūraṇa derivative, with none standing
for all other formations. Sequence includes all non-fraction uses.
The optional ña and the later special measure and animal part
provisions are isolated from the basic an rule. -/

open B111 (Plan OrdinalUse)

structure Share where
  ordinal : Option Nat
  register : Register
  use : OrdinalUse

def part (s : Share) : Prop :=
  s.use = .share ∨ s.use = .measure ∨ s.use = .animalLimb

theorem part_iff (s : Share) : s.use ≠ .sequence ↔ part s := by
  unfold part
  cases s.use <;> decide

def anChoice (tiya : Bool) (s : Share) : List Plan :=
  s.ordinal.toList.flatMap fun n =>
    gate (decide (n < 4) == tiya)
      (gate ((B111.fractions n s.register s.use).contains (.attach .an)) [.attach .an])

def tiyaReading (q : Query Share Plan) : Prop :=
  (q.input.ordinal = some 2 ∨ q.input.ordinal = some 3) ∧
    part q.input ∧ q.proposed = .attach .an

-- coverage: 5.3.48 | exactTiya | An is offered for the ordinal tīya fraction stems dvitīya and tṛtīya in either register
-- reading: 5.3.48 | exactTiya | Kāśikā, A pūraṇa suffix and a share meaning are required, sequence alone fails, no Vedic exclusion | Analysed pūraṇa rank or absence, share use and register, technical affix before accent | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactTiya : RuleExact "5.3.48" (test (anChoice true)) tiyaReading := by
  refine ⟨?_, ⟨⟨⟨some 3, .vedic, .share⟩, .attach .an⟩, rfl⟩,
    ⟨⟨⟨some 3, .vedic, .sequence⟩, .attach .an⟩, rfl⟩⟩
  intro q
  unfold tiyaReading
  rw [test_iff, anChoice]
  cases q.input.ordinal with
  | none => simp
  | some n =>
    simp [B111.anBoundary, ← part_iff]
    by_cases h : n = 2 ∨ n = 3
    · rcases h with rfl | rfl <;> simp
    · have hn : n ≠ 2 ∧ n ≠ 3 := by omega
      by_cases b : n < 4
      · have ng : ¬4 ≤ n := by omega
        simp [hn.1, hn.2, ng]
      · simp [hn.1, hn.2, b]

def earlyShare (q : Query Share Plan) : Prop :=
  (∃ n, q.input.ordinal = some n ∧ 4 ≤ n ∧ n ≤ 10) ∧
  q.input.register = .ordinary ∧ part q.input ∧ q.proposed = .attach .an

-- coverage: 5.3.49 | exactEarlyShare | Non-Vedic an extends the share rule to the fourth through tenth pūraṇa ranks
-- reading: 5.3.49 | exactEarlyShare | Bālamanoramā treats the second and third as already provided in both registers by 5.3.48 | Pūraṇa rank or absence, register, share meaning, technical affix before accent | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.49.htm
theorem exactEarlyShare : RuleExact "5.3.49" (test (anChoice false)) earlyShare := by
  refine ⟨?_, ⟨⟨⟨some 10, .ordinary, .share⟩, .attach .an⟩, rfl⟩,
    ⟨⟨⟨some 11, .ordinary, .share⟩, .attach .an⟩, rfl⟩⟩
  intro q
  unfold earlyShare
  rw [test_iff, anChoice]
  cases q.input.ordinal with
  | none => simp
  | some n =>
    have bound : n < 11 ↔ n ≤ 10 := by omega
    by_cases h : n < 4
    · have low : ¬4 ≤ n := by omega
      simp [h, low]
    · have n4 : 4 ≤ n := by omega
      have n2 : n ≠ 2 := by omega
      have n3 : n ≠ 3 := by omega
      simp [B111.anBoundary, ← part_iff, h, n4, n2, n3, bound, and_assoc, and_comm,
        and_left_comm]

def additionalNya (s : Share) : List Plan :=
  s.ordinal.toList.flatMap fun k =>
    let menu := B111.fractions k s.register s.use
    gate (menu.contains (.attach .nya)) (menu.filter (fun a =>
      a == .attach .an || a == .attach .nya))

def sixthEighth (q : Query Share Plan) : Prop :=
  (q.input.ordinal = some 6 ∨ q.input.ordinal = some 8) ∧
  q.input.register = .ordinary ∧ part q.input ∧
    (q.proposed = .attach .an ∨ q.proposed = .attach .nya)

-- coverage: 5.3.50 | exactSixthEighth | In ordinary sixth and eighth share formations ña joins the earlier an
-- reading: 5.3.50 | exactSixthEighth | Kāśikā, Ca preserves an before the special provision of 5.3.51, the Vedic exclusion continues | The ordinary ordinal ranks six and eight denote ṣaṣṭha and aṣṭama, with case of use and register given | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactSixthEighth : RuleExact "5.3.50" (test additionalNya) sixthEighth := by
  refine ⟨?_, ⟨⟨⟨some 6, .ordinary, .share⟩, .attach .nya⟩, rfl⟩,
    ⟨⟨⟨some 6, .vedic, .share⟩, .attach .nya⟩, rfl⟩⟩
  rintro ⟨⟨n,r,u⟩,a⟩
  simp only [test_iff, additionalNya, sixthEighth, part]
  cases n with
  | none => simp
  | some n =>
    by_cases h : n = 6 ∨ n = 8
    · rcases h with rfl | rfl <;> cases r <;> cases u <;>
        simp [B111.fractions, B111.offer]
    · have n6 : n ≠ 6 := by omega
      have n8 : n ≠ 8 := by omega
      simp [B111.additionalNya, n6, n8]


/-- On the Bālamanoramā interpretation the two affixes from
5.3.50 are already prescribed. The special menu operates within
that derivation. Thus its ordinary register is inherited. In the
eighth-share case the source of the elision is recorded even
though both elisions have the same audible result. -/
def matched (s : Share) : List Plan :=
  s.ordinal.toList.flatMap fun n =>
    let xs := B111.fractions n s.register s.use
    gate (xs.contains (.attach .kan) || xs.contains (.luk .an)) xs

def specialShare (q : Query Share Plan) : Prop :=
  q.input.register = .ordinary ∧
    ((q.input.ordinal = some 6 ∧ q.input.use = .measure ∧
      (q.proposed = .attach .an ∨ q.proposed = .attach .nya ∨ q.proposed = .attach .kan)) ∨
     (q.input.ordinal = some 8 ∧ q.input.use = .animalLimb ∧
      (q.proposed = .attach .an ∨ q.proposed = .attach .nya ∨
       q.proposed = .luk .an ∨ q.proposed = .luk .nya)))

-- coverage: 5.3.51 | exactMatchedShares | A sixth used as a measure adds kan and an eighth as an animal part permits luk of either preceding affix, retaining both earlier choices
-- reading: 5.3.51 | exactMatchedShares | Bālamanoramā treats the two preceding affixes as already prescribed by 5.3.50, inheriting the ordinary register, and ca retains both | Analysed pūraṇa rank, register and denotation of the share as a measure or an animal part | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.51.htm
theorem exactMatchedShares : RuleExact "5.3.51" (test matched) specialShare := by
  refine ⟨?_, ⟨⟨⟨some 8, .ordinary, .animalLimb⟩, .luk .nya⟩, rfl⟩,
    ⟨⟨⟨some 6, .ordinary, .animalLimb⟩, .luk .nya⟩, rfl⟩⟩
  rintro ⟨⟨n,r,u⟩,a⟩
  simp only [test_iff, matched, specialShare]
  cases n with
  | none => simp
  | some n =>
    by_cases h : n = 6 ∨ n = 8
    · rcases h with rfl | rfl <;> cases r <;> cases u <;>
        simp [B111.fractions, B111.offer]
    · have n6 : n ≠ 6 := by omega
      have n8 : n ≠ 8 := by omega
      simp [(B111.matchedShares n r u).1, (B111.matchedShares n r u).2.1, n6, n8]

/-! Absence of companions need not be numerical singularity.
A party can consist of several participants, each included in the
party being described. Assistance from outside the party is decisive.
The two sources for luk remain distinct. -/

def alone (p : CountWord × B111.EkaUse) : List Plan :=
  gate (p.1 == .eka) (B111.solitary p.2)

def unassisted : B111.EkaUse → Prop
  | .numeral => False
  | .party members helpers => members ≠ [] ∧ ¬∃ h, h ∈ helpers ∧ h ∉ members

def aloneReading (q : Query (CountWord × B111.EkaUse) Plan) : Prop :=
  q.input.1 = .eka ∧ unassisted q.input.2 ∧
    (q.proposed = .attach .akinic ∨ q.proposed = .attach .kan ∨
     q.proposed = .luk .akinic ∨ q.proposed = .luk .kan)

-- coverage: 5.3.52 | exactAlone | Unassisted eka licenses ākinic, kan and luk of either even for a plurality, excluding numerical eka
-- reading: 5.3.52 | exactAlone | Kāśikā, Ca carries kan and luk, the latter optional for either affix | Lexical identity, numeral versus party sense, participants and assistants as arbitrary identifiers | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactAlone : RuleExact "5.3.52" (test alone) aloneReading := by
  refine ⟨?_, ⟨⟨(.eka, .party [1,2] []), .luk .kan⟩, rfl⟩,
    ⟨⟨(.eka, .party [1,2] [3]), .attach .akinic⟩, rfl⟩⟩
  rintro ⟨⟨h,u⟩,a⟩
  cases u <;> simp [alone, aloneReading, unassisted, B111.solitary, B111.offer,
    not_and, and_assoc]

/-- The past and present indices are those of properties of the
referent or of the genitive relations of that referent, as appropriate.
A former relation does not imply that the person concerned has died.
The result records the base identity and marked suffix before joining. -/
inductive Role where
  | property
  | relation (source : Case)
  | other
  deriving DecidableEq

structure History where
  role : Role
  base : Nat
  past : List Nat
  current : List Nat

def former (genitive : Bool) (h : History) : List (Nat × PersonalEnding) :=
  let expected := if genitive then Role.relation .gen else .property
  let ceased := (h.past.filter (fun x => !h.current.contains x)).contains h.base
  gate (h.role == expected && ceased)
    (([PersonalEnding.carat] ++ if genitive then [PersonalEnding.rupya] else []).map (h.base, ·))

def previous (h : History) : Prop := h.base ∈ h.past ∧ h.base ∉ h.current

theorem ceased_iff (h : History) :
    (h.past.filter (fun x => !h.current.contains x)).contains h.base = true ↔
      previous h := by simp [previous]

-- coverage: 5.3.53 | exactFormerProperty | A property formerly borne by the referent gives caraṭ on the corresponding nominal
-- reading: 5.3.53 | exactFormerProperty | Kāśikā, Bhūtapūrva qualifies the sense of the base, in contrast to the genitive construction of 5.3.54 | Nominal identity and past and current properties of the same referent | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactFormerProperty : RuleExact "5.3.53" (test (former false))
    (fun q => q.input.role = .property ∧ previous q.input ∧
      q.proposed = (q.input.base, .carat)) := by
  refine ⟨?_, ⟨⟨⟨.property, 7, [7], []⟩, (7, .carat)⟩, rfl⟩,
    ⟨⟨⟨.property, 7, [7], [7]⟩, (7, .carat)⟩, rfl⟩⟩
  intro q
  simp [former, previous, and_assoc]

-- coverage: 5.3.54 | exactFormerRelation | For a former relation expressed with a genitive, the base takes rūpya or caraṭ
-- reading: 5.3.54 | exactFormerRelation | Kāśikā, Bhūtapūrva now qualifies the relation conveyed by the derivative, ca retains caraṭ | Source case and the former and current relation inventories indexed by their nominal bases | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactFormerRelation : RuleExact "5.3.54" (test (former true))
    (fun q => q.input.role = .relation .gen ∧ previous q.input ∧
      (q.proposed = (q.input.base, .carat) ∨ q.proposed = (q.input.base, .rupya))) := by
  refine ⟨?_, ⟨⟨⟨.relation .gen, 1, [1], [2]⟩, (1, .rupya)⟩, rfl⟩,
    ⟨⟨⟨.relation .abl, 1, [1], [2]⟩, (1, .rupya)⟩, rfl⟩⟩
  intro q
  simp [former, previous, and_assoc]


/-! Degree. A comparison supplies a rank for the item and one for
its standard. Only the ordering matters. The standard can be implicit,
the best of the other items, or another group. A previously intensified
nominal can again be compared. The frame records what the accompanying
expression means, independently of the degree suffix.

The ordinary routes below resolve the contrast of 55–57 and apply
the general filter of 58. They precede the exceptional permissions of
59–65. In particular a non-quality nominal does not receive an
ajādi through this general route. The special Vedic route extends it.
-/
open B112 (Degree)

inductive Word where
  | quality | otherNominal | trn | trc | finite | unrelated
  deriving DecidableEq

inductive Frame where
  | pair | separated | unmarked
  deriving DecidableEq

structure Comparison where
  word : Word
  rank : Nat
  standard : Nat
  frame : Frame
  register : Register

def comparePair (f : Frame) : List Degree :=
  if f == .unmarked then [.tamap, .isthan] else [.tarap, .iyasun]

def nominal (w : Word) : Prop :=
  w = .quality ∨ w = .otherNominal ∨ w = .trn ∨ w = .trc

def feasible (w : Word) : Prop := nominal w ∨ w = .finite

theorem word_iff (w : Word) :
    (w != .unrelated) = true ↔ feasible w := by
  unfold feasible nominal
  cases w <;> decide

def higher (s : Comparison) : Prop := s.standard < s.rank

def narrower (s : Comparison) : Prop := s.frame = .pair ∨ s.frame = .separated

def ordinaryDegree (s : Comparison) : List Degree :=
  gate (s.word != .unrelated && decide (s.standard < s.rank))
    ((comparePair s.frame).filter fun d => !d.vocalic || s.word == .quality)

def generalDegree (q : Query Comparison Degree) : Prop :=
  feasible q.input.word ∧ higher q.input ∧
    ((q.input.frame = .unmarked ∧
      (q.proposed = .tamap ∨ (q.proposed = .isthan ∧ q.input.word = .quality))) ∨
     (narrower q.input ∧
      (q.proposed = .tarap ∨ (q.proposed = .iyasun ∧ q.input.word = .quality))))

theorem ordinary_iff (q : Query Comparison Degree) :
    test ordinaryDegree q = true ↔ generalDegree q := by
  simp only [test_iff, ordinaryDegree, mem_gate, Bool.and_eq_true, word_iff,
    decide_eq_true_eq, generalDegree, higher, and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  unfold narrower
  cases q.input.frame <;> cases q.proposed <;>
    simp [comparePair, B112.vocalicDegree,
      show Degree.tarap.vocalic = false by rfl, show Degree.tamap.vocalic = false by rfl,
      show Degree.iyasun.vocalic = true by rfl, show Degree.isthan.vocalic = true by rfl]

def highest (verb : Bool) (s : Comparison) : List Degree :=
  gate ((s.word == .finite) == verb && s.frame == .unmarked) (ordinaryDegree s)

def highestNominal (q : Query Comparison Degree) : Prop :=
  nominal q.input.word ∧ higher q.input ∧ q.input.frame = .unmarked ∧
    (q.proposed = .tamap ∨ (q.proposed = .isthan ∧ q.input.word = .quality))

-- coverage: 5.3.55 | exactNominalHighest | Nominal excess outside the two comparative frames gives tamap and, on quality words, iṣṭhan by the general route
-- reading: 5.3.55 | exactNominalHighest | Kāśikā, With 5.3.57–58 applied, before 5.3.59–65, repeated intensification is possible | Source category, ordering relative to the contextual standard and meaning of any accompanying term | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactNominalHighest : RuleExact "5.3.55" (test (highest false)) highestNominal := by
  constructor
  · intro q
    rw [test_iff, highest, mem_gate]
    simp only [← test_iff ordinaryDegree, ordinary_iff,
      generalDegree, highestNominal, feasible, narrower]
    cases q.input.frame <;> cases q.input.word <;>
      simp [nominal, and_assoc, and_left_comm, and_comm]
  · exact ⟨⟨⟨.quality, 2, 1, .unmarked, .ordinary⟩, .isthan⟩, rfl⟩
  · exact ⟨⟨⟨.otherNominal, 2, 1, .unmarked, .ordinary⟩, .isthan⟩, rfl⟩

-- coverage: 5.3.56 | exactFiniteHighest | A finite verb in the general superlative frame receives tamap alone
-- reading: 5.3.56 | exactFiniteHighest | Kāśikā, The tiṅ extension is subject to 5.3.57 and the restriction of vowel-initial suffixes under 5.3.58 | Source category, comparison to a contextual standard and meaning of any accompanying term | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactFiniteHighest : RuleExact "5.3.56" (test (highest true))
    (fun q => q.input.word = .finite ∧ higher q.input ∧
      q.input.frame = .unmarked ∧ q.proposed = .tamap) := by
  refine ⟨?_, ⟨⟨⟨.finite, 2, 1, .unmarked, .ordinary⟩, .tamap⟩, rfl⟩,
    ⟨⟨⟨.finite, 2, 1, .unmarked, .ordinary⟩, .isthan⟩, rfl⟩⟩
  intro q
  rw [test_iff, highest, mem_gate]
  simp only [← test_iff ordinaryDegree, ordinary_iff,
    generalDegree, feasible, narrower]
  cases q.input.frame <;> cases q.input.word <;> simp [nominal]

def compareWith (s : Comparison) : List Degree :=
  gate (s.frame != .unmarked) (ordinaryDegree s)

def comparative (q : Query Comparison Degree) : Prop :=
  feasible q.input.word ∧ higher q.input ∧ narrower q.input ∧
    (q.proposed = .tarap ∨ (q.proposed = .iyasun ∧ q.input.word = .quality))

-- coverage: 5.3.57 | exactComparative | Reference to two or to a separated standard selects tarap and, on quality words, īyasun by the general route
-- reading: 5.3.57 | exactComparative | Kāśikā, Either frame admits both affixes without ordered pairing, applying 5.3.58 before exceptions 5.3.59–65, finite verbs included | Source category and ranks, a semantic pair or separated comparison expression identified upstream | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactComparative : RuleExact "5.3.57" (test compareWith) comparative := by
  refine ⟨?_, ⟨⟨⟨.quality, 2, 1, .separated, .ordinary⟩, .iyasun⟩, rfl⟩,
    ⟨⟨⟨.quality, 2, 1, .pair, .ordinary⟩, .isthan⟩, rfl⟩⟩
  intro q
  rw [test_iff, compareWith, mem_gate]
  simp only [← test_iff ordinaryDegree, ordinary_iff,
    generalDegree, comparative, narrower]
  cases q.input.frame <;> simp

-- coverage: 5.3.58 | exactQualityFilter | The two vowel-initial degrees are restricted to quality words while consonant-initial choices remain available
-- reading: 5.3.58 | exactQualityFilter | Kāśikā, A restriction on suffixes within 5.3.55–57, before the special permissions of 5.3.59ff | Nominal or verbal status, quality sense, ordering and comparison frame | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactQualityFilter : RuleExact "5.3.58" (test ordinaryDegree) generalDegree := by
  exact ⟨ordinary_iff,
    ⟨⟨⟨.quality, 2, 1, .pair, .ordinary⟩, .tarap⟩, rfl⟩,
    ⟨⟨⟨.trn, 2, 1, .pair, .ordinary⟩, .iyasun⟩, rfl⟩⟩

def agentDegree (s : Comparison) : List Degree :=
  gate (s.register == .vedic && [Word.trn, .trc].contains s.word &&
    decide (s.rank > s.standard)) ((comparePair s.frame).filter Degree.vocalic)

def agentReading (q : Query Comparison Degree) : Prop :=
  q.input.register = .vedic ∧ (q.input.word = .trn ∨ q.input.word = .trc) ∧
    higher q.input ∧ ((q.input.frame = .unmarked ∧ q.proposed = .isthan) ∨
      (narrower q.input ∧ q.proposed = .iyasun))

-- coverage: 5.3.59 | exactVedicAgent | Vedic tṛn and tṛc agent stems also license the vowel-initial affix corresponding to the comparison frame
-- reading: 5.3.59 | exactVedicAgent | Kāśikā, Both tṛ affixes are included, this addition leaves the consonant-initial options intact | Affix origin of the stem, register, comparison ranks and frame, before subsequent loss of tṛ | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactVedicAgent : RuleExact "5.3.59" (test agentDegree) agentReading := by
  refine ⟨?_, ⟨⟨⟨.trc, 3, 2, .pair, .vedic⟩, .iyasun⟩, rfl⟩,
    ⟨⟨⟨.trc, 3, 2, .pair, .ordinary⟩, .iyasun⟩, rfl⟩⟩
  intro q
  rw [test_iff, agentDegree, agentReading, narrower]
  cases q.input.frame <;> cases q.proposed <;>
    simp [comparePair, higher, and_assoc, B112.vocalicDegree]


/-! Stem substitutions. Strings in this section use SLP1. A degree
suffix may be supplied on the strength of the very prescription
that requires its presence, as the Kāśikā explains on 5.3.60. No
extra quality test is imposed. Other stems and other suffixes are
the two residual inputs. -/

open B112 (Lexeme Tape Possessive)

abbrev Environment := Option Lexeme × Option Degree

inductive Substitution where
  | shra | both | old | near | young

def stems (a : Substitution) (p : Environment) : List String :=
  match p with
  | (some b, some d) =>
    let xs := B112.bases b d
    gate d.vocalic (match a with
      | .shra => gate (b == .prashasya) (xs.take 1)
      | .both => gate (b == .prashasya) xs
      | .old => gate (b == .vrddha) (xs ++ ["varza"])
      | .near => gate ([Lexeme.antika, .badha].contains b) xs
      | .young => gate ([Lexeme.yuvan, .alpa].contains b) xs)
  | _ => []

def vowelDegree (d : Option Degree) : Prop := d = some .isthan ∨ d = some .iyasun

def changes (a : Substitution) (p : Option Lexeme) (w : String) : Prop :=
  match a with
  | .shra => p = some .prashasya ∧ w = "Sra"
  | .both => p = some .prashasya ∧ (w = "Sra" ∨ w = "jya")
  | .old => p = some .vrddha ∧ (w = "jya" ∨ w = "varza")
  | .near => (p = some .antika ∧ w = "neda") ∨ (p = some .badha ∧ w = "sADa")
  | .young =>
      (p = some .yuvan ∧ (w = "kan" ∨ w = "yuvan")) ∨
      (p = some .alpa ∧ (w = "kan" ∨ w = "alpa"))

theorem substitutions_iff (a : Substitution) (q : Query Environment String) :
    test (stems a) q = true ↔ vowelDegree q.input.2 ∧ changes a q.input.1 q.proposed := by
  rcases q with ⟨⟨b,d⟩,w⟩
  cases d with
  | none => simp [stems, vowelDegree]
  | some d =>
    cases b with
    | none => cases a <;> simp [stems, changes]
    | some b =>
      by_cases h : d.vocalic = true
      · have vd : vowelDegree (some d) := by
          simp [vowelDegree, (B112.vocalicDegree d).mp h]
        cases a <;> cases b <;> simp [vd, stems, B112.bases, h, Lexeme.spelling, changes]
      · have vd : ¬vowelDegree (some d) := by
          simpa [vowelDegree, B112.vocalicDegree] using h
        simp [stems, h, vd]

-- coverage: 5.3.60 | exactShra | Praśasya receives śra before either vowel-initial degree suffix
-- reading: 5.3.60 | exactShra | Kāśikā, The primary substitution, before the jya alternative of 5.3.61, carries its own permission to use ajādi | Identified lexeme and following suffix in a degree derivation, local base in SLP1 before subsequent sound changes | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactShra : RuleExact "5.3.60" (test (stems .shra))
    (fun q => vowelDegree q.input.2 ∧ changes .shra q.input.1 q.proposed) := by
  exact ⟨substitutions_iff .shra, ⟨⟨(some .prashasya, some .iyasun), "Sra"⟩, rfl⟩,
    ⟨⟨(some .prashasya, some .tarap), "Sra"⟩, rfl⟩⟩

-- coverage: 5.3.61 | exactSecondBase | Jya joins śra for praśasya before both vowel-initial degree affixes
-- reading: 5.3.61 | exactSecondBase | Kāśikā, The conjunction retains śra and excludes the unreplaced stem | Identified lexeme and following suffix in a degree derivation, local base in SLP1 before subsequent sound changes | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactSecondBase : RuleExact "5.3.61" (test (stems .both))
    (fun q => vowelDegree q.input.2 ∧ changes .both q.input.1 q.proposed) := by
  exact ⟨substitutions_iff .both, ⟨⟨(some .prashasya, some .iyasun), "jya"⟩, rfl⟩,
    ⟨⟨(some .prashasya, some .tarap), "jya"⟩, rfl⟩⟩

-- coverage: 5.3.62 | exactVrddha | Vṛddha admits jya beside the competing varṣa substitute before both vowel-initial degrees
-- reading: 5.3.62 | exactVrddha | Kāśikā, The Kāśikā expressly retains varṣa from 6.4.157 alongside jya by force of the two prescriptions | Identified lexeme and following suffix in a degree derivation, local base in SLP1 before subsequent sound changes | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactVrddha : RuleExact "5.3.62" (test (stems .old))
    (fun q => vowelDegree q.input.2 ∧ changes .old q.input.1 q.proposed) := by
  exact ⟨substitutions_iff .old, ⟨⟨(some .vrddha, some .iyasun), "varza"⟩, rfl⟩,
    ⟨⟨(some .vrddha, some .tarap), "varza"⟩, rfl⟩⟩

-- coverage: 5.3.63 | exactNedaSadha | Antika takes neda and bāḍha takes sādha before either vowel-initial degree
-- reading: 5.3.63 | exactNedaSadha | Kāśikā, Ordered pairing is between stems and replacements only, both affixes trigger each pair | Identified lexeme and following suffix in a degree derivation, local base in SLP1 before subsequent sound changes | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactNedaSadha : RuleExact "5.3.63" (test (stems .near))
    (fun q => vowelDegree q.input.2 ∧ changes .near q.input.1 q.proposed) := by
  exact ⟨substitutions_iff .near, ⟨⟨(some .badha, some .iyasun), "sADa"⟩, rfl⟩,
    ⟨⟨(some .badha, some .tarap), "sADa"⟩, rfl⟩⟩

-- coverage: 5.3.64 | exactKan | Yuvan and alpa can each change to kan or retain the base at this step before either vowel-initial degree
-- reading: 5.3.64 | exactKan | Kāśikā, Optional local replacement, retention of yuvan precedes its independent change to yava | Identified lexeme and following suffix in a degree derivation, local base in SLP1 before subsequent sound changes | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactKan : RuleExact "5.3.64" (test (stems .young))
    (fun q => vowelDegree q.input.2 ∧ changes .young q.input.1 q.proposed) := by
  exact ⟨substitutions_iff .young, ⟨⟨(some .yuvan, some .iyasun), "kan"⟩, rfl⟩,
    ⟨⟨(some .yuvan, some .tarap), "kan"⟩, rfl⟩⟩

/-- The stem is segmented before consonant alternation. Only a
genuine vin or matup is in scope. An identical final string of a
different origin takes the residual tag. -/
structure Possession where
  basis : Tape
  suffix : Option Possessive
  degree : Option Degree

def dropPossessive (s : Possession) : List Tape :=
  match s.suffix, s.degree with
  | some p, some d =>
    let original := s.basis ++ p.material
    let result := B112.possessiveBase s.basis p d
    gate (result != original) [result]
  | _, _ => []

def possessionReading (q : Query Possession Tape) : Prop :=
  (q.input.suffix = some .vini ∨ q.input.suffix = some .matup) ∧
    vowelDegree q.input.degree ∧ q.proposed = q.input.basis

-- coverage: 5.3.65 | exactPossessiveLuk | Luk removes the complete vin or matup component before either vowel-initial degree, retaining the arbitrary preceding basis
-- reading: 5.3.65 | exactPossessiveLuk | Kāśikā, The deletion itself establishes that the vowel-initial degrees occur after these stems | Segmented basis, affix identity before mat or vat alternation and following suffix | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactPossessiveLuk : RuleExact "5.3.65" (test dropPossessive) possessionReading := by
  refine ⟨?_, ⟨⟨⟨['x'], some .matup, some .isthan⟩, ['x']⟩, rfl⟩,
    ⟨⟨⟨['x'], some .matup, some .tamap⟩, ['x']⟩, rfl⟩⟩
  rintro ⟨⟨x,p,d⟩,w⟩
  cases p with
  | none => simp [dropPossessive, possessionReading]
  | some p =>
    cases d with
    | none => simp [dropPossessive, possessionReading, vowelDegree]
    | some d =>
      cases p <;> cases d <;> simp [dropPossessive, possessionReading,
        vowelDegree, B112.possessiveBase, B112.vocalicDegree, Possessive.material]


/-! The material to which a derivative attaches is supplied after
the relevant nominal preparation or as a finite word. SLP1 strings
show placement before any further junction. The tiṅ restriction to
neuter singular on verbal praise is recorded on the result, without
inflecting the derivative. -/

open B112 (Piece Reading Ending)

structure Description where
  host : Option Ending
  meaning : Option Reading
  material : String

inductive Route where
  | praise | approximate | prefixal | kind

def route (r : Route) (h : Ending) (a : Piece) : Bool :=
  match r with
  | .praise => a == .rupap
  | .approximate => [Piece.kalpap, .deshya, .deshiyar].contains a
  | .prefixal => h == .sup && [Piece.kalpap, .deshya, .deshiyar, .bahuc].contains a
  | .kind => a == .jatiyar

def describe (r : Route) (s : Description) : List (Piece × String) :=
  match s.host, s.meaning with
  | some h, some m => (B112.realize h m s.material).filter (fun p => route r h p.1)
  | _, _ => []

def approximation (x : String) (p : Piece × String) : Prop :=
  p = (.kalpap, x ++ "kalpa") ∨ p = (.deshya, x ++ "deSya") ∨
    p = (.deshiyar, x ++ "deSIya")

def ordinaryHost (h : Option Ending) : Prop := h = some .sup ∨ h = some .tin

def reading (r : Route) (q : Query Description (Piece × String)) : Prop :=
  let s := q.input
  let p := q.proposed
  match r with
  | .praise => ordinaryHost s.host ∧ s.meaning = some .praise ∧ p = (.rupap, s.material ++ "rUpa")
  | .approximate => ordinaryHost s.host ∧ s.meaning = some .slightShortfall ∧
      approximation s.material p
  | .prefixal => s.host = some .sup ∧ s.meaning = some .slightShortfall ∧
      (approximation s.material p ∨ p = (.bahuc, "bahu" ++ s.material))
  | .kind => s.host = some .sup ∧ s.meaning = some .particularKind ∧
      p = (.jatiyar, s.material ++ "jAtIya")

theorem description_iff (r : Route) (q : Query Description (Piece × String)) :
    test (describe r) q = true ↔ reading r q := by
  rcases q with ⟨⟨h,m,x⟩,p⟩
  cases h with
  | none => cases r <;> simp [describe, reading, ordinaryHost]
  | some h =>
    cases m with
    | none => cases r <;> simp [describe, reading]
    | some m =>
      cases r <;> cases h <;> cases m <;>
        simp [describe, reading, ordinaryHost, B112.realize, B112.pieces,
          Piece.attach, route, approximation, or_assoc]

inductive Agreement where
  | regular | neuterSingular
  deriving DecidableEq

def praise (s : Description) : List ((Piece × String) × Agreement) :=
  (describe .praise s).map fun p =>
    (p, if s.host == some .tin then .neuterSingular else .regular)

def excellence (q : Query Description ((Piece × String) × Agreement)) : Prop :=
  q.input.meaning = some .praise ∧ q.proposed.1 = (.rupap, q.input.material ++ "rUpa") ∧
    ((q.input.host = some .sup ∧ q.proposed.2 = .regular) ∨
     (q.input.host = some .tin ∧ q.proposed.2 = .neuterSingular))

-- coverage: 5.3.66 | exactRupap | Praise adds rūpap on either nominal or finite material, with neuter singular required on the verbal derivative
-- reading: 5.3.66 | exactRupap | Kāśikā, Praise marks excellence in the sense of the base, even for an otherwise disapproved profession, tiṅ carries from 5.3.56 | Word class, quality assessment in respect of the denotation and prepared material in SLP1 | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactRupap : RuleExact "5.3.66" (test praise) excellence := by
  refine ⟨?_, ⟨⟨⟨some .tin, some .praise, "pacati"⟩,
    ((.rupap, "pacatirUpa"), .neuterSingular)⟩, rfl⟩,
    ⟨⟨⟨some .tin, some .praise, "pacati"⟩, ((.rupap, "pacatirUpa"), .regular)⟩, rfl⟩⟩
  rintro ⟨s,p,t⟩
  have e := description_iff .praise ⟨s,p⟩
  simp only [test_iff, reading] at e
  have mapped (xs : List (Piece × String)) (v : Agreement) :
      (p,t) ∈ xs.map (fun x => (x,v)) ↔ p ∈ xs ∧ t = v := by
    rw [List.mem_map]
    constructor
    · rintro ⟨x,h,g⟩
      cases g
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨_,h,rfl⟩
  simp only [test_iff, praise, mapped, e, excellence]
  cases s.host with
  | none => simp [ordinaryHost]
  | some h => cases h <;> simp [ordinaryHost, and_assoc]

-- coverage: 5.3.67 | exactApproximation | A slight shortfall offers the three postposed alternatives kalpap, deśya and deśīyar on nominal and finite words
-- reading: 5.3.67 | exactApproximation | Kāśikā, The tiṅ extension continues, with slight incompleteness distinguished from a large shortfall, before adding bahuc | Word class, meaning and prepared material in SLP1 | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactApproximation : RuleExact "5.3.67" (test (describe .approximate))
    (reading .approximate) := by
  exact ⟨description_iff .approximate,
    ⟨⟨⟨some .tin, some .slightShortfall, "pacati"⟩, (.kalpap, "pacatikalpa")⟩, rfl⟩,
    ⟨⟨⟨some .sup, some .largeShortfall, "pawu"⟩, (.kalpap, "pawukalpa")⟩, rfl⟩⟩

-- coverage: 5.3.68 | exactBahuc | On sup words only, preposed bahuc joins the three postposed alternatives for slight incompleteness
-- reading: 5.3.68 | exactBahuc | Kāśikā, The prefix is optional, and sup excludes finite words from the enlarged set | Word class, meaning and prepared material in SLP1, placement before subsequent accent | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactBahuc : RuleExact "5.3.68" (test (describe .prefixal))
    (reading .prefixal) := by
  exact ⟨description_iff .prefixal,
    ⟨⟨⟨some .sup, some .slightShortfall, "pawu"⟩, (.bahuc, "bahupawu")⟩, rfl⟩,
    ⟨⟨⟨some .sup, some .slightShortfall, "pawu"⟩, (.bahuc, "pawubahu")⟩, rfl⟩⟩

-- coverage: 5.3.69 | exactJatiyar | Jātīyar is postposed to a sup base for a bearer of a particular kind, excluding manner alone
-- reading: 5.3.69 | exactJatiyar | Kāśikā, The kind qualifies the referent, unlike the pure manner of thāl, and the sup restriction continues | Word class, distinction between bearer and manner, prepared material in SLP1 | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactJatiyar : RuleExact "5.3.69" (test (describe .kind)) (reading .kind) := by
  exact ⟨description_iff .kind,
    ⟨⟨⟨some .sup, some .particularKind, "pawu"⟩, (.jatiyar, "pawujAtIya")⟩, rfl⟩,
    ⟨⟨⟨some .sup, some .mannerOnly, "pawu"⟩, (.jatiyar, "pawujAtIya")⟩, rfl⟩⟩


/-! The domain before iva. Each branch stands for its whole block,
including its local exceptions. A default here is inherited by that
branch before any more specific suffix is supplied. The connected
rules for individual meanings are treated separately below. Nominal
and personal-name hosts are ordinary nominal designations. A pronoun,
indeclinable or finite word has its own tag. -/

open B112 (Host Affix)

inductive Branch where
  | earlier | unknown | contempt | compassion | policy | small | short
  | slender | choice | reproach | likeness | later
  deriving DecidableEq

def inside (b : Branch) : Bool :=
  ![Branch.earlier, .likeness, .later].contains b

def beforeIva (b : Branch) : Prop :=
  b ∈ [Branch.unknown, .contempt, .compassion, .policy, .small, .short,
    .slender, .choice, .reproach]

theorem inside_iff (b : Branch) : inside b = true ↔ beforeIva b := by
  unfold beforeIva
  cases b <;> decide

def plain (h : Host) : Prop := h = .nominal ∨ h = .personName

theorem ka_iff (h : Host) : B112.ordinary h = .ka ↔ plain h := by
  unfold plain
  cases h <;> decide

def offerKa (p : Branch × Host) : List Affix :=
  let a := B112.ordinary p.2
  gate (inside p.1 && a == .ka) [a]

def kaReading (q : Query (Branch × Host) Affix) : Prop :=
  beforeIva q.input.1 ∧ plain q.input.2 ∧ q.proposed = .ka

-- coverage: 5.3.70 | exactKaDomain | The general ka provision covers ordinary nominal bases throughout the branches before the likeness rule
-- reading: 5.3.70 | exactKaDomain | Kāśikā, Default after the host exception 5.3.71 and before local replacements in each sense branch, ending before 5.3.96 | Host class and semantic branch in the 5.3 sequence, the selection branch includes both two and many | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactKaDomain : RuleExact "5.3.70" (test offerKa) kaReading := by
  refine ⟨?_, ⟨⟨(.unknown, .nominal), .ka⟩, rfl⟩,
    ⟨⟨(.likeness, .nominal), .ka⟩, rfl⟩⟩
  intro q
  simp only [test_iff, offerKa, mem_gate, Bool.and_eq_true, inside_iff,
    beq_iff_eq, List.mem_singleton, kaReading, ← ka_iff, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun e => by rw [e]

/-- The chosen word can be the stem or the inflected form according
to usage. An SLP1 sound is one element. The specification identifies
the rightmost vowel by its wholly non-vocalic tail. -/
def beforeTi (x y : Tape) : Prop :=
  ∃ l v r, x = l ++ v :: r ∧ B112.isVowel v = true ∧
    (∀ c ∈ r, B112.isVowel c = false) ∧ y = l ++ 'a' :: 'k' :: v :: r

theorem splitTape (x : Tape) :
    (∀ c ∈ x, B112.isVowel c = false) ∨
    ∃ l v r, x = l ++ v :: r ∧ B112.isVowel v = true ∧ (∀ c ∈ r, B112.isVowel c = false) := by
  induction x with
  | nil => exact .inl (by simp)
  | cons c xs ih =>
    rcases ih with no | ⟨l,v,r,h,hv,hr⟩
    · cases e : B112.isVowel c with
      | false => exact .inl (by simp [e]; exact no)
      | true => exact .inr ⟨[],c,xs,rfl,e,no⟩
    · exact .inr ⟨c::l,v,r,by simp [h],hv,hr⟩

theorem insertion_iff (x y : Tape) :
    B112.insertAk x = some y ↔ beforeTi x y := by
  constructor
  · intro e
    rcases splitTape x with no | ⟨l,v,r,h,hv,hr⟩
    · rw [B112.noVowel x no] at e
      contradiction
    · rw [h,B112.beforeTi l v r hv hr] at e
      exact ⟨l,v,r,h,hv,hr,(Option.some.inj e).symm⟩
  · rintro ⟨l,v,r,rfl,hv,hr,rfl⟩
    exact B112.beforeTi l v r hv hr

structure Insertion where
  branch : Branch
  host : Host
  word : Tape

def insert (s : Insertion) : List Tape :=
  gate (inside s.branch && B112.ordinary s.host == .akac) (B112.insertAk s.word).toList

def inserted (q : Query Insertion Tape) : Prop :=
  beforeIva q.input.branch ∧
  (q.input.host = .indeclinable ∨ q.input.host = .pronoun ∨ q.input.host = .finite) ∧
    beforeTi q.input.word q.proposed

-- coverage: 5.3.71 | exactAkac | Akac inserts ak immediately before the final vowel of an indeclinable, pronoun or finite word in the pre-iva domain
-- reading: 5.3.71 | exactAkac | Kāśikā, Tiṅ carries forward, the supplied locus follows usage, placement is before 5.3.72 and excludes separate vārttika additions for tūṣṇīm | Semantic branch, grammatical host class and stem or inflected locus as an arbitrary SLP1 sequence | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactAkac : RuleExact "5.3.71" (test insert) inserted := by
  refine ⟨?_, ⟨⟨⟨.unknown, .pronoun, "sarve".toList⟩, "sarvake".toList⟩, rfl⟩,
    ⟨⟨⟨.unknown, .nominal, "sarve".toList⟩, "sarvake".toList⟩, rfl⟩⟩
  intro q
  simp [insert, inserted, inside_iff, B112.akacHost, insertion_iff, and_assoc]

def changeK (s : Insertion) : List Tape :=
  gate (inside s.branch && s.host == .indeclinable && s.word.getLast? == some 'k')
    (B112.akac s.host s.word).toList

def dental (q : Query Insertion Tape) : Prop :=
  beforeIva q.input.branch ∧ q.input.host = .indeclinable ∧
    ∃ x, q.input.word = x ++ ['k'] ∧ beforeTi (x ++ ['d']) q.proposed

-- coverage: 5.3.72 | exactFinalK | With akac on a k-final indeclinable the final k becomes d and ak precedes ṭi
-- reading: 5.3.72 | exactFinalK | Kāśikā, The linked operation retains the indeclinable condition, the d is underlying before word-final changes | Pre-iva branch and grammatical class, input in SLP1 at the akac step | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactFinalK : RuleExact "5.3.72" (test changeK) dental := by
  refine ⟨?_, ⟨⟨⟨.contempt, .indeclinable, "Dik".toList⟩, "Dakid".toList⟩, rfl⟩,
    ⟨⟨⟨.contempt, .indeclinable, "Dik".toList⟩, "Dakik".toList⟩, rfl⟩⟩
  rintro ⟨⟨b,h,x⟩,y⟩
  simp only [test_iff, changeK, mem_gate, inside_iff, Bool.and_eq_true,
    beq_iff_eq, dental, and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  rintro rfl
  constructor
  · rintro ⟨e,p⟩
    have tail : x.dropLast ++ ['k'] = x := by
      obtain ⟨z,rfl⟩ := List.getLast?_eq_some_iff.mp e
      simp
    exact ⟨x.dropLast, tail.symm, by
      simpa [B112.akac, B112.ordinary, B112.finalChange, e, insertion_iff] using p⟩
  · rintro ⟨z,rfl,u⟩
    simp [B112.akac, B112.ordinary, B112.finalChange, insertion_iff, u]


/-! The sense branches below query the identity of the affix.
Placement and the connected k change have their own steps above.
The naming exception is to ka. On an akac host it leaves the general
rule intact even if a designation is intended. We test affix identity
on the given host class, leaving a reanalysis as an ordinary noun
to the input. A personal name is itself an ordinary
nominal at this step, so a prior name does not by itself prevent
use as a new derogatory designation.

In the compassion branches the person directly pitied differs from
an instrument associated with compassion. Following Nyāsa on 5.3.77,
conciliation and a gift are compatible with the relevant attitude.
Coercion and sowing dissension do not qualify.
-/

open B112 (Use Relation)

structure Speech where
  host : Host
  sense : Option Use
  material : Tape

def regularAffix (h : Host) (a : Affix) : Prop :=
  (plain h ∧ a = .ka) ∨
  ((h = .pronoun ∨ h = .indeclinable ∨ h = .finite) ∧ a = .akac)

theorem regular_iff (h : Host) (a : Affix) : a = B112.ordinary h ↔ regularAffix h a := by
  cases h <;> simp [B112.ordinary, regularAffix, plain]

inductive Channel where
  | knowledge | blame | name | direct | means

def baseMarker (a : Affix) : Bool := [Affix.ka, .akac, .kan].contains a

def baseChoices (s : Speech) (u : Use) : List Affix :=
  let h := if u == .disparage true && s.host == .personName then Host.nominal else s.host
  (B112.choices h s.material u).filter baseMarker

def semantic (ch : Channel) (s : Speech) : List Affix :=
  match ch, s.sense with
  | .knowledge, some (.knowledge k d) => baseChoices s (.knowledge k d)
  | .blame, some (.disparage n) =>
    if n && B112.ordinary s.host == .ka then [] else baseChoices s (.disparage false)
  | .name, some (.disparage true) => baseChoices s (.disparage true)
  | .direct, some (.compassion .recipient) => baseChoices s (.compassion .recipient)
  | .means, some (.compassion (.instrument m)) => baseChoices s (.compassion (.instrument m))
  | _, _ => []

def associated (u : Option Use) : Prop :=
  u = some (.compassion (.instrument .gentleSpeech)) ∨
  u = some (.compassion (.instrument .gift))

def meaning (ch : Channel) (q : Query Speech Affix) : Prop :=
  let s := q.input
  match ch with
  | .knowledge => s.sense = some (.knowledge true false) ∧ regularAffix s.host q.proposed
  | .blame => (s.sense = some (.disparage false) ∨
      (s.sense = some (.disparage true) ∧ ¬plain s.host)) ∧ regularAffix s.host q.proposed
  | .name => s.sense = some (.disparage true) ∧ plain s.host ∧ q.proposed = .kan
  | .direct => s.sense = some (.compassion .recipient) ∧ regularAffix s.host q.proposed
  | .means => associated s.sense ∧ regularAffix s.host q.proposed

theorem careChoices (s : Speech) (r : Relation) :
    baseChoices s (.compassion r) =
    gate r.licensed [B112.ordinary s.host] := by
  have erase : ((B112.extras s.host s.material).filter baseMarker) = [] := by
    unfold B112.extras
    split <;> rfl
  have pre : baseMarker (B112.ordinary s.host) = true := by
    cases s.host <;> rfl
  cases r with
  | recipient =>
    simp [baseChoices, B112.choices, B112.inherited, B112.Relation.licensed, erase, pre, gate, List.filter_cons]
  | instrument m =>
    cases m <;> simp [baseChoices, B112.choices, B112.inherited,
      B112.Relation.licensed, B112.Means.kind, erase, pre, gate, List.filter_cons]

theorem semantic_iff (ch : Channel) (q : Query Speech Affix) :
    test (semantic ch) q = true ↔ meaning ch q := by
  rcases q with ⟨⟨h,u,x⟩,a⟩
  cases u with
  | none => cases ch <;> simp [semantic, meaning, associated]
  | some u =>
    cases u with
    | knowledge k d =>
      cases ch <;> simp [semantic, meaning, associated]
      cases k <;> cases d <;> cases h <;>
        simp [baseChoices, baseMarker, B112.choices, B112.inherited, B112.ordinary, ← regular_iff]
    | disparage n =>
      cases n <;> cases ch <;> simp [semantic, meaning, associated]
      all_goals cases h <;> simp [baseChoices, baseMarker, B112.choices, B112.inherited, B112.ordinary,
        plain, ← regular_iff]
    | compassion r =>
      cases r with
      | recipient => cases ch <;> simp [semantic, meaning, associated, careChoices,
          B112.Relation.licensed, regular_iff]
      | instrument m => cases ch <;> cases m <;>
          simp [semantic, meaning, associated, careChoices, B112.Relation.licensed,
            B112.Means.kind, regular_iff]

-- coverage: 5.3.73 | exactUnknown | Recognition with an unknown particular licenses ka or akac according to the host
-- reading: 5.3.73 | exactUnknown | Kāśikā, The kind must be recognized while a relevant detail such as ownership remains unknown | Word class and independent knowledge of kind and of the particular in question | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactUnknown : RuleExact "5.3.73" (test (semantic .knowledge)) (meaning .knowledge) := by
  exact ⟨semantic_iff .knowledge,
    ⟨⟨⟨.nominal, some (.knowledge true false), "aSva".toList⟩, .ka⟩, rfl⟩,
    ⟨⟨⟨.nominal, some (.knowledge false false), "aSva".toList⟩, .ka⟩, rfl⟩⟩

-- coverage: 5.3.74 | exactBlame | Disparagement gives ka or akac according to the host except where naming replaces ka by kan
-- reading: 5.3.74 | exactBlame | Kāśikā, The naming exception of 5.3.75 is to ka alone, preserving akac on pronominal, indeclinable and finite hosts | Host class, disparaging meaning and naming intent | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactBlame : RuleExact "5.3.74" (test (semantic .blame)) (meaning .blame) := by
  exact ⟨semantic_iff .blame,
    ⟨⟨⟨.pronoun, some (.disparage true), "sarva".toList⟩, .akac⟩, rfl⟩,
    ⟨⟨⟨.finite, some (.knowledge true true), "pacati".toList⟩, .akac⟩, rfl⟩⟩

-- coverage: 5.3.75 | exactBlameName | A disparaging derivative intended as a name replaces ordinary nominal ka by kan
-- reading: 5.3.75 | exactBlameName | Kāśikā, The exception targets ka, with the resulting name as the relevant designation | Nominal class, disparagement and naming intent | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactBlameName : RuleExact "5.3.75" (test (semantic .name)) (meaning .name) := by
  exact ⟨semantic_iff .name,
    ⟨⟨⟨.nominal, some (.disparage true), "aSva".toList⟩, .kan⟩, rfl⟩,
    ⟨⟨⟨.nominal, some (.disparage false), "aSva".toList⟩, .kan⟩, rfl⟩⟩

-- coverage: 5.3.76 | exactDirectCare | Direct compassion for the referent invokes ka or akac according to the host
-- reading: 5.3.76 | exactDirectCare | Kāśikā, The direct relation of 5.3.76, prior to the special alternatives for personal names | Word class and relation of the referent to the compassionate attitude | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactDirectCare : RuleExact "5.3.76" (test (semantic .direct)) (meaning .direct) := by
  exact ⟨semantic_iff .direct,
    ⟨⟨⟨.finite, some (.compassion .recipient), "pacati".toList⟩, .akac⟩, rfl⟩,
    ⟨⟨⟨.finite, some (.compassion (.instrument .force)), "pacati".toList⟩, .akac⟩, rfl⟩⟩

-- coverage: 5.3.77 | exactAssociatedCare | A connected means of conciliating or giving in compassion invokes ka or akac according to the host
-- reading: 5.3.77 | exactAssociatedCare | Kāśikā, Nyāsa excludes division and coercion from the indirect compassionate relation, prior to the name alternatives | Host class, compassion and the associated strategy, distinguished from the direct recipient | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.77.htm
theorem exactAssociatedCare : RuleExact "5.3.77" (test (semantic .means)) (meaning .means) := by
  exact ⟨semantic_iff .means,
    ⟨⟨⟨.nominal, some (.compassion (.instrument .gift)), "aSva".toList⟩, .ka⟩, rfl⟩,
    ⟨⟨⟨.nominal, some (.compassion (.instrument .division)), "aSva".toList⟩, .ka⟩, rfl⟩⟩


/-! The special personal names. A bare name and a name whose first
member is upa can no longer be distinguished reliably by their first
three letters after sandhi. We use the original morphological member
and count the vowels of the actual name. The Eastern reference is
honorific in the Kāśikā. The alternatives are marked affixes, before
the truncations of 5.3.83 and following. -/

structure NameUse where
  utterance : Speech
  initialMember : Option String

inductive NameEnding where
  | existing (a : Affix)
  | adac | vuc
  deriving DecidableEq

inductive NameStep where
  | thac | more | upa

def compassion : Option Use → Bool
  | some (.compassion r) => r.licensed
  | _ => false

def compassionate (u : Option Use) : Prop :=
  u = some (.compassion .recipient) ∨ associated u

theorem compassionate_iff (u : Option Use) : compassion u = true ↔ compassionate u := by
  cases u with
  | none => simp [compassion, compassionate, associated]
  | some u =>
    cases u with
    | compassion r =>
      cases r with
      | recipient => unfold compassionate associated; decide
      | instrument m => cases m <;> unfold compassionate associated <;> decide
    | _ => simp [compassion, compassionate, associated]

def nameMenu (n : NameStep) (s : NameUse) : List NameEnding :=
  let x := s.utterance
  let extra := B112.extras x.host x.material
  let menu := (B112.ordinary x.host :: extra).map NameEnding.existing
  gate (compassion x.sense && !extra.isEmpty) (match n with
    | .thac => menu.take 2
    | .more => menu
    | .upa => gate (s.initialMember == some "upa") (menu ++ [.adac, .vuc]))

def longName (s : Speech) : Prop :=
  s.host = .personName ∧
    ∃ a b c rest, s.material.filter B112.isVowel = a :: b :: c :: rest

theorem length_iff (xs : Tape) : 2 < xs.length ↔
    ∃ a b c rest, xs = a :: b :: c :: rest := by
  cases xs with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b xs => cases xs <;> simp

def firstOptions (a : NameEnding) : Prop :=
  a = .existing .ka ∨ a = .existing .thac

def laterOptions (a : NameEnding) : Prop :=
  firstOptions a ∨ a = .existing .ghan ∨ a = .existing .ilac

def nameReading (n : NameStep) (q : Query NameUse NameEnding) : Prop :=
  let x := q.input.utterance
  compassionate x.sense ∧ longName x ∧
    match n with
    | .thac => firstOptions q.proposed
    | .more => laterOptions q.proposed
    | .upa => q.input.initialMember = some "upa" ∧
        (laterOptions q.proposed ∨ q.proposed = .adac ∨ q.proposed = .vuc)

theorem names_iff (n : NameStep) (q : Query NameUse NameEnding) :
    test (nameMenu n) q = true ↔ nameReading n q := by
  rcases q with ⟨⟨⟨h,u,x⟩,i⟩,a⟩
  simp only [test_iff, nameMenu, nameReading, longName, ← length_iff, B112.extras,
    B112.vowelCount]
  by_cases p : h = .personName ∧ 2 < (x.filter B112.isVowel).length
  · obtain ⟨rfl,k⟩ := p
    cases n <;> simp [k, B112.ordinary, compassionate_iff, firstOptions,
      laterOptions, or_assoc]
  · simp only [if_neg p]
    simp [p]

-- coverage: 5.3.78 | exactThac | A human name with at least three vowels has the option of ṭhac beside ka in either compassion branch
-- reading: 5.3.78 | exactThac | Kāśikā, Both 5.3.76 and 5.3.77 carry forward, with the Nyāsa restriction on compassionate means, before 5.3.79 | Analysed personal name or other word in SLP1, compassion and its relation to the referent | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactThac : RuleExact "5.3.78" (test (nameMenu .thac)) (nameReading .thac) := by
  exact ⟨names_iff .thac,
    ⟨⟨⟨⟨.personName, some (.compassion .recipient), "devadatta".toList⟩, some "deva"⟩,
      .existing .thac⟩, rfl⟩,
    ⟨⟨⟨⟨.personName, some (.compassion .recipient), "datta".toList⟩, none⟩,
      .existing .thac⟩, rfl⟩⟩

-- coverage: 5.3.79 | exactGhanIlac | Ghan and ilac join both earlier suffix choices on qualifying polysyllabic human names
-- reading: 5.3.79 | exactGhanIlac | Kāśikā, Both compassion branches and the three-vowel lower bound continue, ca preserves ka and ṭhac | Name class, SLP1 material and type of compassionate relation, including the Nyāsa distinction on means | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactGhanIlac : RuleExact "5.3.79" (test (nameMenu .more)) (nameReading .more) := by
  exact ⟨names_iff .more,
    ⟨⟨⟨⟨.personName, some (.compassion .recipient), "devadatta".toList⟩, some "deva"⟩,
      .existing .ilac⟩, rfl⟩,
    ⟨⟨⟨⟨.nominal, some (.compassion .recipient), "devadatta".toList⟩, some "deva"⟩,
      .existing .ilac⟩, rfl⟩⟩

-- coverage: 5.3.80 | exactUpaName | Names beginning with the member upa add aḍac and vuc to ka, ṭhac, ghan and ilac
-- reading: 5.3.80 | exactUpaName | Kāśikā, The reference to the Eastern teachers is honorific, the three-vowel and compassion conditions continue | Original first member before sandhi, name class, SLP1 material and type of compassionate relation | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactUpaName : RuleExact "5.3.80" (test (nameMenu .upa)) (nameReading .upa) := by
  exact ⟨names_iff .upa,
    ⟨⟨⟨⟨.personName, some (.compassion .recipient), "upendradatta".toList⟩, some "upa"⟩,
      .adac⟩, rfl⟩,
    ⟨⟨⟨⟨.personName, some (.compassion .recipient), "devadatta".toList⟩, some "deva"⟩,
      .adac⟩, rfl⟩⟩


/-- The class word is now being used as a personal name. The
alternative to choosing kan leaves any other attested derivation
undisturbed. In particular this optional event does not prescribe
ilac on every short name. -/
inductive Origin where
  | classTerm | other
  deriving DecidableEq

def namedClass (p : Speech × Origin) : List (Option Affix) :=
  gate (p.1.host == .personName && p.2 == .classTerm && compassion p.1.sense)
    [some .kan, none]

def classReading (q : Query (Speech × Origin) (Option Affix)) : Prop :=
  q.input.2 = .classTerm ∧ q.input.1.host = .personName ∧
    compassionate q.input.1.sense ∧ (q.proposed = some .kan ∨ q.proposed = none)

-- coverage: 5.3.81 | exactClassTerm | A class term used as a human name permits kan or declining that option in either compassion branch with no vowel minimum
-- reading: 5.3.81 | exactClassTerm | Kāśikā, Vā continues but bahvac does not, declining kan leaves independently attested alternatives to their own prescriptions | Class-term origin, actual personal-name use, relation to compassion as in 5.3.76–77 | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactClassTerm : RuleExact "5.3.81" (test namedClass) classReading := by
  refine ⟨?_, ⟨⟨(⟨.personName, some (.compassion .recipient), "siMha".toList⟩,
    .classTerm), some .kan⟩, rfl⟩,
    ⟨⟨(⟨.nominal, some (.compassion .recipient), "siMha".toList⟩,
    .classTerm), some .kan⟩, rfl⟩⟩
  intro q
  simp [namedClass, classReading, compassionate_iff, and_assoc, and_left_comm, and_comm]

/-- Outer members in reverse order, each internally in forward
lexical order before sandhi. For instance vyāghra-mahājina has
two outer members. In the second member mahat precedes ajina.
This preserves a constituent boundary which a flat sequence loses. -/
structure Compound where
  host : Host
  sense : Option Use
  reversedMembers : List (List String)

def endsAjina (xs : List String) : Bool := xs.reverse.head? == some "ajina"

theorem endsAjina_iff (xs : List String) :
    endsAjina xs = true ↔ ∃ prefixWords, xs = prefixWords ++ ["ajina"] := by
  simp only [endsAjina, beq_iff_eq]
  constructor
  · intro h
    cases e : xs.reverse with
    | nil => simp [e] at h
    | cons a ys =>
      simp [e] at h
      exact ⟨ys.reverse, by rw [← List.reverse_reverse xs, e, List.reverse_cons, h]⟩
  · rintro ⟨p,rfl⟩
    simp

def loseAjina (c : Compound) : List (List (List String) × Affix) :=
  match c.reversedMembers with
  | final :: rest =>
    gate (c.host == .personName && c.sense == some (.compassion .recipient) &&
      endsAjina final && !rest.isEmpty) [(rest.reverse, .kan)]
  | [] => []

def ajinaReading (q : Query Compound (List (List String) × Affix)) : Prop :=
  q.input.host = .personName ∧ q.input.sense = some (.compassion .recipient) ∧
    q.proposed.2 = .kan ∧ q.proposed.1 ≠ [] ∧
    ∃ inner, q.input.reversedMembers = (inner ++ ["ajina"]) :: q.proposed.1.reverse

-- coverage: 5.3.82 | exactAjina | A personal compound name in ajina for the recipient of compassion takes kan and loses its whole final member
-- reading: 5.3.82 | exactAjina | Kāśikā and Nyāsa, Direct compassion, with deletion of the entire last member even if internally complex as in vyāghramahājina | Human-name status, relation to compassion and nested compound members before sandhi | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.82.htm
theorem exactAjina : RuleExact "5.3.82" (test loseAjina) ajinaReading := by
  refine ⟨?_, ⟨⟨⟨.personName, some (.compassion .recipient), [["mahat","ajina"],["vyāghra"]]⟩,
    ([["vyāghra"]], .kan)⟩, rfl⟩,
    ⟨⟨⟨.personName, some (.compassion .recipient), [["mahat","ajina"],["vyāghra"]]⟩,
    ([["vyāghra"],["mahat"]], .kan)⟩, rfl⟩⟩
  rintro ⟨⟨h,u,m⟩,w,a⟩
  cases m with
  | nil => simp [loseAjina, ajinaReading]
  | cons x xs =>
    simp [loseAjina, ajinaReading, endsAjina_iff, and_assoc]
    intro hh hu
    constructor
    · rintro ⟨hx,hn,rfl,ha⟩
      simp [hx,hn,ha]
    · rintro ⟨ha,hn,hx,rfl⟩
      simp [hx,hn,ha]


/-! Truncation is a step after the personal-name affix has been
selected. None represents other origins, even if the sounds match.
For the present provision the vowel-initial status of ghan and vuc
uses their substitutes iya and aka. The explicit mention of ṭha
includes ṭhac even when its substitute is k. The following computation
is the basic second-vowel rule before the exception of 5.3.84 and
the supplementary vārttikas about compounds and sandhi vowels. -/

def eligibleEnding : Option NameEnding → Bool
  | some (.existing .thac) => true
  | some a => B112.isVowel (match a with
      | .existing .ghan | .existing .ilac => 'i'
      | .adac | .vuc => 'a'
      | _ => 'k')
  | none => false

def sectionEnding (a : Option NameEnding) : Prop :=
  a = some (.existing .thac) ∨ a = some (.existing .ghan) ∨
  a = some (.existing .ilac) ∨ a = some .adac ∨ a = some .vuc

theorem ending_iff (a : Option NameEnding) : eligibleEnding a = true ↔ sectionEnding a := by
  unfold sectionEnding
  cases a with
  | none => decide
  | some a =>
    cases a with
    | existing e => cases e <;> decide
    | _ => decide

/-- Keep the tape through the vowel of zero-based index n. -/
def through (n : Nat) : Tape → Option Tape
  | [] => none
  | c :: cs =>
    if B112.isVowel c && n == 0 then some [c]
    else (through (if B112.isVowel c then n - 1 else n) cs).map (c :: ·)

theorem through_sound (n : Nat) (x y : Tape) (h : through n x = some y) :
    ∃ l v r, x = l ++ v :: r ∧ B112.isVowel v = true ∧
      (l.filter B112.isVowel).length = n ∧ y = l ++ [v] := by
  induction x generalizing n y with
  | nil => simp [through] at h
  | cons c cs ih =>
    rw [through] at h
    split at h
    · rename_i e
      simp at e
      exact ⟨[],c,cs,rfl,e.1,e.2.symm,(Option.some.inj h).symm⟩
    · rename_i e
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some'.mp h
      obtain ⟨l,v,r,hx,hv,hl,rfl⟩ := ih _ _ hz
      refine ⟨c::l,v,r,by simp [hx],hv,?_,rfl⟩
      cases g : B112.isVowel c <;> simp [g, List.filter_cons] at hl e ⊢ <;> omega

theorem through_complete (l : Tape) (v : Char) (r : Tape) (hv : B112.isVowel v = true) :
    through (l.filter B112.isVowel).length (l ++ v :: r) = some (l ++ [v]) := by
  induction l with
  | nil => simp [through, hv]
  | cons c cs ih =>
    cases g : B112.isVowel c <;> simp [through, List.filter_cons, g, ih]

def truncate (p : Tape × Option NameEnding) : List Tape :=
  gate (eligibleEnding p.2) (through 1 p.1).toList

def retained (q : Query (Tape × Option NameEnding) Tape) : Prop :=
  sectionEnding q.input.2 ∧
    ∃ l v r, q.input.1 = l ++ v :: r ∧ B112.isVowel v = true ∧
      (l.filter B112.isVowel).length = 1 ∧ q.proposed = l ++ [v]

-- coverage: 5.3.83 | exactSecondVowel | Before ṭhac or a vowel-initial name suffix of this section, retain the base through its second vowel inclusive
-- reading: 5.3.83 | exactSecondVowel | Kāśikā, General truncation before 5.3.84 and independent vārttika exceptions, following the iya and aka substitutes of ghan and vuc | Name material as an SLP1 tape and an affix already assigned in the compassion section, other origins marked separately | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactSecondVowel : RuleExact "5.3.83" (test truncate) retained := by
  refine ⟨?_, ⟨⟨("devadatta".toList, some (.existing .thac)), "deva".toList⟩, rfl⟩,
    ⟨⟨("devadatta".toList, some (.existing .ka)), "deva".toList⟩, rfl⟩⟩
  rintro ⟨⟨x,a⟩,y⟩
  simp only [test_iff, truncate, mem_gate, ending_iff, retained, Option.mem_toList]
  apply and_congr_right
  intro _
  constructor
  · exact through_sound 1 x y
  · rintro ⟨l,v,r,rfl,hv,hl,rfl⟩
    rw [← hl]
    exact through_complete l v r hv

end Panini.Certified.Comparisons
