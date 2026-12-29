import Panini.Indeclinables
import Panini.Fruit
import Panini.Batch.B003
import Panini.Batch.B151
import Panini.Batch.B163
import Panini.Batch.B165

/-!
# Why phala has a long vowel in the plural

Compare the worked derivation of phalāni and the Kāśikā on 6.4.8 at
https://ashtadhyayi.github.io/suutra/6.4/6.4.8/
and the account of the short śi substitute at
https://avg-sanskrit.org/sutras/1-1-42.html .

The shared domain is an ordinary neuter short-a stem in the non-vocative
nominative. The prefix preceding that a is preserved as a list of phones.
The equations are local to this boundary, prior to any retroflexion. They
do not license every prefix as a noun or decide other lexical exceptions.
Indices in Fruit traces start at zero. We compare the resulting states
and intermediate stem operations, without reading rule-number strings.
-/

namespace Panini.Integration.Strong

open Batch

def nominativeSlot (n : Fruit.Number) : Indeclinables.Slot :=
  ⟨.nominative, match n with
    | .singular => .singular
    | .dual => .dual
    | .plural => .plural⟩

/-- B163 retains the name of the source ending throughout substitution. -/
def source : Fruit.Number → B163.Ending
  | .singular => .su
  | .dual => .au
  | .plural => .jas

/-- Fruit distinguishes the two substitutes even after removal of ś.
Only those identities and the original sup labels matter to this test. -/
def identityAt : Fruit.Ending → Indeclinables.Ending
  | .shortShi | .shortI | .strongI => .shi
  | .su => .sup (nominativeSlot .singular)
  | .au => .sup (nominativeSlot .dual)
  | .jas => .sup (nominativeSlot .plural)
  | _ => .other

def designated (e : Fruit.Ending) : Bool :=
  Indeclinables.sarvanamasthana .neuter (identityAt e)

def endingAt (n : Fruit.Number) (index : Nat) : Option Fruit.Ending :=
  ((Fruit.trace n)[index]?).map (fun event => event.2.ending)

def strongAfterReplacement (n : Fruit.Number) : Bool :=
  (endingAt n 1).any designated

-- coverage: 1.1.42 | designation_agrees | Compare neuter first-case designations before and after replacement for all three numbers.
-- coverage: 7.1.20 | designation_agrees | The substituted neuter nominative plural in Fruit agrees with the śi projection.
-- connects: Panini.Indeclinables | Panini.Fruit | designation_agrees | The projection from original slots agrees with designation of the actual substituted endings.
-- connects: Panini.Indeclinables | Panini.Batch.B163 | designation_agrees | The slot projection and the source-based strong test agree on the neuter first triplet.
theorem designation_agrees (n : Fruit.Number) :
    endingAt n 0 = some (Fruit.nominative n) ∧
    (endingAt n 0).any designated = false ∧
    strongAfterReplacement n =
      Indeclinables.sarvanamasthana .neuter
        (Indeclinables.shiStage .neuter (nominativeSlot n)) ∧
    strongAfterReplacement n = B163.strong true (source n) ∧
    (strongAfterReplacement n = true ↔ n = .plural) := by
  cases n <;> decide

/-- Compare the actual dual and plural traces against the two scripts.
The erased ending keeps the original designation, even though the
classification transition itself occurs only after erasure in Fruit. -/
-- coverage: 7.1.19 | marker_paths | Neuter nominative au leads to the long substitute and visible ī without a strong designation.
-- coverage: 1.3.9 | marker_paths | Removing initial ś leaves distinct ī and i in the two non-singular traces.
-- connects: Panini.Batch.B003 | Panini.Fruit | marker_paths | Both the audible replacement and the designation agree across marker deletion in the dual and plural.
theorem marker_paths (n : Fruit.Number) (h : n ≠ .singular) :
    let script := if n = .dual then B003.longShi else B003.shi
    let original := if n = .dual then [B003.Sign.sound "au"] else B003.jas
    endingAt n 1 = some (if n = .dual then .longShi else .shortShi) ∧
    ((endingAt n 2).map (fun e => [e.text])) =
      some (B003.replaceAt false (B003.audible original) script) ∧
    strongAfterReplacement n = B003.strong true script ∧
    (endingAt n 2).any designated = B003.strong true script ∧
    (Fruit.Rule.classify ∈ (Fruit.trace n).map Prod.fst ↔ B003.strong true script = true) := by
  cases n <;> first | contradiction | decide

/-! The only material built locally is the stem boundary. B165 supplies
the SLP1 spellings of the Śivasūtra representatives. B151 reads them
right to left, with index one denoting the penult. -/

def slp : B163.Phone → Char
  | .listed sound => B165.letter sound
  | .aa => 'A'
  | .ii => 'I'
  | .uu => 'U'
  | .rr => 'F'

def encode (xs : B163.Stem) : B151.RWord := (xs.map slp).reverse

def shortStem (front : B163.Stem) : B163.Stem := front ++ [.listed .a]

/-- Read every stem alternative output by the existing num computation. -/
def afterNum (front : B163.Stem) (n : Fruit.Number) : List B151.RWord :=
  (B163.neuterBase (shortStem front) (source n)).map (fun form => encode form.body)

-- coverage: 1.1.47 | num_result | The inserted dental n immediately follows the final a for arbitrary preceding phones.
-- coverage: 7.1.72 | num_result | The ordinary short-a neuter receives one num precisely in the designated first-case slot.
-- connects: Panini.Batch.B163 | Panini.Fruit | num_result | The observed designation of the first-case substitute predicts the computed stem with or without num.
theorem num_result (front : B163.Stem) (n : Fruit.Number) :
    afterNum front n =
      [if strongAfterReplacement n then 'n' :: 'a' :: encode front
       else 'a' :: encode front] := by
  have noIk : B163.ik (.listed .a) = false := by decide
  have insert := B163.num_at_last_vowel front [] (.listed .a) (by decide) rfl
  have plural := (B163.neuter_strong front (.listed .a) (.inr (by decide))).1
  rw [(designation_agrees n).2.2.2.1]
  cases n with
  | singular | dual =>
    simp [afterNum, shortStem, source, B163.neuterBase, B163.strong, B163.one,
      List.getLast?_append, noIk, encode, slp, B165.letter]
  | plural =>
    simp [afterNum, shortStem, source, plural, insert, B163.strong, B163.one,
      encode, slp, B165.letter]

/-- B151 has a dedicated śi constructor. Its au is non-neuter, so a
neuter dual is handled by excluding this strong-ending operation entirely.
The result concerns only the operation on the stem before vowel sandhi. -/
def lengthRule (n : Fruit.Number) (w : B151.RWord) : B151.Change :=
  if strongAfterReplacement n then B151.nominalRule .ordinary .shi .lexical w
  else .keep

def afterLength (front : B163.Stem) (n : Fruit.Number) : List B151.RWord :=
  (afterNum front n).flatMap (fun w => (lengthRule n w).run w)

/-- Holding the ending fixed and changing only the presence of n changes
the actual operation selected by B151. The result also holds at the
edges that its restricted n-stem test treats specially before other endings. -/
-- coverage: 6.4.8 | eligibility | The ordinary śi branch changes from keep to mandatory penult lengthening precisely after the dental n is appended to short a.
theorem eligibility (xs : B151.RWord) :
    B151.nominalRule .ordinary .shi .lexical ('a' :: xs) = .keep ∧
    B151.nominalRule .ordinary .shi .lexical ('n' :: 'a' :: xs) = .must 1 ∧
    B151.nominal .ordinary .shi .lexical ('n' :: 'a' :: xs) = ['n' :: 'A' :: xs] ∧
    B151.nominal .ordinary .sambuddhi .lexical ('n' :: 'a' :: xs) = ['n' :: 'a' :: xs] := by
  have after :
      B151.nominalRule .ordinary .shi .lexical ('n' :: 'a' :: xs) = .must 1 := by
    change B151.beforeStrongN .ordinary .shi 'a' xs = _
    cases h : B151.restrictedN 'a' xs <;> simp [B151.beforeStrongN, h]
  refine ⟨?_, after, ?_, rfl⟩
  · rfl
  · rw [B151.nominal, after]
    rfl

-- connects: Panini.Batch.B163 | Panini.Batch.B151 | length_result | All stem alternatives from neuterBase feed the nominal length rule where the substituted ending is strong.
theorem length_result (front : B163.Stem) (n : Fruit.Number) :
    afterLength front n =
      [if n = .plural then 'n' :: 'A' :: encode front else 'a' :: encode front] := by
  rw [afterLength, num_result]
  simp [lengthRule, (designation_agrees n).2.2.2.2]
  split
  · rw [(eligibility (encode front)).2.1]
    rfl
  · rfl

/-! Read the stem directly from the Fruit state. In particular, do not
reconstruct its nasal or vowel quantity from the number or the rule name. -/

def stateStem (front : B163.Stem) (state : Fruit.State) : B151.RWord :=
  let v : B163.Phone := match state.vowel with
    | .a => .listed .a
    | .longA => .aa
    | .e => .listed .e
  encode (front ++ if state.nasal then [v, .listed .n] else [v])

def stemAt (front : B163.Stem) (n : Fruit.Number) (index : Nat) : Option B151.RWord :=
  ((Fruit.trace n)[index]?).map (fun event => stateStem front event.2)

/-- Compare the classified stem, the augmented stem and the lengthened
stem, in order. The two B151 decisions hold the register, formation and
ending fixed. Equality of lists compares every alternative, including
its multiplicity, to the corresponding single observed state. -/
-- connects: Panini.Fruit | Panini.Batch.B151 | actual_plural_trace | The classified and augmented stem states yield keep and must 1 respectively, and the computed output equals the final trace stem.
-- connects: Panini.Fruit | Panini.Batch.B163 | actual_plural_trace | NeuterBase with the original jas agrees with the stem at the insertion step of the actual plural trace.
theorem actual_plural_trace (front : B163.Stem) :
    (endingAt .plural 3).any designated = true ∧
    stemAt front .plural 3 = some (encode (shortStem front)) ∧
    (stemAt front .plural 3).map (B151.nominalRule .ordinary .shi .lexical) =
      some .keep ∧
    afterNum front .plural = (stemAt front .plural 4).toList ∧
    (stemAt front .plural 4).map (B151.nominalRule .ordinary .shi .lexical) =
      some (.must 1) ∧
    afterLength front .plural = (stemAt front .plural 5).toList ∧
    afterLength front .plural = ['n' :: 'A' :: encode front] := by
  have ready : strongAfterReplacement .plural = true :=
    (designation_agrees .plural).2.2.2.2.mpr rfl
  refine ⟨by decide, rfl, ?_⟩
  rw [num_result, length_result, ready]
  obtain ⟨before, after, _⟩ := eligibility (encode front)
  simp [stemAt, Fruit.plural_steps, stateStem, encode, slp, B165.letter] at before after ⊢
  exact ⟨before, after⟩

/-- The two observable changes, including their absence, detect the
corresponding events in the actual trace for every nominative number. -/
theorem observed_changes (front : B163.Stem) (n : Fruit.Number) :
    (afterNum front n ≠ [encode (shortStem front)] ↔
      Fruit.Rule.insertNum ∈ (Fruit.trace n).map Prod.fst) ∧
    (afterLength front n ≠ afterNum front n ↔
      Fruit.Rule.lengthen ∈ (Fruit.trace n).map Prod.fst) := by
  obtain ⟨_, _, insertion, lengthening⟩ := Fruit.dual_plural_contrast n
  have short : encode (shortStem front) = 'a' :: encode front := by
    simp [encode, shortStem, slp, B165.letter]
  rw [length_result, num_result, short, insertion, lengthening]
  simp only [(designation_agrees n).2.2.2.2]
  by_cases h : n = .plural <;> simp [h]

/-- Two negative controls on the identical augmented input. Freezing the
earlier decision misses the lengthening. So does substituting the dual
designation, even with an n artificially supplied. -/
theorem negative_controls (front : B163.Stem) :
    let augmented := 'n' :: 'a' :: encode front
    let premature := lengthRule .plural (encode (shortStem front))
    premature.run augmented = [augmented] ∧
    premature.run augmented ≠ afterLength front .plural ∧
    (lengthRule .dual augmented).run augmented = [augmented] ∧
    afterLength front .dual = [encode (shortStem front)] ∧
    Fruit.Rule.lengthen ∉ (Fruit.trace .dual).map Prod.fst := by
  have short : encode (shortStem front) = 'a' :: encode front := by
    simp [encode, shortStem, slp, B165.letter]
  have early : lengthRule .plural (encode (shortStem front)) = .keep := by
    rw [short]
    exact (eligibility (encode front)).1
  have weak (w : B151.RWord) : lengthRule .dual w = .keep := rfl
  dsimp only
  rw [early, weak, length_result, length_result, short]
  refine ⟨rfl, ?_, rfl, rfl, by decide⟩
  simp [B151.Change.run]

/-- SLP1 denotes ph by P and long ā by A. Fruit renders the full word in IAST. -/
theorem phala :
    let front : B163.Stem := [.listed .ph, .listed .a, .listed .l]
    (afterNum front .dual).map B151.spell = ["Pala"] ∧
    (afterNum front .plural).map B151.spell = ["Palan"] ∧
    (afterLength front .plural).map B151.spell = ["PalAn"] ∧
    Fruit.derive? "phala" 2 = some "phale" ∧
    Fruit.derive? "phala" 3 = some "phalāni" := by decide

end Panini.Integration.Strong
