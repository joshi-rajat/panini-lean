import Panini.Batch.B004
import Panini.Batch.B005
import Panini.Batch.B061
import Panini.Batch.B063
import Panini.Batch.B123
import Panini.Batch.B155
import Panini.Batch.B175
import Panini.Batch.B179
import Panini.Batch.B180
import Panini.Batch.B188
import Panini.Batch.B191
import Panini.Batch.B200

/-!
# Third-person active perfect of bhid and bhū

The caller chooses ordinary, unprefixed, agentive parasmaipada liṭ,
the root and the number. We take direct contact with the ending, with no
intervening affix or iṭ. We produce isolated forms at pause, without
accent. The two lexical entries exclude homonyms and derived roots.

* Kāśikā and Nyāsa on the non-pit condition and the bhū exception
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.5.htm
  https://ashtadhyayi.github.io/sutra-details/?sutra=1.2.6
* Vasu on ṇal inheriting p from tip for 1.2.5
  https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.5/
* The three third-person forms of bhid appear together in the paradigm at
  https://msrvvp.ac.in/msrvssb1/wp-content/uploads/2023/01/Sanskrit-VB-8th.pdf#page=189
  The bhū forms are given at https://akshara.ru/sutraani/6/4/88 .

The code retains the source and substitute as separate objects. A tag from
the original ending tests 1.2.5 even though the new citation of ṇal contains
no p. The present use of 1.1.56 is limited to that one inherited property.
-/

namespace Panini.Grammar.Perfect

open Batch
open Batch.B063 (Count)
abbrev Phones := List Char

inductive Root where
  | bhid | bhu
  deriving DecidableEq, Repr

def Root.analysis : Root → B005.Root
  | .bhid => ⟨[.bh], .i, [.d]⟩
  | .bhu => B005.bhu

def vocal : B005.Vowel → Char
  | .a => 'a' | .«ā» => 'A' | .i => 'i' | .«ī» => 'I'
  | .u => 'u' | .«ū» => 'U' | .«ṛ» => 'f'

def slp (r : B005.Root) : Phones :=
  r.onset.map B175.code ++ vocal r.vowel :: r.coda.map B175.code

/-- The right-hand scan sees exactly the vowel and the entire coda,
independent of onset size. Aspirates occupy one position. -/
theorem ti_transcription (r : B005.Root)
    (hc : ∀ x ∈ r.coda, B004.vowel (B175.code x) = false) :
    B004.ti (slp r) = some (vocal r.vowel :: r.coda.map B175.code) := by
  have hv : B004.vowel (vocal r.vowel) = true := by cases r.vowel <;> decide
  have h : ∀ c ∈ (r.coda.map B175.code).reverse, B004.vowel c = false := by
    intro c h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
    exact hc x hx
  simp only [B004.ti, slp, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append, B004.scanTi_coda _ _ hv _ h]
  simp

/-- The default from the SLP1 scan and the lexical exception together
recover the structured-root classifier, for every analysed coda. -/
-- coverage: 1.2.5 | kit_agreement | Direct liṭ, inherited p checked against a one-sound-per-character scan of the last vowel and coda.
-- coverage: 1.2.6 | kit_agreement | The two named exceptions supplement this default on B005's monosyllabic root domain.
-- connects: Panini.Batch.B004 | Panini.Batch.B005 | kit_agreement | The scan-based default plus indh and bhū agrees with the structured liṭ classifier.
theorem kit_agreement (r : B005.Root) (before : List B004.Part)
    (front : B004.Front) (marks : List B004.It)
    (hc : ∀ x ∈ r.coda, B004.vowel (B175.code x) = false) :
    B005.lit r (marks.contains .p) = .kit ↔
      B004.asK (before ++ [.root ⟨slp r, false⟩]) ⟨.lit, front, marks⟩ = true ∨
      r = B005.indh ∨ r = B005.bhu := by
  rw [B004.perfect_by_ti before ⟨slp r, false⟩ _ (ti_transcription r hc)]
  have h : (r.coda.map B175.code).length + 1 ≤ 2 ↔ r.coda.length < 2 := by
    rw [List.length_map]
    omega
  simp only [B005.lit, List.length_cons, h]
  split <;> simp_all

def slot : Count → B061.Slot
  | .sg => .praSg
  | .du => .praDu
  | .pl => .praPl

def original (n : Count) := B061.basic .parasmai (slot n)
def ending (n : Count) := B061.perfectActive (slot n)

def classes (n : Count) :=
  B063.classes .ordinary (B063.personal .others .lit ⟨.parasmai, .third, n⟩)

-- coverage: 3.4.78 | ending_alignment | The three original third-person parasmaipada slots retain their marked endings.
-- coverage: 3.4.82 | ending_alignment | Refine each liṭ slot to the corresponding perfect active ending.
-- coverage: 3.4.115 | ending_alignment | Ordinary liṭ tiṅ endings have only the ārdhadhātuka designation.
-- connects: Panini.Batch.B061 | Panini.Batch.B063 | ending_alignment | Personal ending substitution and verbal designation refer to the same three liṭ slots.
theorem ending_alignment (n : Count) (base : String) :
    (B061.assign .parasmai (slot n) (.la .lit)).affix = some (original n) ∧
    B061.forms (.ordinary base) .lit .parasmai (slot n) = [(base, ending n)] ∧
    classes n = [.ardhadhatuka] := by
  exact ⟨rfl, rfl, B063.perfectOverride _ _⟩

/-- Only p and ṇ of these endings occur in B004's inventory. The final
l is still available in the full B061 citation. -/
def input (n : Count) : B004.Affix :=
  { kind := .lit
    front := .ordinary ((ending n).text.toList.headD 'a')
    marks := (if (original n).pit then [.p] else []) ++
      (if (ending n).leftIt == "ṇ" then [.retroflexN] else []) }

-- coverage: 1.1.56 | inherited_p | Retain the source p status specifically for the perfect kit test after tip becomes ṇal.
-- connects: Panini.Batch.B061 | Panini.Batch.B004 | inherited_p | Distinguish inherited p from the markers in the substitute citation.
theorem inherited_p (n : Count) :
    (input n).marks.contains .p = (original n).pit ∧
    ((original n).pit = true ↔ n = .sg) ∧ (ending n).pit = false ∧
    ((input n).marks.contains .retroflexN = true ↔ (ending n).citation = "ṇal") ∧
    (ending n).text.toList.head? = some (input n).front.sound := by
  cases n <;> decide

def defaults (r : Root) (n : Count) :=
  B004.readings [.root ⟨slp r.analysis, false⟩] (input n)

/-- Combine B004's positive transfers with the full k-decision of B005.
Keep every compatible path. In particular an added k may refine a
default with no k. The velar nasal feature is retained independently. -/
def markings (r : Root) (n : Count) : List B004.Transfer :=
  (defaults r n).flatMap fun t =>
    (B005.lit r.analysis (original n).pit).paths.filterMap fun k =>
      if !t.kit || k then some { t with kit := k } else none

theorem marking_exact (r : Root) (n : Count) :
    defaults r n = [⟨decide (n ≠ .sg), false⟩] ∧
    markings r n = [⟨decide (r = .bhu ∨ n ≠ .sg), false⟩] ∧
    (markings r n).map B004.Transfer.kit = (B005.lit r.analysis (original n).pit).paths := by
  cases r <;> cases n <;> decide

/-- The exceptional marking affects exactly one of these six cells. -/
theorem exception_visible (r : Root) (n : Count) :
    markings r n ≠ defaults r n ↔ r = .bhu ∧ n = .sg := by
  cases r <;> cases n <;> decide

/-!
## Keeping the two occurrences apart

Use the copy-before-vuk analysis in R. Rajpopat, *In Pāṇini We Trust*,
pp. 187–188, https://www.cam.ac.uk/system/files/rajpopat_phd_thesis_15_dec_2022.pdf#page=188 .
The computations on the two positions are projections. In particular the
late deaspiration is computed on the copy alone. No priority between
unrelated operations is inferred from this computational order.
https://sanskritvidya.com/panini/7/4/73
https://avg-sanskrit.org/sutras/8-4-54.html
-/

def block : Root → B123.Block
  | .bhid => ⟨[.bh], .i, [.d]⟩
  | .bhu => ⟨[.bh], .uu, []⟩

/-- Partial translations reject consonants and vowels outside this sample.
Aspirated bh remains a single consonant. -/
def consonant : B123.C → Option Sound
  | .bh => some .bh | .d => some .d | _ => none

def nucleus : B123.V → Option B005.Vowel
  | .i => some .i | .uu => some .«ū» | _ => none

def readBlock (x : B123.Block) : Option B005.Root := do
  return ⟨← x.onset.mapM consonant, ← nucleus x.vowel, ← x.coda.mapM consonant⟩

def copies (r : Root) (k : Bool) := B123.perfect k (block r)

-- coverage: 6.1.8 | both_occurrences | Ordinary liṭ on these two uncopied single-vowel roots gives two occurrences.
-- coverage: 6.1.4 | both_occurrences | The earlier occurrence is the copy and the second recovers the entire original root.
-- connects: Panini.Batch.B005 | Panini.Batch.B123 | both_occurrences | Transcribing both blocks of the liṭ copy recovers the marker classifier's root.
theorem both_occurrences (r : Root) (k : Bool) :
    B123.advance .lit (.root 0 (.one (block r))) = .copied (copies r k) ∧
    (B123.Stage.copied (copies r k)).earlier = some (block r).text ∧
    readBlock (copies r k).first = some r.analysis ∧
    readBlock (copies r k).second = some r.analysis := by
  cases r <;> cases k <;> decide

def lower (x : B005.Root) : B179.Copy :=
  let v := match x.vowel with
    | .a => B179.Vowel.a | .«ā» => .aa | .i => .i | .«ī» => .ii
    | .u => .u | .«ū» => .uu | .«ṛ» => .vocalicR
  B179.reduceCopy .other false ⟨x.onset, v, x.coda⟩

def lexeme : Root → B180.Lexeme
  | .bhu => .bhu
  | .bhid => .simple ⟨"b", .i, ["d"]⟩

/-- Check the onset, surviving nucleus and deleted coda before using
B180's lexical adjustment. The labial stop is voiced in both roots. -/
def adapt (x : B179.Copy) : Option B180.Copy := do
  guard (x.onset = [B200.stop .labial true true] ∧ x.coda = [])
  let v ← match x.v with
    | .i => some B180.Vowel.i
    | .u => some B180.Vowel.u
    | _ => none
  let c := B175.code (B200.onset true .labial true true)
  return ⟨String.singleton c, v⟩

-- coverage: 7.4.59 | copy_alignment | Long ū in the bhū copy gives u before the lexical adjustment, while i stays short.
-- coverage: 7.4.60 | copy_alignment | The abhyāsa retains bh and drops the d of bhid.
-- coverage: 8.4.54 | copy_alignment | Project the voiced aspirated labial to b in the copy only.
-- connects: Panini.Batch.B123 | Panini.Batch.B179 | copy_alignment | Feed only the earlier block to copy reduction.
-- connects: Panini.Batch.B179 | Panini.Batch.B200 | copy_alignment | The retained stop and empty coda permit the abhyāsa deaspiration.
-- connects: Panini.Batch.B179 | Panini.Batch.B180 | copy_alignment | Reduction with the onset projection agrees with the lexical input to perfectStage.
theorem copy_alignment (r : Root) (k : Bool) :
    ((readBlock (copies r k).first).map lower).bind adapt =
      some (lexeme r).shape.copy ∧
    (lexeme r).shape.copy.text = (if r = .bhu then "bu" else "bi") ∧
    (lower r.analysis).onset = [.bh] ∧ (lower r.analysis).coda = [] := by
  cases r <;> cases k <;> decide

/-- Project a licensed pair to the shortened, adjusted copy and the
still ungraded root. Neither resulting copy contains a long vowel, so
its IAST spelling is also valid SLP1 here. -/
def parts (r : Root) (k : Bool) : Option (Phones × Phones) := do
  let pair := copies r k
  let first ← readBlock pair.first
  let second ← readBlock pair.second
  let reduced ← adapt (lower first)
  guard (reduced = (lexeme r).shape.copy)
  let j := B180.perfectStage (lexeme r) (.lit k)
  return (j.text.toList, slp second)

-- coverage: 7.4.73 | copy_exact | In the ordinary agentive perfect bhū has ba and preserves the long ū in the second member.
-- connects: Panini.Batch.B123 | Panini.Batch.B180 | copy_exact | A lexical adjustment of the copied vowel leaves the second occurrence intact.
theorem copy_exact (r : Root) (k : Bool) :
    parts r k = some (if r = .bhu then ['b','a'] else ['b','i'], slp r.analysis) := by
  cases r <;> cases k <;> decide

/-!
## Affix-controlled grade

The B175 guṇa operation is used with actual ārdhadhātuka designation,
reduplicated history and effective k or ṅ marking. For bhū we use the
reading in which kit precludes strengthening. The alternative explanation
by earlier, obligatory vuk and the debate on vṛddhi before ṇal are not
adjudicated here. There is no general vṛddhi engine in this file.
https://edizionicafoscari.unive.it/media/pdf/article/bhasha/2023/1/art-10.30687-bhasha-2785-5953-2023-01-002_IGAwo6K.pdf#page=13
https://sanskritvidya.com/panini/7/3/86
-/

def gradedEnding (n : Count) (t : B004.Transfer) : B175.Affix :=
  { kind := if classes n = [.ardhadhatuka] then .ardha else .other
    first := (input n).front.sound
    rest := (ending n).text.toList.tail
    pit := (original n).pit
    mark := if t.kit then .kit else if t.ngit then .ngit else .free
    tag := if (input n).marks.contains .retroflexN then .nal else .ordinary }

-- connects: Panini.Batch.B061 | Panini.Batch.B175 | grade_features | Transfer the entire pronounced ending, p status and ṇal tag.
-- connects: Panini.Batch.B063 | Panini.Batch.B175 | grade_features | The liṭ designation is reflected in the verbal grade test.
-- connects: Panini.Batch.B004 | Panini.Batch.B175 | grade_features | Either effective transferred marker blocks the ordinary grade request.
theorem grade_features (n : Count) (t : B004.Transfer) :
    (gradedEnding n t).text = (ending n).text.toList ∧
    (gradedEnding n t).pit = (original n).pit ∧
    ((gradedEnding n t).tag = .nal ↔ (ending n).citation = "ṇal") ∧
    (gradedEnding n t).kind = .ardha ∧
    ((gradedEnding n t).openGrade = true ↔ t.kit = false ∧ t.ngit = false) := by
  obtain ⟨k, g⟩ := t
  cases n <;> cases k <;> cases g <;> decide

def graded (r : Root) (n : Count) : List Phones :=
  (markings r n).flatMap fun t =>
    ((parts r t.kit).toList).flatMap fun pair =>
      B175.grade (pair.1 ++ pair.2) .repeated (gradedEnding n t)

-- coverage: 7.3.86 | bhid_grade | Only singular ṇal permits guṇa of the short penultimate i of bhid in this series.
-- connects: Panini.Batch.B005 | Panini.Batch.B175 | bhid_grade | Short-ik grade alternatives and the full reduplicated stem agree after transcription.
-- connects: Panini.Batch.B004 | Panini.Batch.B175 | bhid_grade | The independent local vowel diagnostic predicts the same i or e as the whole-stem operation.
theorem bhid_grade (n : Count) :
    graded .bhid n =
      (B005.gradeStems Root.bhid.analysis (B005.lit Root.bhid.analysis (original n).pit)).map
        (fun sounds => ['b','i'] ++ sounds.map B175.code) ∧
    graded .bhid n = (B004.gradePaths "Bid" (input n) 'i').map (fun c => ['b','i','B',c,'d']) ∧
    graded .bhid n = [if n = .sg then "biBed".toList else "biBid".toList] := by
  cases n <;> decide

-- coverage: 1.1.5 | bhu_block | The effective k-marking keeps long ū throughout the three perfect forms.
-- coverage: 7.3.84 | bhu_block | The ordinary guṇa request on final ū is blocked by kit in all three liṭ slots.
-- connects: Panini.Batch.B005 | Panini.Batch.B175 | bhu_block | The bhū exception survives into the calculation on the full repeated stem.
theorem bhu_block (n : Count) :
    graded .bhu n = ["baBU".toList] ∧
    (markings .bhu n).all (fun t => !(gradedEnding n t).openGrade) = true := by
  cases n <;> decide

/-- A second analysis could give the right vowels for the wrong reason.
Misclassifying the liṭ ending as sārvadhātuka confers ṅit in the dual
and plural. Those two slots need kit. Both markers prevent guṇa, so
observing the three vowels alone would miss this error. -/
theorem hidden_marking_error (n : Count) :
    let wrong := {input n with kind := B004.Kind.sarvadhatuka}
    let alternatives := B004.readings [.root ⟨slp Root.bhid.analysis, false⟩] wrong
    alternatives = [⟨false, decide (n ≠ .sg)⟩] ∧
    (alternatives ≠ markings .bhid n ↔ n ≠ .sg) ∧
    B004.gradePaths "Bid" wrong 'i' = B004.gradePaths "Bid" (input n) 'i' := by
  cases n <;> decide

/-- A control calculation. Replacing source p by the literal marks
of ṇal would incorrectly leave the i of the singular ungraded. -/
theorem lost_p_control :
    let stripped := {input .sg with marks := (input .sg).marks.erase .p}
    let paths := B004.readings [.root ⟨slp Root.bhid.analysis, false⟩] stripped
    paths = [⟨true, false⟩] ∧
      paths.flatMap (fun t =>
        B175.grade "biBid".toList .repeated {gradedEnding .sg t with pit := false}) ≠
        graded .bhid .sg := by
  decide

/-!
## Vuk and the pausal ending

B155 sees the original bhū onset separate from the copy. Only the three
vowel-initial affixes are used here. For dual and plural the end of the
isolated word passes through ru before visarga.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.88.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.66.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.15.htm
-/

def atBoundary (r : Root) (suffix host : Phones) : List Phones :=
  match r with
  | .bhid => [host]
  | .bhu =>
    match host.reverse with
    | 'U' :: 'B' :: prior => B155.rootStem .ordinary .verbal prior.reverse ['B'] .uu .lit suffix
    | _ => []

def stems (r : Root) (n : Count) : List Phones :=
  (graded r n).flatMap (atBoundary r (ending n).text.toList)

-- coverage: 6.4.88 | vuk_iff | The inserted v follows bhū precisely at a vowel-initial liṭ ending, for arbitrary prior material.
-- connects: Panini.Batch.B155 | Panini.Batch.B175 | vuk_iff | The preserved final ū in the graded stem supplies the input to vuk in all three cells.
theorem vuk_iff (prior suffix : Phones) (n : Count) :
    (atBoundary .bhu suffix (prior ++ ['B','U']) = [prior ++ ['B','U','v']] ↔
      B155.startsVowel suffix = true) ∧
    graded .bhu n = ["baBU".toList] ∧ stems .bhu n = ["baBUv".toList] := by
  refine ⟨?_, (bhu_block n).1, by cases n <;> decide⟩
  have h : atBoundary .bhu suffix (prior ++ ['B','U']) =
      B155.rootStem .ordinary .verbal prior ['B'] .uu .lit suffix := by
    simp [atBoundary]
  rw [h]
  cases hv : B155.startsVowel suffix with
  | true => exact iff_of_true (B155.bhu_augment _ _ _ (.inr rfl) hv) rfl
  | false => simp [B155.rootStem, B155.atVowel, hv, B155.High.sound]

/-- The only nonidentity SLP1 spellings occurring in the generated
stems are B and U. Ending text from B061 is already in IAST. -/
def spell (xs : Phones) : String :=
  String.join (xs.map fun c =>
    match c with
    | 'B' => "bh"
    | 'U' => "ū"
    | ch => String.singleton ch)

def atPause (word : List Char) : Option String :=
  match word.reverse with
  | [] => none
  | last :: body =>
    match B188.ruAt true body.reverse last with
    | .plain c => some (String.mk (body.reverse ++ [c]))
    | .ru =>
      match B191.replaceLast .ru .pause with
      | [.visarga] => some (String.mk (body.reverse ++ ['ḥ']))
      | _ => none

-- coverage: 8.2.66 | pause_window | Pada-final s goes through ru while final a is retained.
-- coverage: 8.3.15 | pause_window | Ru from the final s of an isolated form yields visarga at pause.
-- connects: Panini.Batch.B188 | Panini.Batch.B191 | pause_window | Preserve the ru origin until the pausal replacement.
theorem pause_window (pre : List Char) :
    atPause (pre ++ ['s']) = some (String.mk (pre ++ ['ḥ'])) ∧
    atPause (pre ++ ['a']) = some (String.mk (pre ++ ['a'])) := by
  simp [atPause, B188.ruAt]
  rfl

def forms (r : Root) (n : Count) : List String :=
  (stems r n).filterMap fun xs => atPause (spell xs ++ (ending n).text).toList

def paradigm (r : Root) := [Count.sg, .du, .pl].map (forms r)

-- connects: Panini.Batch.B061 | Panini.Batch.B155 | paradigms | Join the three active perfect endings to the independently computed and augmented stems.
-- connects: Panini.Batch.B180 | Panini.Batch.B191 | paradigms | The adjusted copy survives in all six isolated forms after final-s processing.
theorem paradigms :
    paradigm .bhid = [["bibheda"], ["bibhidatuḥ"], ["bibhiduḥ"]] ∧
    paradigm .bhu = [["babhūva"], ["babhūvatuḥ"], ["babhūvuḥ"]] := by
  decide

/-- Every cell gives one output. None of the six outputs is shared. -/
theorem six_distinct :
    let cells := paradigm .bhid ++ paradigm .bhu
    (∀ cell ∈ cells, cell.length = 1) ∧ cells.flatten.length = 6 ∧
      cells.flatten.Nodup := by
  dsimp only
  rw [paradigms.1, paradigms.2]
  decide

end Panini.Grammar.Perfect
