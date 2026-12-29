import Panini.Batch.B027
import Panini.Batch.B063
import Panini.Batch.B064
import Panini.Batch.B158
import Panini.Batch.B160
import Panini.Grammar.VowelJunction
import Panini.Grammar.Visarga

/-!
# Two feminine dvigu families through the direct cases

Start with an analysed feminine short-a dvigu whose last constituent is
kāṇḍa or puruṣa. The caller supplies the preceding numeral material after
composition and the intended sense. In the non-collective cases taddhita
luk has already happened. The two endings distinguish a plot from other
uses of kāṇḍa and a length from a purchase with puruṣa.

Each surviving ṭāp or ṅīp branch proceeds through sup attachment, the
āp dual test, ending loss or vowel contact and the pause treatment of
final s. We assume an ordinary non-pronominal substantive or adjective
and exclude vocative, Vedic, accent and exceptional stem operations. The
number is that of the referents of the *whole* compound. Collective counts
are handled separately below. The low-level body excludes its final a.
It is opaque where batches inspect only the final sound. In particular
B158 sees precisely the shared IAST/SLP1 final a.

For the two contexts and examples see the Kāśikā on 4.1.23–24:
* https://sanskritvidya.com/hi/panini/4/1/23
* https://sanskritvidya.com/hi/panini/4/1/24

Stem loss, āp substitution, and the independent ā/ī paradigm check:
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
* https://sanskritvidya.com/panini/7/1/18
* https://www.learnsanskrit.org/guide/nominals/aa-ii-and-uu-stems/
-/

namespace Panini.Derivation.Feminine

open Batch
open B063 (Stri)
open B064 (DviguUse)
open B160 (Direct Count)
open Grammar

/-- The final constituent is fixed by construction. -/
inductive Head where
  | kanda | purusa
  deriving DecidableEq, Repr

def Head.tag : Head → B064.DviguEnd
  | .kanda => .kanda
  | .purusa => .purusa

def Head.body (h : Head) (pre : String) : String :=
  pre ++ match h with | .kanda => "kāṇḍ" | .purusa => "puruṣ"

def routes (h : Head) (use : DviguUse) : List Stri :=
  (B064.dvigu h.tag use).filterMap fun
    | .tap => some .tap
    | .ngip => some .ngip
    | _ => none

/-- Independent statement of the four readings, without route priorities. -/
def Eligible : Head → DviguUse → Stri → Prop
  | _, .collective, s => s = .ngip
  | .kanda, .luk .plotLength, s => s = .tap
  | .kanda, .luk _, s => s = .ngip
  | .purusa, .luk .purchase, s => s = .tap
  | .purusa, .luk _, _ => True

-- coverage: 4.1.21 | routes_iff | Both collective compounds take ṅīp independently of the luk conditions.
-- coverage: 4.1.23 | routes_iff | For kāṇḍa after luk only field measurement selects ṭāp.
-- coverage: 4.1.24 | routes_iff | For puruṣa after luk both length readings allow two suffixes and purchase allows only ṭāp.
theorem routes_iff (h : Head) (use : DviguUse) (s : Stri) :
    s ∈ routes h use ↔ Eligible h use s := by
  cases use with
  | collective => cases h <;> cases s <;> simp [Eligible] <;> decide
  | luk sense => cases h <;> cases sense <;> cases s <;> simp [Eligible] <;> decide

/-- The displayed vowels of ṭāp and ṅīp are supplied after it deletion.
The short-a base contracts with ā but loses a before feminine ī. -/
def stem (body : String) : Stri → String
  | .tap => body ++ Integration.FirstVowel.render
      (B128.homogeneous [] .a .short .a .long [])
  | .ngip => String.mk (B158.aiEdit .feminineI (body.data ++ ['a'])) ++ "ī"

def endingVowel : Stri → String
  | .tap => "ā"
  | .ngip => "ī"

-- coverage: 6.4.148 | stem_eq | Before feminine ṅīp the final short a is deleted and every preceding character survives.
-- coverage: 6.1.101 | stem_eq | Before the surviving ā of ṭāp the two a-series vowels jointly give ā.
theorem stem_eq (body : String) (s : Stri) : stem body s = body ++ endingVowel s := by
  cases s with
  | tap => rfl
  | ngip =>
    rw [stem, (B158.ai_loss body.data 'a' (by decide) .other).2.1]
    rfl

-- connects: Panini.Batch.B064 | Panini.Batch.B158 | stem_agreement | Every selected ṅīp stem, including the second alternative, agrees with final-a loss.
-- connects: Panini.Batch.B064 | Panini.Batch.B128 | stem_agreement | The joint ā replacement reproduces each selected ṭāp spelling without losing alternatives or order.
theorem stem_agreement (body : String) (h : Head) (use : DviguUse) :
    (routes h use).map (stem body) = B064.dviguForms body h.tag use := by
  have he : stem body = fun s => body ++ endingVowel s := funext (stem_eq body)
  rw [he]
  cases use with
  | collective => cases h <;> rfl
  | luk sense => cases h <;> cases sense <;> rfl

def row : Direct → B063.Case
  | .nom => .nom
  | .acc => .acc

def column : Count → B063.Count
  | .sg => .sg
  | .du => .du
  | .pl => .pl

def nominal (body : String) (s : Stri) : B160.Nominal :=
  ⟨(stem body s).data, if s = .tap then .feminineAp else .common, false⟩

/-- The extended-base representation retains the original short-a base and
suffix. Only an attached nominal affix with matching citation is rewritten. -/
def rewrite? (body : String) (s : Stri) (d : Direct) (n : Count) : Option B160.Ending := do
  let b := B063.Base.extended (body ++ "a") s
  let (_, .nominal name) ← B063.attach (row d) (column n) b | none
  if name = (B160.Sup.direct d n).citation then
    return B160.directEnding (nominal body s) d n
  else none

-- coverage: 4.1.1 | attached | Both feminine extensions support direct nominal attachments on the pre-suffix base.
-- coverage: 4.1.2 | attached | Each of the six direct-case citations supplied by B063 passes the corresponding B160 input check.
-- connects: Panini.Batch.B063 | Panini.Batch.B160 | attached | A successfully attached direct ending is always passed through to the later rewriting function.
theorem attached (body : String) (s : Stri) (d : Direct) (n : Count) :
    rewrite? body s d n = some (B160.directEnding (nominal body s) d n) := by
  cases d <;> cases n <;> rfl

-- coverage: 7.1.18 | rewrite_eq | Exactly the two direct duals after ṭāp receive śī. The ṅīp forms keep the original dual citations.
-- connects: Panini.Batch.B128 | Panini.Batch.B160 | rewrite_eq | The contracted ā on the āp route passes the dual substitution test, in contrast to the ī route.
theorem rewrite_eq (body : String) (s : Stri) (d : Direct) (n : Count) :
    rewrite? body s d n =
      some (if s = .tap ∧ n = .du then .replace "śī" else .keep (.direct d n)) := by
  rw [attached]
  cases s <;> cases d <;> cases n <;>
    simp [nominal, stem_eq, endingVowel, B160.directEnding, B160.numeralPlural,
      B160.Kind.pronominal, String.data_append, List.getLast?_append] <;> rfl

/-! ## Realization of the rewritten affix

B128 supplies the marker-free segment sequences. In particular, the raw
ā + ī after the āp substitution remains available for guṇa, and ī + au
remains available for yaṇ. A homophonous as from jas or śas gets its
own grammatical treatment before conversion to a pause form.
-/

def localSup? : B160.Ending → Option B128.Sup
  | .keep (.direct .nom .sg) => some .su
  | .keep (.direct .acc .sg) => some .am
  | .keep (.direct .nom .du) => some .au
  | .keep (.direct .acc .du) => some .aut
  | .keep (.direct .nom .pl) => some .jas
  | .keep (.direct .acc .pl) => some .shas
  | .replace "śī" => some .shi
  | _ => none

private def series : Stri → B128.Series
  | .tap => .a
  | .ngip => .i

/-- Use the actual nominative s supplied by B128. A surviving s would
be outside the specified feminine singular derivation. -/
def nominative (s : Stri) : List String :=
  let (v, family) : B126.Phone × B126.Feminine :=
    match s with | .tap => (.aa, .aap) | .ngip => (.ii, .ngi)
  if B128.Sup.su.letters = ['s'] ∧ B126.endingResidue v family .su [.p .s] = [] then
    [endingVowel s]
  else []

private def restS (v : String) : List String :=
  if Visarga.atSite v true Visarga.nominal .pause = [.visarga] then [v ++ "ḥ"] else []

/-- Reject residual sequences outside the chosen analysis. The SLP1
character O is the single vowel au. -/
def finish : B128.Segments → List String
  | ['A', 'I'] => VowelJunction.surfaces "" .internal false .aa .ii ""
  | ['I', 'O'] => VowelJunction.surfaces "" .internal false .ii .au ""
  | ['A', 'a', 's'] =>
      (VowelJunction.surfaces "" .internal false .aa .a "").flatMap restS
  | ['I', 'a', 's'] =>
      (VowelJunction.surfaces "" .internal false .ii .a "").flatMap restS
  | [v, 's'] => if v ∈ ['A', 'I'] then restS (Integration.FirstVowel.render [v]) else []
  | [v, 'm'] => if v ∈ ['A', 'I'] then [Integration.FirstVowel.render [v, 'm']] else []
  | _ => []

def realize (s : Stri) (e : B160.Ending) : List String :=
  match localSup? e with
  | none => []
  | some .su => nominative s
  | some y => (B128.nominal (series s) .long y .fem .ordinary).flatMap finish

/-- Direct cells of a single chosen feminine extension. -/
def inflect (body : String) (s : Stri) (d : Direct) (n : Count) : List String :=
  ((rewrite? body s d n).toList.flatMap (realize s)).map (body ++ ·)

/-- Independent ā/ī paradigm in ordinary citation spelling. -/
def tail : Stri → Direct → Count → String
  | .tap, .nom, .sg => "ā"
  | .tap, .acc, .sg => "ām"
  | .tap, _, .du => "e"
  | .tap, _, .pl => "āḥ"
  | .ngip, .nom, .sg => "ī"
  | .ngip, .acc, .sg => "īm"
  | .ngip, _, .du => "yau"
  | .ngip, .nom, .pl => "yaḥ"
  | .ngip, .acc, .pl => "īḥ"

-- coverage: 6.1.68 | realized_cells | Both long feminine endings erase the single surviving consonant of nominative su.
-- coverage: 6.1.87 | realized_cells | The āp dual merges ā with the ī of śī after the nominal step leaves both vowels.
-- coverage: 6.1.77 | realized_cells | Long ī becomes y in the two duals and before the a of jas, but not before śas.
-- coverage: 6.1.107 | realized_cells | Both accusative singular paths retain the long vowel and the m of am.
-- coverage: 6.1.105 | realized_cells | In ordinary usage the long stem blocks the first-vowel merger before jas, exposing the following a.
-- coverage: 6.1.102 | realized_cells | The śas branch retains its long first vowel before residual s, giving distinct ī-stem plural forms.
-- coverage: 8.3.15 | realized_cells | At pause, the surviving plural s passes through ru to visarga after local vowel operations.
-- connects: Panini.Batch.B160 | Panini.Batch.B126 | realized_cells | Retained su is reduced after the long āp and ṅī stems only in the nominated singular cells.
-- connects: Panini.Batch.B128 | Panini.Grammar.VowelJunction | realized_cells | The post-nominal segment sequence selects actual internal guṇa, yaṇ or homogeneous merger.
-- connects: Panini.Batch.B128 | Panini.Grammar.Visarga | realized_cells | Final s in the two plural routes feeds the ordinary pause procedure.
theorem realized_cells (s : Stri) (d : Direct) (n : Count) :
    realize s (if s = .tap ∧ n = .du then .replace "śī" else .keep (.direct d n)) =
      [tail s d n] := by
  cases s <;> cases d <;> cases n <;> decide

-- connects: Panini.Batch.B063 | Panini.Grammar.VowelJunction | inflect_eq | Each successful sup attachment and substitution reaches exactly its expected direct cell, with the full stem body preserved.
theorem inflect_eq (body : String) (s : Stri) (d : Direct) (n : Count) :
    inflect body s d n = [body ++ tail s d n] := by
  simp [inflect, rewrite_eq, realized_cells]

/-- All eligible forms in suffix selection order. -/
def forms (pre : String) (h : Head) (use : DviguUse) (d : Direct) (n : Count) :
    List String :=
  (routes h use).flatMap fun s => inflect (h.body pre) s d n

-- connects: Panini.Batch.B064 | Panini.Batch.B160 | forms_iff | A surface is returned exactly when an eligible compound-specific suffix reaches that case-number cell through the direct substitution.
theorem forms_iff {pre word : String} {h : Head} {use : DviguUse} {d : Direct} {n : Count} :
    word ∈ forms pre h use d n ↔ ∃ s, Eligible h use s ∧ h.body pre ++ tail s d n = word := by
  simp [forms, List.mem_flatMap, inflect_eq, routes_iff, eq_comm]

theorem forms_eq (pre : String) (h : Head) (use : DviguUse) (d : Direct) (n : Count) :
    forms pre h use d n = (routes h use).map fun s => h.body pre ++ tail s d n := by
  unfold forms
  induction routes h use with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons, ih, inflect_eq]
    rfl

/-- The actual formation table survives nominative singular inflection,
including both eligible puruṣa alternatives. -/
theorem nominative_stems (pre : String) (h : Head) (use : DviguUse) :
    forms pre h use .nom .sg = B064.dviguForms (h.body pre) h.tag use := by
  rw [forms_eq, ← stem_agreement]
  have he : (fun s => h.body pre ++ tail s .nom .sg) = stem (h.body pre) := by
    funext s
    rw [stem_eq]
    cases s <;> rfl
  rw [he]

/-! ## Exact inverse with known compound and interpretation -/

theorem cells_eq_iff (body : String) (s t : Stri) (d e : Direct) (n m : Count) :
    body ++ tail s d n = body ++ tail t e m ↔
      s = t ∧ n = m ∧ (d = e ∨ n = .du ∨ (s = .tap ∧ n = .pl)) := by
  have cancel (x y : String) : body ++ x = body ++ y ↔ x = y := by
    constructor
    · intro h
      have hd := congrArg String.data h
      rw [String.data_append, String.data_append] at hd
      exact congrArg String.mk (List.append_cancel_left hd)
    · rintro rfl
      rfl
  rw [cancel]
  cases s <;> cases t <;> cases d <;> cases e <;> cases n <;> cases m <;> decide

theorem alternatives_distinct (pre : String) (h : Head) (use : DviguUse)
    (d : Direct) (n : Count) :
    (forms pre h use d n).Nodup := by
  have unique : (routes h use).Pairwise (· ≠ ·) := by
    cases use with
    | collective => cases h <;> decide
    | luk sense => cases h <;> cases sense <;> decide
  rw [forms_eq]
  exact unique.map _ fun s t hne eq => hne ((cells_eq_iff _ s t d d n n).mp eq).1

-- connects: Panini.Batch.B064 | Panini.Batch.B128 | two_forms_iff | The puruṣa length choice survives all six direct inflections, including the two homophonous original as endings.
theorem two_forms_iff (pre : String) (h : Head) (use : DviguUse) (d : Direct) (n : Count) :
    (forms pre h use d n).length = 2 ↔
      h = .purusa ∧ (use = .luk .plotLength ∨ use = .luk .otherLength) := by
  rw [forms_eq, List.length_map]
  cases use with
  | collective => cases h <;> decide
  | luk sense => cases h <;> cases sense <;> decide

structure Parse where
  suffix : Stri
  direct : Direct
  number : Count
  deriving DecidableEq, Repr

private def slots (s : Stri) : List Parse :=
  [Direct.nom, .acc].flatMap fun d => [Count.sg, .du, .pl].map fun n => ⟨s, d, n⟩

private theorem slots_iff (s t : Stri) (d : Direct) (n : Count) :
    Parse.mk s d n ∈ slots t ↔ s = t := by
  cases s <;> cases t <;> cases d <;> cases n <;> decide

/-- Search the computed forms, retaining both cases wherever they coincide. -/
def recover (pre : String) (h : Head) (use : DviguUse) (word : String) : List Parse :=
  ((routes h use).flatMap slots).filter fun p =>
    decide (word ∈ inflect (h.body pre) p.suffix p.direct p.number)

theorem recover_iff {pre word : String} {h : Head} {use : DviguUse}
    {s : Stri} {d : Direct} {n : Count} :
    Parse.mk s d n ∈ recover pre h use word ↔
      Eligible h use s ∧ word = h.body pre ++ tail s d n := by
  simp [recover, List.mem_flatMap, slots_iff, routes_iff, inflect_eq]

/-- Only the direct case can be lost. The suffix and number are recoverable
even when the chosen reading licenses two feminine stems. -/
theorem recover_generated {pre : String} {h : Head} {use : DviguUse}
    {s : Stri} (hs : Eligible h use s) (d : Direct) (n : Count)
    (t : Stri) (e : Direct) (m : Count) :
    Parse.mk t e m ∈ recover pre h use (h.body pre ++ tail s d n) ↔
      s = t ∧ n = m ∧ (d = e ∨ n = .du ∨ (s = .tap ∧ n = .pl)) := by
  rw [recover_iff, cells_eq_iff]
  exact ⟨And.right, fun h => ⟨h.1 ▸ hs, h⟩⟩

theorem recovery_examples :
    recover "dvi" .purusa (.luk .plotLength) "dvipuruṣe" =
      [⟨.tap, .nom, .du⟩, ⟨.tap, .acc, .du⟩] ∧
    recover "dvi" .purusa (.luk .plotLength) "dvipuruṣīḥ" = [⟨.ngip, .acc, .pl⟩] ∧
    recover "dvi" .purusa (.luk .purchase) "dvipuruṣīḥ" = [] ∧
    recover "dvi" .kanda (.luk .plotLength) "dvikāṇḍāḥ" =
      [⟨.tap, .nom, .pl⟩, ⟨.tap, .acc, .pl⟩] ∧
    recover "dvi" .kanda (.luk .otherLength) "dvikāṇḍāḥ" = [] := by decide

/-! ## Counting collective referents

For these two numeral prefixes, the written initial and the group size
come from the same input. Following B027's reading of 2.4.1, one occurrence
of a group takes singular agreement and more copies count as whole groups.
The input total counts constituents, so zero and incomplete groups have
no form here. A luk-derived attribute has no such counting interface.
See https://sanskritvidya.com/panini/2/4/1 .
-/

inductive Numeral where
  | two | three
  deriving DecidableEq, Repr

def Numeral.size : Numeral → Nat
  | .two => 2
  | .three => 3

def Numeral.text : Numeral → String
  | .two => "dvi"
  | .three => "tri"

private def toCount : B027.Number → Count
  | .singular => .sg
  | .dual => .du
  | .plural => .pl

def counted (k : Numeral) (total : Nat) (h : Head) (d : Direct) : List String :=
  (B027.agreement {} (.dvigu k.size) total).toList.flatMap fun n =>
    forms k.text h .collective d (toCount n)

theorem collective_form (pre : String) (h : Head) (d : Direct) (n : Count) :
    forms pre h .collective d n = [h.body pre ++ tail .ngip d n] := by
  rw [forms_eq]
  cases h <;> rfl

-- coverage: 2.4.1 | counted_iff | For dvi and tri collectives generate a form only for positive whole groups and inflect for the number of groups.
-- connects: Panini.Batch.B027 | Panini.Batch.B064 | counted_iff | The group count sets the number of the exclusively ṅīp collective formation.
-- connects: Panini.Batch.B027 | Panini.Batch.B160 | counted_iff | The count selected by collective agreement is carried through the direct-case ending rewrite.
theorem counted_iff {k : Numeral} {total : Nat} {h : Head} {d : Direct} {word : String} :
    word ∈ counted k total h d ↔
      ∃ copies n, total = copies * k.size ∧ B027.numberOf copies = some n ∧
        word = h.body k.text ++ tail .ngip d (toCount n) := by
  have hk : 2 ≤ k.size := by cases k <;> decide
  constructor
  · intro hw
    have hd : total % k.size = 0 := by
      by_cases he : total % k.size = 0
      · exact he
      · simp [counted, B027.agreement, B027.groupSize, hk, he] at hw
    have htotal : total = total / k.size * k.size :=
      (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)).symm
    unfold counted at hw
    rw [htotal, B027.collective_count {} k.size _ hk] at hw
    obtain ⟨n, hn, he⟩ := List.mem_flatMap.mp hw
    refine ⟨_, n, htotal, ?_, ?_⟩
    · simpa using hn
    · simpa [collective_form] using he
  · rintro ⟨copies, n, rfl, hn, rfl⟩
    rw [counted, B027.collective_count {} k.size copies hk, hn]
    simp [collective_form]

theorem counted_examples :
    counted .two 2 .purusa .nom = ["dvipuruṣī"] ∧
    counted .two 4 .purusa .nom = ["dvipuruṣyau"] ∧
    counted .three 9 .purusa .nom = ["tripuruṣyaḥ"] ∧
    counted .three 9 .purusa .acc = ["tripuruṣīḥ"] ∧
    counted .three 4 .purusa .nom = [] ∧ counted .two 0 .kanda .acc = [] := by decide

theorem length_examples :
    forms "dvi" .purusa (.luk .otherLength) .nom .sg = ["dvipuruṣā", "dvipuruṣī"] ∧
    forms "dvi" .purusa (.luk .otherLength) .acc .sg = ["dvipuruṣām", "dvipuruṣīm"] ∧
    forms "dvi" .purusa (.luk .otherLength) .nom .du = ["dvipuruṣe", "dvipuruṣyau"] ∧
    forms "dvi" .purusa (.luk .otherLength) .nom .pl = ["dvipuruṣāḥ", "dvipuruṣyaḥ"] ∧
    forms "dvi" .purusa (.luk .otherLength) .acc .pl = ["dvipuruṣāḥ", "dvipuruṣīḥ"] ∧
    forms "dvi" .purusa (.luk .purchase) .nom .sg = ["dvipuruṣā"] ∧
    forms "tri" .kanda (.luk .plotLength) .nom .sg = ["trikāṇḍā"] ∧
    forms "tri" .kanda (.luk .otherLength) .nom .sg = ["trikāṇḍī"] := by decide

end Panini.Derivation.Feminine
