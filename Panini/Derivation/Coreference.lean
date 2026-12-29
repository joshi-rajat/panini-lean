import Panini.Grammar.Compound
import Panini.Grammar.Phonemes
import Panini.Batch.B019
import Panini.Batch.B020
import Panini.Batch.B021
import Panini.Batch.B022
import Panini.Batch.B024
import Panini.Batch.B128
import Panini.Batch.B147

/-!
# Participial compounds and the interpretation of order

We compare three readings of two connected nominal expressions. Two
predicates can apply to the same referent in sequence or contrast an
affirmative kta with its own nañ counterpart. A kta can instead take a
distinct object. Here only the object route allows two orders for one
fixed input analysis. We carry the source cases and numbers through to
the loss of both sup endings, retaining the ordered uninflected members.
The optional renderer below covers only internal a + a. It omits outer
sandhi and sentence-level disambiguation.

The caller supplies the intended reading, semantic suitability, predicate
analysis and referent indices. Co-predicates in this sample agree in case
and number. Their use together is assumed meaningful, including partially
completed actions in the oppositional reading. We omit supplementary pairs
like gata-pratyāgata, special reversals and retention of case endings.
The chronological reading excludes the independent named modifiers in
2.1.49. We enumerate only compounds, omitting the unjoined alternative.

Source readings from the Kāśikā and Nyāsa. The three chapter 2 pāda 1 page
numbers are one lower than the Kāśikā headings and the pinned numbering.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.48.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.30.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.73.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.74.htm
-/

namespace Panini.Derivation.Coreference

open Batch

abbrev Number := B018.Vacana
abbrev Case := B020.Case
abbrev Nominal := B021.Nominal

structure Item where
  term : Nominal
  form : Case := .nom
  number : Number := .eka
  deriving DecidableEq, Repr

def row : Case → Fin 7
  | .nom => 0 | .acc => 1 | .ins => 2 | .dat => 3
  | .abl => 4 | .gen => 5 | .loc => 6

/-- Occurrence numbers distinguish the two source words even when both
denote the same individual. -/
def Item.word (x : Item) (occurrence : Nat) : B018.Word :=
  ⟨occurrence, x.term.key, .sup (B018.selectSup (row x.form) x.number)⟩

def Item.member (x : Item) (citation : B006.Vibhakti) : B006.Member :=
  ⟨[x.term.locus], citation, id⟩

structure Result where
  source₁ : B018.Word
  source₂ : B018.Word
  members : List String
  karmadharaya : Bool
  deriving DecidableEq, Repr

def build (x y : Item) : Result :=
  let a := x.word 0
  let b := y.word 1
  ⟨a, b, (Grammar.Compound.interior a).getD [] ++ (Grammar.Compound.interior b).getD [],
    B006.possibleKarmadharaya .tatpurusa (x.member .nom) (y.member .instr)⟩

-- coverage: 1.2.42 | build_spec | Singleton denotations classify the ordered tatpuruṣa as karmadhāraya exactly at a shared locus.
-- coverage: 2.4.71 | build_spec | Both sup endings disappear from the compound members while retaining the original case and number on each source.
-- connects: Panini.Batch.B006 | Panini.Grammar.Compound | build_spec | The co-reference test uses denotations separate from the two word occurrences whose internal sup is removed.
theorem build_spec (x y : Item) :
    (build x y).members = [x.term.key, y.term.key] ∧
    ((build x y).karmadharaya = true ↔ x.term.locus = y.term.locus) ∧
    B018.classify (build x y).source₁.ending = some (.nominal (row x.form), x.number) ∧
    B018.classify (build x y).source₂.ending = some (.nominal (row y.form), y.number) := by
  refine ⟨rfl, ?_, B018.classifyMember (.nominal (row x.form)) x.number,
    B018.classifyMember (.nominal (row y.form)) y.number⟩
  simp [build, B006.sharedReferent, Item.member]

inductive Reading where
  | successive (earlier later : Nat)
  | opposition
  deriving DecidableEq, Repr

def temporal (x y : Item) (t u : Nat) : B020.Pair :=
  { first := x.term.key, second := y.term.key, leftCase := x.form, rightCase := y.form,
    leftId := x.term.locus, rightId := y.term.locus,
    leftTime? := some t, rightTime? := some u }

def apposition (x y : Item) (r : Reading) : List Result :=
  if x.form ≠ y.form ∨ x.number ≠ y.number then [] else
  match r with
  | .successive t u =>
    if x.term.key ∉ B020.namedModifiers ∧ 49 ∈ B020.grounds (temporal x y t u)
    then [build x y] else []
  | .opposition =>
    if (B021.ktaOpposition x.term y.term).isSome then [build x y] else []

def condition (x y : Item) : Reading → Prop
  | .successive t u => x.term.key ∉ B020.namedModifiers ∧ x.term.key ≠ y.term.key ∧ t < u
  | .opposition => ∃ b, x.term.origin = .kta b false ∧ y.term.origin = .kta b true

-- coverage: 2.1.49 | apposition_iff | Distinct unlisted predicates in the temporal branch require strictly increasing time in addition to co-reference and agreement.
-- coverage: 2.1.60 | apposition_iff | The contrast branch requires an affirmative kta before a negated one with the identical analysed base.
-- connects: Panini.Batch.B020 | Panini.Batch.B021 | apposition_iff | Chronology and identity under negation give different ordering conditions with a common agreement and reference constraint.
theorem apposition_iff (x y : Item) (r : Reading) (z : Result) :
    z ∈ apposition x y r ↔ x.form = y.form ∧ x.number = y.number ∧
      x.term.locus = y.term.locus ∧ condition x y r ∧ z = build x y := by
  by_cases hc : x.form = y.form
  · by_cases hn : x.number = y.number
    · cases r with
      | successive t u =>
        by_cases h : x.term.key ∈ B020.namedModifiers <;>
          simp [apposition, hc, hn, B020.apposition_iff, temporal, B020.prior, h,
            condition, and_assoc]
      | opposition =>
        simp [apposition, hc, hn, Option.isSome_iff_exists, B021.kta_iff, condition,
          and_assoc, and_left_comm, and_comm]
    · simp [apposition, hn]
  · simp [apposition, hc]

theorem apposition_result {x y : Item} {r : Reading} {z : Result}
    (hz : z ∈ apposition x y r) :
    z.karmadharaya = true ∧ z.members = [x.term.key, y.term.key] := by
  obtain ⟨_, _, he, _, rfl⟩ := (apposition_iff ..).mp hz
  exact ⟨(build_spec x y).2.1.mpr he, (build_spec x y).1⟩

/-- Reversing the input words and their associated times cannot yield a
second order for the same reading. In the other branch polarity itself
prevents reversal. -/
def exchange : Reading → Reading
  | .successive t u => .successive u t
  | .opposition => .opposition

theorem no_exchange {x y : Item} {r : Reading} {z : Result} (h : z ∈ apposition x y r) :
    apposition y x (exchange r) = [] := by
  have hz := ((apposition_iff ..).mp h).2.2.2.1
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hw
  have hw' := ((apposition_iff ..).mp hw).2.2.2.1
  cases r with
  | successive t u => exact Nat.lt_asymm hz.2.2 hw'.2.2
  | opposition =>
    obtain ⟨a, ha, _⟩ := hz
    obtain ⟨b, _, hb⟩ := hw'
    simp [ha] at hb

/-! ## Forming the negative member

The small lexicon keeps the underlying root and preverbs separate from
three spellings. IAST is used for comparison and output, SLP1 for the
boundary operation and Devanāgarī for the seven-stem test of B019.
The kta derivations themselves are lexical inputs.
-/

inductive Kta where
  | srita | atita | patita | gata | atyasta | prapta | apanna
  | krta | snata | anulipta | asita
  deriving DecidableEq, Repr

structure Entry where
  key : String
  slp : String
  deva : String
  basis : B021.Base
  deriving DecidableEq, Repr

def Kta.entry : Kta → Entry
  | .srita => ⟨"śrita", "Srita", "श्रित", ⟨"śri", []⟩⟩
  | .atita => ⟨"atīta", "atIta", "अतीत", ⟨"i", ["ati"]⟩⟩
  | .patita => ⟨"patita", "patita", "पतित", ⟨"pat", []⟩⟩
  | .gata => ⟨"gata", "gata", "गत", ⟨"gam", []⟩⟩
  | .atyasta => ⟨"atyasta", "atyasta", "अत्यस्त", ⟨"as", ["ati"]⟩⟩
  | .prapta => ⟨"prāpta", "prApta", "प्राप्त", ⟨"āp", ["pra"]⟩⟩
  | .apanna => ⟨"āpanna", "Apanna", "आपन्न", ⟨"pad", ["ā"]⟩⟩
  | .krta => ⟨"kṛta", "kfta", "कृत", ⟨"kṛ", []⟩⟩
  | .snata => ⟨"snāta", "snAta", "स्नात", ⟨"snā", []⟩⟩
  | .anulipta => ⟨"anulipta", "anulipta", "अनुलिप्त", ⟨"lip", ["anu"]⟩⟩
  | .asita => ⟨"aśita", "aSita", "अशित", ⟨"aś", []⟩⟩

def Kta.item (k : Kta) (i : Nat) (c : Case := .nom) (n : Number := .eka) : Item :=
  ⟨⟨k.entry.key, i, .other, .kta k.entry.basis false⟩, c, n⟩

def negativeStems (k : Kta) (related : Bool) : List String :=
  let host : B022.Nom := { stem := k.entry.slp, referent := 0, form := .kta }
  (B022.modify "nañ" related (.subanta host)).flatMap fun pair =>
    (B147.negative pair.2 .ordinary).filterMap fun (a, b) =>
      Grammar.Phonemes.slpToIAST? (a ++ b)

def needsN (k : Kta) : Bool := k ∈ [Kta.atita, .atyasta, .apanna, .anulipta, .asita]

def negativeKey (k : Kta) : String := (if needsN k then "an" else "a") ++ k.entry.key

-- coverage: 2.2.6 | negative_exact | Only a linked nañ and nominal yield the negative member in the sampled participial derivations.
-- coverage: 6.3.73 | negative_exact | Ordinary nañ loses n on all eleven related stems before the further vowel test.
-- coverage: 6.3.74 | negative_exact | Nuṭ is supplied exactly for the five vowel-initial members, including āpanna with long ā.
-- connects: Panini.Batch.B022 | Panini.Batch.B147 | negative_exact | Compound formation feeds the two changes to nañ and the next member, with no output when the relation fails.
theorem negative_exact (k : Kta) (related : Bool) :
    Grammar.Phonemes.slpToIAST? k.entry.slp = some k.entry.key ∧
    negativeStems k related = if related then [negativeKey k] else [] := by
  cases k <;> cases related <;> decide

def negated (k : Kta) (i : Nat) (c : Case) (n : Number) (s : String) : Item :=
  ⟨⟨s, i, .other, .kta k.entry.basis true⟩, c, n⟩

def contrast (x : Item) (k : Kta) (i : Nat) (c : Case) (n : Number) (related : Bool) :
    List Result :=
  (negativeStems k related).flatMap fun s => apposition x (negated k i c n s) .opposition

-- connects: Panini.Batch.B021 | Panini.Batch.B147 | contrast_iff | A nuṭ-bearing negative still has its own affirmative base. The common case, number, root and preverbs are recoverable despite the altered spelling.
theorem contrast_iff (x : Item) (k : Kta) (i : Nat) (c : Case) (n : Number) (b : Bool)
    (z : Result) :
    z ∈ contrast x k i c n b ↔ b = true ∧ x.form = c ∧ x.number = n ∧
      x.term.locus = i ∧ x.term.origin = .kta k.entry.basis false ∧
      z = build x (negated k i c n (negativeKey k)) := by
  rw [contrast, (negative_exact k b).2]
  cases b <;> simp [apposition_iff, condition, negated]

/-- In this lexicon a positive ending in a and the a of the nañ member
meet. Only the contacting phones are supplied to the SLP1 operation. -/
def contract (z : Result) : Option String := do
  let [x, y] := z.members | none
  if x.toList.getLast? = some 'a' ∧ y.toList.head? = some 'a' then
    let merged := B128.homogeneous [] .a .short .a .short []
    let long ← Grammar.Phonemes.slpToIAST? (String.mk merged)
    return String.mk x.toList.dropLast ++ long ++ String.mk y.toList.tail
  else none

def contrastStem (k : Kta) : String :=
  String.mk k.entry.key.toList.dropLast ++ "ā" ++
    (if needsN k then "n" else "") ++ k.entry.key

-- coverage: 6.1.101 | contracted | In every matching positive and negative pair both short a occurrences give a single ā and any nuṭ survives.
-- connects: Panini.Batch.B128 | Panini.Batch.B147 | contracted | The new right member begins in a after nañ reduction, with any inserted n following the joint vowel.
theorem contracted (k : Kta) (i : Nat) (c : Case) (n : Number) :
    (contrast (k.item i c n) k i c n true).filterMap contract = [contrastStem k] := by
  rw [contrast, (negative_exact k true).2]
  have h : apposition (k.item i c n) (negated k i c n (negativeKey k)) .opposition =
      [build (k.item i c n) (negated k i c n (negativeKey k))] := by
    simp [apposition, Kta.item, negated, B021.ktaOpposition, B021.offer]
  simp only [if_true, List.flatMap_cons, List.flatMap_nil, List.append_nil, h]
  cases k <;> rfl

/-! ## A distinct argument of the same predicate

Here the kta is nominative. The unexpressed object of its underlying
action is semantically distinct. We exclude homonymous members so that
the observed order of the two keys also identifies their roles.
-/

def seven := [Kta.srita, .atita, .patita, .gata, .atyasta, .prapta, .apanna]

def candidates (arg : String) (k : Kta) (c : Case) : List B022.Members :=
  let tag : B019.CaseTag := if c = .acc then .acc else .other
  let fs := B019.dependentForms (.nominal tag) (.kta k.entry.deva)
  if .joined .tatpurusa ∈ fs then
    B022.attained k.entry.key arg (if c = .acc then .accusative else .other)
  else []

-- coverage: 2.1.24 | candidates_eq | The seven accusative complements produce argument-first compounds. Four other kta entries are rejected.
-- coverage: 2.2.4 | candidates_eq | The extra order is retained precisely for prāpta and āpanna without a second copy of the usual order.
-- connects: Panini.Batch.B019 | Panini.Batch.B022 | candidates_eq | The Devanāgarī participle test and the IAST ordering rule share the same stem and source case.
theorem candidates_eq (s : String) (k : Kta) (c : Case) :
    candidates s k c =
      if c = .acc ∧ k ∈ seven then
        (s, k.entry.key) :: (if k = .prapta ∨ k = .apanna then [(k.entry.key, s)] else [])
      else [] := by
  cases c <;> cases k <;> rfl

def objectRoute (x : Item) (k : Kta) (i : Nat) (v : Number) : List Result :=
  let y := k.item i .nom v
  if x.term.locus = i ∨ x.term.key = k.entry.key then [] else
  (candidates x.term.key k x.form).map fun p =>
    if p.1 = x.term.key then build x y else build y x

def validObject (x : Item) (k : Kta) (i : Nat) : Prop :=
  x.form = .acc ∧ k ∈ seven ∧ x.term.locus ≠ i ∧ x.term.key ≠ k.entry.key

theorem object_iff (x : Item) (k : Kta) (i : Nat) (v : Number) (z : Result) :
    z ∈ objectRoute x k i v ↔ validObject x k i ∧
      (z = build x (k.item i .nom v) ∨
        ((k = .prapta ∨ k = .apanna) ∧ z = build (k.item i .nom v) x)) := by
  simp only [objectRoute, candidates_eq, validObject]
  by_cases h : x.term.locus = i ∨ x.term.key = k.entry.key
  · rcases h with h | h <;> simp [h]
  rw [if_neg h]
  obtain ⟨hi, hk⟩ := not_or.mp h
  by_cases hp : x.form = .acc ∧ k ∈ seven
  · rw [if_pos hp]
    by_cases e : k = .prapta ∨ k = .apanna <;>
      simp [hp.1, hp.2, hi, hk, Ne.symm hk, e]
  · rw [if_neg hp]
    simp [← and_assoc, hp]

-- connects: Panini.Batch.B006 | Panini.Batch.B022 | object_excludes_apposition | Switching to participle-first order leaves the distinct object relation intact and cannot yield a co-referential compound.
theorem object_excludes_apposition {x : Item} {k : Kta} {i : Nat} {v : Number}
    {z : Result} (h : z ∈ objectRoute x k i v) :
    z.karmadharaya = false ∧ ∀ a b r, z ∉ apposition a b r := by
  have hc : z.karmadharaya = false := by
    obtain ⟨⟨_, _, hi, _⟩, h | ⟨_, h⟩⟩ := (object_iff ..).mp h
    · rw [h, ← Bool.not_eq_true, (build_spec ..).2.1]
      exact hi
    · rw [h, ← Bool.not_eq_true, (build_spec ..).2.1]
      exact Ne.symm hi
  exact ⟨hc, fun _ _ _ hm => Bool.false_ne_true (hc.symm.trans (apposition_result hm).1)⟩

theorem predicate_first_iff (x : Item) (k : Kta) (i : Nat) (v : Number) :
    [k.entry.key, x.term.key] ∈ (objectRoute x k i v).map Result.members ↔
      validObject x k i ∧ (k = .prapta ∨ k = .apanna) := by
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, hm⟩
    obtain ⟨ok, rfl | ⟨h, _⟩⟩ := (object_iff ..).mp hz
    · rw [(build_spec ..).1] at hm
      exact (ok.2.2.2 (List.cons.inj hm).1).elim
    exact ⟨ok, h⟩
  · rintro ⟨ok, h⟩
    exact ⟨_, (object_iff ..).mpr ⟨ok, .inr ⟨h, rfl⟩⟩, (build_spec ..).1⟩

/-! ## Motion

Restrict the predicate to agent-denoting gata. The supplied goal or
path is its object. The motion case alternatives are evaluated before
the accusative tatpuruṣa test. A row with no compound records that the
case was available to the source construction. We make no claim about
other constructions with a dative.
-/

def sourceCase : B024.Vibhakti → Case
  | .acc => .acc | .dat => .dat | .ins => .ins | .abl => .abl | .loc => .loc

def motion (goal : Nominal) (event actor : Nat) (n v : Number) (body path : Bool)
    (marks : List B024.Mark) : List (Case × List Result) :=
  let slot : B024.Slot := ⟨event, goal.locus, .karman⟩
  let cases := B024.assign marks slot (.motion body path)
  cases.map fun c => (sourceCase c, objectRoute ⟨goal, sourceCase c, n⟩ .gata actor v)

-- coverage: 2.3.1 | motion_exact | The goal token contributes no case row when the same object role is already expressed.
-- coverage: 2.3.12 | motion_exact | Bodily motion to a non-traversed destination adds the dative source row, which cannot supply an accusative compound.
-- connects: Panini.Batch.B024 | Panini.Batch.B019 | motion_exact | Both case choices are preserved, with only one of them feeding the seven-stem compound rule.
theorem motion_exact (goal : Nominal) (event actor : Nat) (n v : Number) (body path : Bool)
    (marks : List B024.Mark) (hi : goal.locus ≠ actor) (hk : goal.key ≠ "gata") :
    motion goal event actor n v body path marks =
      if B024.expressed marks ⟨event, goal.locus, .karman⟩ then [] else
        [(.acc, [build ⟨goal, .acc, n⟩ (Kta.gata.item actor .nom v)])] ++
          (if body && !path then [(.dat, [])] else []) := by
  cases body <;> cases path <;> cases h : B024.expressed marks ⟨event, goal.locus, .karman⟩ <;>
    simp [motion, B024.assign, h, B024.roleCases, B024.objectCases, B024.optionalDative,
      sourceCase, objectRoute, hi, hk, candidates_eq, seven, Kta.entry]

theorem motion_inverse (goal : Nominal) (event actor : Nat) (n v : Number) (body path : Bool)
    (marks : List B024.Mark) (hi : goal.locus ≠ actor) (hk : goal.key ≠ "gata") (z : Result) :
    z ∈ (motion goal event actor n v body path marks).flatMap Prod.snd ↔
      B024.expressed marks ⟨event, goal.locus, .karman⟩ = false ∧
        z = build ⟨goal, .acc, n⟩ (Kta.gata.item actor .nom v) := by
  rw [motion_exact goal event actor n v body path marks hi hk]
  split <;> simp_all

/-! ## Tests on the same members under changes of analysis -/

theorem opposition_controls :
    let x := Kta.krta.item 8
    let y := Kta.asita.item 8 .ins
    (contrast x .krta 8 .nom .eka true).filterMap contract = ["kṛtākṛta"] ∧
    (contrast y .asita 8 .ins .eka true).filterMap contract = ["aśitānaśita"] ∧
    contrast x .gata 8 .nom .eka true = [] ∧
    contrast x .krta 3 .nom .eka true = [] ∧
    contrast x .krta 8 .acc .eka true = [] ∧
    contrast x .krta 8 .nom .dvi true = [] ∧
    contrast x .krta 8 .nom .eka false = [] := by
  decide

theorem order_controls :
    let a := Kta.snata.item 10
    let b := Kta.anulipta.item 10
    let c : Item := ⟨B021.word "jīvikā" 4, .acc, .eka⟩
    (apposition a b (.successive 2 5)).filterMap contract = ["snātānulipta"] ∧
    apposition a b (.successive 5 2) = [] ∧
    apposition a b (.successive 2 2) = [] ∧
    apposition a (Kta.anulipta.item 4) (.successive 2 5) = [] ∧
    (objectRoute c .prapta 10 .eka).map Result.members =
      [["jīvikā", "prāpta"], ["prāpta", "jīvikā"]] ∧
    objectRoute {c with form := .dat} .prapta 10 .eka = [] ∧
    objectRoute c .krta 10 .eka = [] := by
  decide

/-- A negative from the same root with a different preverb sequence
does not qualify under the same-base test. -/
theorem changed_preverb (i : Nat) :
    let x := Kta.krta.item i
    let other := B021.participle "asaṃskṛta" "kṛ" ["sam"] true i
    apposition x ⟨other, .nom, .eka⟩ .opposition = [] := by
  rfl

theorem motion_controls :
    let g := B021.word "grāma" 7
    let m := motion g 4 2 .eka .eka
    let slot : B024.Slot := ⟨4, 7, .karman⟩
    (m true false []).map Prod.fst = [.acc, .dat] ∧
    (m true true []).map Prod.fst = [.acc] ∧
    (m false false []).map Prod.fst = [.acc] ∧
    ((m true false []).flatMap Prod.snd).map Result.members = [["grāma", "gata"]] ∧
    m true false [⟨slot, .compound⟩] = [] ∧
    m true false [⟨slot, .sup⟩] = m true false [] ∧
    m true false [⟨⟨5, 7, .karman⟩, .compound⟩] = m true false [] := by
  decide

/-! ## Decoding the contracted opposition

This inverse is confined to the eleven bases above and their ordinary
nañ forms. It recovers the lexical base, leaving the lost external
features of the two uninflected members undetermined.
-/

def identify (s : String) : Option Kta :=
  (seven ++ [Kta.krta, .snata, .anulipta, .asita]).find? fun k => contrastStem k == s

theorem identify_iff (k : Kta) (s : String) :
    identify s = some k ↔ contrastStem k = s := by
  constructor
  · intro h
    exact beq_iff_eq.mp (List.find?_some (p := fun x => contrastStem x == s) h)
  · rintro rfl
    cases k <;> decide

theorem basis_identity (a b : Kta) : a.entry.basis = b.entry.basis ↔ a = b := by
  cases a <;> cases b <;> decide

theorem surface_iff (a b : Kta) (i j : Nat) (c d : Case) (u v : Number) (link : Bool)
    (s : String) :
    s ∈ (contrast (a.item i c u) b j d v link).filterMap contract ↔
      link = true ∧ i = j ∧ c = d ∧ u = v ∧ a = b ∧ identify s = some a := by
  constructor
  · intro hs
    obtain ⟨z, hz, _⟩ := List.mem_filterMap.mp hs
    obtain ⟨hl, hc, hn, hi, he, _⟩ := (contrast_iff ..).mp hz
    have hab := (basis_identity a b).mp (B021.Origin.kta.inj he).1
    change c = d at hc
    change u = v at hn
    change i = j at hi
    refine ⟨hl, hi, hc, hn, hab, ?_⟩
    subst b j d v link
    rw [contracted, List.mem_singleton] at hs
    exact (identify_iff ..).mpr hs.symm
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, hid⟩
    rw [contracted, List.mem_singleton]
    exact ((identify_iff ..).mp hid).symm

end Panini.Derivation.Coreference
