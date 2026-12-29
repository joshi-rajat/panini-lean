import Panini.Batch.B002
import Panini.Batch.B008
import Panini.Batch.B031
import Panini.Batch.B100
import Panini.Batch.B101
import Panini.Grammar.Paradigm

/-!
# What survives in a comparison with vati?

We take a nominal standard with an ordinary masculine or neuter short-a
paradigm. Its gender, lexical eligibility, intended comparison and
meaning keys are given. In an instrumental paraphrase equal normalized
action keys represent the same activity. They can include a supplied
activity implicit in the standard. We follow B101's action restriction
on the accusative use. Our inverse analysis recovers candidate formal
paraphrases. It does not check their plausibility in discourse.

The stem is already in precomposed IAST. B101.compareVati passes its
string through unchanged, so it can carry this spelling without using
B101's SLP1 phonological tests. No change to the base before v is
assumed on this regular class. We supply the nasal final i of taught
vati. The default su probe on the independent derivative is separate
from the internal case ending. We consider the indeclinable construction
only, with no accent or external sandhi. The Vedic preverb case and
possessive suffixes with similar spelling are outside this fragment.

The Kāśikā readings and examples follow the project's sūtra numbers.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.117.htm

For the worked brāhmaṇa derivation and the two stages of ending loss see
* https://sanskrit.nic.in/msp/upload/digitized_slm_pdf/Prak_Shastri/2nd_year/PS_II_01_patha_24_27.pdf
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.38.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.82.htm
-/

namespace Panini.Derivation.Comparison

open Batch Grammar Integration

abbrev Case := B063.Case
abbrev Count := B063.Count
abbrev Gender := Paradigm.Gender

inductive Frame where
  | equal (standard compared : B100.Ground)
  | iva
  | worthy (action : Bool)
  deriving DecidableEq, Repr

def relation : Case → B100.Relation
  | .nom => .nominative | .acc | .abl => .other
  | .instr => .instrumental | .dat => .dative
  | .gen => .genitive | .loc => .locative

def nominal : Case → B101.Case
  | .nom => .nom | .acc => .acc | .instr => .instr | .dat => .dat
  | .abl => .abl | .gen => .gen | .loc => .loc

def propose (stem : String) (c : Case) : Frame → Option B101.Proposal
  | .equal s t =>
      if B100.comparison (relation c) s t = [.attach .vati] then some (stem, .vati) else none
  | .iva => B101.compareVati stem (.nominal (nominal c)) .iva false
  | .worthy a => B101.compareVati stem (.nominal (nominal c)) (.worthy a) false

/-- Independent semantic description of the licensed paraphrases. -/
def Licensed (c : Case) : Frame → Prop
  | .equal s t => c = .instr ∧ ∃ key, s = .action key ∧ t = .action key
  | .iva => c = .loc ∨ c = .gen
  | .worthy a => c = .acc ∧ a = true

-- coverage: 5.1.115 | propose_iff | The equality frame requires an instrumental and a shared action key. Mere qualities cannot license it.
-- coverage: 5.1.116 | propose_iff | In the iva frame only locative and genitive standards survive.
-- coverage: 5.1.117 | propose_iff | The supplied worthy-action reading selects the accusative, excluding a non-action.
-- connects: Panini.Batch.B100 | Panini.Batch.B101 | propose_iff | The three frames share a nominal case interface and a single vati proposal type with an exact semantic domain.
theorem propose_iff (stem : String) (c : Case) (f : Frame) (p : B101.Proposal) :
    propose stem c f = some p ↔ Licensed c f ∧ p = (stem, .vati) := by
  cases f with
  | equal s t =>
    have hr : relation c = .instrumental ↔ c = .instr := by cases c <;> decide
    simp [propose, Licensed, B100.actionComparison, hr, eq_comm]
  | iva => cases c <;> simp [propose, nominal, B101.compareVati, Licensed, eq_comm]
  | worthy a => cases a <;> cases c <;> simp [propose, nominal, B101.compareVati, Licensed, eq_comm]

/-! ## From a technical proposal to a word -/

def taught : List B008.Phone :=
  [.c .v, B008.oral .a, .c (.stop .dental .voiceless), .v .i .unspecified true]

def letter? : B008.Phone → Option Char
  | .c .v => some 'v'
  | .v .a _ false => some 'a'
  | .c (.stop .dental .voiceless) => some 't'
  | _ => none

def exponent? : B101.Affix → Option (B002.Word × String)
  | .vati => do
      let cs ← (B008.surface (.affix true false) taught).mapM letter?
      return (.vati, String.mk cs)
  | _ => none

-- coverage: 1.3.2 | marker | On supplied vati with nasal final i precisely that vowel is marked.
-- coverage: 1.3.9 | marker | Removing the marked vowel preserves the original non-final dental t.
-- connects: Panini.Batch.B008 | Panini.Batch.B101 | marker | The vati proposal gives vat by it processing and partial transliteration of all remaining sounds.
theorem marker :
    (B008.analyse (.affix true false) taught).flatMap B008.Piece.lost =
      [.v .i .unspecified true] ∧
    exponent? .vati = some (.vati, "vat") := by decide

def sourceCase : Case → B031.Case
  | .nom => .nom | .acc => .acc | .instr => .ins | .dat => .dat
  | .abl => .abl | .gen => .gen | .loc => .loc

def sourceNumber : Count → B031.Num
  | .sg => .sg | .du => .du | .pl => .pl

def inner (c : Case) (n : Count) : List String :=
  (B031.internal .inPratipadika (.sup (sourceCase c) (sourceNumber n))).visible (B063.sup c n)

def outer (w : B002.Word) : List (List String) :=
  let host := if B002.avyaya w then B031.Host.simpleAvyaya else .ordinary
  (B031.external host (.sup .nom .sg)).map fun a => a.visible (B063.sup .nom .sg)

def render (p : B101.Proposal) (c : Case) (n : Count) : List String :=
  match exponent? p.2 with
  | none => []
  | some (w, e) =>
    let derived := p.1 ++ String.join (inner c n) ++ e
    (outer w).flatMap fun suffix => Paradigm.pause (derived ++ String.join suffix)

-- coverage: 2.4.71 | two_losses | Any nominal source slot disappears in the derived stem before vati.
-- coverage: 1.1.38 | two_losses | The enumerated comparative vati has the indeclinable analysis, unlike the vatup control.
-- coverage: 2.4.82 | two_losses | The default external su probe disappears only on the indeclinable side of this contrast.
-- connects: Panini.Batch.B002 | Panini.Batch.B031 | two_losses | The lexical category determines which external action is taken independently of the internal sup loss.
theorem two_losses (c : Case) (n : Count) :
    inner c n = [] ∧
    B002.enumerated .vati = true ∧ outer .vati = [[]] ∧
    B002.avyaya (.base .vatup) = false ∧ outer (.base .vatup) = [[B063.sup .nom .sg]] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def outputs (stem : String) : List String := [stem ++ "vat", stem ++ "vad"]

-- coverage: 8.2.39 | render_vati | The final dental from vati goes through voiced d at the word boundary.
-- coverage: 8.4.56 | render_vati | Both dental pause options remain on every successful vati proposal.
-- connects: Panini.Batch.B101 | Panini.Grammar.Paradigm | render_vati | The comparative suffix after both elisions supplies the final stop to the ordinary pause computation.
theorem render_vati (stem : String) (c : Case) (n : Count) :
    render (stem, .vati) c n = outputs stem := by
  have ho := (two_losses c n).2.2.1
  simp [render, marker.2, (two_losses c n).1, ho, String.join, Paradigm.pause, outputs]
  rfl

/-! ## Derivation and inverse analysis -/

structure Trace where
  frame : Frame
  source : Paradigm.Cell
  citation : String
  paraphrases : List String
  affix : B101.Affix
  forms : List String
  deriving DecidableEq, Repr

/-- Only the standard's noun is spelled out in the paraphrase field.
It is inflected independently of the internal technical ending. -/
def derive? (stem : String) (g : Gender) (c : Case) (n : Count) (f : Frame) :
    Option Trace := do
  let base ← Retroflex.base? stem
  let p ← propose stem c f
  return ⟨f, (c, n), B063.sup c n, Paradigm.forms base g c n, p.2, render p c n⟩

-- connects: Panini.Batch.B100 | Panini.Grammar.Paradigm | derive_iff | Both sides of the comparison are computed for the same stem, including the number and case of the instrumental standard.
-- connects: Panini.Batch.B101 | Panini.Grammar.Paradigm | derive_iff | The iva and worthy frames govern the paraphrase's inflection while their successful output is independent of it.
theorem derive_iff (stem : String) (g : Gender) (c : Case) (n : Count) (f : Frame) (t : Trace) :
    derive? stem g c n f = some t ↔ Licensed c f ∧
      ∃ base, Retroflex.base? stem = some base ∧
        t = ⟨f, (c, n), B063.sup c n, Paradigm.forms base g c n, .vati, outputs stem⟩ := by
  constructor
  · intro h
    cases hb : Retroflex.base? stem with
    | none => simp [derive?, hb] at h
    | some base =>
      cases hp : propose stem c f with
      | none => simp [derive?, hp] at h
      | some p =>
        obtain ⟨hl, rfl⟩ := (propose_iff _ _ _ _).mp hp
        exact ⟨hl, base, rfl, by simpa [derive?, hb, hp, render_vati] using h.symm⟩
  · rintro ⟨hl, base, hb, rfl⟩
    have hp := (propose_iff stem c f (stem, .vati)).mpr ⟨hl, rfl⟩
    simp [derive?, hb, hp, render_vati]

def compareCount? (stem : String) (g : Gender) (c : Case) (k : Nat) (f : Frame) :
    Option Trace :=
  (NumberCase.number? k).bind fun n => derive? stem g c n f

-- connects: Panini.Integration.NumberCase | Panini.Batch.B101 | count_success | A valid stem and compatible comparative frame require a positive source count. The output does not impose singular on the standard.
theorem count_success (stem : String) (g : Gender) (c : Case) (k : Nat) (f : Frame) :
    (compareCount? stem g c k f).isSome = true ↔
      (Retroflex.base? stem).isSome = true ∧ 0 < k ∧ Licensed c f := by
  cases hk : NumberCase.number? k with
  | none =>
    have h0 := (NumberCase.count_iff k).1.mp hk
    rw [compareCount?, hk]
    simp [h0]
  | some n =>
    have hk' : 0 < k := Nat.pos_of_ne_zero fun e =>
      Option.noConfusion (hk.symm.trans ((NumberCase.count_iff k).1.mpr e))
    rw [compareCount?, hk, Option.some_bind, Option.isSome_iff_exists]
    simp only [derive_iff]
    cases hb : Retroflex.base? stem <;> simp [hk', and_comm]

/-- Inverse inference erases the meaning key. An instrumental candidate
requires the existence of a common action, not any specific one. -/
def eligible : Case → Bool
  | .instr | .loc | .gen | .acc => true
  | _ => false

theorem eligible_iff (c : Case) : eligible c = true ↔ ∃ f, Licensed c f := by
  constructor
  · intro h
    cases c with
    | instr => exact ⟨.equal (.action "study") (.action "study"), rfl, "study", rfl, rfl⟩
    | acc => exact ⟨.worthy true, rfl, rfl⟩
    | gen => exact ⟨.iva, .inr rfl⟩
    | loc => exact ⟨.iva, .inl rfl⟩
    | _ => contradiction
  · rintro ⟨f, h⟩
    cases f <;> cases c <;> simp_all [Licensed, eligible]

def analyze (stem : String) (g : Gender) (source word : String) : List Paradigm.Cell :=
  if word ∈ outputs stem then
    (Paradigm.analyze stem g source).filter fun cn => eligible cn.1
  else []

/-- Soundness and completeness for the pair of observations. This
excludes a phonologically plausible source that cannot receive vati. -/
theorem analyze_iff (stem : String) (g : Gender) (source word : String) (c : Case) (n : Count) :
    (c, n) ∈ analyze stem g source word ↔
      ∃ f t, derive? stem g c n f = some t ∧ source ∈ t.paraphrases ∧ word ∈ t.forms := by
  constructor
  · intro h
    unfold analyze at h
    split at h
    · rename_i hw
      obtain ⟨hs, he⟩ := List.mem_filter.mp h
      obtain ⟨f, hf⟩ := (eligible_iff c).mp he
      cases hb : Retroflex.base? stem with
      | none => simp [Paradigm.analyze, hb] at hs
      | some base =>
        simp only [Paradigm.analyze, hb, Paradigm.mem_search_iff] at hs
        exact ⟨f, _, (derive_iff _ _ _ _ _ _).mpr ⟨hf, base, hb, rfl⟩, hs, hw⟩
    · contradiction
  · rintro ⟨f, t, ht, hs, hw⟩
    obtain ⟨hf, base, hb, rfl⟩ := (derive_iff _ _ _ _ _ _).mp ht
    rw [analyze, if_pos (show word ∈ outputs stem from hw)]
    exact List.mem_filter.mpr ⟨by simpa [Paradigm.analyze, hb, Paradigm.mem_search_iff] using hs,
      (eligible_iff c).mpr ⟨f, hf⟩⟩

/-! ## Which features can be recovered? -/

/-- Undo the pause spelling and remove the visible exponent. This is
a candidate stem only. The morphological and semantic checks follow. -/
def strip? (word : String) : Option String :=
  match word.data.reverse with
  | 't' :: 'a' :: 'v' :: rest | 'd' :: 'a' :: 'v' :: rest => some ⟨rest.reverse⟩
  | _ => none

theorem strip_generated {stem word : String} (hw : word ∈ outputs stem) :
    strip? word = some stem := by
  simp only [outputs, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> simp [strip?] <;> rfl

/-- The two observations suffice for the inverse search even when
the lexical stem has not been supplied to the listener. -/
def infer (g : Gender) (source word : String) : List (String × Paradigm.Cell) :=
  match strip? word with
  | none => []
  | some stem => (analyze stem g source word).map fun cn => (stem, cn)

theorem infer_iff (stem : String) (g : Gender) (source word : String) (c : Case) (n : Count) :
    (stem, c, n) ∈ infer g source word ↔
      ∃ f t, derive? stem g c n f = some t ∧ source ∈ t.paraphrases ∧ word ∈ t.forms := by
  constructor
  · intro h
    unfold infer at h
    split at h
    · contradiction
    · obtain ⟨x, hx, hEq⟩ := List.mem_map.mp h
      cases hEq
      exact (analyze_iff _ _ _ _ _ _).mp hx
  · rintro ⟨f, t, ht, hs, hw⟩
    have hm := (analyze_iff stem g source word c n).mpr ⟨f, t, ht, hs, hw⟩
    obtain ⟨_, _, _, rfl⟩ := (derive_iff _ _ _ _ _ _).mp ht
    rw [infer, strip_generated (show word ∈ outputs stem from hw)]
    exact List.mem_map.mpr ⟨_, hm, rfl⟩

def slots : List Paradigm.Cell := B063.allCells.filter fun cn => eligible cn.1

/-- The derived word alone determines the source stem and leaves all
twelve slots live, counting formal hypotheses without discourse facts. -/
theorem word_only {stem base word : String} (hb : Retroflex.base? stem = some base)
    (hw : word ∈ outputs stem) (g : Gender) (x : String) (c : Case) (n : Count) :
    (∃ f t, derive? x g c n f = some t ∧ word ∈ t.forms) ↔
      x = stem ∧ (c, n) ∈ slots := by
  have all : (c, n) ∈ B063.allCells := by cases c <;> cases n <;> decide
  rw [slots, List.mem_filter, and_iff_right all]
  constructor
  · rintro ⟨f, t, ht, h⟩
    obtain ⟨hf, _, _, rfl⟩ := (derive_iff _ _ _ _ _ _).mp ht
    have hx := strip_generated (show word ∈ outputs x from h)
    exact ⟨Option.some.inj (hx.symm.trans (strip_generated hw)), (eligible_iff c).mpr ⟨f, hf⟩⟩
  · rintro ⟨rfl, he⟩
    obtain ⟨f, hf⟩ := (eligible_iff c).mp he
    exact ⟨f, _, (derive_iff _ _ _ _ _ _).mpr ⟨hf, base, hb, rfl⟩, hw⟩

theorem twelve_slots : slots.length = 12 ∧ slots.Nodup := by decide +kernel

/-- Explicit prediction independent of the parser and of the spelling
algorithm. A dative or ablative sharing the instrumental dual cannot
survive. Nor can a nominative sharing an accusative. -/
def alternatives : Gender → Case → Count → List Paradigm.Cell
  | _, .gen, .du | _, .loc, .du => [(.gen, .du), (.loc, .du)]
  | .neuter, .acc, .du | .neuter, .loc, .sg => [(.acc, .du), (.loc, .sg)]
  | _, c, n => [(c, n)]

private theorem restricted_readings (g : Gender) (c : Case) (n : Count) (h : eligible c = true) :
    ((Paradigm.readings g c n).filter fun cn => eligible cn.1) = alternatives g c n := by
  cases c <;> first | contradiction | (cases g <;> cases n <;> decide)

-- connects: Panini.Grammar.Paradigm | Panini.Batch.B100 | infer_exact | The instrumental dual loses both of its homophonous alternatives under the semantic case filter.
-- connects: Panini.Grammar.Paradigm | Panini.Batch.B101 | infer_exact | Only the locative-genitive dual pair and the neuter accusative-dual versus locative-singular pair survive as ambiguities.
theorem infer_exact {stem source word : String} {g : Gender} {c : Case} {n : Count}
    {f : Frame} {t : Trace} (ht : derive? stem g c n f = some t)
    (hs : source ∈ t.paraphrases) (hw : word ∈ t.forms) :
    infer g source word = (alternatives g c n).map fun cn => (stem, cn) := by
  obtain ⟨hf, base, hb, rfl⟩ := (derive_iff _ _ _ _ _ _).mp ht
  have hn : word ∈ outputs stem := hw
  have hp : source ∈ Paradigm.forms base g c n := hs
  rw [infer, strip_generated hn]
  change (analyze stem g source word).map _ = _
  rw [analyze, if_pos hn, Paradigm.analyze, hb]
  simp only [Paradigm.search_exact hp, restricted_readings g c n ((eligible_iff c).mpr ⟨f, hf⟩)]

theorem ambiguous_iff {stem source word : String} {g : Gender} {c : Case} {n : Count}
    {f : Frame} {t : Trace} (ht : derive? stem g c n f = some t)
    (hs : source ∈ t.paraphrases) (hw : word ∈ t.forms) :
    1 < (infer g source word).length ↔
      ((c = .gen ∨ c = .loc) ∧ n = .du) ∨
      (g = .neuter ∧ ((c = .acc ∧ n = .du) ∨ (c = .loc ∧ n = .sg))) := by
  rw [infer_exact ht hs hw, List.length_map]
  cases g <;> cases c <;> cases n <;> decide

/-! ## Extra evidence from the number of standards -/

def inferCount (g : Gender) (k : Nat) (source word : String) : List (String × Paradigm.Cell) :=
  (infer g source word).filter fun item => NumberCase.number? k == some item.2.2

theorem inferCount_iff (stem : String) (g : Gender) (k : Nat) (source word : String)
    (c : Case) (n : Count) :
    (stem, c, n) ∈ inferCount g k source word ↔
      ∃ f t, compareCount? stem g c k f = some t ∧ t.source = (c, n) ∧
        source ∈ t.paraphrases ∧ word ∈ t.forms := by
  simp only [inferCount, List.mem_filter, beq_iff_eq, infer_iff]
  constructor
  · rintro ⟨⟨f, t, ht, hs, hw⟩, hk⟩
    refine ⟨f, t, by rw [compareCount?, hk]; exact ht, ?_, hs, hw⟩
    obtain ⟨_, _, _, rfl⟩ := (derive_iff _ _ _ _ _ _).mp ht
    rfl
  · rintro ⟨f, t, ht, hn, hs, hw⟩
    cases hk : NumberCase.number? k with
    | none => simp [compareCount?, hk] at ht
    | some m =>
      rw [compareCount?, hk, Option.some_bind] at ht
      have hmn : m = n := by
        obtain ⟨_, _, _, rfl⟩ := (derive_iff _ _ _ _ _ _).mp ht
        exact congrArg Prod.snd hn
      subst m
      exact ⟨⟨f, t, ht, hs, hw⟩, rfl⟩

-- connects: Panini.Integration.NumberCase | Panini.Grammar.Paradigm | count_exact | Count resolves the neuter cross-number ambiguity. Exactly the genitive-locative dual remains.
theorem count_exact {stem source word : String} {g : Gender} {c : Case} {n : Count}
    {k : Nat} {f : Frame} {t : Trace} (ht : derive? stem g c n f = some t)
    (hs : source ∈ t.paraphrases) (hw : word ∈ t.forms)
    (hk : NumberCase.number? k = some n) :
    inferCount g k source word =
      if (c = .gen ∨ c = .loc) ∧ n = .du then [(stem, .gen, .du), (stem, .loc, .du)]
      else [(stem, c, n)] := by
  rw [inferCount, infer_exact ht hs hw, hk]
  cases g <;> cases c <;> cases n <;> rfl

/-- Even a listener who knows the count, the exact original technical
ending and the iva frame cannot in general recover the case from
these observations. A dual supplies a witness for every regular stem. -/
theorem no_case_decoder {stem base : String} (hb : Retroflex.base? stem = some base) (g : Gender) :
    ¬ ∃ decode : Nat → String → String → String → Case,
      ∀ c k t source word, compareCount? stem g c k .iva = some t →
        source ∈ t.paraphrases → word ∈ t.forms →
        decode k t.citation source word = c := by
  rintro ⟨decode, h⟩
  obtain ⟨src, hgen, hloc⟩ := (Paradigm.syncretism_iff base g .gen .loc .du .du).mpr
    (by cases g <;> decide)
  have pair (c : Case) (hc : Licensed c .iva) (hs : src ∈ Paradigm.forms base g c .du) :
      decode 2 (B063.sup c .du) src (stem ++ "vat") = c := by
    have ht := (derive_iff stem g c .du .iva _).mpr ⟨hc, base, hb, rfl⟩
    exact h c 2 _ src (stem ++ "vat") ht hs (List.Mem.head _)
  have h1 : decode 2 "os" src (stem ++ "vat") = .gen := pair .gen (.inr rfl) hgen
  have h2 : decode 2 "os" src (stem ++ "vat") = .loc := pair .loc (.inl rfl) hloc
  exact B063.Case.noConfusion (h1.symm.trans h2)

/-! ## Executable contrasts -/

def study : Frame := .equal (.action "study") (.action "study")

theorem brahmana :
    compareCount? "brāhmaṇa" .masc .instr 1 study =
      some ⟨study, (.instr, .sg), "ṭā", ["brāhmaṇena"], .vati, ["brāhmaṇavat", "brāhmaṇavad"]⟩ ∧
    compareCount? "brāhmaṇa" .masc .acc 1 (.worthy true) =
      some ⟨.worthy true, (.acc, .sg), "am", ["brāhmaṇam"], .vati, ["brāhmaṇavat", "brāhmaṇavad"]⟩ ∧
    infer .masc "brāhmaṇābhyām" "brāhmaṇavad" = [("brāhmaṇa", .instr, .du)] := by
  decide +kernel

/-- The city name is treated as neuter with a single city intended.
The alternative involving two standards is a formal candidate before
the count or the particular meaning is known. -/
theorem iva_examples :
    compareCount? "devadatta" .masc .gen 1 .iva =
      some ⟨.iva, (.gen, .sg), "ṅas", ["devadattasya"], .vati, ["devadattavat", "devadattavad"]⟩ ∧
    infer .neuter "pāṭaliputre" "pāṭaliputravat" =
      [("pāṭaliputra", .acc, .du), ("pāṭaliputra", .loc, .sg)] ∧
    inferCount .neuter 1 "pāṭaliputre" "pāṭaliputravat" = [("pāṭaliputra", .loc, .sg)] ∧
    inferCount .masc 2 "devadattayoḥ" "devadattavat" =
      [("devadatta", .gen, .du), ("devadatta", .loc, .du)] := by
  decide +kernel

/-- The rājan example fails only at the short-a parser. Its accusative
worthy-action construction is explicitly attested under 5.1.117. -/
theorem rejection_examples :
    compareCount? "putra" .masc .instr 1 (.equal (.quality "stout") (.quality "stout")) = none ∧
    compareCount? "putra" .masc .instr 1 (.equal (.possession "cows") (.possession "cows")) = none ∧
    compareCount? "putra" .masc .instr 1 (.equal (.action "study") (.action "run")) = none ∧
    compareCount? "putra" .masc .acc 1 (.worthy false) = none ∧
    compareCount? "putra" .masc .instr 1 .iva = none ∧
    compareCount? "putra" .masc .loc 0 .iva = none ∧
    propose "rājan" .acc (.worthy true) = some ("rājan", .vati) ∧
    compareCount? "rājan" .masc .acc 1 (.worthy true) = none ∧
    infer .masc "putrasya" "putravati" = [] ∧
    infer .masc "putrasya" "devadattavat" = [] ∧
    infer .masc "putrāya" "putravat" = [] := by
  decide +kernel

end Panini.Derivation.Comparison
