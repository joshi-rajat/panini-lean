import Panini.Batch.B109
import Panini.Batch.B110
import Panini.Batch.B170

/-!
# Analysing adverbs of source, place and time

The shared vocabulary is B110's idam, tad, kim, yad, with dvi testing
the exclusion in 5.3.2. We compare a plain ablative and the two readings
of the locative. The temporal parameter says whether the extra licence
for a time outside today is available. It is not a full interpretation
of deixis. Outputs omit the inflected paraphrase and the distinct
honorific construction of 5.3.14. Strings are unaccented IAST at pause.

Sources and readings
* Kāśikā and Nyāsa on 5.3.1–21, including the separate analysis of
  adhunā and the overlap of prescriptions for rhil
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.17.htm
  https://ashtadhyayi.com/kashika/20
  https://www.ashtadhyayi.com/nyaas/20
  https://avg-sanskrit.org/sutras/5-3-21.html
* As in B109 we admit both kva and kutra. The narrower view is discussed
  at https://vishvasa.github.io/sanskrit/koshaH/articles/nIleshaH/kutra/ .
  The Vedic extensions follow B109 and B110. Compare
  https://sanskritvidya.com/panini/5/3/20 .
* Kāśikā on 7.2.102–105
  https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
  https://ashtadhyayi.github.io/sutra-details/?sutra=7.2.105

The inverse results concern this finite domain only. They make no claim
that these words are unambiguous in an arbitrary Sanskrit text.
-/

namespace Panini.Derivation.Adverbs

open Batch

abbrev Pronoun := B110.Pronoun
abbrev Register := B110.Register
abbrev Day := B110.DayRelation
abbrev SourceCase := B110.SourceCase
abbrev Affix := B109.Affix

inductive Meaning where
  | source | place | time
  deriving DecidableEq, Repr

def Meaning.input : Meaning → SourceCase
  | .source => .abl
  | .place | .time => .loc

def base : Pronoun → B109.Base
  | .idam => .idam | .tad => .tad | .kim => .kim | .yad => .yad | .dvi => .dvi

def register : Register → B109.Register
  | .ordinary => .ordinary | .vedic => .vedic

def toAffix : B110.TimeSuffix → Affix
  | .daa => .da | .rhil => .rhil | .daaniim => .danim

/-- B109 includes dhunā. Retain that route and add only new endings
from the three series represented in B110. -/
def temporal (p : Pronoun) (r : Register) (d : Day) : List Affix :=
  let earlier := B109.choose (base p) .time
  let extended := (B110.temporal r .loc d p).map toAffix
  earlier ++ extended.filter (fun a => !(earlier.contains a))

def endings (p : Pronoun) (m : Meaning) (r : Register) (d : Day) : List Affix :=
  match m with
  | .source => B109.choose (base p) .ablative
  | .place => B109.choose (base p) (.place (register r))
  | .time => temporal p r d

-- coverage: 5.3.17 | temporal_union | Dhunā on idam survives the addition of all three shared temporal suffix series.
-- coverage: 5.3.18 | temporal_union | Dānīm on idam is retained alongside the earlier rhil and dhunā alternatives.
-- coverage: 5.3.19 | temporal_union | The tad series retains both dā and dānīm without duplicating an earlier licence.
-- connects: Panini.Batch.B109 | Panini.Batch.B110 | temporal_union | After excluding only dhunā, the merged list is the later three-series projection in its exact order.
theorem temporal_union (p : Pronoun) (r : Register) (d : Day) :
    (temporal p r d).Nodup ∧
    (temporal p r d).filter (· != .dhuna) = (B110.temporal r .loc d p).map toAffix ∧
    (.dhuna ∈ temporal p r d ↔ p = .idam) ∧
    (.danim ∈ temporal p r d ↔ p = .idam ∨ p = .tad) ∧
    (p = .tad → .da ∈ temporal p r d) := by
  cases p <;> cases r <;> cases d <;> decide

-- coverage: 5.3.20 | temporal_licenses | Vedic idam adds dā and Vedic tad admits rhil even without the non-today condition.
-- coverage: 5.3.21 | temporal_licenses | The non-today extension takes account of both earlier licences and excludes dvi.
theorem temporal_licenses (p : Pronoun) (r : Register) (d : Day) :
    (.da ∈ temporal p r d ↔
      p = .kim ∨ p = .yad ∨ p = .tad ∨ (p = .idam ∧ r = .vedic)) ∧
    (.rhil ∈ temporal p r d ↔
      p ≠ .dvi ∧ (p = .idam ∨ (p = .tad ∧ r = .vedic) ∨ d = .outsideToday)) := by
  cases p <;> cases r <;> cases d <;> decide

/-! ## Stem changes at the selected ending

B170 explicitly represents five adverbial contexts for kim. For rhil
we retain B109's general ka rule. Idam uses the special whole-stem
operations in B109. On the B170 branches only plain Latin segments
occur in the stem, so SLP1 and IAST spell those segments identically.
-/

def kimContext : Affix → Option B170.KimEnding
  | .tasil => some .tasil
  | .tral => some .tral
  | .ha => some .ha
  | .atSuffix => some .atLoc
  | .da => some .da
  | _ => none

def stems (p : Pronoun) (a : Affix) : List String :=
  match p with
  | .tad => [String.mk (B170.tyadBase (.dental .tad) .principal a.vibhakti)]
  | .yad => [String.mk (B170.tyadBase (.dental .yad) .principal a.vibhakti)]
  | .kim =>
    match kimContext a with
    | some k => [String.mk (B170.interrogative k)]
    | none => B109.stems .kim a
  | .idam | .dvi => B109.stems (base p) a

-- coverage: 7.2.102 | stem_agreement | The vibhakti-conditioned dental substitutions for tad and yad agree with the chapter-five renderer.
-- connects: Panini.Batch.B170 | Panini.Batch.B109 | stem_agreement | Cross-check the dental stems and all five explicit kim contexts against the earlier substitution function.
theorem stem_agreement (p : Pronoun) (a : Affix) :
    stems p a = B109.stems (base p) a := by
  cases p <;> cases a <;> decide

-- coverage: 7.2.103 | kim_stems | The ordinary ka shows up before temporal dā and rhil.
-- coverage: 7.2.104 | kim_stems | The t and h environments of tasil, tral and ha alone yield ku.
-- coverage: 7.2.105 | kim_stems | Only the special at suffix triggers kva in the shared affix sample.
theorem kim_stems (a : Affix) :
    (stems .kim a = ["ku"] ↔ a = .tasil ∨ a = .tral ∨ a = .ha) ∧
    (stems .kim a = ["kva"] ↔ a = .atSuffix) ∧
    ((a = .da ∨ a = .rhil) → stems .kim a = ["ka"]) := by
  cases a <;> decide

/-! ## Derivations with an explicit source case -/

structure Entry where
  pronoun : Pronoun
  meaning : Meaning
  affix : Affix
  stem : String
  deriving DecidableEq, Repr

def Entry.word (x : Entry) : String := B109.joinForm x.affix x.stem

def entries (p : Pronoun) (m : Meaning) (r : Register) (d : Day) : List Entry :=
  (endings p m r d).flatMap fun a =>
    (stems p a).map fun s => ⟨p, m, a, s⟩

def derive (p : Pronoun) (c : SourceCase) (m : Meaning) (r : Register) (d : Day) :
    List Entry :=
  if c = m.input then entries p m r d else []

def forms (p : Pronoun) (c : SourceCase) (m : Meaning) (r : Register) (d : Day) :
    List String :=
  (derive p c m r d).map Entry.word

theorem realization_iff (p : Pronoun) (c : SourceCase) (m : Meaning) (r : Register)
    (d : Day) (w : String) :
    w ∈ forms p c m r d ↔ c = m.input ∧
      ∃ a ∈ endings p m r d, ∃ s ∈ B109.stems (base p) a, B109.joinForm a s = w := by
  by_cases h : c = m.input <;> simp [forms, derive, h, entries, stem_agreement, Entry.word]
  constructor
  · rintro ⟨_, ⟨a, ha, s, hs, rfl⟩, hw⟩
    exact ⟨a, ha, s, hs, hw⟩
  · rintro ⟨a, ha, s, hs, hw⟩
    exact ⟨⟨p, m, a, s⟩, ⟨a, ha, s, hs, rfl⟩, hw⟩

-- coverage: 5.3.2 | eligibility | With the right source case all four pronouns yield forms while dvi yields none, for every day and register.
theorem eligibility (p : Pronoun) (c : SourceCase) (m : Meaning) (r : Register)
    (d : Day) :
    forms p c m r d ≠ [] ↔ c = m.input ∧ p ≠ .dvi := by
  by_cases h : c = m.input
  · simp [forms, derive, h]
    cases p <;> cases m <;> cases r <;> cases d <;> decide
  · simp [forms, derive, h]

-- coverage: 5.3.1 | live_endings | Every licensed suffix across the three readings supplies a vibhakti context for the stem operations.
theorem live_endings (p : Pronoun) (m : Meaning) (r : Register) (d : Day) :
    ∀ a ∈ endings p m r d, a.vibhakti = true := by
  cases p <;> cases m <;> cases r <;> cases d <;> decide

-- coverage: 5.3.7 | spatial_agreement | The source reading applied to a plain ablative recovers the earlier tasil forms.
-- coverage: 5.3.10 | spatial_agreement | Both registers of locative place recover the earlier tral series with its special cases.
theorem spatial_agreement (p : Pronoun) (r : Register) (d : Day) :
    forms p .abl .source r d = B109.forms (base p) .ablative ∧
    forms p .loc .place r d = B109.forms (base p) (.place (register r)) := by
  cases p <;> cases r <;> cases d <;> decide

-- connects: Panini.Batch.B110 | Panini.Batch.B170 | temporal_agreement | The stem operations followed by joining recover the three-series independent word list, including rejection by source case.
theorem temporal_agreement (p : Pronoun) (c : SourceCase) (r : Register) (d : Day) :
    ((derive p c .time r d).filter (fun x => x.affix != .dhuna)).map Entry.word =
      B110.timeWords r c d p := by
  cases c <;> cases p <;> cases r <;> cases d <;> decide

/-! ## Inverting the derivation

The richest setting contains all the candidates. It does not constrain
the time reference of a word like adhunā. A day parameter merely enables
the extra licence of 5.3.21. A recovered entry identifies its morphology
without fixing a unique register or day.
-/

def maximal (p : Pronoun) (m : Meaning) : List Entry := entries p m .vedic .outsideToday

def allowed (r : Register) (d : Day) (x : Entry) : Bool :=
  match x.pronoun, x.meaning, x.affix with
  | .kim, .place, .ha | .idam, .time, .da => r == .vedic
  | .tad, .time, .rhil => r == .vedic || d == .outsideToday
  | .kim, .time, .rhil | .yad, .time, .rhil => d == .outsideToday
  | _, _, _ => true

theorem restriction (p : Pronoun) (m : Meaning) (r : Register) (d : Day) :
    entries p m r d = (maximal p m).filter (allowed r d) := by
  cases p <;> cases m <;> cases r <;> cases d <;> decide

def catalog : List Entry :=
  [B110.Pronoun.idam, .tad, .kim, .yad, .dvi].flatMap fun p =>
    [Meaning.source, .place, .time].flatMap (maximal p)

def analyze (w : String) : Option Entry := catalog.find? fun x => x.word == w

theorem distinct_words : catalog.length = 21 ∧ (catalog.map Entry.word).Nodup := by
  decide

theorem maximal_fields {p : Pronoun} {m : Meaning} {x : Entry} (h : x ∈ maximal p m) :
    x.pronoun = p ∧ x.meaning = m := by
  unfold maximal entries at h
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
  exact ⟨rfl, rfl⟩

theorem maximal_recovers (p : Pronoun) (m : Meaning) :
    ∀ x ∈ maximal p m, analyze x.word = some x := by
  cases p <;> cases m <;> decide

theorem analyze_iff (w : String) (x : Entry) :
    analyze w = some x ↔ x ∈ maximal x.pronoun x.meaning ∧ x.word = w := by
  constructor
  · intro h
    unfold analyze at h
    have hx := List.mem_of_find?_eq_some h
    have hw := List.find?_some h
    unfold catalog at hx
    obtain ⟨p, _, hy⟩ := List.mem_flatMap.mp hx
    obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp hy
    obtain ⟨hp, he⟩ := maximal_fields hm
    exact ⟨by rw [hp, he]; exact hm, by simpa using hw⟩
  · rintro ⟨hm, rfl⟩
    exact maximal_recovers _ _ _ hm

/-- Exact test for a proposed derivation. Unknown strings, a case mismatch,
and the wrong register or day fail independently. -/
theorem inverse_iff (w : String) (p : Pronoun) (c : SourceCase) (m : Meaning)
    (r : Register) (d : Day) :
    w ∈ forms p c m r d ↔ ∃ x, analyze w = some x ∧ x.pronoun = p ∧ x.meaning = m ∧
      c = m.input ∧ allowed r d x = true := by
  by_cases hc : c = m.input
  · rw [forms, derive, if_pos hc, restriction, List.mem_map]
    constructor
    · rintro ⟨x, hx, hw⟩
      obtain ⟨hm, ha⟩ := List.mem_filter.mp hx
      obtain ⟨hp, he⟩ := maximal_fields hm
      exact ⟨x, hw ▸ maximal_recovers p m x hm, hp, he, hc, ha⟩
    · rintro ⟨x, hx, hp, he, _, ha⟩
      obtain ⟨hm, hw⟩ := (analyze_iff w x).mp hx
      rw [hp, he] at hm
      exact ⟨x, List.mem_filter.mpr ⟨hm, ha⟩, hw⟩
  · simp [forms, derive, hc]

/-- Within this vocabulary even across different register/day choices a
shared word identifies its pronoun, paraphrase case and semantic branch. -/
theorem unique_source {w : String} {p q : Pronoun} {c b : SourceCase} {m n : Meaning}
    {r t : Register} {d e : Day}
    (h : w ∈ forms p c m r d) (k : w ∈ forms q b n t e) :
    p = q ∧ c = b ∧ m = n := by
  obtain ⟨x, hx, rfl, rfl, rfl, _⟩ := (inverse_iff ..).mp h
  obtain ⟨y, hy, rfl, rfl, rfl, _⟩ := (inverse_iff ..).mp k
  have hxy := Option.some.inj (hx.symm.trans hy)
  rw [hxy]
  exact ⟨rfl, rfl, rfl⟩

/-! ## Diagnostic contrasts -/

-- coverage: 5.3.11 | idam_contrast | Iha alone represents idam as a place. The temporal branch preserves an independent series.
-- coverage: 5.3.3 | idam_contrast | The short i of itaḥ, iha and idānīm contrasts with the exceptional a of adhunā.
-- coverage: 5.3.4 | idam_contrast | The r-initial rhil gives etarhi in both registers. The th-initial branch is outside this vocabulary.
-- coverage: 5.3.16 | idam_contrast | Etarhi remains an option with temporal idam even on the ordinary today setting, where ha is absent.
theorem idam_contrast (r : Register) (d : Day) :
    forms .idam .abl .source r d = ["itaḥ"] ∧
    forms .idam .loc .place r d = ["iha"] ∧
    forms .idam .loc .time r d =
      ["etarhi", "adhunā", "idānīm"] ++ (if r = .vedic then ["idā"] else []) ∧
    analyze "idhunā" = none ∧ analyze "irhi" = none := by
  cases r <;> cases d <;> decide

-- coverage: 5.3.12 | kim_contrast | Both kva and kutra are preserved on the chosen reading of the place locative of kim.
-- coverage: 5.3.13 | kim_contrast | The extra kuha is specifically Vedic, in contrast with the day-conditioned karhi.
-- coverage: 5.3.15 | kim_contrast | Temporal dā gives kadā in both registers in the kim branch.
theorem kim_contrast (r : Register) (d : Day) :
    forms .kim .abl .source r d = ["kutaḥ"] ∧
    forms .kim .loc .place r d =
      ["kva", "kutra"] ++ (if r = .vedic then ["kuha"] else []) ∧
    forms .kim .loc .time r d =
      ["kadā"] ++ (if d = .outsideToday then ["karhi"] else []) ∧
    analyze "kudā" = none ∧ analyze "katra" = none := by
  cases r <;> cases d <;> decide

/-- Tarhi alone identifies neither Vedic usage nor a non-today licence.
The report of a single analysis survives even when both conditions hold. -/
theorem tarhi_contrast (r : Register) (d : Day) :
    ("tarhi" ∈ forms .tad .loc .time r d ↔ r = .vedic ∨ d = .outsideToday) ∧
    ("yarhi" ∈ forms .yad .loc .time r d ↔ d = .outsideToday) ∧
    analyze "tarhi" = some ⟨.tad, .time, .rhil, "ta"⟩ ∧
    forms .tad .loc .time .vedic .outsideToday = ["tadā", "tadānīm", "tarhi"] := by
  cases r <;> cases d <;> decide

end Panini.Derivation.Adverbs
