import Panini.Batch.B007
import Panini.Batch.B075
import Panini.Batch.B076
import Panini.Grammar.Paradigm

/-!
# From a supported geographical fact to a nominative place name

Each reading fixes a lexical base, the intended one of the four relations
and a site. The caller supplies the supporting case, a list of independently
available facts and the two geographical and naming conditions of B075.
We request a derivative throughout. We distinguish the two genitive senses
even when both refer to the same base. The underlying ordinary suffix is
retained through the well exception, lexical alternatives and lup.

This is the **derivational** account of lup. The alternative of storing
place names directly (B007 on 1.2.53–55) is outside this search. We use
the masculine singular of janapada, kūpa or grāma as appropriate, and the
neuter singular convention of the six śarkarā examples. Overt audumbara
and vaidiśa here follow B076's janapada counterexamples to *elision*.
We take the naming condition to allow the overt derivative in those
examples. The śirīṣa special affixes are applied to a masculine village
like the śirīṣāḥ example. The corresponding overt forms are predictions.
Accent and external sandhi are omitted. Words are given at pause.

Kāśikā readings and grammatical evidence
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.71.htm
* https://sanskritvidya.com/panini/4/2/73 (the longer well name)
* https://sanskritvidya.com/panini/4/2/74 (contrast in accent)
* https://sanskritvidya.com/panini/4/2/80 (three classes for śirīṣa)
* https://sanskritvidya.com/panini/4/2/81 (districts and two contrasts)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.82.htm
* https://sanskritvidya.com/panini/4/2/83 (six nominatives)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.51.htm
* https://sanskritvidya.com/hi/panini/6/1/68 (feminine āp)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.109.htm
-/

namespace Panini.Derivation.PlaceName

open Batch Grammar

inductive Maker where
  | datta | gupta | dirghavaratra
  deriving DecidableEq, Repr

inductive Reading where
  | pancala | kuru | matsya | anga | vanga | magadha
  | udumbara | vidisa | sirisa | sarkara
  | well (maker : Maker) (north : Bool)
  deriving DecidableEq, Repr

def Reading.slp : Reading → String
  | .pancala => "paYcAla" | .kuru => "kuru" | .matsya => "matsya"
  | .anga => "aNga" | .vanga => "vaNga" | .magadha => "magaDa"
  | .udumbara => "udumbara" | .vidisa => "vidiSA"
  | .sirisa => "SirIza" | .sarkara => "SarkarA"
  | .well .datta _ => "datta" | .well .gupta _ => "gupta"
  | .well .dirghavaratra _ => "dIrGavaratra"

def Reading.base (r : Reading) := B075.Base.plain r.slp.toList

/-- Expand only the nonidentity SLP1 symbols occurring in the lexicon. -/
def Reading.stem (r : Reading) : String :=
  String.join (r.slp.toList.map fun c => match c with
    | 'Y' => "ñ" | 'N' => "ṅ" | 'A' => "ā" | 'I' => "ī" | 'G' => "gh"
    | 'D' => "dh" | 'S' => "ś" | 'z' => "ṣ" | _ => String.singleton c)

def Reading.site : Reading → B076.Site
  | .well _ north => .well (if north then .north else .south)
  | .sirisa | .sarkara => .other
  | _ => .janapada

def Reading.relation : Reading → B076.Relation
  | .well .. => .madeBy
  | .udumbara | .sarkara => .contains
  | .vidisa | .sirisa => .near
  | _ => .homeOf

def Reading.fact (r : Reading) : B075.Fact :=
  match r with
  | .well .. => .madeBy r.base
  | .udumbara | .sarkara => .present r.base
  | .vidisa | .sirisa => .near r.base
  | _ => .homeOf r.base

structure Context where
  land : Bool
  naming : Bool
  source : B076.SupportingCase
  facts : List B075.Fact

def caseOf : B076.SupportingCase → B075.Vibhakti
  | .nominative => .nom | .instrumental => .instr | .genitive => .gen
  | _ => .other

abbrev Licensed (q : Context) (r : Reading) : Prop :=
  q.land = true ∧ q.naming = true ∧ q.source = B076.support r.relation ∧ r.fact ∈ q.facts

/-- Only the selected fact can license the intended sense. Other genitives
in the database cannot supply the missing relation. -/
def ordinary (q : Context) (r : Reading) : Option B075.Affix :=
  if r.fact ∈ q.facts then
    B075.place q.land q.naming (caseOf q.source) r.base [r.fact]
  else none

-- coverage: 4.2.67 | ordinary_eq | Presence requires a nominative source, the selected fact, a place and naming intent.
-- coverage: 4.2.68 | ordinary_eq | Each well requires evidence for its own maker in the instrumental.
-- coverage: 4.2.69 | ordinary_eq | Each resident group requires its own genitive residence relation.
-- coverage: 4.2.70 | ordinary_eq | Proximity uses the same case as residence, with a distinct selected fact.
-- connects: Panini.Batch.B075 | Panini.Batch.B076 | ordinary_eq | The selected fact and B075 case gate agree exactly with B076 support for all readings and databases.
theorem ordinary_eq (q : Context) (r : Reading) :
    ordinary q r = if Licensed q r then some (B075.placeAffix r.base) else none := by
  have he : B075.evidence r.base [r.fact] (caseOf q.source) = true ↔
      q.source = B076.support r.relation := by
    cases hc : q.source <;> cases r <;>
      simp [B075.evidence, caseOf, Reading.fact, Reading.relation, B076.support]
  by_cases h : r.fact ∈ q.facts <;>
    simp [ordinary, B075.place, B075.license, h, Licensed, he]

/-- Start with aṇ or añ from B075. For wells use the SLP1 vowel count,
including the last vowel. For the two overlapping classes retain the
special plans as well as the appropriate ordinary outcomes. -/
def refinePlans (r : Reading) (a : B075.Affix) : List B076.Plan :=
  if a ≠ .aY ∧ a ≠ .aR then [] else
  let affix : B076.Affix := if a = .aY then .aNj else .aN
  match r with
  | .well _ north =>
    [.add (if 3 ≤ B075.vowelCount r.slp.toList ∨ north then .aNj else affix)]
  | .udumbara | .vidisa => [.add affix]
  | .sirisa => .lup affix :: B076.extra r.stem
  | .sarkara => .lup affix :: .add affix :: B076.extra r.stem
  | _ => [.lup affix]

-- coverage: 4.2.71 | refine_eq | Kuru receives añ before janapada lup. Other district bases here retain ordinary aṇ.
-- coverage: 4.2.73 | refine_eq | The three-vowel threshold applied to the SLP1 maker agrees with the IAST site computation.
-- coverage: 4.2.74 | refine_eq | The north-bank override reaches even the two short maker names.
-- connects: Panini.Batch.B075 | Panini.Batch.B076 | refine_eq | Refining the earlier suffix agrees with the entire independent list of plans including each underlying elided suffix.
theorem refine_eq (r : Reading) :
    refinePlans r (B075.placeAffix r.base) = B076.plans r.stem r.site := by
  cases r with
  | well m north => cases m <;> cases north <;> rfl
  | _ => rfl

/-! ## Number and gender, then nominative morphology -/

def Reading.sourceFeatures : Reading → B007.Features
  | .sarkara | .vidisa => ⟨.feminine, .singular⟩
  | .well .. => ⟨.masculine, .singular⟩
  | _ => ⟨.masculine, .plural⟩

def Reading.target : Reading → B007.Features
  | .sarkara => ⟨.neuter, .singular⟩
  | _ => ⟨.masculine, .singular⟩

def loss : B076.Plan → B007.Loss
  | .lup _ => .taddhitaLup
  | _ => .none

def features (r : Reading) (p : B076.Plan) : B007.Features :=
  B007.agree (loss p) r.sourceFeatures r.target

def count : B007.Number → B063.Count
  | .singular => .sg | .dual => .du | .plural => .pl

/-- For u + jas use o before as, then av in internal contact. The only
phonemes passed to the SLP1 renderer here are a, v and s. -/
def uPlural (body : String) : List String :=
  (B176.decline (.short body .u .masc) .jas).flatMap fun f =>
    if f.last = "o" ∧ f.aug = "" ∧ f.ending = "as" then
      (B126.junction true ⟨.internal, .nominal, some 1⟩ [] (.p .o) (.p .a) [.p .s]).flatMap
        fun xs => (Paradigm.pause (String.mk (xs.map fun x => B175.code x.radical))).map
          (f.base ++ ·)
    else []

-- coverage: 7.3.109 | uPlural_eq | Jas produces o on the masculine short u used here.
-- coverage: 6.1.78 | uPlural_eq | Internal o plus as gives avas before final s treatment.
-- connects: Panini.Batch.B176 | Panini.Batch.B126 | uPlural_eq | Feed guṇa of short u in the jas slot to internal vowel contact, then realize the pause ending.
theorem uPlural_eq (body : String) : uPlural body = [body ++ "avaḥ"] := rfl

/-- Ordinary short-a endings are extended to these names. The only
feminine ā in this output lexicon is analysed as āp. The remaining
u-stem branch is the regular masculine plural of kuru. -/
def nominative (stem : String) (f : B007.Features) : List String :=
  let body := B076.strip stem
  match stem.toList.getLast?, f.gender, f.number with
  | some 'a', .masculine, n => Paradigm.forms body .masc .nom (count n)
  | some 'a', .neuter, n => Paradigm.forms body .neuter .nom (count n)
  | some 'u', .masculine, .plural => uPlural body
  | some 'ā', .feminine, .singular =>
    if B126.endingResidue .aa .aap .su [.p .s] = [] then [stem] else []
  | _, _, _ => []

structure Branch where
  initial : B075.Affix
  plan : B076.Plan
  stem : String
  agreement : B007.Features
  words : List String
  deriving DecidableEq

def finish (r : Reading) (a : B075.Affix) (p : B076.Plan) : Branch :=
  let s := B076.realize r.stem r.site p
  let f := features r p
  ⟨a, p, s, f, nominative s f⟩

def derive (q : Context) (r : Reading) : List Branch :=
  match ordinary q r with
  | none => []
  | some a => (refinePlans r a).map (finish r a)

def forms (q : Context) (r : Reading) : List String :=
  (derive q r).flatMap Branch.words

def result (r : Reading) := finish r (B075.placeAffix r.base)

-- connects: Panini.Batch.B075 | Panini.Batch.B076 | derive_eq | The facts, case and two naming guards gate all later alternatives together, in the original order.
theorem derive_eq (q : Context) (r : Reading) :
    derive q r = if Licensed q r then (B076.plans r.stem r.site).map (result r) else [] := by
  rw [derive, ordinary_eq]
  by_cases h : Licensed q r
  · rw [if_pos h, if_pos h]
    simp only [refine_eq, result]
  · rw [if_neg h, if_neg h]

theorem mem_derive (q : Context) (r : Reading) (b : Branch) :
    b ∈ derive q r ↔ Licensed q r ∧ ∃ p ∈ B076.plans r.stem r.site, result r p = b := by
  rw [derive_eq]
  by_cases h : Licensed q r <;> simp [h]

-- connects: Panini.Batch.B075 | Panini.Batch.B076 | stems_eq | Erasing the derivation and inflection retains exactly the supported B076 stem list.
theorem stems_eq (q : Context) (r : Reading) :
    (derive q r).map Branch.stem =
      if q.land ∧ q.naming ∧ r.fact ∈ q.facts then
        B076.derive r.stem r.site r.relation q.source else [] := by
  have ht : B076.toponym r.relation = true := by cases r <;> rfl
  rw [derive_eq]
  by_cases hc : q.source = B076.support r.relation
  · simp [Licensed, hc, B076.derive, ht, B076.forms, result, finish, List.map_map,
      Function.comp_def, apply_ite (List.map Branch.stem)]
  · simp [Licensed, hc, B076.wrongCase]

-- coverage: 1.2.51 | agreement_iff | On branches whose base and referent differ, exactly lup transfers both features.
-- connects: Panini.Batch.B007 | Panini.Batch.B076 | agreement_iff | Recover actual elision from the agreement of a generated branch when source and target features differ.
theorem agreement_iff {q : Context} {r : Reading} {b : Branch} (hb : b ∈ derive q r)
    (hd : r.sourceFeatures ≠ r.target) :
    b.agreement = r.sourceFeatures ↔ ∃ a, b.plan = .lup a := by
  obtain ⟨_, p, _, rfl⟩ := (mem_derive q r b).mp hb
  change features r p = r.sourceFeatures ↔ ∃ a, p = .lup a
  rw [features, B007.transferExactlyLup _ _ _ hd]
  cases p <;> simp [loss]

/-! ## Independent reference spellings and an inverse

The following table is used only for verification. The generator takes
neither an inflected form nor a plan from it. In particular, two entries
sharing a spelling need to survive the inverse. -/

def expected : Reading → List (B076.Plan × String)
  | .pancala => [(.lup .aN, "pañcālāḥ")]
  | .kuru => [(.lup .aNj, "kuravaḥ")]
  | .matsya => [(.lup .aN, "matsyāḥ")]
  | .anga => [(.lup .aN, "aṅgāḥ")]
  | .vanga => [(.lup .aN, "vaṅgāḥ")]
  | .magadha => [(.lup .aN, "magadhāḥ")]
  | .udumbara => [(.add .aN, "audumbaraḥ")]
  | .vidisa => [(.add .aN, "vaidiśaḥ")]
  | .well m north =>
    let a := if north ∨ m = .dirghavaratra then B076.Affix.aNj else .aN
    let word := match m with
      | .datta => "dāttaḥ" | .gupta => "gauptaḥ" | .dirghavaratra => "dairghavaratraḥ"
    [(.add a, word)]
  | .sirisa =>
    [(.lup .aN, "śirīṣāḥ"), (.add .vuNj, "śairīṣakaḥ"),
     (.add .Thac, "śirīṣikaḥ"), (.add .kak, "śairīṣakaḥ")]
  | .sarkara =>
    [(.lup .aN, "śarkarā"), (.add .aN, "śārkaram"),
     (.add .Thac, "śarkarikam"), (.add .kak, "śārkarakam"),
     (.add .Thak, "śārkarikam"), (.add .cha, "śarkarīyam")]

def observe (b : Branch) : List (B076.Plan × String) :=
  b.words.map (b.plan, ·)

-- coverage: 4.2.81 | reference | Six resident names yield plural words under lup, while two overt district derivatives stay singular.
-- coverage: 4.2.82 | reference | The ordinary śirīṣa suffix is elided and gives plural agreement alongside three overt singular alternatives.
-- coverage: 4.2.83 | reference | Only ordinary aṇ alternates with lup in the six śarkarā forms.
-- coverage: 4.2.84 | reference | The two additional śarkarā affixes surface as distinct neuter nominative forms.
-- coverage: 6.1.68 | reference | On the feminine singular śarkarā branch the apṛkta s of su disappears after āp.
-- connects: Panini.Batch.B076 | Panini.Batch.B007 | reference | The actual suffix plan determines whether to transfer features before adding the ending.
-- connects: Panini.Batch.B007 | Panini.Grammar.Paradigm | reference | Compute the nominatives with the agreement-selected gender and number on all short-a branches.
theorem reference (r : Reading) :
    ((B076.plans r.stem r.site).map (result r)).flatMap observe = expected r := by
  cases r with
  | well m north => cases m <;> cases north <;> rfl
  | _ => rfl

/-- No failed inflection can be masked by two spellings from another
branch, even for the reading with homophonous plans. -/
theorem one_word {q : Context} {r : Reading} {b : Branch} (h : b ∈ derive q r) :
    b.words.length = 1 := by
  obtain ⟨_, p, hp, rfl⟩ := (mem_derive q r b).mp h
  have all : ∀ a ∈ B076.plans r.stem r.site, (result r a).words.length = 1 := by
    cases r with
    | well m north => cases m <;> cases north <;> decide
    | _ => decide
  exact all p hp

theorem observed_eq (q : Context) (r : Reading) :
    (derive q r).flatMap observe = if Licensed q r then expected r else [] := by
  rw [derive_eq]
  by_cases h : Licensed q r
  · rw [if_pos h, if_pos h, reference]
  · rw [if_neg h, if_neg h]
    rfl

theorem forms_eq (q : Context) (r : Reading) :
    forms q r = if Licensed q r then (expected r).map Prod.snd else [] := by
  have h := congrArg (List.map Prod.snd) (observed_eq q r)
  simpa [List.map_flatMap, Function.comp_def, observe, List.map_map, forms,
    apply_ite (List.map Prod.snd)] using h

theorem rejected_iff (q : Context) (r : Reading) :
    forms q r = [] ↔ ¬ Licensed q r := by
  have h : expected r ≠ [] := by cases r <;> simp [expected]
  rw [forms_eq]
  by_cases hl : Licensed q r <;> simp [hl, h]

def analyze (q : Context) (r : Reading) (word : String) : List B076.Plan :=
  ((derive q r).filter (fun b => decide (word ∈ b.words))).map Branch.plan

theorem analyze_iff (q : Context) (r : Reading) (word : String) (p : B076.Plan) :
    p ∈ analyze q r word ↔ Licensed q r ∧ (p, word) ∈ expected r := by
  have h : p ∈ analyze q r word ↔ (p, word) ∈ (derive q r).flatMap observe := by
    simp [analyze, observe, and_assoc, and_comm, and_left_comm]
  rw [h, observed_eq]
  by_cases hl : Licensed q r <;> simp [hl]

private theorem collisions (r : Reading) :
    ∀ a ∈ expected r, ∀ b ∈ expected r, a.2 = b.2 → a.1 ≠ b.1 →
      r = .sirisa ∧ a.2 = "śairīṣakaḥ" := by
  cases r with
  | well m north => cases m <;> cases north <;> decide
  | _ => decide

/-- Invert the actual generator with meaning and site fixed. Even with
the source known, the two differently marked affixes can coincide. -/
-- coverage: 4.2.80 | ambiguity_iff | Precisely the vuñ and kak alternatives for śirīṣa produce the same unaccented word within a reading.
-- connects: Panini.Batch.B075 | Panini.Batch.B076 | ambiguity_iff | Recover the only ambiguous word of a fixed reading, conditional on its full fact and case licence.
theorem ambiguity_iff (q : Context) (r : Reading) (word : String) :
    (∃ a ∈ analyze q r word, ∃ b ∈ analyze q r word, a ≠ b) ↔
      Licensed q r ∧ r = .sirisa ∧ word = "śairīṣakaḥ" := by
  constructor
  · rintro ⟨a, ha, b, hb, hne⟩
    obtain ⟨hl, hx⟩ := (analyze_iff q r word a).mp ha
    exact ⟨hl, collisions r (a, word) hx (b, word)
      ((analyze_iff q r word b).mp hb).2 rfl hne⟩
  · rintro ⟨hl, rfl, rfl⟩
    refine ⟨.add .vuNj, (analyze_iff ..).mpr ⟨hl, by decide⟩,
      .add .kak, (analyze_iff ..).mpr ⟨hl, by decide⟩, by decide⟩

theorem sirisa_inverse (q : Context) (h : Licensed q .sirisa) :
    analyze q .sirisa "śairīṣakaḥ" = [.add .vuNj, .add .kak] := by
  rw [analyze, derive_eq, if_pos h]
  rfl

/-- Compare the two banks while holding the maker, all facts and
supporting case fixed. The longer name already takes añ on either bank. -/
theorem banks (q : Context) (m : Maker) :
    forms q (.well m true) = forms q (.well m false) ∧
    (derive q (.well m true) ≠ derive q (.well m false) ↔
      Licensed q (.well m true) ∧ m ≠ .dirghavaratra) := by
  rw [forms_eq, forms_eq, derive_eq, derive_eq]
  have he : Licensed q (.well m false) ↔ Licensed q (.well m true) := by cases m <;> rfl
  by_cases h : Licensed q (.well m true)
  · simp only [if_pos h, if_pos (he.mpr h), and_iff_right h]
    cases m <;> decide
  · simp [h, he]

/-- A proximity assertion cannot serve as evidence for a residence
reading even though B075 would accept either fact in the genitive. -/
theorem genitive_control :
    let r := Reading.pancala
    let q : Context := ⟨true, true, .genitive, [.near r.base]⟩
    B075.place true true .gen r.base q.facts = some .aR ∧
    forms q r = [] ∧
    forms {q with facts := r.fact :: q.facts} r = ["pañcālāḥ"] := by
  exact ⟨rfl, rfl, rfl⟩

theorem naming_controls :
    let r := Reading.kuru
    let q : Context := ⟨true, true, .genitive, [r.fact]⟩
    analyze q r "kuravaḥ" = [.lup .aNj] ∧
    forms {q with naming := false} r = [] ∧
    forms {q with land := false} r = [] ∧
    forms {q with source := .nominative} r = [] ∧
    analyze q r "kauravaḥ" = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Panini.Derivation.PlaceName
