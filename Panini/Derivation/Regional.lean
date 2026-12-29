import Panini.Batch.B076
import Panini.Batch.B077
import Panini.Batch.B078
import Panini.Batch.B079
import Panini.Batch.B080
import Panini.Batch.B081
import Panini.Batch.B082

/-!
# Regional derivatives in two locative readings

Kaccha, Sindhu, Varṇu and Sālva are the sample in B079. The Kāśikā's
Kacchādi list at 4.2.133 also includes Raṅku, Kuru and dvīpa. Here those
three have independent competing rules. The two controls are apakara,
paired with Sindhu for birth, and Mathurā, a town with ordinary aṇ.

The basis of comparison is the Kāśikāvṛtti on
* [4.2.92, 100, 125, 130 and 133–136](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/)
* [4.3.10, 25, 32–33 and 53](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/)
* [Kuru and its human restriction](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.130.htm)
* [Sindhu displaces even human vuñ](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.32.htm)
* [The ordered pair of additional options](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.33.htm).

Assume the analysis and semantic compatibility of the paraphrase, a decision
to form a śaiṣika derivative, and no other special rules. Each site has the
indicated place reading, Kuru is the lexically plural janapada, and dvīpa
has an explicit coastal feature. Only the ordinary locative birth and
presence readings are queried. A negative result reports no analysis here.
Accent, inflection, feminine formation, and general parsing are excluded.
-/

namespace Panini.Derivation.Regional

open Panini.Batch

abbrev Reading := B076.Relation
abbrev Case := B076.SupportingCase
abbrev Target := B079.Referent

inductive Site where
  | kaccha | sindhu | varnu | salva | ranku | kuru | dvipa (coastal : Bool)
  | apakara | mathura
  deriving DecidableEq, Repr

def Site.slp : Site → String
  | .kaccha => "kacCa"
  | .sindhu => "sinDu"
  | .varnu => "varRu"
  | .salva => "sAlva"
  | .ranku => "raNku"
  | .kuru => "kuru"
  | .dvipa _ => "dvIpa"
  | .apakara => "apakara"
  | .mathura => "maTurA"

def Site.iast : Site → String
  | .kaccha => "kaccha"
  | .sindhu => "sindhu"
  | .varnu => "varṇu"
  | .salva => "sālva"
  | .ranku => "raṅku"
  | .kuru => "kuru"
  | .dvipa _ => "dvīpa"
  | .apakara => "apakara"
  | .mathura => "mathurā"

/-- The grammatical suffix is retained even when the spelling loses its identity. -/
inductive Suffix where
  | aN | aY | vuY | sphak | yaY | kan
  deriving DecidableEq, Repr

/-- Unaccented SLP1 stems on the licensed inputs. Only Sindhu and apakara
receive kan here. Both keep the stem vowel intact before -ka. -/
def spell (s : Site) : Suffix → String
  | .aN => B077.attach s.slp .aN
  | .aY => B077.attach s.slp .aY
  | .vuY => B077.attach s.slp .vuY
  | .sphak => B077.attach s.slp .sphak
  | .yaY => B077.attach s.slp .yaY
  | .kan => s.slp ++ "ka"

/-- In the Kacchādi domain, laughter and speech are properties of
a person in the intended interpretation of 4.2.134. -/
def linked (t : Target) : Bool := t.human || t.inPerson

theorem linked_iff (t : Target) :
    linked t = true ↔ t = .person ∨ t = .infantry ∨ t = .laughter ∨ t = .speech := by
  cases t <;> decide

private def countrySuffix : B079.Affix → Option Suffix
  | .aN => some .aN
  | .vuY => some .vuY
  | _ => none

private def districtSuffix : B078.Affix → Option Suffix
  | .aN => some .aN
  | .vuY => some .vuY
  | _ => none

private def rankuSuffix : B077.Affix → Option Suffix
  | .aN => some .aN
  | .vuY => some .vuY
  | .sphak => some .sphak
  | _ => none

private def planSuffix : B080.Plan → Option Suffix
  | ⟨.aN, .keep⟩ => some .aN
  | ⟨.vuJ, .keep⟩ => some .vuY
  | ⟨.yaJ, .keep⟩ => some .yaY
  | _ => none

private def birthSuffix : B081.Plan → Option Suffix
  | ⟨_, .kan, false⟩ => some .kan
  | ⟨_, .«aṇ», false⟩ => some .aN
  | ⟨_, .«añ», false⟩ => some .aY
  | _ => none

/-- Raṅku uses B077's cow, person and blanket as representatives of animal,
human-related and remaining readings. Cow is the only nonhuman animal in
the shared vocabulary. B080's human flag likewise signals application of
4.2.134. The Sālva restrictions are local to that country. -/
def regional (s : Site) (t : Target) : List Suffix :=
  match s with
  | .ranku =>
    let r := if t = .cow then B077.Referent.cow
             else if linked t then .person else .blanket
    (B077.lexical s.slp r .elsewhere).filterMap rankuSuffix
  | .kuru =>
    let all := B078.country s.slp.toList .otherPlace .country .lexicalPlural
    let permitted := if linked t then all.filter (· == .vuY) else all
    permitted.filterMap districtSuffix
  | .dvipa coast =>
    (B080.plans s.iast (.island coast (linked t))).filterMap planSuffix
  | .apakara => (B078.basic s.slp.toList .otherPlace).filterMap districtSuffix
  | .mathura =>
    (B082.select (.nominal s.iast false) .loc (.present .other)).filterMap
      (fun a => if a = .«aṇ» then some .aN else none)
  | _ => (B079.fromCountry s.slp true t).toList.filterMap countrySuffix

/-- B081 supplies birth exceptions. B080 independently derives Mathurā.
The two lists have disjoint supports on the inventory, proved below. -/
def forBirth (s : Site) : List Suffix :=
  (B081.derive .locative (.born false) s.iast).filterMap birthSuffix ++
  (B080.plans s.iast (.born .locative false)).filterMap planSuffix

/-- A specific birth list replaces the entire regional list. In particular
Sindhu loses ordinary human vuñ when 4.3.32–33 supply kan and aṇ. -/
def choose (s : Site) (t : Target) (birth : Bool) : List Suffix :=
  if birth && !(forBirth s).isEmpty then forBirth s else regional s t

def derive (s : Site) (t : Target) (r : Reading) (c : Case) : List Suffix :=
  if c = .locative ∧ c = B076.support r ∧ ¬B076.earlier r ∧ ¬B076.toponym r then
    choose s t (decide (r = .bornIn))
  else []

def forms (s : Site) (t : Target) (r : Reading) (c : Case) : List String :=
  (derive s t r c).map (spell s)


/-! ## Intermediate decisions and the exact priority order -/

-- coverage: 4.2.125 | kuru_filter | Lexically plural country vuñ is the input to the Kuru options.
-- coverage: 4.2.130 | kuru_filter | Kuru keeps both suffixes only outside the human and human-related restriction.
-- connects: Panini.Batch.B078 | Panini.Batch.B079 | kuru_filter | Kuru alternation filtered by the shared human and human-related feature.
theorem kuru_filter (t : Target) :
    B078.district "kuru".toList .otherPlace .country .lexicalPlural = [.vuY] ∧
    B078.country "kuru".toList .otherPlace .country .lexicalPlural = [.vuY, .aN] ∧
    regional .kuru t = (if linked t then [.vuY] else [.vuY, .aN]) := by
  obtain ⟨hd, hc⟩ := B078.optionalCountries "kuru".toList .otherPlace
    (by decide) (.inl rfl)
  refine ⟨hd, hc, ?_⟩
  simp only [regional, Site.slp, hc]
  cases linked t <;> rfl

-- coverage: 4.2.100 | ranku_animal | Only the cow among the shared targets allows ṣphak alongside aṇ, excluding inanimate objects.
-- connects: Panini.Batch.B077 | Panini.Batch.B079 | ranku_animal | Distinguish Raṅku's animal alternatives from the human and remaining Kacchādi readings.
theorem ranku_animal (t : Target) :
    regional .ranku t =
      (if t = .cow then [.aN, .sphak] else if linked t then [.vuY] else [.aN]) ∧
    (.sphak ∈ regional .ranku t ↔ t = .cow) := by
  cases t <;> decide

-- coverage: 4.3.10 | island_override | Proximity to the sea displaces both ordinary Kacchādi suffixes on dvīpa.
-- connects: Panini.Batch.B079 | Panini.Batch.B080 | island_override | Human-related readings feed the inland choice only.
theorem island_override (t : Target) (coastal : Bool) :
    regional (.dvipa coastal) t =
      if coastal then [.yaY] else if linked t then [.vuY] else [.aN] := by
  simp only [regional, Site.iast]
  cases coastal <;> cases linked t <;> rfl

/-- A direct expression for the singleton default, prior to the genuinely
branching Raṅku and Kuru cases and the coastal dvīpa exception. -/
def favorsVu (s : Site) (t : Target) : Bool :=
  match s with
  | .apakara | .mathura => false
  | .salva => match t with
    | .infantry => false
    | .cow | .gruel => true
    | _ => linked t
  | _ => linked t

-- coverage: 4.2.133 | regional_eq | The inherited Kacchādi aṇ default with the stated alternatives and exceptions on seven members.
-- coverage: 4.2.134 | regional_eq | Human or human-related vuñ under the Kuru, Raṅku, dvīpa and Sālva constraints.
-- coverage: 4.2.135 | regional_eq | Sālva excludes infantry from its otherwise human vuñ branch.
-- coverage: 4.2.136 | regional_eq | Sālva shifts cow and gruel to vuñ, separately from the human condition.
-- connects: Panini.Batch.B077 | Panini.Batch.B078 | regional_eq | A cow can give two suffixes at either Raṅku or Kuru, but the extra choice differs.
-- connects: Panini.Batch.B078 | Panini.Batch.B080 | regional_eq | Compare Kuru and dvīpa on the same personal and nonpersonal readings.
theorem regional_eq (s : Site) (t : Target) :
    regional s t =
      if s = .dvipa true then [.yaY]
      else if s = .ranku ∧ t = .cow then [.aN, .sphak]
      else if s = .kuru ∧ linked t = false then [.vuY, .aN]
      else if favorsVu s t then [.vuY] else [.aN] := by
  cases s with
  | ranku => rw [(ranku_animal t).1]; simp [favorsVu]
  | kuru => rw [(kuru_filter t).2.2]; cases hl : linked t <;> simp [favorsVu, hl]
  | dvipa c => rw [island_override]; cases c <;> simp [favorsVu]
  | apakara | mathura => rfl
  | _ => cases t <;> decide

-- coverage: 4.3.32 | birth_split | Of the ten sites, only Sindhu and apakara receive kan in this birth fragment.
-- coverage: 4.3.33 | birth_split | The second birth option after kan is aṇ for Sindhu and añ for apakara.
-- connects: Panini.Batch.B080 | Panini.Batch.B081 | birth_split | The ordinary Mathurā birth analysis and the two birth exceptions are disjoint.
theorem birth_split (s : Site) :
    (B081.derive .locative (.born false) s.iast =
      if s = .sindhu then [B081.attach s.iast .kan, B081.attach s.iast .«aṇ»]
      else if s = .apakara then [B081.attach s.iast .kan, B081.attach s.iast .«añ»]
      else []) ∧
    (B080.plans s.iast (.born .locative false) =
      if s = .mathura then [B080.plain .aN] else []) := by
  cases s <;> exact ⟨rfl, rfl⟩

theorem forBirth_eq (s : Site) :
    forBirth s =
      if s = .sindhu then [.kan, .aN]
      else if s = .apakara then [.kan, .aY]
      else if s = .mathura then [.aN] else [] := by
  rw [forBirth, (birth_split s).1, (birth_split s).2]
  cases s <;> rfl

-- coverage: 4.3.25 | birth_or_regional | The ordinary locative birth affix is inherited except at Sindhu and apakara among the ten sites.
-- connects: Panini.Batch.B079 | Panini.Batch.B081 | birth_or_regional | Sindhu birth replaces regional vuñ even for a person and retains an aṇ alternative.
-- connects: Panini.Batch.B080 | Panini.Batch.B082 | birth_or_regional | Mathurā receives the same aṇ from independent birth and presence branches.
theorem birth_or_regional (s : Site) (t : Target) (b : Bool) :
    choose s t b =
      if b = true ∧ s = .sindhu then [.kan, .aN]
      else if b = true ∧ s = .apakara then [.kan, .aY]
      else regional s t := by
  rw [choose, forBirth_eq]
  cases b <;> cases s <;> rfl



/-! ## What the derivation licenses -/

theorem derive_eq (s : Site) (t : Target) (r : Reading) (c : Case) :
    derive s t r c =
      if c = .locative ∧ (r = .bornIn ∨ r = .presentIn)
      then choose s t (decide (r = .bornIn)) else [] := by
  cases r <;> cases c <;> rfl

theorem choice_nonempty (s : Site) (t : Target) (b : Bool) :
    choose s t b ≠ [] := by
  rw [birth_or_regional, regional_eq]
  repeat' split
  all_goals simp

-- coverage: 4.2.92 | domain | Two locative residual readings succeed, earlier, place-naming and other readings fall outside this fragment.
-- coverage: 4.3.53 | domain | Presence in any of the ten analysed sites licenses regional derivation exactly with locative support.
-- connects: Panini.Batch.B076 | Panini.Batch.B082 | domain | The residual heading and supporting case gate the presence branch including Mathurā.
theorem domain (s : Site) (t : Target) (r : Reading) (c : Case) :
    forms s t r c ≠ [] ↔ c = .locative ∧ (r = .bornIn ∨ r = .presentIn) := by
  rw [forms, derive_eq]
  split <;> simp_all [choice_nonempty]

/-- A two-way choice always yields distinct spellings here even though identical stems
can have different analyses across readings. -/
theorem distinct_stems (s : Site) (t : Target) (b : Bool) :
    ((choose s t b).map (spell s)).Nodup := by
  rw [birth_or_regional, regional_eq]
  split
  · rename_i h
    rw [h.2]
    decide
  split
  · rename_i h
    rw [h.2]
    decide
  split
  · simp
  split
  · rename_i h
    rw [h.1]
    decide
  split
  · rename_i h
    rw [h.1]
    decide
  split <;> simp

/-- Exactly four ways to get two different stems. No third stem is
available on any input, including overlaps with the human restriction. -/
theorem length_choice (s : Site) (t : Target) (b : Bool) :
    (choose s t b).length =
      if (b = true ∧ (s = .sindhu ∨ s = .apakara)) ∨
          (s = .ranku ∧ t = .cow) ∨ (s = .kuru ∧ linked t = false)
      then 2 else 1 := by
  rw [birth_or_regional, regional_eq]
  cases s <;> cases b <;> simp [favorsVu] <;> repeat' split
  all_goals simp_all

theorem alternatives (s : Site) (t : Target) (r : Reading) (c : Case) :
    (forms s t r c).Nodup ∧
    (forms s t r c).length =
      if c = .locative ∧ (r = .bornIn ∨ r = .presentIn) then
        if (r = .bornIn ∧ (s = .sindhu ∨ s = .apakara)) ∨
            (s = .ranku ∧ t = .cow) ∨ (s = .kuru ∧ linked t = false)
        then 2 else 1
      else 0 := by
  rw [forms, derive_eq]
  split
  · exact ⟨distinct_stems _ _ _, by simp only [List.length_map, length_choice,
      decide_eq_true_eq]⟩
  · exact ⟨by simp, rfl⟩

/-- Human-related vuñ can be lost to a coastal reading or to a birth
exception. Kuru also permits it for nonhuman derivatives. -/
theorem vun_iff (s : Site) (t : Target) (b : Bool) :
    .vuY ∈ choose s t b ↔
      s = .kuru ∨
        (favorsVu s t = true ∧ s ≠ .dvipa true ∧ ¬(b = true ∧ s = .sindhu)) := by
  rw [birth_or_regional, regional_eq]
  cases s <;> cases b <;> simp [favorsVu] <;> repeat' split
  all_goals simp_all [linked, B079.Referent.human, B079.Referent.inPerson]

/-- A change in reading affects the complete set of suffixes precisely
on the ordered pair of 4.3.32–33. -/
theorem reading_matters (s : Site) (t : Target) :
    derive s t .bornIn .locative ≠ derive s t .presentIn .locative ↔
    s = .sindhu ∨ s = .apakara := by
  change choose s t true ≠ choose s t false ↔ _
  rw [birth_or_regional, birth_or_regional]
  cases s <;> simp
  all_goals rw [regional_eq]; simp [favorsVu]
  all_goals split <;> simp



/-! ## Inverse queries by unaccented stem -/

/-- For one site, target and supporting case, recover every compatible
reading together with its grammatical suffix. -/
def analyse (s : Site) (t : Target) (c : Case) (w : String) : List (Reading × Suffix) :=
  ([.bornIn, .presentIn] : List Reading).flatMap fun r =>
    ((derive s t r c).filter (fun a => spell s a == w)).map (fun a => (r, a))

theorem analyse_iff (s : Site) (t : Target) (c : Case) (w : String)
    (r : Reading) (a : Suffix) :
    (r, a) ∈ analyse s t c w ↔ a ∈ derive s t r c ∧ spell s a = w := by
  simp only [analyse, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq,
    beq_iff_eq]
  constructor
  · rintro ⟨_, _, _, h, rfl, rfl⟩
    exact h
  · rintro ⟨ha, hw⟩
    have h : forms s t r c ≠ [] := by
      intro he
      have hm : spell s a ∈ forms s t r c := List.mem_map_of_mem ha
      rw [he] at hm
      contradiction
    refine ⟨r, ?_, a, ⟨ha, hw⟩, rfl, rfl⟩
    simpa using ((domain s t r c).mp h).2

private theorem injective_on_list {α β : Type} {f : α → β} {xs : List α}
    (h : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs)
    (eq : f a = f b) : a = b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha <;>
      rcases List.mem_cons.mp hb with hb | hb
    · exact hb.symm
    · exact (h.1 (List.mem_map.mpr ⟨b, hb, eq.symm⟩)).elim
    · subst b
      exact (h.1 (List.mem_map.mpr ⟨a, ha, eq⟩)).elim
    · exact ih h.2 ha hb

theorem unique_within_reading {s : Site} {t : Target} {c : Case}
    {w : String} {r : Reading} {a b : Suffix}
    (ha : (r, a) ∈ analyse s t c w) (hb : (r, b) ∈ analyse s t c w) :
    a = b := by
  rw [analyse_iff] at ha hb
  exact injective_on_list (alternatives s t r c).1 ha.1 hb.1 (ha.2.trans hb.2.symm)

/-- A spelling shared across readings can hide a change of affix. The
following equivalence only concerns actually licensed pairs. -/
theorem collision_iff {s : Site} {t : Target} {a b : Suffix}
    (ha : a ∈ derive s t .bornIn .locative)
    (hb : b ∈ derive s t .presentIn .locative) :
    spell s a = spell s b ↔ a = b ∨ (s = .apakara ∧ a = .aY ∧ b = .aN) := by
  constructor
  · intro eq
    by_cases h : s = .sindhu ∨ s = .apakara
    · rcases h with rfl | rfl
      · change a ∈ ([.kan, .aN] : List Suffix) at ha
        change b ∈ regional .sindhu t at hb
        rw [regional_eq] at hb
        simp [favorsVu] at hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        cases hl : linked t <;> simp [hl] at hb <;> subst b <;> rcases ha with rfl | rfl
        all_goals first | exact Or.inl rfl | exact (absurd eq (by decide))
      · change a ∈ ([.kan, .aY] : List Suffix) at ha
        change b ∈ ([.aN] : List Suffix) at hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        subst b
        rcases ha with rfl | rfl
        · exact (absurd eq (by decide))
        · exact Or.inr ⟨rfl, rfl, rfl⟩
    · have same := Decidable.byContradiction (fun ne => h ((reading_matters s t).mp ne))
      rw [same] at ha
      exact Or.inl (injective_on_list (alternatives s t .presentIn .locative).1 ha hb eq)
  · rintro (rfl | ⟨rfl, rfl, rfl⟩) <;> rfl

theorem different_affixes_iff (s : Site) (t : Target) (w : String) :
    (∃ a b, (.bornIn, a) ∈ analyse s t .locative w ∧
      (.presentIn, b) ∈ analyse s t .locative w ∧ a ≠ b) ↔
    s = .apakara ∧ w = "Apakara" := by
  constructor
  · rintro ⟨a, b, ha, hb, ne⟩
    rw [analyse_iff] at ha hb
    obtain ⟨rfl, rfl, rfl⟩ :=
      ((collision_iff ha.1 hb.1).mp (ha.2.trans hb.2.symm)).resolve_left ne
    exact ⟨rfl, ha.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨.aY, .aN, ?_, ?_, by decide⟩ <;> rw [analyse_iff]
    · exact ⟨List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), rfl⟩
    · exact ⟨List.mem_singleton.mpr rfl, rfl⟩



/-- In terms of spelling, birth retains every presence stem except
at Sindhu in the human-related branch. This includes the case where
the two analyses of āpakara involve different affixes. -/
theorem inherited_iff (s : Site) (t : Target) :
    (∀ w ∈ forms s t .presentIn .locative, w ∈ forms s t .bornIn .locative) ↔
    ¬(s = .sindhu ∧ linked t = true) := by
  by_cases h : s = .sindhu ∨ s = .apakara
  · rcases h with rfl | rfl
    · change (∀ w ∈ (regional .sindhu t).map (spell .sindhu),
        w ∈ ["sinDuka", "sEnDava"]) ↔ _
      rw [regional_eq]
      cases hl : linked t <;> simp [favorsVu, hl] <;> decide
    · change (∀ w ∈ ["Apakara"], w ∈ ["apakaraka", "Apakara"]) ↔ _
      simp
  · have same := Decidable.byContradiction (fun ne => h ((reading_matters s t).mp ne))
    simp [forms, same, show s ≠ .sindhu from fun e => h (.inl e)]

/-! ## Stem and analysis checks -/

-- connects: Panini.Batch.B077 | Panini.Batch.B080 | island_forms | Compute all three island stems with the shared SLP1 operation and the independent IAST renderer.
theorem island_forms (t : Target) (coastal : Bool) :
    forms (.dvipa coastal) t .presentIn .locative =
        (if coastal then ["dvEpya"] else if linked t then ["dvEpaka"] else ["dvEpa"]) ∧
    B080.forms "dvīpa" (.island coastal (linked t)) =
        (if coastal then ["dvaipya"] else if linked t then ["dvaipaka"] else ["dvaipa"]) := by
  change ((regional (.dvipa coastal) t).map (spell (.dvipa coastal)) = _) ∧ _
  rw [island_override]
  cases coastal <;> cases linked t <;> exact ⟨rfl, rfl⟩

-- connects: Panini.Batch.B080 | Panini.Batch.B082 | town_control | Mathurā agrees across the birth and presence modules and the common SLP1 spelling pass.
theorem town_control (t : Target) :
    B080.forms "mathurā" (.born .locative false) = ["māthura"] ∧
    B082.select (.nominal "mathurā" false) .loc (.present .other) = [.«aṇ»] ∧
    forms .mathura t .bornIn .locative = ["mATura"] ∧
    forms .mathura t .presentIn .locative = ["mATura"] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem country_controls :
    forms .ranku .cow .bornIn .locative = ["rANkava", "rANkavAyaRa"] ∧
    forms .kuru .cow .bornIn .locative = ["kOravaka", "kOrava"] ∧
    forms .kuru .laughter .bornIn .locative = ["kOravaka"] ∧
    forms .salva .cow .presentIn .locative = ["sAlvaka"] ∧
    forms .salva .infantry .presentIn .locative = ["sAlva"] ∧
    forms .kaccha .infantry .presentIn .locative = ["kAcCaka"] ∧
    forms .varnu .cow .presentIn .locative = ["vArRava"] ∧
    forms .sindhu .person .bornIn .locative = ["sinDuka", "sEnDava"] ∧
    forms .sindhu .person .presentIn .locative = ["sEnDavaka"] ∧
    forms .sindhu .person .bornIn .genitive = [] ∧
    forms .kuru .cow .collection .genitive = [] := by
  repeat' apply And.intro
  all_goals rfl

theorem inverse_controls :
    analyse .apakara .person .locative "Apakara" =
      [(.bornIn, .aY), (.presentIn, .aN)] ∧
    analyse .sindhu .person .locative "sEnDavaka" = [(.presentIn, .vuY)] ∧
    analyse .sindhu .cow .locative "sEnDava" = [(.bornIn, .aN), (.presentIn, .aN)] ∧
    analyse .sindhu .cow .genitive "sEnDava" = [] ∧
    analyse (.dvipa true) .person .locative "dvEpaka" = [] ∧
    analyse .kuru .person .locative "kOrava" = [] := by
  repeat' apply And.intro
  all_goals rfl


end Panini.Derivation.Regional
