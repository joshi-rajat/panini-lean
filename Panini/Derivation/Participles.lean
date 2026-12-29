import Panini.Grammar.Personal
import Panini.Batch.B003
import Panini.Batch.B035
import Panini.Batch.B045
import Panini.Batch.B063
import Panini.Batch.B163
import Panini.Batch.B169
import Panini.Integration.Direct
import Panini.Integration.Nasal
import Panini.Integration.NumberCase

/-!
# Agentive present participles of pac with a neuter accusative head

One ongoing, uninterrupted event and a supplied agent analysis of unprefixed
bhvādi pac. The modifier and its head share a referent. The head's count is
the agent's count, with zero excluded. The wider agreement test also checks
address and the ordinary first-case exclusion. Only the accusative is
inflected below. Neither the object of cooking nor an exceptional nominative
construction is used to license agreement.

We take the two pada choices from Personal before any tiṅ is attached.
For the principal result, explicitSelf means that a linked word expresses
the benefit to the agent. The two participial substitutes then feed the
ordinary śap operation. The neuter declension is unaccented, before external
sandhi or optional changes at pause. No other root, tense, direct kṛt
proposal, patient participle or lexical exception is covered.

Sources for the lexical and syntactic choices and for the distinct stems
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.124.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.125.htm
* https://www.learnsanskrit.org/vyakarana/krt/shatr-and-shanac/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.82.htm
-/

namespace Panini.Derivation.Participles

open Batch Integration
open Grammar.Personal (Party Benefit)

structure Scene where
  event : B045.Event
  now : Nat
  agent : Party
  head : Nat
  benefit : Benefit
  deriving Repr

def request (x : Scene) : Grammar.Personal.Request :=
  {verb := .pac x.benefit, agent := x.agent}

def grants (x : Scene) : List B018.Pada :=
  (Grammar.Personal.agentEvidence .lat (request x)).padas

theorem grants_eq (x : Scene) :
    grants x = match x.benefit with
      | .intended who => [if who = x.agent.id then .atmane else .parasmai]
      | .explicitSelf => [.parasmai, .atmane] := by
  rcases x with ⟨e, t, a, i, b⟩
  unfold grants
  cases b <;> rw [Grammar.Personal.cooking_choices .lat _ _ (show
    (request _).verb = .pac _ from rfl)] <;> rfl

def series : B018.Pada → B045.Pada
  | .parasmai => .parasmai
  | .atmane => .atmane

def affix (d : B018.Pada) : B045.Affix := B045.participle (series d)

def tag : B045.Affix → Option B018.Affix
  | .satr => some .shatr
  | .sanac => some .shanac
  | _ => none

-- connects: Panini.Batch.B018 | Panini.Batch.B045 | recover_pada | The independent classification of each laṭ substitute recovers its licensing pada.
-- coverage: 1.4.100 | recover_pada | The āna substitute śānac belongs to the middle series while śatṛ belongs to the other series.
-- coverage: 3.2.127 | recover_pada | Both laṭ substitutes are sat at these agreement sites.
theorem recover_pada (d : B018.Pada) :
    (tag (affix d)).bind B018.padaOf = some d ∧ (affix d).sat = true := by
  cases d <;> decide

/-- Retaining laṭ does not yield a participle in this search. -/
def proposal (x : Scene) (c : B045.Nominal) (d : B018.Pada) : Option B045.Affix :=
  match B045.presentAt x.event x.now (series d) x.agent.id (.agrees x.head c) with
  | some (.replaced a) => some a
  | _ => none

def offers (x : Scene) (c : B045.Nominal) : List B045.Affix :=
  (grants x).filterMap (proposal x c)

def Licensed (x : Scene) : Prop :=
  (x.event.start ≤ x.now ∧ x.now < x.event.finish) ∧ x.agent.id = x.head

instance (x : Scene) : Decidable (Licensed x) := by unfold Licensed; infer_instance

private theorem proposal_eq (x : Scene) (c : B045.Nominal) (d : B018.Pada) :
    proposal x c d =
      if Licensed x ∧ (c.nonFirst = true ∨ c = .first true) then some (affix d)
      else none := by
  by_cases ht : x.event.start ≤ x.now ∧ x.now < x.event.finish
  · by_cases he : x.agent.id = x.head <;>
      simp [proposal, B045.presentAt, B045.ordinaryPresent, B045.Event.ongoing,
        B045.replaceLat, B045.Site.trigger, ht, he, Licensed, affix]
    by_cases hc : c.nonFirst = true ∨ c = .first true <;> simp [hc]
  · simp [proposal, B045.presentAt, B045.ordinaryPresent, B045.Event.ongoing, ht, Licensed]

-- connects: Panini.Grammar.Personal | Panini.Batch.B045 | offers_eq | Every licensed agent series gives one participle exactly inside the syntactic and temporal domain.
-- coverage: 3.2.123 | offers_eq | The ordinary present test is inclusive at the start and exclusive at completion.
-- coverage: 3.2.124 | offers_eq | Non-first agreement requires identity of the head and the agent of the ongoing cooking event.
-- coverage: 3.2.125 | offers_eq | Address restores the replacements in the first case only for the same participant.
theorem offers_eq (x : Scene) (c : B045.Nominal) :
    offers x c =
      if Licensed x ∧ (c.nonFirst = true ∨ c = .first true) then (grants x).map affix
      else [] := by
  have h : proposal x c = fun d =>
      if Licensed x ∧ (c.nonFirst = true ∨ c = .first true) then some (affix d)
      else none := funext (proposal_eq x c)
  rw [offers, h]
  split <;> simp_all [List.filterMap_eq_map']

theorem address (x : Scene) :
    offers x (.first false) = [] ∧ offers x (.first true) = offers x .accusative := by
  simp [offers_eq, B045.Nominal.nonFirst]

/-! ## From the substitute to the two different stem operations

For these two substitutes the initial ś is specified as a marker. The
theme calculation uses the verbal designation. In the śatṛ branch num
is tested at the original accusative coordinate in B163. B160 processes
the same coordinate for the neuter replacement. The replacement's script
supplies the audible ending. In the śānac branch the input to 7.2.82 is
the marker-free āna. Its resulting a-stem enters Direct.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.72.htm
-/

def verbal : B045.Affix → Option B063.Affix
  | .satr => some (.otherVerbal "śatṛ" ['ś', 'ṛ'])
  | .sanac => some (.otherVerbal "śānac" ['ś', 'c'])
  | _ => none

def stages (a : B045.Affix) : List B035.Stage :=
  match verbal a with
  | none => []
  | some v =>
    let site := if .sarvadhatuka ∈ B063.classes .ordinary v
      then B035.Following.sarva .kartari else .outside
    B035.vikarana .bhvadi "pac" none .ordinary site

-- coverage: 3.4.113 | common_stage | Both sat replacements carry the supplied ś marker and receive the ordinary sārvadhātuka designation.
-- coverage: 3.1.68 | common_stage | Each designated agentive substitute gives the single regular śap stage of pac.
-- connects: Panini.Batch.B063 | Panini.Batch.B035 | common_stage | The verbal marker designation determines the input to theme selection for both participles.
theorem common_stage (d : B018.Pada) :
    (verbal (affix d)).map (B063.classes .ordinary) = some [.sarvadhatuka] ∧
    stages (affix d) = [B035.suffixed "pac" .shap] ∧
    (stages (affix d)).map B035.Stage.join = ["paca"] := by
  cases d <;> decide

structure Result where
  participle : B045.Affix
  original : B160.Sup
  stem : String
  replacement : B160.Ending
  word : String
  deriving Repr, DecidableEq

/-- Only the three single-letter tokens in the supplied theme are needed. -/
private def themePhone : Char → Option B163.Phone
  | 'p' => some (.listed .p)
  | 'a' => some (.listed .a)
  | 'c' => some (.listed .c)
  | _ => none

def accusative : Fruit.Number → B163.Ending
  | .singular => .am | .dual => .auT | .plural => .shas

def satrStems (st : B035.Stage) (n : Fruit.Number) : List B163.Form :=
  if st.sign = .shap then
    match st.join.data.mapM themePhone with
    | none => []
    | some xs => B163.satr xs .shap false true (accusative n)
  else []

def audible? : B160.Ending → Option String
  | .luk => some ""
  | .replace "śī" => some (String.join (B003.audible B003.longShi))
  | .replace "śi" => some (String.join (B003.audible B003.shi))
  | _ => none

def satrResults (st : B035.Stage) (n : Fruit.Number) : List Result :=
  let original := Direct.initial .acc n
  (satrStems st n).flatMap fun f =>
    let stem := Nasal.spell f.body
    (B160.rewriteSup .ordinary ⟨stem.data, .common, true⟩ original).filterMap fun a =>
      (audible? a).map fun tail => ⟨.satr, original, stem, a, stem ++ tail⟩

def middleStem (st : B035.Stage) : String :=
  let pair := B169.participial st.join.data "āna".data
  String.mk (pair.1 ++ pair.2)

def sanacResults (st : B035.Stage) (n : Fruit.Number) : List Result :=
  let stem := middleStem st
  match Fruit.base? stem with
  | none => []
  | some base =>
    let h := Direct.history base .acc n
    [⟨.sanac, h.initial, stem, h.replacement, h.surface⟩]

def inflect (n : Fruit.Number) (a : B045.Affix) : List Result :=
  (stages a).flatMap fun st =>
    match a with
    | .satr => satrResults st n
    | .sanac => sanacResults st n
    | _ => []

def derive (x : Scene) : List Result :=
  match Fruit.number? x.agent.count with
  | none => []
  | some n => (offers x .accusative).flatMap (inflect n)

def words (x : Scene) : List String := (derive x).map Result.word

/-- Independent six-cell specification. The stem column shows the result of
the participial operation, before the a-stem inflectional steps in Direct. -/
def expected : B018.Pada → Fruit.Number → Result
  | .parasmai, .singular => ⟨.satr, .direct .acc .sg, "pacat", .luk, "pacat"⟩
  | .parasmai, .dual => ⟨.satr, .direct .acc .du, "pacant", .replace "śī", "pacantī"⟩
  | .parasmai, .plural => ⟨.satr, .direct .acc .pl, "pacant", .replace "śi", "pacanti"⟩
  | .atmane, .singular => ⟨.sanac, .direct .acc .sg, "pacamāna", .replace "am", "pacamānam"⟩
  | .atmane, .dual => ⟨.sanac, .direct .acc .du, "pacamāna", .replace "śī", "pacamāne"⟩
  | .atmane, .plural => ⟨.sanac, .direct .acc .pl, "pacamāna", .replace "śi", "pacamānāni"⟩

-- coverage: 7.1.81 | satr_cells | The śap stem takes obligatory num in the neuter accusative dual before śī.
-- coverage: 7.1.72 | satr_cells | The t-final neuter takes num before the plural śi.
-- coverage: 7.1.23 | satr_cells | The singular consonant stem has luk of accusative am.
-- coverage: 7.1.19 | satr_cells | The dual auṭ is replaced by long śī on the neuter śatṛ branch.
-- coverage: 7.1.20 | satr_cells | The plural śas is replaced by short śi on the neuter śatṛ branch.
-- connects: Panini.Batch.B163 | Panini.Batch.B160 | satr_cells | One accusative coordinate controls both the śatṛ nasal and the independent ending substitution.
-- connects: Panini.Batch.B160 | Panini.Batch.B003 | satr_cells | Render the long and short substituted endings by erasing their initial ś marker.
theorem satr_cells (n : Fruit.Number) :
    inflect n .satr = [expected .parasmai n] := by
  cases n <;> decide

-- coverage: 7.2.82 | sanac_cells | Before āna the selected theme supplies short a, licensing m in all three neuter accusatives.
-- coverage: 7.1.24 | sanac_cells | The resulting short-a stem has am in the singular instead of the consonant stem's luk.
-- connects: Panini.Batch.B169 | Panini.Integration.Direct | sanac_cells | The computed muk stem passes the a-stem input guard and supplies all three inflectional histories.
theorem sanac_cells (n : Fruit.Number) :
    (stages .sanac).map middleStem = ["pacamāna"] ∧
    inflect n .sanac = [expected .atmane n] := by
  cases n <;> decide

theorem inflect_eq (n : Fruit.Number) (d : B018.Pada) :
    inflect n (affix d) = [expected d n] := by
  cases d with
  | parasmai => exact satr_cells n
  | atmane => exact (sanac_cells n).2

/-! ## Exact licensing and inverse checks

The comparison with finite endings is a separate computation in the same
agent context. The request contains no pronoun associate and uses the third
person. We compare the possible series and number slots, without using a
finite suffix to build a participle.
-/

theorem derive_eq (x : Scene) :
    derive x = if Licensed x then
      match Fruit.number? x.agent.count with
      | none => []
      | some n => (grants x).map fun d => expected d n
    else [] := by
  rw [derive, offers_eq]
  cases hn : Fruit.number? x.agent.count <;> by_cases h : Licensed x <;>
    simp [h, B045.Nominal.nonFirst, List.flatMap_map, inflect_eq, ← List.map_eq_flatMap]

theorem mem_derive (x : Scene) (r : Result) :
    r ∈ derive x ↔ Licensed x ∧ ∃ n d, Fruit.number? x.agent.count = some n ∧
      d ∈ grants x ∧ expected d n = r := by
  rw [derive_eq]
  by_cases h : Licensed x
  · cases hn : Fruit.number? x.agent.count <;> simp [h, hn]
  · simp [h]

theorem distinct_cells (d e : B018.Pada) (n m : Fruit.Number) :
    (expected d n).word = (expected e m).word ↔ d = e ∧ n = m := by
  cases d <;> cases e <;> cases n <;> cases m <;> decide

-- connects: Panini.Batch.B045 | Panini.Grammar.Personal | word_iff | On arbitrary intervals the observed accusative recovers exactly a licensed series and a matching count.
theorem word_iff (x : Scene) (d : B018.Pada) (n : Fruit.Number) :
    (expected d n).word ∈ words x ↔
      Licensed x ∧ Fruit.number? x.agent.count = some n ∧ d ∈ grants x := by
  rw [words, List.mem_map]
  constructor
  · rintro ⟨r, hr, he⟩
    obtain ⟨hx, m, e, hm, hd, rfl⟩ := (mem_derive x r).mp hr
    obtain ⟨rfl, rfl⟩ := (distinct_cells e d m n).mp he
    exact ⟨hx, hm, hd⟩
  · rintro ⟨hx, hn, hd⟩
    exact ⟨_, (mem_derive x _).mpr ⟨hx, n, d, hn, hd, rfl⟩, rfl⟩

def verbalNumber : Fruit.Number → B018.Vacana
  | .singular => .eka | .dual => .dvi | .plural => .bahu

private theorem count_eq (k : Nat) (n : Fruit.Number) :
    Fruit.number? k = some n ↔ Grammar.Personal.CountFits k (verbalNumber n) := by
  cases n with
  | singular => exact (Fruit.number_iff k).1
  | dual => exact (Fruit.number_iff k).2.1
  | plural => exact (Fruit.number_iff k).2.2

-- connects: Panini.Grammar.Personal | Panini.Batch.B018 | finite_slot_iff | Recover a corresponding third-person laṭ slot from the inflected participle exactly under the additional agreement and event conditions.
-- coverage: 1.4.102 | finite_slot_iff | The number column of every comparable agentive tiṅ matches the number of the accusative participle.
theorem finite_slot_iff (x : Scene) (d : B018.Pada) (n : Fruit.Number) :
    (expected d n).word ∈ words x ↔ Licensed x ∧
      B018.selectTing d .prathama (verbalNumber n) ∈
        (Grammar.Personal.derive .lat (request x)).map Grammar.Personal.Result.index := by
  rw [word_iff, Grammar.Personal.agent_slot_iff .lat (request x) rfl, count_eq]
  simp only [grants, request, B018.agree, true_and]
  rw [and_comm (a := Grammar.Personal.CountFits _ _)]

-- connects: Panini.Integration.NumberCase | Panini.Batch.B160 | citation_agreement | For arbitrary agent counts the selected original slot predicts precisely the technical accusative citation in the generated record.
-- coverage: 4.1.2 | citation_agreement | Reconstruct the original am, auṭ or śas even when the replacement loses the original citation.
theorem citation_agreement (x : Scene) (r : Result) (hr : r ∈ derive x) :
    NumberCase.predict? .acc x.agent.count = some r.original.citation ∧
      ∃ d ∈ grants x, (tag r.participle).bind B018.padaOf = some d := by
  obtain ⟨_, n, d, hn, hd, rfl⟩ := (mem_derive x r).mp hr
  refine ⟨?_, d, hd, ?_⟩
  · rw [NumberCase.predict_eq, NumberCase.number_eq_fruit, hn]
    cases d <;> cases n <;> rfl
  · cases d <;> cases n <;> rfl

private theorem number_missing (k : Nat) : Fruit.number? k = none ↔ k = 0 := by
  rw [← (NumberCase.count_iff k).1, NumberCase.number_eq_fruit]
  simp

theorem rejected_iff (x : Scene) :
    derive x = [] ↔ ¬Licensed x ∨ x.agent.count = 0 := by
  rw [derive_eq, ← number_missing]
  by_cases h : Licensed x
  · cases hc : Fruit.number? x.agent.count <;> cases hb : x.benefit <;>
      simp [h, hc, grants_eq, hb]
  · simp [h]

-- coverage: 1.3.72 | ordinary_benefit | Without an explicit linked expression of benefit the beneficiary alone selects the active or middle participle when licensed.
-- connects: Panini.Grammar.Personal | Panini.Integration.Direct | ordinary_benefit | For each count and eligible event the ordinary lexical decision gives exactly one of the two inflected words.
theorem ordinary_benefit (x : Scene) (n : Fruit.Number) (who : Nat)
    (h : Licensed x) (hn : Fruit.number? x.agent.count = some n)
    (hb : x.benefit = .intended who) :
    words x = [(expected (if who = x.agent.id then .atmane else .parasmai) n).word] := by
  simp [words, derive_eq, h, hn, grants_eq, hb]

-- coverage: 1.3.77 | two_iff | For a positive count, two distinct participles require an ongoing event, the same head and a linked word expressing principal benefit to the cook.
theorem two_iff (x : Scene) :
    (words x).length = 2 ↔
      Licensed x ∧ x.agent.count ≠ 0 ∧ x.benefit = .explicitSelf := by
  rw [words, List.length_map, derive_eq, ne_eq, ← number_missing]
  by_cases h : Licensed x
  · cases hc : Fruit.number? x.agent.count <;> cases hb : x.benefit <;>
      simp [h, hc, grants_eq, hb]
  · simp [h]

theorem no_duplicates (x : Scene) : (words x).Nodup := by
  have ne (n : Fruit.Number) : (expected .parasmai n).word ≠ (expected .atmane n).word :=
    fun h => by cases (distinct_cells _ _ _ _ |>.mp h).1
  rw [words, derive_eq]
  by_cases h : Licensed x
  · cases hc : Fruit.number? x.agent.count <;> cases hb : x.benefit <;>
      simp [h, hc, grants_eq, hb, ne]
  · simp [h]

private def dual : Scene := ⟨⟨2, 8⟩, 2, ⟨7, 2⟩, 7, .explicitSelf⟩

example : words dual = ["pacantī", "pacamāne"] ∧
    words { dual with benefit := .intended 7 } = ["pacamāne"] ∧
    words { dual with benefit := .intended 9 } = ["pacantī"] ∧
    words { dual with agent := ⟨7, 5⟩ } = ["pacanti", "pacamānāni"] := by decide

example : words { dual with now := 8 } = [] ∧ words { dual with head := 9 } = [] ∧
    words { dual with agent := ⟨7, 0⟩ } = [] ∧
    offers dual (.first false) = [] ∧ offers dual (.first true) = [.satr, .sanac] := by decide

end Panini.Derivation.Participles
