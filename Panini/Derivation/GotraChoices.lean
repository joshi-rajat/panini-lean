import Panini.Batch.B008
import Panini.Batch.B069
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B171

/-!
# Apatya alternatives, 4.1.117–128

The input presupposes descent and a decision to derive a masculine stem.
The lineage label describes the descendant. It is relevant only to four
ancestors in this inventory. There is no test of generation, no yuvan
extension, and no inflection or accent. The two readings of the second
item in 117 are alternative analyses of the source text. Both are kept.
Only the non-kṣudrā reading of kulaṭā and feminine base caṭakā are used.
Dākṣi is an already derived control, outside the scope of the output.
We do not exhaust the gaṇas or the vārttikas. In particular the kalyāṇī
group here consists of kalyāṇī and two compounds in bhaga.

Kāśikāvṛtti on the following rules, also Nyāsa on 117 and Bālamanoramā
on 126. We use the reading bhrauveya in the entry on 125.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.117.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.118.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.119.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.120.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.121.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.122.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.123.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.124.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.125.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.126.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.127.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.128.htm
-/

namespace Panini.Derivation.GotraChoices

open Batch
open B069 (Lineage Ancestor Plan plain)

inductive Source where
  | vikarna | shunga | shungaa | chagala | kushitaka
  | pila | manduka | suparna | datta | yamuna | atri | nidhi | marici | dakshi
  | shubhra | bhru | kalyani | subhaga | durbhaga | kulata | cataka
  deriving DecidableEq, Repr

def Source.base : Source → String
  | .vikarna => B069.spelling .vikarna
  | .shunga => B069.spelling .shunga
  | .shungaa => "śuṅgā"
  | .chagala => B069.spelling .chagala
  | .kushitaka => B069.spelling .kushitaka
  | .pila => "pīlā"
  | .manduka => "maṇḍūka"
  | .suparna => "suparṇā"
  | .datta => "dattā"
  | .yamuna => "yamunā"
  | .atri => "atri"
  | .nidhi => "nidhi"
  | .marici => "marīci"
  | .dakshi => B069.render "dakṣa" (plain .iNj)
  | .shubhra => "śubhra"
  | .bhru => "bhrū"
  | .kalyani => "kalyāṇī"
  | .subhaga => "subhagā"
  | .durbhaga => "durbhagā"
  | .kulata => "kulaṭā"
  | .cataka => "caṭakā"

/-- The text reading changes the spelling, leaving the second position fixed. -/
def Source.family? : Source → Option Ancestor
  | .vikarna => some .vikarna
  | .shunga | .shungaa => some .shunga
  | .chagala => some .chagala
  | .kushitaka => some .kushitaka
  | _ => none

def aligned : List (Ancestor × Lineage) :=
  (B008.assign [Ancestor.vikarna, .shunga, .chagala]
    [Lineage.vatsa, .bharadvaja, .atri]).getD []

/-- A distinct rule supplies ḍhak for two sources under a single condition. -/
def special (a : Ancestor) (l : Lineage) : Option Plan :=
  if (a, l) ∈ aligned then some (plain .aN)
  else if l = .kashyapa ∧ a ∈ [Ancestor.vikarna, .kushitaka] then some (plain .dhak)
  else none

/-- The feminine compounds inherit ḍhak and change the base before it.
The substitution is compulsory for these two entries. -/
def ordinary (x : Source) : List Plan :=
  match x with
  | .pila | .datta | .shungaa => B069.femininePlans x.base .woman true
  | .yamuna => B069.femininePlans x.base .river true
  | .suparna | .cataka => B069.femininePlans x.base .other false
  | .kalyani | .kulata => B069.femininePlans x.base .woman false
  | .subhaga | .durbhaga =>
    (B069.feminineDefault x.base .woman false true).map (fun p => {p with edit := .inang})
  | _ => B069.namePlans x.base (x == .dakshi)

def proposals (x : Source) (l : Lineage) : List Plan :=
  match x.family?.bind (special · l) with
  | some p => [p]
  | none => ordinary x

-- coverage: 1.3.10 | alignment | Equal-length ordered assignment selects exactly the aṇ pairs of the five-ancestor selector.
-- coverage: 4.1.117 | alignment | Ordered aṇ and the two Kaśyapa cases give precisely the special part of the earlier lineage model.
-- coverage: 4.1.124 | alignment | The Kaśyapa condition is tested independently of membership in the two source names.
-- connects: Panini.Batch.B008 | Panini.Batch.B069 | alignment | Compare assignment plus the Kaśyapa exception with the aṇ and ḍhak tests for all earlier ancestors.
theorem alignment (a : Ancestor) (l : Lineage) (g : Bool) :
    ((a, l) ∈ aligned ↔ B069.byLineage a l g = .aN) ∧
    (special a l = some (plain .dhak) ↔ B069.byLineage a l g = .dhak) := by
  rw [B069.orderedLineages, B069.kashyapaLineage]
  cases a <;> cases l <;> decide

/-- One constructor per affix and accompanying base operation. -/
inductive Route where
  | an | inj | dhak | withVuk | withIn | airak
  deriving DecidableEq, Repr

def Route.plan : Route → Plan
  | .an => plain .aN
  | .inj => plain .iNj
  | .dhak => plain .dhak
  | .withVuk => ⟨.dhak, .vuk⟩
  | .withIn => ⟨.dhak, .inang⟩
  | .airak => plain .airak

def route? : Plan → Option Route
  | ⟨.aN, .ordinary⟩ => some .an
  | ⟨.iNj, .ordinary⟩ => some .inj
  | ⟨.dhak, .ordinary⟩ => some .dhak
  | ⟨.dhak, .vuk⟩ => some .withVuk
  | ⟨.dhak, .inang⟩ => some .withIn
  | ⟨.airak, .ordinary⟩ => some .airak
  | _ => none

def routes (x : Source) (l : Lineage) : List Route :=
  (proposals x l).filterMap route?

/-- A specification by source and lineage, independent of phonological spelling. -/
def licensed (l : Lineage) : Source → List Route
  | .vikarna => if l = .vatsa then [.an] else if l = .kashyapa then [.dhak] else [.inj]
  | .shunga => if l = .bharadvaja then [.an] else [.inj]
  | .shungaa => if l = .bharadvaja then [.an] else [.dhak]
  | .chagala => if l = .atri then [.an] else [.inj]
  | .kushitaka => if l = .kashyapa then [.dhak] else [.inj]
  | .pila => [.an, .dhak]
  | .manduka => [.dhak, .an, .inj]
  | .yamuna | .marici => [.an]
  | .suparna | .datta | .atri | .nidhi | .shubhra => [.dhak]
  | .bhru => [.withVuk]
  | .kalyani | .subhaga | .durbhaga => [.withIn]
  | .kulata => [.withIn, .dhak]
  | .cataka => [.airak]
  | .dakshi => []

-- coverage: 4.1.120 | routes_exact | Unnamed suparṇā and the two compound feminine-affix bases inherit ḍhak, with inaṅ on the latter.
-- coverage: 4.1.121 | routes_exact | Dattā has only ḍhak, Yamunā only aṇ and Pīlā both, preserving the two-vowel restriction and exception.
-- coverage: 4.1.122 | routes_exact | Atri and nidhi receive ḍhak, marīci receives aṇ and iñ-derived Dākṣi is outside this fragment.
-- coverage: 4.1.123 | routes_exact | Śubhra takes ḍhak while ordinary short-a lineage controls outside the marked pairings keep iñ.
theorem routes_exact (x : Source) (l : Lineage) :
    routes x l = licensed l x ∧ (routes x l).map Route.plan = proposals x l := by
  cases x <;> first | rfl | exact ⟨rfl, rfl⟩ | (cases l <;> decide)

/-!
## The suffix as taught

Work in SLP1 between the lexical and output stages. The inventory needs
only a few IAST digraphs on input. In particular ch stands for one sound.
Ḍh undergoes 7.1.2 before marker recognition, following the timing in
the Kāśikā. The exception is visible in its discussion of 1.3.7.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.9.htm
-/

private def encode : List Char → List Char
  | [] => []
  | 'b' :: 'h' :: t => 'B' :: encode t
  | 'c' :: 'h' :: t => 'C' :: encode t
  | 'd' :: 'h' :: t => 'D' :: encode t
  | c :: t =>
    let s := match c with
      | 'ā' => 'A' | 'ī' => 'I' | 'ū' => 'U' | 'ṇ' => 'R' | 'ṅ' => 'N'
      | 'ṭ' => 'w' | 'ḍ' => 'q' | 'ś' => 'S' | 'ṣ' => 'z' | x => x
    s :: encode t

def iast (cs : List Char) : String := String.join (cs.map fun
  | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'E' => "ai" | 'O' => "au"
  | 'R' => "ṇ" | 'N' => "ṅ" | 'w' => "ṭ" | 'q' => "ḍ" | 'S' => "ś"
  | 'z' => "ṣ" | 'B' => "bh" | 'C' => "ch" | 'D' => "dh"
  | x => String.singleton x)

theorem source_roundtrip (x : Source) : iast (encode x.base.toList) = x.base := by
  cases x <;> decide

def Route.raw : Route → String
  | .an => "aR"
  | .inj => "iY"
  | .airak => "Erak"
  | .dhak | .withVuk | .withIn => "Qak"

private def phone? : Char → Option B008.Phone
  | 'a' => some (B008.oral .a)
  | 'i' => some (B008.oral .i)
  | 'e' => some (B008.oral .e)
  | 'E' => some (B008.oral .ai)
  | 'y' => some (.c .y)
  | 'r' => some (.c .r)
  | 'Q' => some (.c (.stop .retroflex .voicedAsp))
  | 'R' => some (.c (.stop .retroflex .nasal))
  | 'Y' => some (.c (.stop .palatal .nasal))
  | 'k' => some (.c (.stop .velar .voiceless))
  | _ => none

/-- No opening pairs occur in affixes. Retain source letters with their
classification so both elided and overt sounds remain available. -/
def readAffix (cs : List Char) : List Char × List Char :=
  let ps := B008.analyse (.affix true false) (cs.filterMap phone?)
  let parts := cs.zip ps
  ((parts.filter (fun s => !s.2.lost.isEmpty)).map Prod.fst,
   (parts.filter (fun s => !s.2.overt.isEmpty)).map Prod.fst)

def Route.scan (r : Route) := readAffix (B159.expandInitial r.raw.toList)

def Route.marker (r : Route) : B170.Marker :=
  match r.scan.1 with
  | ['R'] => .nit
  | ['Y'] => .nyit
  | ['k'] => .kit
  | _ => .plain

-- coverage: 1.3.3 | analysis | All the taught affixes have exactly their final consonant as an it after the initial expansion.
-- coverage: 1.3.9 | analysis | Keeping only overt sounds recovers the four exponents and the lost sound still supplies a grade trigger.
-- coverage: 7.1.2 | analysis | Initial ḍh expands before the it scan to give eya in all three ḍhak routes.
-- connects: Panini.Batch.B008 | Panini.Batch.B159 | analysis | The expanded affix reaches marker analysis without losing either member of ey.
-- connects: Panini.Batch.B008 | Panini.Batch.B170 | analysis | A single lost ṇ, ñ or k supplies a non-plain marker for each taddhita.
theorem analysis (r : Route) :
    let cs := B159.expandInitial r.raw.toList
    (cs.filterMap phone?).length = cs.length ∧
      r.scan.1 = r.raw.toList.getLast?.toList ∧
      r.scan.2 = cs.dropLast ∧
      iast r.scan.2 = B069.exponent r.plan.affix ∧ r.marker ≠ .plain := by
  cases r <;> decide

theorem early_scan_loses_ey :
    readAffix Route.dhak.raw.toList = (['Q','k'], ['a']) ∧
    Route.dhak.scan = (['k'], "eya".toList) := by decide

/-!
## Editing the base

The following edits presuppose a bha base at the taddhita boundary.
Apply vuk or inaṅ before testing the right edge. In particular vuk
protects the vowel of bhrū. For the two feminine compounds we expose
the bhaga member to 7.3.19 with its lexical short-a ending, then replace
that ending by in. This presentation computes the interaction of the
two sites, without claiming a global ordering of aṅga operations.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.147.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.118.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.19.htm
-/

def reshape (r : Route) (base : List Char) : List Char :=
  match r.plan.edit with
  | .vuk => base ++ ['v']
  | .inang => base.dropLast ++ ['i', 'n']
  | _ => base

def edge (r : Route) (cs : List Char) : List Char :=
  let f := if r.plan.affix = .dhak then B158.Next.tad .dha else .tad .other
  B158.aiEdit f (B158.uEdit f cs)

def Source.first? : Source → Option String
  | .subhaga => some "su"
  | .durbhaga => some "dur"
  | _ => none

def body (x : Source) (r : Route) : List Char :=
  match x.first? with
  | none =>
    let before := reshape r (encode x.base.toList)
    B170.strengthen (.taddhita r.marker false) (edge r before)
  | some l =>
    let (p, q) := B171.compound l "Baga" r.raw
    edge r (reshape r (p ++ q).toList)

def stem (x : Source) (r : Route) : String := iast (body x r ++ r.scan.2)

def stems (x : Source) (l : Lineage) := (routes x l).map (stem x)

/-- Vuk displaces final ū from the right edge. This implication applies to
arbitrary material on the left, even when no lexical license is claimed. -/
-- coverage: 4.1.125 | protected_uu | For a final ū the vuk edit prevents deletion, with ḍhak held fixed and kadrū excluded from the control.
-- connects: Panini.Batch.B069 | Panini.Batch.B158 | protected_uu | The vuk accompanying ḍhak moves ū out of reach of the regular final-vowel edit.
theorem protected_uu (left : List Char) (h : left ++ ['U'] ≠ "kadrU".toList) :
    edge .withVuk (reshape .withVuk (left ++ ['U'])) = left ++ ['U', 'v'] ∧
    B158.uEdit (.tad .dha) (reshape .dhak (left ++ ['U'])) = left := by
  constructor
  · change B158.aiEdit (.tad .dha) (B158.uEdit (.tad .dha) ((left ++ ['U']) ++ ['v'])) = _
    simp [B158.aiEdit, B158.uEdit, B158.Next.isTad, B158.sl]
  · exact (B158.dha_over_grade left 'U' (Or.inr rfl) h).1

-- coverage: 4.1.126 | bhaga_both | Subhagā and durbhagā yield inaṅ before ḍhak, with strong vowels on both sides of the boundary.
-- coverage: 7.3.19 | bhaga_both | The ordinary single-target rendering of both compounds misses the second ā required in these forms.
-- connects: Panini.Batch.B069 | Panini.Batch.B171 | bhaga_both | The feminine ḍhak of the compound proposal feeds double grading before realizing inaṅ.
theorem bhaga_both (l : Lineage) :
    stems .subhaga l = ["saubhāgineya"] ∧ stems .durbhaga l = ["daurbhāgineya"] ∧
    B069.forms "subhagā" (proposals .subhaga l) = ["saubhagineya"] ∧
    B069.forms "durbhagā" (proposals .durbhaga l) = ["daurbhagineya"] := by
  repeat' first | apply And.intro | rfl

-- coverage: 6.4.148 | edge_loss | The same deletion of final a, ā, i or ī applies before each of these suffixes, after testing for u.
-- connects: Panini.Batch.B069 | Panini.Batch.B158 | edge_loss | Both contexts selected by the earlier affix analysis give the same vowel deletion here.
theorem edge_loss (left : List Char) (v : Char)
    (hv : v ∈ ['a', 'A', 'i', 'I']) (r : Route) : edge r (left ++ [v]) = left := by
  have h : v ≠ 'u' ∧ v ≠ 'U' ∧ (B158.sl "aAiI").contains v = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  unfold edge
  dsimp only
  split <;> simp [B158.uEdit, h.1, h.2.1] <;> exact (B158.ai_loss left v h.2.2 _).1

-- coverage: 7.2.117 | rendering_domain | For the selected aṇ and iñ paths the marker-driven first-vowel grade agrees with the lexical renderer.
-- coverage: 7.2.118 | rendering_domain | The chosen kit paths agree with the one-site rendering exactly outside the two double-grade compounds.
-- connects: Panini.Batch.B069 | Panini.Batch.B170 | rendering_domain | Identify exactly when the earlier one-site stem list agrees with the marker-driven derivation on the same plans.
-- connects: Panini.Batch.B170 | Panini.Batch.B171 | rendering_domain | Compound grading is the only deviation from uniform first-vowel strengthening in this inventory.
theorem rendering_domain (x : Source) (l : Lineage) :
    stems x l = B069.forms x.base (proposals x l) ↔ x.first? = none := by
  cases x <;> first | exact iff_of_true rfl rfl | (cases l <;> decide)

-- coverage: 4.1.118 | alternatives | The optional aṇ branch of Pīlā is audible beside the regular ḍhak branch, absent in the Dattā control.
-- coverage: 4.1.119 | alternatives | In the three Maṇḍūka forms the suffix changes while the shared base remains constant.
-- coverage: 4.1.127 | alternatives | Both kulaṭā forms have the same surface affix, with the contrast in the base.
-- coverage: 4.1.128 | alternatives | Masculine descent from caṭakā replaces the regular ḍhak output by airak.
-- connects: Panini.Batch.B069 | Panini.Batch.B159 | alternatives | Competing affix choices and the distinct inaṅ option give different counts of visible exponents after expansion.
theorem alternatives (l : Lineage) :
    stems .pila l = ["paila", "paileya"] ∧ stems .datta l = ["dātteya"] ∧
    stems .manduka l = ["māṇḍūkeya", "māṇḍūka", "māṇḍūki"] ∧
    ((routes .manduka l).map (body .manduka)).eraseDups = ["mARqUk".toList] ∧
    ((routes .manduka l).map (fun r => r.scan.2)).Nodup ∧
    stems .kulata l = ["kaulaṭineya", "kaulaṭeya"] ∧
    (routes .kulata l).map (fun r => r.scan.2) = ["eya".toList, "eya".toList] ∧
    stems .cataka l = ["cāṭakaira"] ∧ stem .cataka .dhak = "cāṭakeya" := by
  change stems .pila .other = _ ∧ stems .datta .other = _ ∧
    stems .manduka .other = _ ∧
    ((routes .manduka .other).map (body .manduka)).eraseDups = _ ∧
    ((routes .manduka .other).map (fun r => r.scan.2)).Nodup ∧
    stems .kulata .other = _ ∧
    (routes .kulata .other).map (fun r => r.scan.2) = _ ∧
    stems .cataka .other = _ ∧ _
  decide

theorem single_cases (l : Lineage) :
    stems .suparna l = ["sauparṇeya"] ∧ stems .yamuna l = ["yāmuna"] ∧
    stems .atri l = ["ātreya"] ∧ stems .nidhi l = ["naidheya"] ∧
    stems .marici l = ["mārīca"] ∧ stems .dakshi l = [] ∧
    stems .shubhra l = ["śaubhreya"] ∧ stems .bhru l = ["bhrauveya"] ∧
    stems .kalyani l = ["kālyāṇineya"] := by
  repeat' first | apply And.intro | rfl

/-! ## Inversion with unknown lineage

A result records the complete set of compatible lineage labels separately.
For a source with no lineage test this is the entire label inventory.
-/

def sources : List Source := [
  .vikarna, .shunga, .shungaa, .chagala, .kushitaka, .pila, .manduka, .suparna,
  .datta, .yamuna, .atri, .nidhi, .marici, .dakshi, .shubhra, .bhru, .kalyani,
  .subhaga, .durbhaga, .kulata, .cataka]

def lines : List Lineage := [.traigarta, .vatsa, .bharadvaja, .atri, .kashyapa, .other]

def paths : List Route := [.an, .inj, .dhak, .withVuk, .withIn, .airak]

theorem source_mem (x : Source) : x ∈ sources := by cases x <;> decide
theorem line_mem (l : Lineage) : l ∈ lines := by cases l <;> decide
theorem path_mem (r : Route) : r ∈ paths := by cases r <;> decide

abbrev Reading := Source × Route

def compatible (e : Reading) : List Lineage :=
  lines.filter fun l => (licensed l e.1).contains e.2

theorem compatible_iff (x : Source) (r : Route) (l : Lineage) :
    l ∈ compatible (x, r) ↔ r ∈ routes x l := by
  simp [compatible, line_mem, (routes_exact x l).1]

def inventory : List Reading :=
  sources.flatMap fun x =>
    (paths.map (fun r => (x, r))).filter fun e => ! (compatible e).isEmpty

def recover (s : String) : List Reading :=
  inventory.filter fun e => stem e.1 e.2 == s

private theorem inhabited_iff {α : Type} (xs : List α) :
    (!xs.isEmpty) = true ↔ ∃ x, x ∈ xs := by
  cases xs <;> simp

theorem inventory_iff (x : Source) (r : Route) :
    (x, r) ∈ inventory ↔ ∃ l, r ∈ routes x l := by
  simp only [inventory, List.mem_flatMap, List.mem_filter, List.mem_map, Prod.mk.injEq,
    source_mem, path_mem, true_and, inhabited_iff, compatible_iff]
  constructor
  · rintro ⟨y, ⟨p, rfl, rfl⟩, h⟩
    exact h
  · exact fun h => ⟨x, ⟨r, rfl, rfl⟩, h⟩

theorem recover_iff (s : String) (x : Source) (r : Route) :
    (x, r) ∈ recover s ↔ (∃ l, r ∈ routes x l) ∧ stem x r = s := by
  simp [recover, inventory_iff]

theorem inverse (s : String) (x : Source) (l : Lineage) :
    s ∈ stems x l ↔ ∃ r, (x,r) ∈ recover s ∧ l ∈ compatible (x,r) := by
  simp only [stems, List.mem_map, recover_iff, compatible_iff]
  constructor
  · rintro ⟨r, hr, hs⟩
    exact ⟨r, ⟨⟨l, hr⟩, hs⟩, hr⟩
  · rintro ⟨r, ⟨_, hs⟩, hr⟩
    exact ⟨r, hr, hs⟩

def indistinguishable (a b : Reading) : Prop :=
  a = b ∨
  a = (.shunga, .an) ∧ b = (.shungaa, .an) ∨
  a = (.shungaa, .an) ∧ b = (.shunga, .an)

instance (a b : Reading) : Decidable (indistinguishable a b) := by
  unfold indistinguishable
  infer_instance

private theorem pair_check :
    inventory.Pairwise (fun a b => stem a.1 a.2 = stem b.1 b.2 → indistinguishable a b) := by
  decide

/-- Across all possible lineage labels, even when the labels differ,
the output determines the affix and its accompanying edit. Only one
stem can come from two distinct analyzed bases. -/
-- coverage: 4.1.117 | collision | Śuṅga and Śuṅgā with aṇ alone coincide among all licensed source and route pairs.
theorem collision {x y : Source} {l k : Lineage} {r t : Route}
    (hx : r ∈ routes x l) (hy : t ∈ routes y k) :
    stem x r = stem y t ↔ indistinguishable (x,r) (y,t) := by
  have hi := (inventory_iff x r).mpr ⟨l, hx⟩
  have hj := (inventory_iff y t).mpr ⟨k, hy⟩
  constructor
  · refine List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => Or.inl rfl)
      pair_check ?_ hi hj
    apply pair_check.imp
    intro a b hab h
    rcases hab h.symm with eq | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inl eq.symm
    · exact Or.inr (Or.inr ⟨hb,ha⟩)
    · exact Or.inr (Or.inl ⟨hb,ha⟩)
  · simp only [indistinguishable, Prod.mk.injEq]
    rintro (⟨rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ | ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩) <;> rfl

-- coverage: 4.1.117 | shunga_overlap | The two textual readings yield the same derivative only in Bharadvāja descent.
-- connects: Panini.Batch.B008 | Panini.Batch.B069 | shunga_overlap | Ordered correspondence overrides the feminine default in only one lineage.
theorem shunga_overlap (l k : Lineage) (s : String) :
    (s ∈ stems .shunga l ∧ s ∈ stems .shungaa k) ↔
      l = .bharadvaja ∧ k = .bharadvaja ∧ s = "śauṅga" := by
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨r,hr,hs⟩ := List.mem_map.mp ha
    obtain ⟨t,ht,hu⟩ := List.mem_map.mp hb
    have h := (collision hr ht).mp (hs.trans hu.symm)
    simp [indistinguishable] at h
    obtain ⟨rfl,rfl⟩ := h
    rw [← compatible_iff] at hr ht
    have hl : compatible (.shunga,.an) = [.bharadvaja] := by decide
    have hk : compatible (.shungaa,.an) = [.bharadvaja] := by decide
    exact ⟨by simpa only [hl, List.mem_singleton] using hr,
           by simpa only [hk, List.mem_singleton] using ht, hs.symm⟩
  · rintro ⟨rfl,rfl,rfl⟩
    decide

theorem shunga_readings :
    recover "śauṅga" = [(.shunga,.an), (.shungaa,.an)] ∧
    compatible (.shunga,.an) = [.bharadvaja] ∧
    compatible (.shungaa,.an) = [.bharadvaja] ∧
    recover "śauṅgi" = [(.shunga,.inj)] ∧
    recover "śauṅgeya" = [(.shungaa,.dhak)] ∧
    compatible (.shunga,.inj) = [.traigarta,.vatsa,.atri,.kashyapa,.other] ∧
    compatible (.shungaa,.dhak) = compatible (.shunga,.inj) := by
  decide

theorem ambiguity_iff (s : String) :
    (∃ a ∈ recover s, ∃ b ∈ recover s, a ≠ b) ↔ s = "śauṅga" := by
  constructor
  · rintro ⟨⟨x,r⟩, ha, ⟨y,t⟩, hb, hn⟩
    obtain ⟨⟨l, hx⟩, hs⟩ := (recover_iff _ _ _).mp ha
    obtain ⟨⟨k, hy⟩, ht⟩ := (recover_iff _ _ _).mp hb
    have hi := (collision hx hy).mp (hs.trans ht.symm)
    simp only [indistinguishable, hn, false_or, Prod.mk.injEq] at hi
    rcases hi with ⟨⟨rfl,rfl⟩,_⟩ | ⟨⟨rfl,rfl⟩,_⟩ <;> exact hs.symm
  · rintro rfl
    rw [shunga_readings.1]
    exact ⟨(.shunga,.an), by decide, (.shungaa,.an), by decide, by decide⟩

-- coverage: 4.1.124 | family_inverse | The two Kaśyapa derivatives identify their lineage, while vaikarṇi rules out both Vatsa and Kaśyapa.
theorem family_inverse :
    recover "vaikarṇa" = [(.vikarna,.an)] ∧ compatible (.vikarna,.an) = [.vatsa] ∧
    recover "vaikarṇeya" = [(.vikarna,.dhak)] ∧ compatible (.vikarna,.dhak) = [.kashyapa] ∧
    recover "vaikarṇi" = [(.vikarna,.inj)] ∧
    compatible (.vikarna,.inj) = [.traigarta,.bharadvaja,.atri,.other] ∧
    recover "kauṣītakeya" = [(.kushitaka,.dhak)] ∧
    compatible (.kushitaka,.dhak) = [.kashyapa] ∧
    recover "chāgala" = [(.chagala,.an)] ∧ compatible (.chagala,.an) = [.atri] := by
  decide

theorem rejected_shortcuts :
    recover "saubhagineya" = [] ∧ recover "daurbhagineya" = [] ∧
    recover "bhrāveya" = [] ∧ recover "kālyāṇeya" = [] ∧
    recover "cāṭakeya" = [] ∧ recover "dākṣeya" = [] ∧
    recover "kaulaṭeya" = [(.kulata,.dhak)] ∧ recover "kaulaṭineya" = [(.kulata,.withIn)] := by
  decide

end Panini.Derivation.GotraChoices
