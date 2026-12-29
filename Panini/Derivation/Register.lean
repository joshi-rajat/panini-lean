import Panini.Batch.B093
import Panini.Batch.B094
import Panini.Batch.B095
import Panini.Batch.B098
import Panini.Batch.B126
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B173

/-!
# Vedic and ordinary taddhitas under partial observation

We test the same analyses in two registers and derive uninflected stems.
The caller supplies a segmented base in SLP1, a sense and a paraphrase
construction. In the 4.4 section we presuppose conventional designations.
The field `construed` means the appropriate relation has already been
supplied for a mayaṭ reading, a collection or a same-sense formation.
For example a composition need not use the accusative of deserving.
Month and body distinguish referents in the nominative possessive frame.
The numeral has three readings, including an ordinary measure reading.

The catalogue delimits this comparison, including the permitted lexical
readings. In 5.1 we sample ordinary benefit and measure, and the deserving
examples admitted by B098. In particular B098's Vedic deserving sample
is just yūpa and garta. No general exclusion of megha under 5.1.67 is
intended. Other Vedic attestations, supplemental luk for madhu, compounds,
feminine formation and inflection are outside this fragment. Only the
accent opposition of the two agriya analyses is queried. The register is
grammatical context, with no inference of historical date from a word.

Sources
* Kāśikā on 4.4.105–106, 110, 116–118, 128–129 and 135–141
  https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/चतुर्थः_पादः
* Nyāsa on gha and ghan, following the pinned numbering for 4.4.117
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.117.htm
* Kāśikā on 5.1.1–5, 27, 57 and 63–67, including megha in daṇḍādi
  https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/प्रथमः_पादः
* Sanskrit Documents, commentary on the affix boundary and grading
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.79.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.146.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.118.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
-/

namespace Panini.Derivation.Register

open Panini.Batch
abbrev Mode := B093.Register

inductive Sense where
  | fit | occurring | month | body | equal | possesses | deserves
  | madeOf | collection | same | benefit | measure
  deriving DecidableEq, Repr

inductive Source where
  | loc | nom | instrumentalSingular | acc | dat | construed
  deriving DecidableEq, Repr

def Sense.source : Sense → Source
  | .fit | .occurring => .loc
  | .month | .body | .possesses | .measure => .nom
  | .equal => .instrumentalSingular
  | .deserves => .acc
  | .benefit => .dat
  | .madeOf | .collection | .same => .construed

structure Entry where
  base : String
  sense : Sense
  deriving DecidableEq, Repr

def catalogue : List Entry :=
  [⟨"saBA", .fit⟩, ⟨"agra", .occurring⟩, ⟨"aBra", .occurring⟩, ⟨"meGa", .occurring⟩,
   ⟨"maDu", .month⟩, ⟨"maDu", .body⟩, ⟨"sahasra", .equal⟩, ⟨"sahasra", .possesses⟩,
   ⟨"soma", .deserves⟩, ⟨"soma", .madeOf⟩, ⟨"maDu", .madeOf⟩, ⟨"vasu", .madeOf⟩,
   ⟨"vasu", .collection⟩, ⟨"nakzatra", .same⟩, ⟨"caru", .benefit⟩, ⟨"apUpa", .benefit⟩,
   ⟨"sahasra", .measure⟩, ⟨"meGa", .deserves⟩, ⟨"yUpa", .deserves⟩, ⟨"garta", .deserves⟩,
   ⟨"nakzatra", .collection⟩, ⟨"vasu", .same⟩, ⟨"maDu", .deserves⟩]

/-- SLP1 to IAST on the inventory of these stems and outputs only. -/
def iast (xs : List Char) : String :=
  String.mk (xs.flatMap fun
    | 'A' => ['ā'] | 'U' => ['ū'] | 'I' => ['ī'] | 'O' => ['a','u']
    | 'B' => ['b','h'] | 'D' => ['d','h'] | 'G' => ['g','h'] | 'z' => ['ṣ']
    | c => [c])

inductive Suffix where
  | ya | yat | dha | gha | ghan | cha | nya | an | thak
  deriving DecidableEq, Repr

inductive Origin where
  | early (a : B093.Affix)
  | middle (a : B094.Affix)
  | late (a : B095.Affix)
  | arh (a : B098.Choice)
  deriving DecidableEq, Repr

def Origin.suffix : Origin → Option Suffix
  | .early .ya | .middle .ya => some .ya
  | .early .yat | .middle .yat | .late .yat | .arh .yat => some .yat
  | .early .«ḍha» => some .dha
  | .early .gha | .middle .gha | .late .gha => some .gha
  | .early .ghan => some .ghan
  | .early .cha | .late .cha => some .cha
  | .middle .nya => some .nya
  | .arh .an => some .an
  | .arh .thak => some .thak
  | _ => none

/-- The two analyses of composition come from adjacent sections of 4.4.
Deserving is shared across chapters. The source is checked at entry. -/
def offers (r : Mode) (e : Entry) : List Origin :=
  let w := iast e.base.toList
  let u : B094.Usage := if r = .vedic then .vedicName else .elsewhere
  let v : B095.Register := if r = .vedic then .vedic else .ordinary
  let h : B098.Register := if r = .vedic then .vedic else .ordinary
  match e.sense with
  | .fit => (B093.choices r .suitable w).map .early
  | .occurring => (B093.choices r .occurring w).map .early
  | .month => (B094.possess u [w] .month).map .middle
  | .body => (B094.possess u [w] .body).map .middle
  | .equal => (B094.choose u .instrumentalSingular w .equal).map .middle
  | .possesses => (B094.possess u [w] .other).map .middle
  | .deserves =>
    (B094.choose u .accusative w .deserves).map .middle ++
    (B098.select .acc h (.word w) (.deserves false)).map .arh
  | .madeOf =>
    (B094.composedOf u w).map .middle ++ (B095.vedic v w .madeOf).map .late
  | .collection => (B095.vedic v w .collection).map .late
  | .same => (B095.vedic v w .sameSense).map .late
  | .benefit =>
    if r = .ordinary then (B095.benefit .dative (.bare w)).map .late else []
  | .measure =>
    if r = .ordinary then (B098.select .nom h (.word w) (.ofIt .measure)).map .arh else []

def select (r : Mode) (e : Entry) (k : Source) : List Suffix :=
  if e ∈ catalogue ∧ k = e.sense.source then (offers r e).filterMap Origin.suffix else []

/-- There are no missing suffix cases hidden by the partial conversion. -/
theorem conversion (r : Mode) :
    ∀ e ∈ catalogue, (select r e e.sense.source).length = (offers r e).length ∧
      (select r e e.sense.source).Nodup := by
  cases r <;> decide

/-! ## One phonological procedure for all the licensed affixes

Affix identities specify the marker and surviving sounds. In particular
the ñ of ña leaves a, and the n of ghan leaves gha. The ḍh of ḍha is a
single consonant, distinct from a ḍ marker. All supported boundaries are
bha and in saṃhitā. B173 tests ṭh against the base before final deletion.
-/

def Suffix.marker : Suffix → B170.Marker
  | .nya => .nyit
  | .an => .nit
  | .thak => .kit
  | _ => .plain

def Suffix.body : Suffix → List Char
  | .ya | .yat => ['y','a']
  | .dha => ['Q','a']
  | .gha | .ghan => ['G','a']
  | .cha => ['C','a']
  | .nya | .an => ['a']
  | .thak => ['W','a']

def Suffix.tad : Suffix → B158.Tad
  | .dha => .dha
  | .cha => .cha
  | _ => .other

def exponent (base : String) (a : Suffix) : List Char :=
  B173.thaSuffix base "" (B159.expandInitial a.body)

def edge (stem : List Char) (a : Suffix) : List Char :=
  B158.aiEdit (.tad a.tad) (B158.uEdit (.tad a.tad) stem)

/-- Restricted adapter for the o created by guṇa. The only relevant
right onsets here are y of yat and a of ña. -/
def oChange (right : List Char) : List Char :=
  let out := match right.head? with
    | some 'y' => B126.beforeY ⟨.internal, .nominal, some 0⟩ (.p .o)
    | some 'a' => B126.beforeVowel (.p .o)
    | _ => [.p .o]
  out.filterMap fun
    | .p .a => some 'a' | .p .v => some 'v' | .p .o => some 'o' | _ => none

def join (left right : List Char) : List Char :=
  if left.getLast? = some 'o' then left.dropLast ++ oChange right ++ right
  else left ++ right

structure History where
  suffix : Suffix
  graded : List Char
  beforeContact : List Char
  ending : List Char
  deriving DecidableEq, Repr

def History.stem (h : History) : String := iast (join h.beforeContact h.ending)

def attach (b : String) (a : Suffix) : History :=
  let grade := B170.strengthen (.taddhita a.marker false) b.toList
  ⟨a, grade, edge grade a, exponent b a⟩

def derive (r : Mode) (e : Entry) (k : Source) : List History :=
  (select r e k).map (attach e.base)

def stems (r : Mode) (e : Entry) (k : Source) : List String :=
  (derive r e k).map History.stem

theorem derive_iff (r : Mode) (e : Entry) (k : Source) (h : History) :
    h ∈ derive r e k ↔
      e ∈ catalogue ∧ k = e.sense.source ∧
      h.suffix ∈ (offers r e).filterMap Origin.suffix ∧ h = attach e.base h.suffix := by
  rw [derive, List.mem_map, select]
  split
  · rename_i hcond
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨hcond.1, hcond.2, ha, rfl⟩
    · exact fun ⟨_, _, ha, he⟩ => ⟨_, ha, he.symm⟩
  · rename_i hcond
    exact iff_of_false (by simp) (fun ⟨he, hk, _⟩ => hcond ⟨he, hk⟩)

-- connects: Panini.Batch.B158 | Panini.Batch.B126 | u_boundary | Final u gives o before two affix onsets which give av under distinct conditions.
-- coverage: 6.4.146 | u_boundary | Compute guṇa of u before yat and ña on a stem already graded at the left.
-- coverage: 6.1.79 | u_boundary | The o produced by guṇa gives av immediately before affixal y.
-- coverage: 6.1.78 | u_boundary | Guṇa o also gives av before the surviving a of ña.
theorem u_boundary (xs : List Char) :
    edge (xs ++ ['u']) .yat = xs ++ ['o'] ∧
    edge (xs ++ ['u']) .nya = xs ++ ['o'] ∧
    join (edge (xs ++ ['u']) .yat) ['y','a'] = xs ++ ['a','v','y','a'] ∧
    join (edge (xs ++ ['u']) .nya) ['a'] = xs ++ ['a','v','a'] := by
  have hu : edge (xs ++ ['u']) .yat = xs ++ ['o'] := by
    simp only [edge, Suffix.tad, (B158.u_grade xs .other (by decide)).1]
    simp [B158.aiEdit, B158.Next.isTad, B158.sl]
  have hv : edge (xs ++ ['u']) .nya = xs ++ ['o'] := hu
  refine ⟨hu, hv, ?_⟩
  rw [hu, hv]
  simp only [join, List.getLast?_concat, if_true, List.dropLast_concat,
    List.append_assoc]
  exact ⟨rfl, rfl⟩

-- connects: Panini.Batch.B158 | Panini.Batch.B159 | a_boundary | Final a or ā drops before the expanded ḍha, gha, ghan and cha.
-- coverage: 6.4.148 | a_boundary | The same final-vowel edit on a and ā for the suffix inventory of this comparison.
-- coverage: 7.1.2 | a_boundary | Ḍha, gha and cha give eya, iya and īya, with ghan sharing the middle outcome.
theorem a_boundary (xs : List Char) (v : Char) (hv : v = 'a' ∨ v = 'A') (a : Suffix) :
    let b := String.mk (xs ++ [v])
    edge (xs ++ [v]) a = xs ∧
    exponent b .dha = ['e','y','a'] ∧ exponent b .gha = ['i','y','a'] ∧
    exponent b .ghan = exponent b .gha ∧ exponent b .cha = ['I','y','a'] := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  rcases hv with rfl | rfl <;> simp [edge, B158.uEdit, B158.aiEdit, B158.Next.isTad, B158.sl]

/-- Compare the batch renderers with the shared derivation. B095 has
no renderer for its benefit readings. These are checked separately. -/
def reference (r : Mode) (e : Entry) : List String :=
  let w := iast e.base.toList
  let v : B095.Register := if r = .vedic then .vedic else .ordinary
  (offers r e).flatMap fun
    | .early a => [(B093.realize w a).stem]
    | .middle a => [B094.render w a]
    | .arh a => [B098.render (.word w) a]
    | .late _ => match e.sense with
      | .same => B095.vedicStems v w .sameSense
      | .collection => B095.vedicStems v w .collection
      | .madeOf => B095.vedicStems v w .madeOf
      | _ => []

-- connects: Panini.Batch.B093 | Panini.Batch.B159 | agreement | Expanded initial consonants reproduce the recorded sabhā and agra spellings with multiplicity.
-- connects: Panini.Batch.B094 | Panini.Batch.B170 | agreement | A graded madhu base with ña and its ungraded yat competitor both match the independent renderer.
-- connects: Panini.Batch.B095 | Panini.Batch.B126 | agreement | Vasu goes through o and affixal y to reproduce both vasavya analyses.
-- connects: Panini.Batch.B098 | Panini.Batch.B173 | agreement | The two ordinary ṭhak outcomes match the corresponding 5.1 renderer.
theorem agreement (r : Mode) :
    ∀ e ∈ catalogue, e.sense ≠ .benefit →
      stems r e e.sense.source = reference r e := by
  cases r <;> decide

/-! ## Inverting the derivation

Analyses retain the paraphrase, register and technical suffix. Their
intermediate history is recoverable by replaying the attachment.
-/

structure Analysis where
  mode : Mode
  entry : Entry
  suffix : Suffix
  deriving DecidableEq, Repr

def Analysis.history (a : Analysis) : History := attach a.entry.base a.suffix
def Analysis.spelling (a : Analysis) : String := a.history.stem

def Analysis.accent (a : Analysis) : B093.Accent :=
  if a.entry.base = "agra" then
    match a.suffix with
    | .gha => (B093.realize "agra" .gha).accent
    | .ghan => (B093.realize "agra" .ghan).accent
    | _ => .unspecified
  else .unspecified

def readings : List Analysis :=
  [B093.Register.ordinary, .vedic].flatMap fun r =>
    catalogue.flatMap fun e =>
      (select r e e.sense.source).map fun a => ⟨r, e, a⟩

def infer (w : String) : List Analysis :=
  readings.filter fun a => a.spelling == w

theorem distinct : readings.Nodup := by decide

theorem infer_iff (w : String) (a : Analysis) :
    a ∈ infer w ↔ a.history ∈ derive a.mode a.entry a.entry.sense.source ∧
      a.history.stem = w := by
  rcases a with ⟨r, e, s⟩
  have hr : r ∈ [B093.Register.ordinary, .vedic] := by cases r <;> decide
  have hs : s ∈ select r e e.sense.source ↔
      e ∈ catalogue ∧ s ∈ (offers r e).filterMap Origin.suffix := by
    by_cases h : e ∈ catalogue <;> simp [select, h]
  rw [infer, List.mem_filter, beq_iff_eq, derive_iff]
  change _ ∧ (attach e.base s).stem = w ↔
    (e ∈ catalogue ∧ e.sense.source = e.sense.source ∧
    s ∈ (offers r e).filterMap Origin.suffix ∧ attach e.base s = attach e.base s) ∧ _
  simp only [readings, List.mem_flatMap, List.mem_map, Analysis.mk.injEq,
    and_true, true_and]
  constructor
  · rintro ⟨⟨_, _, _, he, _, ha, rfl, rfl, rfl⟩, hw⟩
    exact ⟨⟨he, (hs.mp ha).2⟩, hw⟩
  · exact fun ⟨⟨he, ha⟩, hw⟩ => ⟨⟨r, hr, e, he, s, hs.mpr ⟨he, ha⟩, rfl, rfl, rfl⟩, hw⟩

/-- A spelling can occur several times. Only membership matters here. -/
def clashes (test : Analysis → Analysis → Bool) : List String :=
  (readings.filter fun a => (infer a.spelling).any fun b => a != b && test a b).map
    Analysis.spelling

theorem clashes_iff (test : Analysis → Analysis → Bool) (w : String) :
    w ∈ clashes test ↔ ∃ a ∈ infer w, ∃ b ∈ infer w, a ≠ b ∧ test a b = true := by
  simp only [clashes, List.mem_map, List.mem_filter, List.any_eq_true,
    Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, by simp [infer, ha], hb⟩
  · rintro ⟨a, ha, b, hb⟩
    obtain ⟨hm, hw⟩ := List.mem_filter.mp ha
    have h : a.spelling = w := beq_iff_eq.mp hw
    subst w
    exact ⟨a, ⟨hm, b, hb⟩, rfl⟩

def crossRegister (a b : Analysis) : Bool := a.mode != b.mode
def crossSuffix (a b : Analysis) : Bool := a.suffix != b.suffix
def stillAlike (a b : Analysis) : Bool :=
  a.mode == b.mode && a.entry.sense.source == b.entry.sense.source && a.accent == b.accent

private theorem crossRegisterList : clashes crossRegister = ["meghya", "meghya"] := by
  decide

-- connects: Panini.Batch.B093 | Panini.Batch.B098 | register_ambiguity | The cloud in Vedic occurrence and ordinary deserving shares its stem.
-- coverage: 4.4.110 | register_ambiguity | A locative Vedic megha gives the yat stem also found in the ordinary accusative sample.
-- coverage: 5.1.66 | register_ambiguity | Ordinary deserving includes megha from daṇḍādi with yat.
theorem register_ambiguity (w : String) :
    (∃ a ∈ infer w, ∃ b ∈ infer w, a ≠ b ∧ crossRegister a b = true) ↔ w = "meghya" := by
  rw [← clashes_iff, crossRegisterList]
  simp

private theorem crossSuffixList : clashes crossSuffix = ["agriya", "agriya"] := by
  decide

-- connects: Panini.Batch.B093 | Panini.Batch.B159 | affix_ambiguity | The distinct gha and ghan histories coincide after their common expansion.
-- coverage: 4.4.117 | affix_ambiguity | Agriya alone contains two different suffix analyses in this inventory.
theorem affix_ambiguity (w : String) :
    (∃ a ∈ infer w, ∃ b ∈ infer w, a ≠ b ∧ crossSuffix a b = true) ↔ w = "agriya" := by
  rw [← clashes_iff, crossSuffixList]
  simp

private theorem stillAlikeList :
    clashes stillAlike =
      ["madhavya", "mādhava", "madhavya", "mādhava", "vasavya", "vasavya"] := by
  decide

-- connects: Panini.Batch.B094 | Panini.Batch.B095 | residual_ambiguity | Register, source and the reported accent leave precisely the two madhu spellings and vasavya ambiguous.
theorem residual_ambiguity (w : String) :
    (∃ a ∈ infer w, ∃ b ∈ infer w, a ≠ b ∧ stillAlike a b = true) ↔
      w = "madhavya" ∨ w = "mādhava" ∨ w = "vasavya" := by
  rw [← clashes_iff, stillAlikeList]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  by_cases h : w = "madhavya" <;> simp [h]

theorem rejection (r : Mode) (e : Entry) (k : Source)
    (h : e ∉ catalogue ∨ k ≠ e.sense.source) :
    derive r e k = [] := by
  rcases h with h | h <;> simp [derive, select, h]

/-! ## Concrete contrasts with both successful and rejected readings -/

-- connects: Panini.Batch.B093 | Panini.Batch.B159 | assembly | The same locative loses ā, and only Vedic ḍha expands to eya.
-- coverage: 4.4.105 | assembly | Ordinary sabhā in the suitability reading has ya.
-- coverage: 4.4.106 | assembly | Vedic ḍha displaces ya in the very same frame.
theorem assembly (r : Mode) (k : Source) :
    stems r ⟨"saBA", .fit⟩ k =
      if k = .loc then [if r = .vedic then "sabheya" else "sabhya"] else [] := by
  cases r <;> cases k <;> decide

-- coverage: 4.4.116 | front | Vedic agra retains yat next to the alternatives.
-- coverage: 4.4.118 | front | Abhra excludes the extra suffixes of agra.
theorem front :
    stems .vedic ⟨"agra", .occurring⟩ .loc = ["agrya", "agriya", "agrīya", "agriya"] ∧
    (infer "agriya").map (fun a => (a.suffix, a.accent)) =
      [(.gha, .finalHigh), (.ghan, .initialHigh)] ∧
    stems .vedic ⟨"aBra", .occurring⟩ .loc = ["abhriya"] ∧
    stems .ordinary ⟨"agra", .occurring⟩ .loc = [] := by decide

-- connects: Panini.Batch.B094 | Panini.Batch.B095 | materials | A single composition reading crosses the 4.4.139–140 batch boundary.
-- coverage: 4.4.137 | materials | Deserving soma yields somya from the accusative, independently of the composition analysis.
-- coverage: 4.4.138 | materials | Made-of soma continues ya without imposing that accusative construction.
-- coverage: 4.4.139 | materials | Made-of madhu has only yat and no ña branch.
-- coverage: 4.4.140 | materials | Made-of vasu and the collective reading share the same yat stem.
-- coverage: 4.4.141 | materials | Same-sense nakṣatra has gha and no collective reading in this sample.
theorem materials (r : Mode) :
    let outputs := ["soma", "maDu", "vasu"].flatMap fun w =>
      stems r ⟨w, .madeOf⟩ .construed
    outputs = (if r = .vedic then ["somya", "madhavya", "vasavya"] else []) ∧
    stems r ⟨"soma", .deserves⟩ .acc = stems r ⟨"soma", .madeOf⟩ .construed ∧
    stems r ⟨"vasu", .collection⟩ .construed = stems r ⟨"vasu", .madeOf⟩ .construed ∧
    stems r ⟨"nakzatra", .same⟩ .construed = (if r = .vedic then ["nakṣatriya"] else []) ∧
    stems r ⟨"nakzatra", .collection⟩ .construed = [] ∧
    stems r ⟨"vasu", .same⟩ .construed = [] ∧
    stems r ⟨"maDu", .deserves⟩ .acc = [] := by
  cases r <;> decide

-- connects: Panini.Batch.B094 | Panini.Batch.B126 | madhu | Madhu passes through o both before yat and before the a remaining from ña.
-- coverage: 4.4.128 | madhu | Month and body both have the possessive yat route on madhu.
-- coverage: 4.4.129 | madhu | Both take the additional ña route which is absent in composition, omitting supplemental luk.
-- coverage: 7.2.117 | madhu | Initial vṛddhi under ña distinguishes the two madhu bases before their common final guṇa.
theorem madhu :
    let paths : List History :=
      [⟨.yat, "maDu".toList, "maDo".toList, "ya".toList⟩,
       ⟨.nya, "mADu".toList, "mADo".toList, ['a']⟩]
    derive .vedic ⟨"maDu", .month⟩ .nom = paths ∧
    derive .vedic ⟨"maDu", .body⟩ .nom = paths ∧
    derive .vedic ⟨"maDu", .madeOf⟩ .construed = paths.take 1 ∧
    paths.map History.stem = ["madhavya", "mādhava"] := by decide

-- connects: Panini.Batch.B094 | Panini.Batch.B098 | thousand | The two Vedic gha histories share an exponent, while the ordinary measurement has aṇ.
-- coverage: 4.4.135 | thousand | Instrumental singular sahasra in comparison yields sahasriya.
-- coverage: 4.4.136 | thousand | Nominative possessive sahasra yields the same stem.
-- coverage: 5.1.57 | thousand | Ordinary nominative measure contrasts by producing sāhasra.
theorem thousand (k : Source) :
    stems .vedic ⟨"sahasra", .equal⟩ k =
      (if k = .instrumentalSingular then ["sahasriya"] else []) ∧
    stems .vedic ⟨"sahasra", .possesses⟩ k =
      (if k = .nom then ["sahasriya"] else []) ∧
    stems .ordinary ⟨"sahasra", .measure⟩ k =
      (if k = .nom then ["sāhasra"] else []) := by
  cases k <;> decide

-- connects: Panini.Batch.B095 | Panini.Batch.B158 | beneficiary | The u-final offering and the a-final cake pass through different vowel operations.
-- coverage: 5.1.2 | beneficiary | Final u on caru prevents the optional cha route in this benefit example.
-- coverage: 5.1.4 | beneficiary | Apūpa has both yat and cha where caru has only yat.
-- coverage: 5.1.5 | beneficiary | The two benefit examples require a dative source.
theorem beneficiary (k : Source) :
    stems .ordinary ⟨"caru", .benefit⟩ k = (if k = .dat then ["caravya"] else []) ∧
    stems .ordinary ⟨"apUpa", .benefit⟩ k =
      (if k = .dat then ["apūpya", "apūpīya"] else []) := by
  cases k <;> decide

-- connects: Panini.Batch.B098 | Panini.Batch.B170 | worthiness | Initial vṛddhi is present with selected ṭhak but absent with Vedic yat.
-- connects: Panini.Batch.B098 | Panini.Batch.B173 | worthiness | The two ordinary affixes are expanded on a-final stems before final-vowel loss.
-- coverage: 5.1.63 | worthiness | Ordinary accusative yūpa and garta in the deserving sample have ṭhak.
-- coverage: 5.1.67 | worthiness | Exactly the Vedic register switches these two readings to yat.
-- coverage: 7.2.118 | worthiness | Ṭhak changes ū to au and a to ā at the left edge of the two bases.
-- coverage: 7.3.50 | worthiness | The ṭh of ṭhak becomes ik after yūpa and garta in the ordinary sample.
theorem worthiness (r : Mode) :
    let entries : List Entry := [⟨"yUpa", .deserves⟩, ⟨"garta", .deserves⟩]
    let results := entries.flatMap fun e => derive r e .acc
    results.map History.suffix = (if r = .vedic then [.yat, .yat] else [.thak, .thak]) ∧
    results.map History.stem =
      (if r = .vedic then ["yūpya", "gartya"] else ["yaupika", "gārtika"]) := by
  cases r <;> decide

end Panini.Derivation.Register
