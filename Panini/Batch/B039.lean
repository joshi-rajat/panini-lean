import Std

/-!
# Choosing agentive kṛt suffixes, Aṣṭādhyāyī 3.1.142–150 and 3.2.1–11

The input supplies the root, verbal prefixes (in their original order), the
role of an accompanying nominal where applicable, and intended meaning. The
output records *suffixes*, distinguishing ṇa from aṇ, and ka from ṭak even
when the visible ending agrees. The two windows concern independent
derivations. Empty results mean no proposal in the window. The model does
not parse Sanskrit, establish transitivity or conventional usage in general,
resolve competition outside these rules, or infer a meaning from a form.

Text and numbering, rows 761–780:
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Readings and examples follow the Kāśikāvṛtti, including its qualifications
on optionality, skilled performance, and restricted objects:
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
-/

namespace Panini.Batch.B039

inductive Preverb where
  | pra | sam | pari | apa | aa | adhi | other
  deriving DecidableEq, Repr

/-- ṇa, aṇ, ka, ac, ṣvun, thakan, ṇyuṭ, vun, ṭak. -/
inductive Krt where
  | na | an | ka | ac | shvun | thakan | nyut | vun | tak
  deriving DecidableEq, Repr

/-! ## 3.1.142–150, without a nominal upapada

The prefix contrast is tested on du and nī. The other named roots in this
window are bare. The two hā roots are distinguished by their senses in
the examples for 3.1.148. The craft list adopts the restriction in the
Kāśikā on 3.1.145. The reading of samabhihāra in 3.1.149 follows also
the discussion of doing something well at the first try in the Nyāsa:
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.149.htm
-/

inductive SimpleRoot where
  | du (ps : List Preverb) | ni (ps : List Preverb)
  | grah | nrt | khan | ranj | sing | haLeave | haGo
  | pru | sr | lu | jiv | nand | other
  deriving DecidableEq, Repr

/-- Each reading singles out one intended sense. In a performance there
is one initial act and an arbitrary number of further acts. -/
inductive Reading where
  | ordinary | aquatic | celestial | house
  | artisan | rice | year
  | performance (well : Bool) (furtherActs : Nat)
  | blessing
  deriving DecidableEq, Repr

def agent (r : SimpleRoot) : Reading → List Krt
  | .ordinary =>
    match r with
    | .du [] | .ni [] => [.na]
    | .grah => [.na, .ac]
    | _ => []
  | .aquatic => if r = .grah then [.na] else []
  | .celestial => if r = .grah then [.ac] else []
  | .house => if r = .grah then [.ka] else []
  | .artisan =>
    if r ∈ [.nrt, .khan, .ranj] then [.shvun]
    else if r = .sing then [.thakan, .nyut] else []
  | .rice => if r = .haLeave then [.nyut] else []
  | .year => if r = .haGo then [.nyut] else []
  | .performance well _ =>
    if well ∧ r ∈ [.pru, .sr, .lu] then [.vun] else []
  | .blessing => [.vun]

-- coverage: 3.1.142 | bareDuNi | In the ordinary reading ṇa requires empty prefix lists on du and nī.
theorem bareDuNi (ps : List Preverb) :
    (.na ∈ agent (.du ps) .ordinary ↔ ps = []) ∧
    (.na ∈ agent (.ni ps) .ordinary ↔ ps = []) := by
  cases ps <;> simp [agent]

-- coverage: 3.1.143 | grahAlternatives | Ṇa and ac alternate for ordinary grah, with fixed aquatic and celestial readings.
theorem grahAlternatives (a : Krt) :
    (a ∈ agent .grah .ordinary ↔ a = .na ∨ a = .ac) ∧
    (a ∈ agent .grah .aquatic ↔ a = .na) ∧
    (a ∈ agent .grah .celestial ↔ a = .ac) := by
  simp [agent]

-- coverage: 3.1.144 | houseOverrides | In the dwelling reading grah takes ka alone, excluding both ordinary alternatives.
theorem houseOverrides (r : SimpleRoot) :
    (agent r .house = [.ka] ↔ r = .grah) ∧
    ∀ a ∈ agent .grah .ordinary, a ∉ agent r .house := by
  by_cases h : r = .grah <;> simp [agent, h]

-- coverage: 3.1.145 | craftRestriction | Ṣvun for the three crafts of nṛt, khan and rañj under the commentary's restriction.
theorem craftRestriction (r : SimpleRoot) :
    .shvun ∈ agent r .artisan ↔ r = .nrt ∨ r = .khan ∨ r = .ranj := by
  cases r <;> simp [agent]

-- coverage: 3.1.146 | singerThakan | Among the artisan readings only singing can take thakan.
theorem singerThakan (r : SimpleRoot) :
    .thakan ∈ agent r .artisan ↔ r = .sing := by
  by_cases h : r = .sing
  · simp [agent, h]
  · simp [agent, h]

-- coverage: 3.1.147 | singerAlternatives | The additional ṇyuṭ coexists with thakan for the professional singer.
theorem singerAlternatives (a : Krt) :
    a ∈ agent .sing .artisan ↔ a = .thakan ∨ a = .nyut := by
  simp [agent]

-- coverage: 3.1.148 | riceAndYear | The two hā examples carry ṇyuṭ alone in the respective rice and year readings.
theorem riceAndYear (r : SimpleRoot) (a : Krt) :
    (a ∈ agent r .rice ↔ r = .haLeave ∧ a = .nyut) ∧
    (a ∈ agent r .year ↔ r = .haGo ∧ a = .nyut) := by
  by_cases h : r = .haLeave <;> by_cases g : r = .haGo <;> simp [agent, h, g]

-- coverage: 3.1.149 | skillCriterion | For pru, sṛ and lū, skilled performance licenses vun independently of repetitions.
theorem skillCriterion (r : SimpleRoot) (well : Bool) (n : Nat) :
    .vun ∈ agent r (.performance well n) ↔
      well = true ∧ (r = .pru ∨ r = .sr ∨ r = .lu) := by
  simp [agent]

-- coverage: 3.1.150 | blessingExtension | A wish for the agent's action extends vun beyond the three skilled-performance roots.
theorem blessingExtension (r : SimpleRoot) (n : Nat) :
    agent r .blessing = [.vun] ∧
    .vun ∉ agent r (.performance false n) ∧
    (agent r (.performance true n) = agent r .blessing ↔
      r ∈ [.pru, .sr, .lu]) := by
  cases r <;> simp [agent]

/-! ## 3.2.1–11, nominal upapadas

Nominal spellings are normalized IAST stems. For transitive uses the
object role is required, including the three kinds discussed at 3.2.1.
For sthā we take only the intransitive locative use of 3.2.4. We leave
aside the wider yogavibhāga reading, action nouns and Vedic variation.

The long-ā class records roots after normalization, including hve to
hvā, ve to vā and gai to gā. These are respectively calling, weaving
and singing. Here mā is measuring and pā is drinking. The other
homonyms are outside the model. For pra at 3.2.6 we require a single
prefix, as in the discussion of gosaṃpradāya at
https://ashtadhyayi-lite.github.io/sutra/3.2.6.html .
-/

inductive ObjectKind where
  | created | modified | reached
  deriving DecidableEq, Repr

inductive Nominal where
  | object (word : String) (kind : ObjectKind)
  | place (word : String)
  | instrument (word : String)
  deriving DecidableEq, Repr

inductive LongA where
  | hva | va | ma | da | jna | khya | ga | pa | tra
  deriving DecidableEq, Repr

inductive Verb where
  | long (r : LongA)
  | kr | lu | i | mrj | nud | hr | gam | drs | sru
  deriving DecidableEq, Repr

inductive Base where
  | transitive (v : Verb) | stand
  deriving DecidableEq, Repr

structure Meaning where
  idle : Bool := false
  bringsJoy : Bool := false
  lifting : Bool := false
  indicatesAge : Bool := false
  habitual : Bool := false
  deriving DecidableEq, Repr

/-- Concrete examples of anabhidhāna in the Kāśikā at 3.2.1. All other
inputs require separate scrutiny of conventional usage. -/
def blocked (v : Verb) (ps : List Preverb) (w : String) : Bool :=
  match v with
  | .gam => ps.isEmpty && w == "grāma"
  | .drs => ps.isEmpty && w == "āditya"
  | .sru => ps.isEmpty && w == "himavat"
  | _ => false

/-- The exceptions in 3.2.2 and 3.2.8 take priority over general ka.
Only the two named prefix environments restore ka here. -/
def longChoice (r : LongA) (ps : List Preverb) (w : String) : Krt :=
  if ps = [] then
    if r ∈ [.hva, .va, .ma] then .an
    else if r = .ga ∨ (r = .pa ∧ w ∈ ["surā", "śīdhu"]) then .tak
    else .ka
  else if ps = [.pra] ∧ r ∈ [.da, .jna] then .ka
  else if ps = [.sam] ∧ r = .khya then .ka
  else .an

/-- 3.2.5 includes the transmitted sense restrictions. For 3.2.9–11,
lifting something can itself indicate a stage of life. With āṅ the
test is for a natural disposition to bring the object. -/
def objectChoice (v : Verb) (ps : List Preverb) (w : String) (m : Meaning) : Krt :=
  match v with
  | .long r => longChoice r ps w
  | .mrj => if ps = [.pari] ∧ w = "tunda" ∧ m.idle then .ka else .an
  | .nud => if ps = [.apa] ∧ w = "śoka" ∧ m.bringsJoy then .ka else .an
  | .hr =>
    if ps = [] then
      if m.lifting && !m.indicatesAge then .an else .ac
    else if ps = [.aa] ∧ m.habitual then .ac else .an
  | _ => .an

def compound (b : Base) (ps : List Preverb) (up : Option Nominal)
    (m : Meaning) : Option Krt :=
  match b, up with
  | .stand, some (.place _) => if ps = [] then some .ka else none
  | .transitive v, some (.object w _) =>
    if blocked v ps w then none else some (objectChoice v ps w m)
  | _, _ => none

/-- Abbreviation for queries with an object, retaining the check for
unidiomatic input. -/
def withObject (v : Verb) (ps : List Preverb) (w : String) (k : ObjectKind)
    (m : Meaning) : Option Krt :=
  compound (.transitive v) ps (some (.object w k)) m

theorem requiresObject (v : Verb) (ps : List Preverb) (up : Option Nominal)
    (m : Meaning) :
    (compound (.transitive v) ps up m).isSome = true ↔
      ∃ w k, up = some (.object w k) ∧ blocked v ps w = false := by
  cases up with
  | none => simp [compound]
  | some n =>
    cases n with
    | object w k => cases h : blocked v ps w <;> simp [compound, h]
    | _ => simp [compound]

-- coverage: 3.2.1 | defaultAn | The aṇ default for kṛ, lū and i covers all three object roles and excludes nonobjects.
theorem defaultAn (v : Verb) (h : v ∈ [Verb.kr, .lu, .i])
    (ps : List Preverb) (up : Option Nominal) (m : Meaning) :
    compound (.transitive v) ps up m = some .an ↔
      ∃ w k, up = some (.object w k) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  cases up with
  | none => simp [compound]
  | some n =>
    cases n <;> rcases h with rfl | rfl | rfl <;>
      simp [compound, blocked, objectChoice]

theorem objectsAndCounterexamples :
    withObject .kr [] "kumbha" .created {} = some .an ∧
    withObject .lu [] "kāṇḍa" .modified {} = some .an ∧
    withObject .i [.adhi] "veda" .reached {} = some .an ∧
    withObject .gam [] "grāma" .reached {} = none ∧
    withObject .drs [] "āditya" .reached {} = none ∧
    withObject .sru [] "himavat" .reached {} = none := by decide

-- coverage: 3.2.2 | retainedAn | Unprefixed hvā, vā and mā retain aṇ where ordinary long-ā roots would take ka.
theorem retainedAn (r : LongA) (w : String) (k : ObjectKind) (m : Meaning) :
    withObject (.long r) [] w k m = some .an ↔
      r = .hva ∨ r = .va ∨ r = .ma := by
  cases r <;> simp [withObject, compound, blocked, objectChoice, longChoice]
  split <;> simp

-- coverage: 3.2.3 | bareLongKa | Exact unprefixed ka domain after the hvā group and the ṭak exception.
theorem bareLongKa (r : LongA) (w : String) (k : ObjectKind) (m : Meaning) :
    withObject (.long r) [] w k m = some .ka ↔
      r ∉ [LongA.hva, .va, .ma, .ga] ∧
      (r = .pa → w ≠ "surā" ∧ w ≠ "śīdhu") := by
  cases r <;> simp [withObject, compound, blocked, objectChoice, longChoice]

-- coverage: 3.2.4 | standLocative | A locative nominal with bare sthā can trigger ka without an object.
theorem standLocative (ps : List Preverb) (w : String) (m : Meaning) :
    (compound .stand ps (some (.place w)) m = some .ka ↔ ps = []) ∧
    compound .stand ps none m = none ∧
    (∀ v, compound (.transitive v) ps (some (.place w)) m = none) := by
  simp [compound]

-- coverage: 3.2.5 | pairedObjects | Matched object, prefix and sense are all required for pari-mṛj and apa-nud to select ka.
theorem pairedObjects (ps : List Preverb) (w : String) (k : ObjectKind)
    (m : Meaning) :
    (withObject .mrj ps w k m = some .ka ↔
      ps = [.pari] ∧ w = "tunda" ∧ m.idle = true) ∧
    (withObject .nud ps w k m = some .ka ↔
      ps = [.apa] ∧ w = "śoka" ∧ m.bringsJoy = true) := by
  simp [withObject, compound, blocked, objectChoice]

theorem pairedContrast :
    withObject .mrj [.pari] "tunda" .reached {idle := true} = some .ka ∧
    withObject .mrj [.pari] "tunda" .reached {} = some .an ∧
    withObject .nud [.apa] "śoka" .modified {bringsJoy := true} = some .ka ∧
    withObject .nud [.apa] "tunda" .modified {bringsJoy := true} = some .an := by
  decide

-- coverage: 3.2.6 | praExtension | For dā and jñā, ka extends from bare roots to precisely singleton pra.
theorem praExtension (ps : List Preverb) (w : String) (k : ObjectKind) (m : Meaning) :
    (withObject (.long .da) ps w k m = some .ka ↔ ps = [] ∨ ps = [.pra]) ∧
    (withObject (.long .jna) ps w k m = some .ka ↔ ps = [] ∨ ps = [.pra]) := by
  by_cases h : ps = [] <;>
    simp [withObject, compound, blocked, objectChoice, longChoice, h]

-- coverage: 3.2.7 | samExtension | For khyā, ka extends from the bare root to precisely singleton sam.
theorem samExtension (ps : List Preverb) (w : String) (k : ObjectKind) (m : Meaning) :
    withObject (.long .khya) ps w k m = some .ka ↔ ps = [] ∨ ps = [.sam] := by
  by_cases h : ps = [] <;>
    simp [withObject, compound, blocked, objectChoice, longChoice, h]

/-- A prefix can restore ka. Adding a second prefix to that expression
returns the default aṇ throughout the modeled long-ā class. -/
theorem stackedPrefixes (r : LongA) (p q : Preverb) (rest : List Preverb)
    (w : String) (k : ObjectKind) (m : Meaning) :
    withObject (.long r) (p :: q :: rest) w k m = some .an := by
  simp [withObject, compound, blocked, objectChoice, longChoice]

-- coverage: 3.2.8 | takDomain | Only bare gā in singing and bare pā in drinking surā or śīdhu select ṭak.
theorem takDomain (r : LongA) (ps : List Preverb) (w : String)
    (k : ObjectKind) (m : Meaning) :
    withObject (.long r) ps w k m = some .tak ↔
      ps = [] ∧ (r = .ga ∨ (r = .pa ∧ (w = "surā" ∨ w = "śīdhu"))) := by
  by_cases h : ps = []
  · cases r <;> simp [withObject, compound, blocked, objectChoice, longChoice, h]
    by_cases hw : w = "surā" <;> simp [hw]
  · simp [withObject, compound, blocked, objectChoice, longChoice, h]
    split
    · simp
    · split <;> simp

-- coverage: 3.2.9 | nonliftingHr | With bare hṛ and no age implication, ac versus aṇ distinguishes taking from lifting.
theorem nonliftingHr (w : String) (k : ObjectKind) (m : Meaning)
    (h : m.indicatesAge = false) :
    (withObject .hr [] w k m = some .ac ↔ m.lifting = false) ∧
    (withObject .hr [] w k m = some .an ↔ m.lifting = true) := by
  cases g : m.lifting <;> simp [withObject, compound, blocked, objectChoice, g, h]

-- coverage: 3.2.10 | ageOverridesLifting | Bare hṛ with lifting regains ac precisely when a stage of life is indicated.
theorem ageOverridesLifting (w : String) (k : ObjectKind) (m : Meaning)
    (h : m.lifting = true) :
    withObject .hr [] w k m = some .ac ↔ m.indicatesAge = true := by
  cases g : m.indicatesAge <;> simp [withObject, compound, blocked, objectChoice, g, h]

-- coverage: 3.2.11 | habitualBringing | Among prefixed hṛ uses, ac requires āṅ alone and habitual action.
theorem habitualBringing (p : Preverb) (ps : List Preverb)
    (w : String) (k : ObjectKind) (m : Meaning) :
    withObject .hr (p :: ps) w k m = some .ac ↔
      p = .aa ∧ ps = [] ∧ m.habitual = true := by
  simp [withObject, compound, blocked, objectChoice, and_assoc]

theorem hrContrasts :
    withObject .hr [] "aṃśa" .reached {} = some .ac ∧
    withObject .hr [] "bhāra" .reached {lifting := true} = some .an ∧
    withObject .hr [] "kavaca" .reached
      {lifting := true, indicatesAge := true} = some .ac ∧
    withObject .hr [.aa] "puṣpa" .reached {habitual := true} = some .ac ∧
    withObject .hr [.aa] "bhāra" .reached {} = some .an := by decide

/-! ## Consequence for the normalized long-ā root

Show just the root and suffix portion before joining it to the prefix
and object. We use the loss of ā before ka or ṭak and the y augment
before aṇ as local spelling conventions (6.4.64, 7.3.33). This does
not handle accent, compounded junctions, gender or inflection.
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.4.64/
* https://sanskritvidya.com/hi/panini/3/2/2
-/

def onset : LongA → String
  | .hva => "hv" | .va => "v" | .ma => "m" | .da => "d" | .jna => "jñ"
  | .khya => "khy" | .ga => "g" | .pa => "p" | .tra => "tr"

def rootPortion (r : LongA) (ps : List Preverb) (w : String) (k : ObjectKind)
    (m : Meaning) : Option String :=
  match withObject (.long r) ps w k m with
  | some .an => some (onset r ++ "āya")
  | some .ka | some .tak => some (onset r ++ "a")
  | _ => none

theorem visiblePortions :
    rootPortion .hva [] "svarga" .reached {} = some "hvāya" ∧
    rootPortion .va [] "tantu" .modified {} = some "vāya" ∧
    rootPortion .ma [] "dhānya" .reached {} = some "māya" ∧
    rootPortion .da [] "go" .reached {} = some "da" ∧
    rootPortion .da [.pra] "sarva" .reached {} = some "da" ∧
    rootPortion .da [.sam, .pra] "go" .reached {} = some "dāya" ∧
    rootPortion .khya [.sam] "go" .reached {} = some "khya" ∧
    rootPortion .ga [] "sāman" .reached {} = some "ga" ∧
    rootPortion .ga [.sam] "sāman" .reached {} = some "gāya" := by decide

/-- A bare root portion alone cannot distinguish ka and ṭak. -/
theorem surfaceAmbiguity :
    rootPortion .pa [] "kṣīra" .reached {} =
      rootPortion .pa [] "surā" .reached {} ∧
    withObject (.long .pa) [] "kṣīra" .reached {} = some .ka ∧
    withObject (.long .pa) [] "surā" .reached {} = some .tak := by decide

end Panini.Batch.B039
