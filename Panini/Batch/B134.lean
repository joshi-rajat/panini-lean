import Std

/-!
# Primary accent in 6.1.221–223 and 6.2.1–17

The readings, examples and restrictions follow the Kāśikāvṛtti under
each numbered rule, including its qualifications on 6.1.222, 6.2.1,
6.2.2 and 6.2.16.

* [Kāśikā 6.1](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/)
* [Kāśikā 6.2](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/)
* [Nyāsa 6.1.223](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.223.htm)

Input is analysed, lower-case IAST. Count each member's vowel nuclei
before inter-member sandhi. The strings denote stems at this stage,
with the lexical forms upajñā and chāyā for the corresponding heads.
A primary accent consists of a one-based vowel position and its pitch.
All other positions are implicitly low. Dependent svarita, surface tone,
inflection, coalescence and later exceptions are outside this pass.

The proper-name and añc passes return none when they cannot assign
an accent. They are separate from compound assignment. In that pass
none as *input* means that the first member is entirely anudātta.
The analysis supplies the lexical accent, compound class, grammatical
relation, meaning, gender and any nested dvigu analysis independently.
The reading fields encode a single relevant interpretation at a time.
-/

namespace Panini.Batch.B134

inductive Pitch where
  | udatta | svarita
  deriving DecidableEq, Repr

structure Accent where
  pos : Nat
  pitch : Pitch
  deriving DecidableEq, Repr

/-- Count ai and au as single vowels inside each member. -/
def countVowels : List Char → Nat
  | [] => 0
  | 'a' :: 'i' :: cs | 'a' :: 'u' :: cs => 1 + countVowels cs
  | c :: cs => (if "aāiīuūṛṝḷḹeo".toList.contains c then 1 else 0) + countVowels cs

def width (s : String) : Nat := countVowels s.toList

def acute (n : Nat) : Accent := ⟨n, .udatta⟩

inductive Gender where
  | feminine | masculine | neuter
  deriving DecidableEq, Repr

/-- The saṃjñā and feminine conditions continue from 6.1.219. -/
def nameAccent (s : String) (g : Gender) (isName : Bool) : Option Accent :=
  if isName && g == .feminine && s.toList.reverse.take 5 == "īvatī".toList.reverse then
    some (acute (width s))
  else none

-- coverage: 6.1.221 | ivatiNames | Final vowel of three feminine names in īvatī, excluding a non-name and other endings.
theorem ivatiNames :
    nameAccent "ahīvatī" .feminine true = some (acute 4) ∧
    nameAccent "kṛṣīvatī" .feminine true = some (acute 4) ∧
    nameAccent "munīvatī" .feminine true = some (acute 4) ∧
    nameAccent "ahīvatī" .feminine false = none ∧
    nameAccent "ahīvatī" .masculine true = none ∧
    nameAccent "haṃsavatī" .feminine true = none := by decide

inductive Root where
  | anc | other
  deriving DecidableEq, Repr

/-- Restrict to the reduced c of añc, as in dadhī-c-ā. The preceding
member has already undergone any lengthening. The vārttika rules out
a taddhita derivative. -/
def ancAccent (prior : String) (root : Root) (residue : String)
    (taddhita : Bool) : Option Accent :=
  if root == .anc && residue == "c" && !taddhita then
    some (acute (width prior))
  else none

-- coverage: 6.1.222 | reducedAnc | Accent the preceding member before reduced añc, with the taddhita restriction.
theorem reducedAnc (s : String) :
    ancAccent s .anc "c" false = some (acute (width s)) ∧
    ancAccent s .anc "c" true = none ∧
    ancAccent s .anc "añc" false = none ∧
    ancAccent s .other "c" false = none := ⟨rfl, rfl, rfl, rfl⟩

example : ancAccent "dadhī" .anc "c" false = some (acute 2) ∧
    ancAccent "madhū" .anc "c" false = some (acute 2) := by decide

/-! ## Compound analysis

For 6.2.2 use the narrower indeclinable inventory nañ, ku and nipāta.
A first member can also qualify through a rule about its relation to a
specified head. For example a destination before vāṇija may be locative.
Each positive route leads to the same retention operation.
-/

inductive Kind where
  | bahuvrihi | tatpurusa | other
  deriving DecidableEq, Repr

inductive First where
  | equality | instrumental | locative | standardOfComparison
  | nanj | ku | nipata | absolutive | accusative | krtya | other
  deriving DecidableEq, Repr

inductive Role where
  | inheritance | impededActivity | destination | merchandise | property | other
  deriving DecidableEq, Repr

inductive Meaning where
  | measure | pretext | windShelter | fresh | seasonal | className
  | resemblance | benefit | specialDelight | ordinary
  deriving DecidableEq, Repr

structure Frame where
  kind : Kind := .tatpurusa
  first : First := .other
  role : Role := .other
  meaning : Meaning := .ordinary
  gender : Gender := .masculine
  secondIsDvigu : Bool := false
  deriving Repr

def firstCondition : First → Bool
  | .absolutive | .other => false
  | _ => true

/-- Closed fragment of the colour vocabulary in the commentary on 6.2.3. -/
def colour (s : String) : Bool :=
  ["kṛṣṇa", "lohita", "sāraṅga", "kalmāṣa", "eta"].contains s

def headCondition (f : Frame) (l r : String) : Bool :=
  match r with
  | "gādha" | "lavaṇa" => f.meaning == .measure
  | "dāyāda" => f.role == .inheritance
  | "cira" | "kṛcchra" => f.role == .impededActivity
  | "pada" => f.meaning == .pretext
  | "nivāta" => f.meaning == .windShelter
  | "śārada" => f.meaning == .fresh
  | "adhvaryu" | "kaṣāya" => f.meaning == .className
  | "sadṛśa" | "pratirūpa" => f.meaning == .resemblance
  | "vāṇija" => f.role == .destination || f.role == .merchandise
  | "mātra" | "upajñā" | "upakrama" | "chāyā" => f.gender == .neuter
  | "sukha" | "priya" => f.meaning == .benefit || f.meaning == .specialDelight
  | "svāmin" => f.role == .property
  | _ => colour r && r != "eta" && colour l

def keeps (f : Frame) (l r : String) : Bool :=
  match f.kind with
  | .bahuvrihi => true
  | .tatpurusa => firstCondition f.first ||
      (f.secondIsDvigu && f.meaning == .measure) || headCondition f l r
  | .other => false

def compoundFinal (l r : String) : Accent := acute (width l + width r)

def assign (f : Frame) (l r : String) (lexical : Option Accent) : Accent :=
  if keeps f l r then lexical.getD (compoundFinal l r) else compoundFinal l r

-- coverage: 6.1.223 | compoundDefault | Last vowel across both constituents when the first has no primary accent, or outside the two exception classes.
theorem compoundDefault (f : Frame) (l r : String) (a : Option Accent) :
    assign f l r none = ⟨width l + width r, .udatta⟩ ∧
    assign {kind := .other} l r a = ⟨width l + width r, .udatta⟩ := by
  cases h : keeps f l r <;> simp only [assign, h] <;> exact ⟨rfl, rfl⟩

/-- For a genuine first-member accent and a vocalic second member,
the result is inside the first member exactly when retention applies.
The two possible sites therefore cannot coincide. -/
theorem location_iff (f : Frame) (l r : String) (a : Accent)
    (ha : a.pos ≤ width l) (hr : 0 < width r) :
    (assign f l r (some a)).pos ≤ width l ↔ keeps f l r = true := by
  cases h : keeps f l r <;> simp [assign, h, compoundFinal, acute, ha, hr]

/-- The assignment cannot lose the only primary accent or put it
beyond the last vocalic slot on well-formed inputs. -/
theorem position_valid (f : Frame) (l r : String) (a : Option Accent)
    (ha : ∀ b, a = some b → 0 < b.pos ∧ b.pos ≤ width l) (hr : 0 < width r) :
    0 < (assign f l r a).pos ∧ (assign f l r a).pos ≤ width l + width r := by
  cases a with
  | none => rw [(compoundDefault f l r none).1]; simp; omega
  | some b =>
    have hb := ha b rfl
    cases h : keeps f l r <;> simp [assign, h, compoundFinal, acute] <;> omega

/-- Rājapṛṣat has a final consonant. Its last vowel is the fourth. -/
example : assign {} "rāja" "pṛṣat" (some (acute 1)) = acute 4 ∧
    assign {} "rāja" "puruṣa" (some (acute 1)) = acute 5 ∧
    width "śauṇḍa" = 2 := by decide

-- coverage: 6.2.1 | bahuvrihiPitch | Both pitch and site survive in a bahuvrīhi, with final udātta for an entirely low first member.
theorem bahuvrihiPitch (l r : String) (a : Accent) :
    assign {kind := .bahuvrihi} l r (some a) = a ∧
    assign {kind := .bahuvrihi} l r none = compoundFinal l r := ⟨rfl, rfl⟩

example : assign {kind := .bahuvrihi} "manuṣya" "nātha" (some ⟨3, .svarita⟩) =
    ⟨3, .svarita⟩ ∧ assign {kind := .bahuvrihi} "sama" "bhāga" none = acute 4 := by decide

-- coverage: 6.2.2 | firstClasses | Seven tatpuruṣa categories with the narrower indeclinables, tested independently of head triggers.
theorem firstClasses (x : First) (l : String) (a : Accent) (ha : a.pos ≤ width l) :
    (assign {first := x} l "mahat" (some a)).pos ≤ width l ↔
      x = .equality ∨ x = .instrumental ∨ x = .locative ∨ x = .standardOfComparison ∨
      x = .nanj ∨ x = .ku ∨ x = .nipata ∨ x = .accusative ∨ x = .krtya := by
  rw [location_iff _ _ _ _ ha (by decide)]
  have hh : keeps {first := x} l "mahat" = firstCondition x := by cases x <;> rfl
  rw [hh]
  cases x <;> decide

/-! ## Controlled contrasts for 6.2.3–17

Each contrast computes both the preserved primary accent and the
fallback site with the same lexical input. A negative conclusion is
local to this pass, with no other independent retention trigger.
-/

def Contrast (yes no : Frame) (l r : String) : Prop :=
  ∀ a : Accent, assign yes l r (some a) = a ∧
    assign no l r (some a) = compoundFinal l r

/-- Every contrast below strictly changes position if both members
are vocalic and the lexical accent belongs to the first member. -/
theorem contrast_separates {yes no : Frame} {l r : String}
    (h : Contrast yes no l r) (a : Accent) (ha : a.pos ≤ width l)
    (hr : 0 < width r) :
    (assign yes l r (some a)).pos < (assign no l r (some a)).pos := by
  rw [(h a).1, (h a).2]
  change a.pos < width l + width r
  omega

-- coverage: 6.2.3 | twoColours | A pair of colour stems versus eta and either non-colour member.
theorem twoColours (a : Accent) :
    assign {} "kṛṣṇa" "sāraṅga" (some a) = a ∧
    assign {} "lohita" "kalmāṣa" (some a) = a ∧
    assign {} "kṛṣṇa" "eta" (some a) = compoundFinal "kṛṣṇa" "eta" ∧
    assign {} "kṛṣṇa" "tila" (some a) = compoundFinal "kṛṣṇa" "tila" ∧
    assign {} "parama" "kṛṣṇa" (some a) = compoundFinal "parama" "kṛṣṇa" :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 6.2.4 | measuredQuantity | Both gādha and lavaṇa with measure versus ordinary readings.
theorem measuredQuantity (l : String) :
    Contrast {meaning := .measure} {} l "gādha" ∧
    Contrast {meaning := .measure} {} l "lavaṇa" :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

-- coverage: 6.2.5 | heir | Inheritance as the first member before dāyāda.
theorem heir (l : String) : Contrast {role := .inheritance} {} l "dāyāda" :=
  fun _ => ⟨rfl, rfl⟩

-- coverage: 6.2.6 | obstructed | Impeded activity before cira and kṛcchra.
theorem obstructed (l : String) :
    Contrast {role := .impededActivity} {} l "cira" ∧
    Contrast {role := .impededActivity} {} l "kṛcchra" :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

-- coverage: 6.2.7 | pretext | Pada understood as a pretext versus ordinary pada.
theorem pretext (l : String) : Contrast {meaning := .pretext} {} l "pada" :=
  fun _ => ⟨rfl, rfl⟩

-- coverage: 6.2.8 | shelter | Nivāta in the wind-shelter reading only among the two cases.
theorem shelter (l : String) : Contrast {meaning := .windShelter} {} l "nivāta" :=
  fun _ => ⟨rfl, rfl⟩

-- coverage: 6.2.9 | freshNotSeasonal | The fresh reading of śārada contrasted with a seasonal reading.
theorem freshNotSeasonal (l : String) :
    Contrast {meaning := .fresh} {meaning := .seasonal} l "śārada" :=
  fun _ => ⟨rfl, rfl⟩

-- coverage: 6.2.10 | className | Adhvaryu and kaṣāya in class designations.
theorem className (l : String) :
    Contrast {meaning := .className} {} l "adhvaryu" ∧
    Contrast {meaning := .className} {} l "kaṣāya" :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

-- coverage: 6.2.11 | resemblance | Sadṛśa and pratirūpa where the compound denotes resemblance.
theorem resemblance (l : String) :
    Contrast {meaning := .resemblance} {} l "sadṛśa" ∧
    Contrast {meaning := .resemblance} {} l "pratirūpa" :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

-- coverage: 6.2.12 | innerDvigu | Measure and an inner dvigu are separately necessary in the tested contexts.
theorem innerDvigu (l : String) :
    Contrast {secondIsDvigu := true, meaning := .measure}
      {secondIsDvigu := true} l "saptaśama" ∧
    Contrast {secondIsDvigu := true, meaning := .measure}
      {meaning := .measure} l "saptaśama" :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

example :
    assign {secondIsDvigu := true, meaning := .measure} "prācya" "saptaśama"
      (some (acute 1)) = acute 1 ∧
    assign {secondIsDvigu := true} "parama" "saptaśama" (some (acute 1)) = acute 7 ∧
    assign {meaning := .measure} "vrīhi" "prastha" (some (acute 1)) = acute 4 := by decide

-- coverage: 6.2.13 | trader | Either a destination or goods before vāṇija, with other first-member triggers inactive.
theorem trader (l : String) :
    Contrast {role := .destination} {} l "vāṇija" ∧
    Contrast {role := .merchandise} {} l "vāṇija" :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

-- coverage: 6.2.14 | neuterHeads | Neuter compounds with the four specified heads versus feminine analyses.
theorem neuterHeads (l : String) :
    Contrast {gender := .neuter} {gender := .feminine} l "mātra" ∧
    Contrast {gender := .neuter} {gender := .feminine} l "upajñā" ∧
    Contrast {gender := .neuter} {gender := .feminine} l "upakrama" ∧
    Contrast {gender := .neuter} {gender := .feminine} l "chāyā" :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

-- coverage: 6.2.15 | beneficial | Sukha and priya expressing benefit.
theorem beneficial (l : String) :
    Contrast {meaning := .benefit} {} l "sukha" ∧
    Contrast {meaning := .benefit} {} l "priya" :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

-- coverage: 6.2.16 | particularDelight | Sukha and priya in the heightened delight reading.
theorem particularDelight (l : String) :
    Contrast {meaning := .specialDelight} {} l "sukha" ∧
    Contrast {meaning := .specialDelight} {} l "priya" :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

-- coverage: 6.2.17 | ownedObject | The first member names the possession before svāmin.
theorem ownedObject (l : String) : Contrast {role := .property} {} l "svāmin" :=
  fun _ => ⟨rfl, rfl⟩

/-- End-to-end checks include a retained svarita, overlapping retention
conditions, and the commentary's ordinary rāja-priya and parama-svāmin. -/
example :
    assign {meaning := .specialDelight} "kanyā" "priya" (some ⟨2, .svarita⟩) = ⟨2, .svarita⟩ ∧
    assign {role := .destination, first := .locative} "madra" "vāṇija" (some (acute 2)) = acute 2 ∧
    assign {} "rāja" "priya" (some (acute 1)) = acute 4 ∧
    assign {} "parama" "svāmin" (some (acute 1)) = acute 5 := by decide

end Panini.Batch.B134
