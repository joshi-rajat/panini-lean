import Std

/-!
# A bounded samāsānta transducer for Pāṇini 5.4.81–100

Sources: the pinned sūtrapāṭha in .tools/panini-3983.json, and the Kāśikā-vṛtti
ad 5.4.81–100. Individual commentary pages follow this pattern, replacing 81
by the desired rule number.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.81.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.87.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.90.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.97.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.4.98.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.99.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.4.100.htm

The input is an already analysed compound with canonical IAST left member, a
right stem and independently supplied construction, sense and derivational
history. The caller establishes that such a compound is possible. In particular,
the dvigu readings presuppose a numeral and the part reading an ekadeśin
construction. The recognized numerals and indeclinables are small samples.
There is no inference of compounding, semantic analysis, or luk itself.

Output is the technical suffix and the transformed right member before joining
the left member. This retains the ac/ṭac distinction even though their audible
vowel is identical. There is no general sandhi, retroflexion, accent, gender
assignment or inflection. The two fixed vedi forms are also rendered separately.
A missing result means only that this fragment licenses neither suffix. External
rules, including restrictions on forming compounds, are outside its domain.
-/

namespace Panini.Batch.B119

inductive Construction where
  | tatpurusa | collectiveDvigu | derivativeDvigu | embeddedDvigu
  | avyayibhava | dvandva | bahuvrihi | fixedMeasure
  deriving DecidableEq, Repr

def Construction.dvigu : Construction → Bool
  | .collectiveDvigu | .derivativeDvigu | .embeddedDvigu => true
  | _ => false

def Construction.tat (k : Construction) : Bool :=
  k == .tatpurusa || k.dvigu

/-- The comparison roles are opposite in the śvan and sakthi examples.
For the former the dog is the standard. For the latter a plank can be
the standard and the thigh the object being described. -/
inductive Sense where
  | ordinary | locative | lengthOfOxCart | altar | partOfWhole
  | preeminent | kind | designation | rightAsStandard | leftAsStandard
  deriving DecidableEq, Repr

/-- Distinguish deletion of a secondary suffix from deletion of sup. -/
inductive History where
  | plain | supLuk | taddhitaPresent | taddhitaLuk
  deriving DecidableEq, Repr

/-- Kāśikā ad 5.4.90 takes uttama as the last listed item, puṇya.
It reports a second interpretation including the penultimate saṅkhyāta. -/
inductive Reading where
  | last | lastTwo
  deriving DecidableEq, Repr

structure Frame where
  first : String
  construction : Construction := .tatpurusa
  sense : Sense := .ordinary
  history : History := .plain
  animate : Bool := false
  reading : Reading := .last
  deriving Repr

inductive Head where
  | rahas | uras | go | tavat | adhvan | anguli | ratri | ahan
  | rajan | sakhi | rajni | anas | asman | ayas | saras
  | taksan | svan | sakthi | nau
  deriving DecidableEq, Repr

inductive Affix where
  | ac | tac
  deriving DecidableEq, Repr

def numeral (w : String) : Bool :=
  ["eka", "dvi", "tri", "pañca", "daśa"].contains w

/-- Lexical upasarga forms, with nir in the form seen before a vowel. -/
def preverb (w : String) : Bool :=
  ["pra", "nir", "ati", "prati", "anu", "ava", "upa"].contains w

def indeclinable (w : String) : Bool :=
  preverb w || w == "dvis" || w == "tris"

def measureFirst (w : String) : Bool := numeral w || indeclinable w

/-- Shared classes of 5.4.86–88. The ahan + rātri dvandva is handled
apart from these, so it cannot introduce an ahan + ahan condition. -/
def temporalFirst (c : Frame) : Bool :=
  measureFirst c.first || c.first == "sarva" || c.sense == .partOfWhole ||
  c.first == "saṅkhyāta" || c.first == "puṇya"

def forbidDay (c : Frame) : Bool :=
  (numeral c.first && c.construction == .collectiveDvigu) ||
  c.first == "puṇya" || c.first == "eka" ||
  (c.reading == .lastTwo && c.first == "saṅkhyāta")

def shortenDay (c : Frame) : Bool := temporalFirst c && !forbidDay c

/-- The ac section has no blanket tatpuruṣa condition before 5.4.86.
For 5.4.83 we restrict āyāma to the cart example of the Nyāsa. -/
def acTest (c : Frame) : Head → Bool
  | .rahas => c.first == "anu" || c.first == "ava" || c.first == "tapta"
  | .uras => c.construction == .avyayibhava && c.first == "prati" && c.sense == .locative
  | .go => c.construction == .avyayibhava && c.first == "anu" && c.sense == .lengthOfOxCart
  | .tavat => c.construction == .fixedMeasure && c.sense == .altar &&
      (c.first == "dvis" || c.first == "tris")
  | .adhvan => preverb c.first
  | .anguli => c.construction.tat && measureFirst c.first
  | .ratri => (c.construction.tat && temporalFirst c) ||
      (c.construction == .dvandva && c.first == "ahan")
  | _ => false

/-- Local conditions within the tatpuruṣa scope. The exclusion for
taddhita-luk at 5.4.92 reappears for the dvigu of 5.4.99. -/
def tacLocal (c : Frame) : Head → Bool
  | .rajan | .ahan | .sakhi => true
  | .go => !(c.history == .taddhitaLuk)
  | .uras => c.sense == .preeminent
  | .anas | .asman | .ayas | .saras => c.sense == .kind || c.sense == .designation
  | .taksan => c.first == "grāma" || c.first == "kauṭa"
  | .svan => c.first == "ati" || (c.sense == .rightAsStandard && !c.animate)
  | .sakthi => c.first == "uttara" || c.first == "mṛga" || c.first == "pūrva" ||
      c.sense == .leftAsStandard
  | .nau => (c.construction.dvigu && !(c.history == .taddhitaLuk)) ||
      (c.construction == .tatpurusa && c.first == "ardha")
  | _ => false

def tacTest (c : Frame) (r : Head) : Bool := c.construction.tat && tacLocal c r

def choose (c : Frame) (r : Head) : Option Affix :=
  if acTest c r then some .ac else if tacTest c r then some .tac else none

/-- Segmentation of the closed right-member lexicon at the part affected
by the vowel suffix. The last vowel and the following nasal form one
ending in the an stems. -/
inductive Ending where
  | an | at | i | a | o | au | s | longI
  deriving DecidableEq, Repr

structure Stem where
  core : String
  ending : Ending
  deriving DecidableEq, Repr

/-- Lexical base supplied to the a-suffix. The day substitution is evaluated
only in the map over the selected suffix below. -/
def base (c : Frame) : Head → Stem
  | .rahas => ⟨"raha", .s⟩
  | .uras => ⟨"ura", .s⟩
  | .go => ⟨"g", .o⟩
  | .tavat => ⟨"tāv", .at⟩
  | .adhvan => ⟨"adhv", .an⟩
  | .anguli => ⟨"aṅgul", .i⟩
  | .ratri => ⟨"rātr", .i⟩
  | .ahan => if shortenDay c then ⟨"ahn", .a⟩ else ⟨"ah", .an⟩
  | .rajan => ⟨"rāj", .an⟩
  | .sakhi => ⟨"sakh", .i⟩
  | .rajni => ⟨"rājñ", .longI⟩
  | .anas => ⟨"ana", .s⟩
  | .asman => ⟨"aśm", .an⟩
  | .ayas => ⟨"aya", .s⟩
  | .saras => ⟨"sara", .s⟩
  | .taksan => ⟨"takṣ", .an⟩
  | .svan => ⟨"śv", .an⟩
  | .sakthi => ⟨"sakth", .i⟩
  | .nau => ⟨"n", .au⟩

/-- Restricted realization for the above lexicon. The at truncation occurs
only for tāvat in the fixed altar expressions (Kāśikā 5.4.84). The o/au
alternants, vowel loss and ṭi loss summarize downstream processing.
Cf. 6.1.78, 6.4.144–145, 6.4.148. The rājñī stem never reaches this step. -/
def Stem.beforeA (s : Stem) : String :=
  match s.ending with
  | .an | .at | .i | .a => s.core
  | .o => s.core ++ "av"
  | .au => s.core ++ "āv"
  | .s => s.core ++ "s"
  | .longI => s.core ++ "ī"

def addA (s : Stem) := s.beforeA ++ "a"

def derive (c : Frame) (r : Head) : Option (Affix × String) :=
  (choose c r).map fun a => (a, addA (base c r))

/-- The two tests cannot compete, even for uras and go, the shared stems. -/
theorem disjoint (c : Frame) (r : Head) (h : acTest c r = true) :
    tacTest c r = false := by
  cases r <;> simp [acTest, tacTest, tacLocal] at h ⊢
  all_goals rw [h.1.1] <;> simp [Construction.tat, Construction.dvigu]

theorem ac_iff (c : Frame) (r : Head) (s : String) (h : addA (base c r) = s) :
    derive c r = some (.ac, s) ↔ acTest c r = true := by
  unfold derive choose
  rw [h]
  cases acTest c r <;> cases tacTest c r <;> simp

theorem tac_iff (c : Frame) (r : Head) (s : String) (h : addA (base c r) = s) :
    derive c r = some (.tac, s) ↔ tacTest c r = true := by
  unfold derive choose
  rw [h]
  cases ha : acTest c r with
  | false => cases tacTest c r <;> simp
  | true => simp [disjoint c r ha]

theorem tac_requires_tat (c : Frame) (r : Head) (s : String)
    (h : derive c r = some (.tac, s)) : c.construction.tat = true := by
  cases ht : c.construction.tat with
  | true => rfl
  | false =>
    unfold derive choose tacTest at h
    cases acTest c r <;> simp [ht] at h

-- coverage: 5.4.81 | rahas_environment | Exact left members yielding ac and rahasa on an analysed compound.
theorem rahas_environment (c : Frame) :
    derive c .rahas = some (.ac, "rahasa") ↔
      c.first = "anu" ∨ c.first = "ava" ∨ c.first = "tapta" := by
  rw [ac_iff c .rahas _ (by rfl)]
  simp [acTest, or_assoc]

-- coverage: 5.4.82 | locative_uras | Prati in the locative avyayibhava licenses ac on uras.
theorem locative_uras (c : Frame) :
    derive c .uras = some (.ac, "urasa") ↔
      c.construction = .avyayibhava ∧ c.first = "prati" ∧ c.sense = .locative := by
  rw [ac_iff c .uras _ (by rfl)]
  simp [acTest, and_assoc]

-- coverage: 5.4.83 | anu_go_length | The anu plus go cart-length reading gives the ac-extended gava.
theorem anu_go_length (c : Frame) :
    derive c .go = some (.ac, "gava") ↔
      c.construction = .avyayibhava ∧ c.first = "anu" ∧ c.sense = .lengthOfOxCart := by
  rw [ac_iff c .go _ (by rfl)]
  simp [acTest, and_assoc]

/-- Restricted feminine ending for the two fixed forms. -/
def altarForm (c : Frame) : Option String :=
  (choose c .tavat).map fun _ => c.first ++ (base c .tavat).beforeA ++ "ā"

-- coverage: 5.4.84 | altar_measures | Derive both vedi measures with truncation and reject the same inputs in an ordinary sense.
theorem altar_measures (s : Sense) :
    (altarForm { first := "dvis", construction := .fixedMeasure, sense := s },
     altarForm { first := "tris", construction := .fixedMeasure, sense := s }) =
       if s = .altar then (some "dvistāvā", some "tristāvā") else (none, none) := by
  cases s <;> decide

-- coverage: 5.4.85 | adhvan_after_preverb | Test a bounded upasarga lexicon and reduce adhvan to adhva with ac.
theorem adhvan_after_preverb (c : Frame) :
    derive c .adhvan = some (.ac, "adhva") ↔ preverb c.first = true := by
  exact ac_iff c .adhvan _ rfl

-- coverage: 5.4.86 | finger_measure | Aṅguli loses final i before ac only with the modeled initial classes in tatpurusa.
theorem finger_measure (c : Frame) :
    derive c .anguli = some (.ac, "aṅgula") ↔
      c.construction.tat = true ∧ (numeral c.first = true ∨ indeclinable c.first = true) := by
  rw [ac_iff c .anguli _ (by rfl)]
  simp [acTest, measureFirst]

-- coverage: 5.4.87 | night_extension | Night accepts the extended initial classes and separately the day-night dvandva.
theorem night_extension (c : Frame) :
    derive c .ratri = some (.ac, "rātra") ↔
      (c.construction.tat = true ∧ temporalFirst c = true) ∨
      (c.construction = .dvandva ∧ c.first = "ahan") := by
  rw [ac_iff c .ratri _ (by rfl)]
  simp [acTest]

theorem day_result (c : Frame) :
    derive c .ahan =
    if c.construction.tat then some (.tac, if shortenDay c then "ahna" else "aha") else none := by
  simp only [derive, choose, acTest, tacTest, tacLocal, base]
  by_cases ht : c.construction.tat = true
  · by_cases hs : shortenDay c = true <;> simp [ht, hs] <;> rfl
  · simp [ht]

-- coverage: 5.4.88 | day_substitution | In the tatpurusa domain the night classes trigger ahna before tac subject to both prohibitions.
theorem day_substitution (c : Frame) :
    derive c .ahan = some (.tac, "ahna") ↔
      c.construction.tat = true ∧ temporalFirst c = true ∧ forbidDay c = false := by
  rw [day_result]
  unfold shortenDay
  cases c.construction.tat <;> cases temporalFirst c <;> cases forbidDay c <;> decide

-- coverage: 5.4.89 | collective_day | Collective numeral compounds keep tac but block the nasal-retaining day form while night still gets ac.
theorem collective_day (c : Frame) (h : numeral c.first = true) :
    derive {c with construction := .collectiveDvigu} .ahan = some (.tac, "aha") ∧
    derive {c with construction := .collectiveDvigu} .ratri = some (.ac, "rātra") := by
  rw [day_result, night_extension]
  simp [Construction.tat, Construction.dvigu, shortenDay, forbidDay, temporalFirst,
    measureFirst, h]

-- coverage: 5.4.90 | exceptional_day | Eka and the last-listed punya block ahna for either reading of uttama.
theorem exceptional_day (c : Frame) (ht : c.construction.tat = true)
    (h : c.first = "eka" ∨ c.first = "puṇya") :
    temporalFirst c = true ∧ derive c .ahan = some (.tac, "aha") := by
  rw [day_result]
  rcases h with h | h <;>
    simp [temporalFirst, measureFirst, numeral, shortenDay, forbidDay, h, ht]

/-- The rival analyses of uttama agree away from the penultimate member. -/
theorem reading_agreement (c : Frame) (h : c.first ≠ "saṅkhyāta") :
    derive {c with reading := .last} .ahan = derive {c with reading := .lastTwo} .ahan := by
  rw [day_result, day_result]
  simp [shortenDay, forbidDay, temporalFirst, h]

theorem reading_difference :
    derive { first := "saṅkhyāta" } .ahan = some (.tac, "ahna") ∧
    derive { first := "saṅkhyāta", reading := .lastTwo } .ahan = some (.tac, "aha") := by
  decide

-- coverage: 5.4.91 | tac_three_heads | Tatpurusa licenses tac on rajan, ahan and sakhi with distinct stem processing and excludes rajni.
theorem tac_three_heads (c : Frame) (h : c.construction.tat = true) :
    derive c .rajan = some (.tac, "rāja") ∧
    derive c .ahan = some (.tac, if shortenDay c then "ahna" else "aha") ∧
    derive c .sakhi = some (.tac, "sakha") ∧ derive c .rajni = none := by
  rw [tac_iff c .rajan _ (by rfl), day_result, tac_iff c .sakhi _ (by rfl)]
  simp [derive, choose, tacTest, tacLocal, acTest, h]

-- coverage: 5.4.92 | go_elision | Only deletion of a secondary suffix bars tac on go among the modeled tatpurusa histories.
theorem go_elision (c : Frame) :
    derive c .go = some (.tac, "gava") ↔
      c.construction.tat = true ∧ c.history ≠ .taddhitaLuk := by
  rw [tac_iff c .go _ (by rfl)]
  simp [tacTest, tacLocal]

-- coverage: 5.4.93 | foremost_uras | Preeminence selects tac on uras in tatpurusa and separates the locative ac route.
theorem foremost_uras (c : Frame) :
    derive c .uras = some (.tac, "urasa") ↔
      c.construction.tat = true ∧ c.sense = .preeminent := by
  rw [tac_iff c .uras _ (by rfl)]
  simp [tacTest, tacLocal]

-- coverage: 5.4.94 | class_or_name | The four tatpurusa heads jointly acquire their a-stems for class or name readings.
theorem class_or_name (c : Frame) :
    (derive c .anas = some (.tac, "anasa") ∧
     derive c .asman = some (.tac, "aśma") ∧
     derive c .ayas = some (.tac, "ayasa") ∧
     derive c .saras = some (.tac, "sarasa")) ↔
    c.construction.tat = true ∧ (c.sense = .kind ∨ c.sense = .designation) := by
  rw [tac_iff c .anas _ (by rfl), tac_iff c .asman _ (by rfl),
      tac_iff c .ayas _ (by rfl), tac_iff c .saras _ (by rfl)]
  simp [tacTest, tacLocal]

-- coverage: 5.4.95 | carpenter | Grama and kauta license taksa independently of the previous class or name condition.
theorem carpenter (c : Frame) :
    derive c .taksan = some (.tac, "takṣa") ↔
      c.construction.tat = true ∧ (c.first = "grāma" ∨ c.first = "kauṭa") := by
  rw [tac_iff c .taksan _ (by rfl)]
  simp [tacTest, tacLocal]

-- coverage: 5.4.96 | ati_svan | Ati gives the tac stem sva independently of animacy in the tatpurusa domain.
theorem ati_svan (c : Frame) (h : c.first = "ati") :
    derive c .svan = some (.tac, "śva") ↔ c.construction.tat = true := by
  rw [tac_iff c .svan _ (by rfl)]
  simp [tacTest, tacLocal, h]

-- coverage: 5.4.97 | inanimate_comparison | Away from ati require an inanimate referent and svan as the standard of comparison.
theorem inanimate_comparison (c : Frame) (h : c.first ≠ "ati") :
    derive c .svan = some (.tac, "śva") ↔
      c.construction.tat = true ∧ c.sense = .rightAsStandard ∧ c.animate = false := by
  rw [tac_iff c .svan _ (by rfl)]
  simp [tacTest, tacLocal, h]

-- coverage: 5.4.98 | thigh_extension | Sakthi after uttara, mrga, purva or a left comparison standard gives saktha.
theorem thigh_extension (c : Frame) :
    derive c .sakthi = some (.tac, "saktha") ↔
    c.construction.tat = true ∧ (c.first = "uttara" ∨ c.first = "mṛga" ∨
      c.first = "pūrva" ∨ c.sense = .leftAsStandard) := by
  rw [tac_iff c .sakthi _ (by rfl)]
  simp [tacTest, tacLocal, or_assoc]

-- coverage: 5.4.99 | dvigu_boat | A dvigu boat compound gives nava with long a exactly outside secondary-suffix luk.
theorem dvigu_boat (c : Frame) (h : c.construction.dvigu = true) :
    derive c .nau = some (.tac, "nāva") ↔ c.history ≠ .taddhitaLuk := by
  have hn : c.construction ≠ .tatpurusa := by
    intro ht
    rw [ht] at h
    contradiction
  rw [tac_iff c .nau _ (by rfl)]
  simp [tacTest, tacLocal, Construction.tat, h, hn]

-- coverage: 5.4.100 | half_boat | In the simple tatpurusa branch ardha licenses nava without a dvigu.
theorem half_boat (w : String) :
    derive { first := w } .nau = some (.tac, "nāva") ↔ w = "ardha" := by
  rw [tac_iff _ .nau _ (by rfl)]
  simp [tacTest, tacLocal, Construction.tat, Construction.dvigu]

/-- Boundary cases from the Kāśikā. The same overt -a may come from distinct
affixes. A changed sense, construction or history may remove it altogether. -/
theorem uras_and_go_contrasts :
    derive { first := "prati", construction := .avyayibhava, sense := .locative }
      .uras = some (.ac, "urasa") ∧
    derive { first := "prati" } .uras = none ∧
    derive { first := "aśva", sense := .preeminent } .uras = some (.tac, "urasa") ∧
    derive { first := "devadatta" } .uras = none ∧
    derive { first := "anu", construction := .avyayibhava, sense := .lengthOfOxCart }
      .go = some (.ac, "gava") ∧
    derive { first := "anu", construction := .avyayibhava } .go = none ∧
    derive { first := "parama" } .go = some (.tac, "gava") := by
  decide

theorem time_and_measure_contrasts :
    derive { first := "pra" } .adhvan = some (.ac, "adhva") ∧
    derive { first := "parama" } .adhvan = none ∧
    derive { first := "dvi", construction := .derivativeDvigu, history := .taddhitaLuk }
      .anguli = some (.ac, "aṅgula") ∧
    derive { first := "pañca", construction := .bahuvrihi } .anguli = none ∧
    derive { first := "ahan", construction := .dvandva } .ratri = some (.ac, "rātra") ∧
    derive { first := "dvi", construction := .derivativeDvigu, history := .taddhitaLuk }
      .ahan = some (.tac, "ahna") ∧
    derive { first := "dvi", construction := .collectiveDvigu }
      .ahan = some (.tac, "aha") ∧
    derive { first := "pūrva", sense := .partOfWhole } .ahan = some (.tac, "ahna") := by
  decide

theorem role_contrasts :
    derive { first := "sat" } .saras = none ∧
    derive { first := "rāja" } .taksan = none ∧
    derive { first := "ati", animate := true } .svan = some (.tac, "śva") ∧
    derive { first := "phalaka", sense := .rightAsStandard } .svan = some (.tac, "śva") ∧
    derive { first := "vānara", sense := .rightAsStandard, animate := true } .svan = none ∧
    derive { first := "a" } .svan = none ∧
    derive { first := "phalaka", sense := .leftAsStandard } .sakthi = some (.tac, "saktha") := by
  decide

theorem history_contrasts :
    derive { first := "pañca", construction := .derivativeDvigu, history := .taddhitaLuk }
      .go = none ∧
    derive { first := "pañca", construction := .derivativeDvigu, history := .taddhitaPresent }
      .go = some (.tac, "gava") ∧
    derive { first := "rāja", history := .supLuk } .go = some (.tac, "gava") ∧
    derive { first := "pañca", construction := .derivativeDvigu, history := .taddhitaLuk }
      .nau = none ∧
    derive { first := "dvi", construction := .collectiveDvigu } .nau = some (.tac, "nāva") ∧
    derive { first := "rāja" } .nau = none ∧
    derive { first := "ardha" } .nau = some (.tac, "nāva") := by
  decide

end Panini.Batch.B119
