import Std

/-!
# Compound endings in Aṣṭādhyāyī 5.4.121–140

These functions take already analysed bahuvrīhis. The lexical forms are in
IAST before sandhi (in particular nañ, dus, sam and ut). The input list
contains the top-level members preceding the final member. The positive
fragment is binary. For dharma this implements the Kāśikā's reading of
kevalāt and tests the three-member counterexample separately.

The output is a list of **last-member stems at this step**. An unchanged
stem means no intervention here. There is no assertion about what other
rules may do to it. The model omits accent, external and inter-member
sandhi, first-member changes (including lengthening in 5.4.127), case
endings and general feminine derivation. For pāda alone we also follow
the effects of ṅīp to show how the listed formations differ. Semantic
information, including comparison and the intended referent, is input.
The model uses the sakthi reading of 121, the core nañ/dus/su cases of
122, and samples of the lexical lists and numerals. Individual nipātanas
are modelled by their effects on these stems.

Sources: the sūtrapāṭha in panini-3983.json, Kāśikāvṛtti, Nyāsa and
Bālamanoramā ad 5.4.121–140. Sanskrit Documents has individual pages
for each consecutive rule, beginning at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.121.htm
The feminine restriction for ūdhas and the sense restriction for gandha
follow the qualifications in the Kāśikā at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.131.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.135.htm
For obligatory versus optional ṅīp see
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.139.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.8.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.130.htm
-/

namespace Panini.Batch.B121

inductive Last where
  | hali | sakthi | praja | medha | dharma | jambha | irma
  | kesha | kaca | danda | musala | janu | udhas | dhanus | jaya | gandha | pada
  deriving DecidableEq, Repr

def Last.stem : Last → String
  | .hali => "hali" | .sakthi => "sakthi"
  | .praja => "prajā" | .medha => "medhā"
  | .dharma => "dharma" | .jambha => "jambha" | .irma => "īrma"
  | .kesha => "keśa" | .kaca => "kaca"
  | .danda => "daṇḍa" | .musala => "musala"
  | .janu => "jānu" | .udhas => "ūdhas" | .dhanus => "dhanus"
  | .jaya => "jāyā" | .gandha => "gandha" | .pada => "pāda"

inductive Action where
  | mutualGrasp | mutualBlows | strike | other
  deriving DecidableEq, Repr

inductive Sense where
  | odor | merchandise | traceAmount
  deriving DecidableEq, Repr

structure Context where
  vedic : Bool := false
  hunter : Bool := false
  action : Action := .other
  feminine : Bool := false
  properName : Bool := false
  sense : Sense := .odor
  comparison : Bool := false
  deriving Repr

/-- Prefixes and final members are separate. All edits below are local
to the final member. Retain the affix/substitution distinction even where
their net effect on the letters coincides. -/
inductive Edit where
  | keep | ac | asic | anic | ic | jnu | anang | ning | i | lopa | lopaNgip
  deriving DecidableEq, Repr

def changeEnd (s t : String) : String :=
  String.mk (s.toList.dropLast ++ t.toList)

/-- Contact of final a or u with an after substitution for s.
The a contracts and u becomes v. -/
def joinAn (base : String) : String :=
  match base.toList.reverse with
  | 'a' :: xs => String.mk (xs.reverse ++ ['a', 'n'])
  | 'u' :: xs => String.mk (xs.reverse ++ ['v', 'a', 'n'])
  | _ => base ++ "an"

/-- On the single applicable stem, y disappears before ni. -/
def joinNi (base : String) : String :=
  match base.toList.reverse with
  | 'y' :: xs => String.mk (xs.reverse ++ ['n', 'i'])
  | _ => base ++ "ni"

/-- Local consequence of 6.4.130 when ṅīp follows pād. -/
def withNgip (base : String) : String :=
  (if base = "pād" then "pad" else base) ++ "ī"

def Edit.apply (s : String) : Edit → String
  | .keep => s
  | .ac => changeEnd s "a"
  | .asic => changeEnd s "as"
  | .anic => changeEnd s "an"
  | .ic | .i => changeEnd s "i"
  | .jnu => "jñu"
  | .anang => joinAn (changeEnd s "")
  | .ning => joinNi (changeEnd s "")
  | .lopa => changeEnd s ""
  | .lopaNgip => withNgip (changeEnd s "")

inductive Plan where
  | only (a : Edit)
  | either (a b : Edit)
  deriving DecidableEq, Repr

def Plan.results (p : Plan) (s : String) : List String :=
  match p with
  | .only a => [a.apply s]
  | .either a b => [a.apply s, b.apply s]

def trio := ["nañ", "dus", "su"]
def jawWords := ["su", "harita", "tṛṇa", "soma"]
def odorWords := ["ut", "pūti", "su", "surabhi"]
def hastyadi := ["hastin", "kaṭola", "gaṇḍola", "gaṇḍolaka",
  "mahilā", "dāsī", "gaṇikā", "kusūla"]
def numerals := ["eka", "dvi", "tri", "catur", "pañca", "aṣṭa", "śata"]
def kumbhapadi := ["kumbha", "śata", "aṣṭa", "jāla", "eka", "mālā",
  "muni", "godhā", "go", "kalaśī", "ghṛta", "dāsī", "sūpa", "pañca"]

/-- Kāśikā 5.4.127–128. For reciprocal action require the repeated
member of 2.2.27. For dvi + implement distinguish the adverbial use
with striking from description of possession. -/
def actionPlan (x : String) (y : Last) (a : Action) : Plan :=
  match y with
  | .kesha | .kaca =>
    if a = .mutualGrasp ∧ x = y.stem then .only .ic else .only .keep
  | .danda | .musala =>
    if (a = .mutualBlows ∧ x = y.stem) ∨ (a = .strike ∧ x = "dvi")
    then .only .ic else .only .keep
  | _ => .only .keep

def smellPlan (x : String) (c : Context) : Plan :=
  match c.sense with
  | .merchandise => .only .keep
  | .traceAmount => .only .i
  | .odor =>
    if x ∈ odorWords ∨ c.comparison = true then .only .i else .only .keep

/-- A lexical feminine can require ṅīp even when a general condition
already supplies lopa. The hastin exclusion belongs to comparison only. -/
def footPlan (x : String) (c : Context) : Plan :=
  if c.feminine = true ∧ x ∈ kumbhapadi then .only .lopaNgip
  else if (c.comparison = true ∧ x ∉ hastyadi) ∨ x ∈ numerals ∨ x = "su" then
    if c.feminine then .either .lopa .lopaNgip else .only .lopa
  else .only .keep

def binary (x : String) (y : Last) (c : Context) : Plan :=
  match y with
  | .hali | .sakthi =>
    if x ∈ trio then .either .keep .ac else .only .keep
  | .praja =>
    if x ∈ trio ∨ (x = "bahu" ∧ c.vedic = true) then .only .asic else .only .keep
  | .medha =>
    if x ∈ trio then .only .asic else .only .keep
  | .dharma => .only .anic
  | .jambha => if x ∈ jawWords then .only .anic else .only .keep
  | .irma =>
    if x = "dakṣiṇa" ∧ c.hunter = true then .only .anic else .only .keep
  | .kesha | .kaca | .danda | .musala => actionPlan x y c.action
  | .janu =>
    if x = "pra" ∨ x = "sam" then .only .jnu
    else if x = "ūrdhva" then .either .keep .jnu else .only .keep
  | .udhas => if c.feminine then .only .anang else .only .keep
  | .dhanus => if c.properName then .either .keep .anang else .only .anang
  | .jaya => .only .ning
  | .gandha => smellPlan x c
  | .pada => footPlan x c

def endings (before : List String) (y : Last) (c : Context) : List String :=
  match before with
  | [x] => (binary x y c).results y.stem
  | _ => [y.stem]

/-- Every binary input receives exactly one or two outcomes. -/
theorem bounded (x : String) (y : Last) (c : Context) :
    (endings [x] y c).length = 1 ∨ (endings [x] y c).length = 2 := by
  simp only [endings]
  cases binary x y c <;> simp [Plan.results]

/-- The optional branches always give different stems. This property
is specific to the plans licensed for each last member: for example,
ic and the substitution i have the same effect on the same input. -/
theorem distinctResults (x : String) (y : Last) (c : Context) :
    (endings [x] y c).Nodup := by
  cases y <;> simp only [endings, binary, actionPlan, smellPlan, footPlan]
  all_goals (repeat' split) <;> decide

-- coverage: 5.4.121 | optionalAc | With nañ, dus or su, both the unchanged i-stem and the ac result occur for hali and sakthi.
theorem optionalAc (x : String) (c : Context) (h : x ∈ trio) :
    endings [x] .hali c = ["hali", "hala"] ∧
    endings [x] .sakthi c = ["sakthi", "saktha"] := by
  simp only [endings, binary, h, if_true]
  constructor <;> rfl

-- coverage: 5.4.122 | obligatoryAsic | For the same three first members prajā and medhā have only their as-stems.
theorem obligatoryAsic (x : String) (c : Context) (h : x ∈ trio) :
    endings [x] .praja c = ["prajas"] ∧
    endings [x] .medha c = ["medhas"] := by
  simp only [endings, binary, h, true_or, if_true]
  constructor <;> rfl

-- coverage: 5.4.123 | vedicBahu | The bahu extension supplies prajas in Vedic usage and does not extend to medhā.
theorem vedicBahu :
    endings ["bahu"] .praja {vedic := true} = ["prajas"] ∧
    endings ["bahu"] .praja {} = ["prajā"] ∧
    endings ["bahu"] .medha {vedic := true} = ["medhā"] := by decide

-- coverage: 5.4.124 | dharmaArity | The anic result dharman requires exactly one preceding top-level member in the flat analysis.
theorem dharmaArity (xs : List String) (c : Context) :
    endings xs .dharma c = ["dharman"] ↔ xs.length = 1 := by
  cases xs with
  | nil => simp [endings, Last.stem]
  | cons x xs =>
    cases xs with
    | nil => exact iff_of_true rfl rfl
    | cons z zs =>
      change ["dharma"] = ["dharman"] ↔ (x :: z :: zs).length = 1
      simp

-- coverage: 5.4.125 | jambhaSet | A lexical first-member filter selects jambhan for su, harita, tṛṇa and soma.
theorem jambhaSet (x : String) (c : Context) :
    endings [x] .jambha c = ["jambhan"] ↔ x ∈ jawWords := by
  simp only [endings, binary]
  split
  · rename_i h
    exact iff_of_true rfl h
  · rename_i h
    exact iff_of_false (by decide) h

-- coverage: 5.4.126 | hunterWound | īrma gives īrman only for dakṣiṇa with a hunter-caused wound.
theorem hunterWound (x : String) (c : Context) :
    endings [x] .irma c = ["īrman"] ↔ x = "dakṣiṇa" ∧ c.hunter = true := by
  simp only [endings, binary]
  split
  · rename_i h
    exact iff_of_true rfl h
  · rename_i h
    exact iff_of_false (by decide) h

-- coverage: 5.4.127 | reciprocal | Mutual grasping and blows require repeated stems for four Kāśikā examples.
theorem reciprocal (x : String) :
    (endings [x] .kesha {action := .mutualGrasp} = ["keśi"] ↔ x = "keśa") ∧
    (endings [x] .kaca {action := .mutualGrasp} = ["kaci"] ↔ x = "kaca") ∧
    (endings [x] .danda {action := .mutualBlows} = ["daṇḍi"] ↔ x = "daṇḍa") ∧
    (endings [x] .musala {action := .mutualBlows} = ["musali"] ↔ x = "musala") := by
  simp only [endings, binary, actionPlan, Last.stem, true_and,
    reduceCtorEq, false_and, or_false]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split
  all_goals first | exact iff_of_true rfl (by assumption)
                  | exact iff_of_false (by decide) (by assumption)

-- coverage: 5.4.128 | strikingPair | Adverbial dvi plus daṇḍa or musala receives ic in a striking use, excluding possession.
theorem strikingPair (a : Action) :
    (endings ["dvi"] .danda {action := a} = ["daṇḍi"] ↔ a = .strike) ∧
    (endings ["dvi"] .musala {action := a} = ["musali"] ↔ a = .strike) := by
  cases a <;> decide

-- coverage: 5.4.129 | kneeRequired | pra and sam are exactly the first members with obligatory whole-stem jñu here.
theorem kneeRequired (x : String) (c : Context) :
    endings [x] .janu c = ["jñu"] ↔ x = "pra" ∨ x = "sam" := by
  simp only [endings, binary]
  split
  · rename_i h
    exact iff_of_true rfl h
  · rename_i h
    split <;> exact iff_of_false (by decide) h

-- coverage: 5.4.130 | kneeOptional | ūrdhva uniquely permits both jānu and jñu in this binary fragment.
theorem kneeOptional (x : String) (c : Context) :
    endings [x] .janu c = ["jānu", "jñu"] ↔ x = "ūrdhva" := by
  simp only [endings, binary]
  split
  · rename_i h
    rcases h with rfl | rfl <;> decide
  · split
    · exact iff_of_true rfl (by assumption)
    · exact iff_of_false (by decide) (by assumption)

-- coverage: 5.4.131 | udderFeminine | Following the Kāśikā qualification, ūdhas gives ūdhan before further feminine formation only for feminine reference.
theorem udderFeminine (x : String) (c : Context) :
    endings [x] .udhas c = ["ūdhan"] ↔ c.feminine = true := by
  simp only [endings, binary]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (by decide) (by assumption)

-- coverage: 5.4.132 | bowOrdinary | For ordinary description, dhanus takes anaṅ with u to v yielding dhanvan.
theorem bowOrdinary (x : String) (c : Context) (h : c.properName = false) :
    endings [x] .dhanus c = ["dhanvan"] := by
  simp only [endings, binary, h, Bool.false_eq_true, if_false]
  rfl

-- coverage: 5.4.133 | bowNames | A proper name adds the unchanged dhanus option, while dhanvan remains available.
theorem bowNames (x : String) (c : Context) :
    "dhanvan" ∈ endings [x] .dhanus c ∧
    ("dhanus" ∈ endings [x] .dhanus c ↔ c.properName = true) := by
  simp only [endings, binary]
  cases c.properName <;> decide

-- coverage: 5.4.134 | wifeStem | Replace final ā with ni and drop y in jāyā, independent of the proper-name condition.
theorem wifeStem (x : String) (c : Context) :
    endings [x] .jaya c = ["jāni"] := by rfl

-- coverage: 5.4.135 | odorRestriction | Outside comparisons, only the four lexical triggers change an odor to gandhi, and goods remain gandha.
theorem odorRestriction (x : String) :
    (endings [x] .gandha {} = ["gandhi"] ↔ x ∈ odorWords) ∧
    endings [x] .gandha {sense := .merchandise} = ["gandha"] := by
  refine ⟨?_, rfl⟩
  simp only [endings, binary, smellPlan, Bool.false_eq_true, or_false]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (by decide) (by assumption)

-- coverage: 5.4.136 | traceSense | When gandha means a small amount, gandhi requires no lexical trigger or comparison.
theorem traceSense (x : String) (c : Context) (h : c.sense = .traceAmount) :
    endings [x] .gandha c = ["gandhi"] := by
  simp only [endings, binary, smellPlan, h]
  rfl

-- coverage: 5.4.137 | odorComparison | An odor comparison extends gandhi to every comparison standard in the binary analysis.
theorem odorComparison (x : String) (c : Context)
    (h : c.sense = .odor) (k : c.comparison = true) :
    endings [x] .gandha c = ["gandhi"] := by
  simp only [endings, binary, smellPlan, h, k, or_true, if_true]
  rfl

/-- Compare a single standard across targets. The exception list has
local scope, even though both rules use the same comparison predicate. -/
theorem comparisonBoundary :
    endings ["hastin"] .gandha {comparison := true} = ["gandhi"] ∧
    endings ["hastin"] .pada {comparison := true} = ["pāda"] ∧
    endings ["vyāghra"] .pada {comparison := true} = ["pād"] ∧
    endings ["vyāghra"] .pada {} = ["pāda"] := by decide

-- coverage: 5.4.138 | comparisonLopa | Absent the numeral and su triggers, nonfeminine comparison deletes the final a exactly outside hastyādi.
theorem comparisonLopa (x : String) (hn : x ∉ numerals) (hs : x ≠ "su") :
    endings [x] .pada {comparison := true} = ["pād"] ↔ x ∉ hastyadi := by
  simp only [endings, binary, footPlan, hn, hs, Bool.false_eq_true, false_and,
    true_and, or_false, if_false]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (by decide) (by assumption)

-- coverage: 5.4.139 | listedFeminine | Selected kumbhapadī items require lopa and ṅīp even if already licensed by numeral or comparison.
theorem listedFeminine (x : String) (c : Context)
    (hf : c.feminine = true) (hx : x ∈ kumbhapadi) :
    endings [x] .pada c = ["padī"] := by
  simp only [endings, binary, footPlan, hf, hx, and_self, if_true]
  rfl

-- coverage: 5.4.140 | countOrSu | With no comparison and no feminine suffix, a sampled numeral or su is necessary and sufficient for pād.
theorem countOrSu (x : String) :
    endings [x] .pada {} = ["pād"] ↔ x ∈ numerals ∨ x = "su" := by
  simp only [endings, binary, footPlan, Bool.false_eq_true, false_and,
    false_or, if_false]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (by decide) (by assumption)

/-- Recover the conditioning of lopa directly from the outputs even
after the feminine alternation. The three routes are not disjoint. -/
theorem footDeletion (x : String) (c : Context) :
    "pāda" ∉ endings [x] .pada c ↔
      (c.feminine = true ∧ x ∈ kumbhapadi) ∨
      (c.comparison = true ∧ x ∉ hastyadi) ∨ x ∈ numerals ∨ x = "su" := by
  simp only [endings, binary, footPlan]
  split
  · rename_i h
    exact iff_of_true (by decide) (.inl h)
  · rename_i notListed
    split
    · rename_i h
      split <;> exact iff_of_true (by decide) (.inr h)
    · rename_i none
      exact iff_of_false (by decide) (fun h => h.elim notListed none)

/-- A listed numeral gets obligatory ṅīp. The same effect can override
the exclusion from comparison for a listed feminine with dāsī. -/
theorem listedOverlap :
    endings ["śata"] .pada {} = ["pād"] ∧
    endings ["śata"] .pada {feminine := true} = ["padī"] ∧
    endings ["dvi"] .pada {feminine := true} = ["pād", "padī"] ∧
    endings ["dāsī"] .pada {comparison := true} = ["pāda"] ∧
    endings ["dāsī"] .pada {feminine := true, comparison := true} = ["padī"] := by
  decide

/-- Negative controls for optionality, agreement of repeated members,
the one-member requirement, and interpreting gandha as wares. -/
theorem negativeControls :
    endings ["bahu"] .hali {} = ["hali"] ∧
    endings ["parama", "sva"] .dharma {} = ["dharma"] ∧
    endings ["patita"] .jambha {} = ["jambha"] ∧
    endings ["dakṣiṇa"] .irma {} = ["īrma"] ∧
    endings ["keśa"] .kaca {action := .mutualGrasp} = ["kaca"] ∧
    endings ["dvi"] .danda {} = ["daṇḍa"] ∧
    endings ["su"] .gandha {sense := .merchandise} = ["gandha"] := by
  decide

end Panini.Batch.B121
