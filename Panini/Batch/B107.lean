import Std

/-!
# Possessive taddhitas, Aṣṭādhyāyī 5.2.100–119

Sources for the divisions and the examples:
* The project's 3983-rule text, 5.2.100–119, including the expanded readings
  in the data at https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
* Kāśikāvṛtti, ad 5.2.100–119, especially its contrasts at 107, 109, 112,
  115, 118 and 119. https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/द्वितीयः_पादः
* Vasu on [5.2.101](https://vedicreader.com/v/s/5.2.101) and
  [5.2.118](https://vedicreader.com/v/s/5.2.118). We follow the project's
  three bases for 101, omitting the vārttika extension to vṛtti. For 118
  the short-a condition follows the Kāśikā reading.

All queries assume the possessive or locative relation of 5.2.94. Each
function enumerates contributions of the stated rule family on its own
domain. An empty result says that the family contributed no analysis.
The lists do not exhaust the grammar. Inputs are normalized IAST stems,
semantic readings, or already segmented compound members. Outputs are
unaccented stems before inflection. The small realization functions model
only the changes needed by the tested examples, including vowel lengthening
before vala (6.3.118). They are not a general phonology or a full gaṇapāṭha.
-/

namespace Panini.Batch.B107

-- coverage: 5.2.100 | threeGanas | Pairs sampled members of the three ganas with sha, na and ilac alongside matup.
-- coverage: 5.2.101 | retroflexAlternatives | Grades the three long-a bases and retains the overlapping picchadi analysis of prajna.
-- coverage: 5.2.102 | tapasAndThousand | Distributes vini and ini separately and excludes than from this sahasra paradigm.
-- coverage: 5.2.103 | sharedGrade | Adds an to both tapas and sahasra without losing either earlier analysis.
-- coverage: 5.2.104 | sandAndGravel | Carries an to sikata and sharkara for non-regions.
-- coverage: 5.2.105 | regionExpansion | Adds elision, ilac and matup in the region reading and preserves an.
-- coverage: 5.2.106 | raisedTeeth | Derives dantura for protruding teeth and contrasts plain possession.
-- coverage: 5.2.107 | raReadings | Tests four conventional ra collocations and excludes the two vessel readings.
-- coverage: 5.2.108 | fixedMa | Forms the two lexicalized ma stems with no matup alternant.
-- coverage: 5.2.109 | hairAlternatives | Adds va to the three regular possessive alternatives of kesha.
-- coverage: 5.2.110 | nameVa | Gates va on naming for long-i gandi and ajaga.
-- coverage: 5.2.111 | pairedIra | Distinguishes iran and irac by base despite identical visible endings.
-- coverage: 5.2.112 | valaReadings | Computes four contextual vala stems including i lengthening and rejects a dusty village.
-- coverage: 5.2.113 | nameVala | Forms dantavala and shikhavala with a long vowel only in this naming branch.
-- coverage: 5.2.114 | fixedForms | Five designated stems from urj, go and mala, including the shared as augment.
-- coverage: 5.2.115 | shortA_iff | Short final a and possession gate ini and than for otherwise eligible ordinary bases.
-- coverage: 5.2.116 | riceExtensions | Extends ini and than to vrihi and maya and restricts shikha to ini alongside matup.
-- coverage: 5.2.117 | bellyAlternatives | Adds ilac to the regular possessive choices on tunda and udara.
-- coverage: 5.2.118 | obligatoryCompound | Two-member eka or go compounds ending in short a take only thanj in this family.
-- coverage: 5.2.119 | coinCompound | Analyzes nishka followed by shata or sahasra and rejects an extra prior member.

inductive Operation where
  | sha | na | ilac | nna | vini | ini | an | lup | matup
  | urac | ra | ma | va | iran | irac | valac | than | thanj
  | mini | inac | imasac
  deriving Repr, DecidableEq

/-- A final sound is removed only when it belongs to the specified set. -/
def trimFinal (w : String) (cs : List Char) : String :=
  match w.toList.getLast? with
  | some c => if c ∈ cs then String.mk w.toList.dropLast else w
  | none => w

/-- Initial vṛddhi on the tested inputs. The first vowel there is a, e, i or o. -/
def grade : List Char → List Char
  | [] => []
  | 'a' :: cs => 'ā' :: cs
  | 'i' :: cs | 'e' :: cs => 'a' :: 'i' :: cs
  | 'o' :: cs => 'a' :: 'u' :: cs
  | c :: cs => c :: grade cs

def beforeVala (w : String) : String :=
  match w.toList.getLast? with
  | some 'i' => String.mk w.toList.dropLast ++ "ī"
  | some 'a' => String.mk w.toList.dropLast ++ "ā"
  | _ => w

/-- Distinguish the morphological operation from its visible realization.
For example, ṭhan and ṭhañ both end in -ika, but only ṭhañ grades the base.
The zero operation lup returns the input without deciding which affix was lost. -/
def realize (w : String) : Operation → String
  | .sha => trimFinal w ['n'] ++ "śa"
  | .na => trimFinal w ['n'] ++ "na"
  | .ilac => trimFinal w ['a','ā'] ++ "ila"
  | .nna | .an => String.mk (grade (trimFinal w ['a','ā']).toList) ++ "a"
  | .vini => w ++ "vin"
  | .ini => trimFinal w ['a','ā','i'] ++ "in"
  | .lup => w
  | .matup =>
      let b := trimFinal w ['n']
      if b.toList.getLast? = some 'i' then b ++ "mat" else b ++ "vat"
  | .urac => trimFinal w ['a'] ++ "ura"
  | .ra => w ++ "ra"
  | .ma => w ++ "ma"
  | .va => w ++ "va"
  | .iran | .irac => trimFinal w ['a'] ++ "īra"
  | .valac => beforeVala w ++ "vala"
  | .than => trimFinal w ['a','ā','i'] ++ "ika"
  | .thanj => String.mk (grade (trimFinal w ['a']).toList) ++ "ika"
  | .mini => w ++ "min"
  | .inac => trimFinal w ['a'] ++ "ina"
  | .imasac => trimFinal w ['a'] ++ "īmasa"

def stems (w : String) (ops : List Operation) : List String := ops.map (realize w)

theorem stems_iff (w x : String) (ops : List Operation) :
    x ∈ stems w ops ↔ ∃ op ∈ ops, realize w op = x := by
  simp [stems]

/-- Independent matches can both contribute. In particular prajñā occurs
both in the picchādi list and in the next sūtra. -/
def offer {α : Type} [DecidableEq α] (x : α) (domain : List α)
    (ops : List Operation) : List Operation :=
  if x ∈ domain then ops else []

theorem mem_offer {α : Type} [DecidableEq α] (x : α) (domain : List α)
    (ops : List Operation) (op : Operation) :
    op ∈ offer x domain ops ↔ x ∈ domain ∧ op ∈ ops := by
  by_cases h : x ∈ domain <;> simp [offer, h]

def groups (w : String) : List Operation :=
  offer w ["loman", "roman"] [.sha] ++
  offer w ["pāman", "vāman"] [.na] ++
  offer w ["piccha", "uras", "prajñā"] [.ilac] ++
  offer w ["prajñā", "śraddhā", "arcā"] [.nna]

def withMatup (ops : List Operation) : List Operation :=
  if ops.isEmpty then [] else ops ++ [.matup]

def firstStems (w : String) := stems w (withMatup (groups w))

theorem threeGanas :
    firstStems "loman" = ["lomaśa", "lomavat"] ∧
    firstStems "pāman" = ["pāmana", "pāmavat"] ∧
    firstStems "piccha" = ["picchila", "picchavat"] ∧
    firstStems "uras" = ["urasila", "urasvat"] := by decide

theorem retroflexAlternatives :
    firstStems "prajñā" = ["prajñila", "prājña", "prajñāvat"] ∧
    firstStems "śraddhā" = ["śrāddha", "śraddhāvat"] ∧
    firstStems "arcā" = ["ārca", "arcāvat"] ∧
    firstStems "vṛtti" = [] := by decide

theorem retroflex_iff (w : String) :
    .nna ∈ groups w ↔ w = "prajñā" ∨ w = "śraddhā" ∨ w = "arcā" := by
  simp [groups, mem_offer]

/-! 102–105. In this family retain the two paired affixes, the extension
with aṇ, and the four choices expressly given for a region in the Kāśikā.
We do not infer a general absence of matup in other contexts. -/
def paired (w : String) : List Operation :=
  offer w ["tapas"] [.vini] ++ offer w ["sahasra"] [.ini]

def mineral (w : String) : Prop := w ∈ ["sikatā", "śarkarā"]

def graded (w : String) (region : Bool) : List Operation :=
  paired w ++ offer w ["tapas", "sahasra"] [.an] ++
  offer w ["sikatā", "śarkarā"]
    ([.an] ++ if region then [.lup, .ilac, .matup] else [])

theorem tapasAndThousand :
    paired "tapas" = [.vini] ∧ paired "sahasra" = [.ini] ∧
    .than ∉ graded "sahasra" false ∧ .vini ∉ graded "sahasra" false := by decide

theorem sharedGrade (region : Bool) :
    stems "tapas" (graded "tapas" region) = ["tapasvin", "tāpasa"] ∧
    stems "sahasra" (graded "sahasra" region) = ["sahasrin", "sāhasra"] := by
  cases region <;> decide

theorem sandAndGravel :
    stems "sikatā" (graded "sikatā" false) = ["saikata"] ∧
    stems "śarkarā" (graded "śarkarā" false) = ["śārkara"] := by decide

theorem regionExpansion (w : String) (region : Bool) :
    (.lup ∈ graded w region ↔ mineral w ∧ region = true) ∧
    (.ilac ∈ graded w region ↔ mineral w ∧ region = true) ∧
    (.an ∈ graded w region ↔ .an ∈ graded w false) := by
  cases region <;> simp [graded, paired, mem_offer, mineral]

theorem regionStems :
    stems "sikatā" (graded "sikatā" true) =
      ["saikata", "sikatā", "sikatila", "sikatāvat"] ∧
    stems "śarkarā" (graded "śarkarā" true) =
      ["śārkara", "śarkarā", "śarkarila", "śarkarāvat"] := by decide

/-! 106–113. For ra and valac the intended referent matters. A vessel
containing honey and a village containing dust deliberately fail the
respective collocation tests. Here the referents are a sample only. -/
inductive Referent where
  | field | wood | animal | jaggery | vessel
  | woman | householder | distiller | king | village
  deriving Repr, DecidableEq

def contextual (w : String) (r : Referent) : List Operation :=
  offer (w,r) [("ūṣa", .field), ("suṣi", .wood), ("muṣka", .animal),
    ("madhu", .jaggery)] [.ra] ++
  offer (w,r) [("rajas", .woman), ("kṛṣi", .householder), ("āsuti", .distiller),
    ("pariṣad", .king)] [.valac]

def contextualStems (w : String) (r : Referent) := stems w (contextual w r)

theorem raReadings :
    contextualStems "ūṣa" .field = ["ūṣara"] ∧
    contextualStems "suṣi" .wood = ["suṣira"] ∧
    contextualStems "muṣka" .animal = ["muṣkara"] ∧
    contextualStems "madhu" .jaggery = ["madhura"] ∧
    contextualStems "ūṣa" .vessel = [] ∧
    contextualStems "madhu" .vessel = [] := by decide

theorem valaReadings :
    contextualStems "rajas" .woman = ["rajasvala"] ∧
    contextualStems "kṛṣi" .householder = ["kṛṣīvala"] ∧
    contextualStems "āsuti" .distiller = ["āsutīvala"] ∧
    contextualStems "pariṣad" .king = ["pariṣadvala"] ∧
    contextualStems "rajas" .village = [] := by decide

def lexical (w : String) : List Operation :=
  offer w ["dyu", "dru"] [.ma] ++
  offer w ["kāṇḍa"] [.iran] ++ offer w ["aṇḍa"] [.irac]

theorem fixedMa :
    stems "dyu" (lexical "dyu") = ["dyuma"] ∧
    stems "dru" (lexical "dru") = ["druma"] ∧
    .matup ∉ lexical "dyu" ∧ .matup ∉ lexical "dru" := by decide

theorem pairedIra :
    lexical "kāṇḍa" = [.iran] ∧ lexical "aṇḍa" = [.irac] ∧
    stems "kāṇḍa" (lexical "kāṇḍa") = ["kāṇḍīra"] ∧
    stems "aṇḍa" (lexical "aṇḍa") = ["aṇḍīra"] := by decide

theorem ira_same_spelling (w : String) : realize w .iran = realize w .irac := rfl

inductive Reading where
  | plain | protruding | designation
  deriving Repr, DecidableEq

def conditioned (w : String) : Reading → List Operation
  | .plain => offer w ["danta"] [.matup]
  | .protruding => offer w ["danta"] [.urac]
  | .designation => offer w ["gāṇḍī", "ajaga"] [.va] ++
                    offer w ["danta", "śikhā"] [.valac]

theorem raisedTeeth :
    stems "danta" (conditioned "danta" .protruding) = ["dantura"] ∧
    stems "danta" (conditioned "danta" .plain) = ["dantavat"] ∧
    conditioned "śikhā" .protruding = [] := by decide

theorem nameVa (w : String) (r : Reading) :
    .va ∈ conditioned w r ↔ r = .designation ∧ (w = "gāṇḍī" ∨ w = "ajaga") := by
  cases r <;> simp [conditioned, mem_offer]

theorem nameVala (w : String) (r : Reading) :
    .valac ∈ conditioned w r ↔ r = .designation ∧ (w = "danta" ∨ w = "śikhā") := by
  cases r <;> simp [conditioned, mem_offer]

theorem designations :
    stems "gāṇḍī" (conditioned "gāṇḍī" .designation) = ["gāṇḍīva"] ∧
    stems "ajaga" (conditioned "ajaga" .designation) = ["ajagava"] ∧
    stems "danta" (conditioned "danta" .designation) = ["dantāvala"] ∧
    stems "śikhā" (conditioned "śikhā" .designation) = ["śikhāvala"] := by decide

/-- 114. Only the lexicalized designation branch, with the augment of ūrj
inserted once before choosing either suffix. The first three items of the
sūtra and additional gender or accent behavior are outside this model. -/
def exceptional (w : String) (r : Reading) : List String :=
  if r = .designation then
    if w = "ūrj" then stems (w ++ "as") [.vini, .valac]
    else if w = "go" then stems w [.mini]
    else if w = "mala" then stems w [.inac, .imasac]
    else []
  else []

theorem fixedForms :
    exceptional "ūrj" .designation = ["ūrjasvin", "ūrjasvala"] ∧
    exceptional "go" .designation = ["gomin"] ∧
    exceptional "mala" .designation = ["malina", "malīmasa"] ∧
    exceptional "ūrj" .plain = [] := by decide

/-! 109 and 115–117. The ordinary branch assumes a base free of other
restrictions, in particular the monosyllabic, kṛt and class-name exclusions
discussed at 115. For śikhā follow the ini-only subdivision at 116. -/
inductive Relation where
  | possessor | locus
  deriving Repr, DecidableEq

def ordinary (w : String) (r : Relation) : List Operation :=
  if w.toList.getLast? = some 'a' ∧ r = .possessor
  then [.ini, .than, .matup] else [.matup]

theorem shortA_iff (w : String) (r : Relation) :
    (.ini ∈ ordinary w r ↔ w.toList.getLast? = some 'a' ∧ r = .possessor) ∧
    (.than ∈ ordinary w r ↔ w.toList.getLast? = some 'a' ∧ r = .possessor) ∧
    .matup ∈ ordinary w r := by
  unfold ordinary
  split <;> simp_all

theorem ordinaryContrast :
    stems "daṇḍa" (ordinary "daṇḍa" .possessor) = ["daṇḍin", "daṇḍika", "daṇḍavat"] ∧
    ordinary "daṇḍa" .locus = [.matup] ∧ ordinary "śraddhā" .possessor = [.matup] := by
  decide

/-- Selected possessive uses only. The repeated anyatarasyām at 109
permits the ordinary ini and ṭhan alongside va and matup. -/
def expanded (w : String) : List Operation :=
  offer w ["keśa"] [.va] ++ offer w ["tunda", "udara"] [.ilac] ++
  (if w ∈ ["vrīhi", "māyā"] then [.ini, .than, .matup]
   else if w = "śikhā" then [.ini, .matup]
   else ordinary w .possessor)

theorem hairAlternatives :
    expanded "keśa" = .va :: ordinary "keśa" .possessor ∧
    stems "keśa" (expanded "keśa") = ["keśava", "keśin", "keśika", "keśavat"] := by
  decide

theorem riceExtensions :
    ordinary "vrīhi" .possessor = [.matup] ∧
    stems "vrīhi" (expanded "vrīhi") = ["vrīhin", "vrīhika", "vrīhimat"] ∧
    stems "māyā" (expanded "māyā") = ["māyin", "māyika", "māyāvat"] ∧
    expanded "śikhā" = [.ini, .matup] := by decide

theorem bellyAlternatives :
    stems "tunda" (expanded "tunda") = ["tundila", "tundin", "tundika", "tundavat"] ∧
    stems "udara" (expanded "udara") = ["udarila", "udarin", "udarika", "udaravat"] ∧
    .ilac ∉ expanded "daṇḍa" := by decide

/-! 118–119. Inputs are licensed two-member compounds without an intervening
sound change. At 118 the singleton branch suppresses matup and ordinary
ini/ṭhan. At 119 only the ṭhañ contribution is being tested. -/
def compound (parts : List String) : List Operation :=
  match parts with
  | [x, y] =>
    if (x ∈ ["eka", "go"] ∧ y.toList.getLast? = some 'a') ∨
       (x = "niṣka" ∧ y ∈ ["śata", "sahasra"]) then [.thanj] else []
  | _ => []

def compoundStems (parts : List String) := stems (String.join parts) (compound parts)

theorem obligatoryCompound (x y : String) (h : x ∈ ["eka", "go"]) :
    compound [x, y] = (if y.toList.getLast? = some 'a' then [.thanj] else []) ∧
    .matup ∉ compound [x, y] ∧ .than ∉ compound [x, y] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp [compound] <;> split <;> simp

theorem firstMembers :
    compoundStems ["eka", "śata"] = ["aikaśatika"] ∧
    compoundStems ["go", "sahasra"] = ["gausahasrika"] ∧
    compound ["eka", "viṃśati"] = [] := by decide

theorem coinCompound (y : String) :
    (.thanj ∈ compound ["niṣka", y] ↔ y = "śata" ∨ y = "sahasra") ∧
    compound ["suvarṇa", "niṣka", y] = [] := by
  simp [compound]

theorem coinStems :
    compoundStems ["niṣka", "śata"] = ["naiṣkaśatika"] ∧
    compoundStems ["niṣka", "sahasra"] = ["naiṣkasahasrika"] ∧
    compoundStems ["śata", "niṣka"] = [] := by decide

end Panini.Batch.B107
