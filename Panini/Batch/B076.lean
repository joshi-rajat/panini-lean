import Std

/-!
# Place names and the shift to śeṣa, 4.2.73–92

Text and numbering follow ashtadhyayi-com/data at 1ad4bfdf66bf73763e4be689d37382e46288bfe4.
The model uses the Kāśikāvṛtti and Bālamanoramā on 4.2.67–93, especially
the cases of the four meanings, the two banks at 74, the exception to
river matup at 77, the overlapping gaṇas at 80, and the six forms at 83.
References by final rule number in the page URLs

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.70.htm
* https://sanskritvidya.com/panini/4/2/73
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.74.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.76.htm
* https://sanskritvidya.com/panini/4/2/77
* https://sanskritvidya.com/panini/4/2/80
* https://sanskritvidya.com/panini/4/2/83
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.85.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.88.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.91.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.92.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.93.htm

The caller supplies a semantically possible relation and an intended
established name. The finite lexica sample those conventions, in particular
where lup and river matup are possible. Input is a stem in lower-case IAST.
Only the examples' morphophonology is intended. No general derivation of
accent, case endings, productive compounds, or arbitrary rule conflicts.
Outputs are uninflected stems. The different analyses remain available even
when they give the same unaccented spelling. Order does not rank alternatives.
-/

namespace Panini.Batch.B076

inductive Bank where
  | north | south | elsewhere
  deriving DecidableEq

inductive Region where
  | sauvira | salva | east | elsewhere
  deriving DecidableEq

inductive Site where
  | well (bankOfVipash : Bank)
  | town (region : Region) (feminine : Bool)
  | river | janapada | other
  deriving DecidableEq

inductive Affix where
  | aN | aNj
  | vuNj | chaN | ka | Thac | ila | sa | ini | ra | DhaNj | Nya | ya | phak
  | phiNj | iNj | Njya | kak | Thak
  | cha | matup | Dmatup | Dvalac | valac
  deriving DecidableEq

/-- Keep the underlying affix under lup. Kuk is an operation on the base. -/
inductive Plan where
  | add (a : Affix)
  | lup (a : Affix)
  | kukCha
  deriving DecidableEq

/-! ## Selection before the later lexical additions

The vowel count treats ai and au as single vowels. The final-member test
assumes final written roṇī is a whole member. The penultimate sound is
tested on the vowel-final examples, with kh distinct from k. The matup
bases of 4.2.72 are outside this sample.
-/

def vowelCount : List Char → Nat
  | [] => 0
  | 'a' :: 'u' :: rest | 'a' :: 'i' :: rest => 1 + vowelCount rest
  | c :: rest =>
    if "aāiīuūṛṝḷeo".toList.contains c then 1 + vowelCount rest else vowelCount rest

def uFinal (s : String) : Bool :=
  match s.toList.reverse with
  | 'u' :: 'a' :: _ => false
  | 'u' :: _ | 'ū' :: _ => true
  | _ => false

def kPenult (s : String) : Bool :=
  match s.toList.reverse with
  | 'i' :: 'a' :: 'k' :: _ | 'u' :: 'a' :: 'k' :: _ => true
  | _ :: 'k' :: _ => true
  | _ => false

def suvastuGroup : List String := ["suvāstu", "varṇu", "bhaṇḍu", "khaṇḍu", "śikhaṇḍin"]

def roniFinal (s : String) : Bool :=
  s.toList.reverse.take 4 == ['ī', 'ṇ', 'o', 'r']

def restoreAN (s : String) : Bool :=
  suvastuGroup.contains s || roniFinal s || kPenult s

def lexicalANj (s : String) : Bool :=
  uFinal s || ["saṅkala", "puṣkala", "sudatta", "subhūta", "palāśa"].contains s

def siteANj (s : String) : Site → Bool
  | .well b => decide (3 ≤ vowelCount s.toList) || b == .north
  | .town r f => f && r != .elsewhere
  | _ => false

def ordinary (s : String) (p : Site) : Affix :=
  if restoreAN s then .aN
  else if lexicalANj s || siteANj s p then .aNj
  else .aN

-- coverage: 4.2.73 | wellThreshold | Exact three-vowel threshold for ordinary wells outside the north bank and independent lexical triggers.
theorem wellThreshold (s : String) (b : Bank) (hb : b ≠ .north)
    (h₁ : restoreAN s = false) (h₂ : lexicalANj s = false) :
    ordinary s (.well b) = .aNj ↔ 3 ≤ vowelCount s.toList := by
  simp [ordinary, siteANj, h₁, h₂, hb]

-- coverage: 4.2.74 | northernWell | North bank removes the vowel threshold in the absence of aṇ exceptions.
theorem northernWell (s : String) (h : restoreAN s = false) :
    ordinary s (.well .north) = .aNj := by
  simp [ordinary, siteANj, h]

-- coverage: 4.2.75 | beyondWells | The two initial gaṇa members take añ in the ordinary layer for every site, including non-wells.
theorem beyondWells (p : Site) :
    ordinary "saṅkala" p = .aNj ∧ ordinary "puṣkala" p = .aNj := by
  constructor <;> rfl

-- coverage: 4.2.76 | feminineRegions | In the ordinary town branch both feminine gender and membership in the three regions are necessary when lexical triggers are absent.
theorem feminineRegions (s : String) (r : Region) (f : Bool)
    (h₁ : restoreAN s = false) (h₂ : lexicalANj s = false) :
    ordinary s (.town r f) = .aNj ↔
      f = true ∧ (r = .sauvira ∨ r = .salva ∨ r = .east) := by
  cases r <;> cases f <;> simp [ordinary, siteANj, h₁, h₂]

-- coverage: 4.2.78 | roniOverride | The aṇ exception applies equally to a bare or compound-final roṇī under the stated segmentation convention.
theorem roniOverride (front : List Char) (p : Site) :
    ordinary (String.mk (front ++ ['r', 'o', 'ṇ', 'ī'])) p = .aN := by
  have h : roniFinal (String.mk (front ++ ['r', 'o', 'ṇ', 'ī'])) = true := by
    change ((front ++ ['r', 'o', 'ṇ', 'ī']).reverse.take 4 == ['ī', 'ṇ', 'o', 'r']) = true
    rw [List.reverse_append]
    rfl
  simp [ordinary, restoreAN, h]

-- coverage: 4.2.79 | kOverrides | Penultimate k defeats both final-u and well conditions for añ in the ordinary layer.
theorem kOverrides (s : String) (p : Site) (h : kPenult s = true) :
    ordinary s p = .aN := by
  simp [ordinary, restoreAN, h]

/-! ## The two parallel sequences of 4.2.80

All seventeen heads and selected further members. The sixth affix follows
the sūtrapāṭha and Bālamanoramā reading sa. For śarkarā the two gaṇa
affixes are those explicitly counted at 4.2.83, despite the extra entry
in some lists at 4.2.80. The two kumuda rows are independent.
-/

def groups : List (List String) := [
  ["arīhaṇa", "drughaṇa", "śirīṣa"], ["kṛśāśva", "ariṣṭa"],
  ["ṛśya", "nyagrodha"], ["kumuda", "śarkarā", "śirīṣa", "nyagrodha"],
  ["kāśa", "vāśa", "tṛṇa"], ["tṛṇa", "naḍa", "bala"],
  ["prekṣā", "halakā", "nyagrodha"], ["aśman"], ["sakhi", "sakhidatta"],
  ["saṅkāśa"], ["bala", "kula"], ["pakṣa", "tuṣa"], ["karṇa", "vasiṣṭha"],
  ["sutaṅgama", "municitta"], ["pragadin", "magadin"],
  ["varāha", "śarkarā", "śirīṣa"], ["kumuda", "gomatha"]]

def parallels : List Affix := [
  .vuNj, .chaN, .ka, .Thac, .ila, .sa, .ini, .ra, .DhaNj,
  .Nya, .ya, .phak, .phiNj, .iNj, .Njya, .kak, .Thak]

def gaNaAffixes (s : String) : List Affix :=
  ((groups.zip parallels).filter (fun row => row.1.contains s)).map Prod.snd

theorem parallelLengths : groups.length = 17 ∧ parallels.length = 17 := by decide

-- coverage: 4.2.80 | parallelLookup | All matching rows of seventeen positionally paired sample classes contribute, including overlaps.
theorem parallelLookup (s : String) (a : Affix) :
    a ∈ gaNaAffixes s ↔ ∃ row ∈ groups.zip parallels, s ∈ row.1 ∧ row.2 = a := by
  simp [gaNaAffixes]

theorem repeatedHeads :
    gaNaAffixes "kumuda" = [.Thac, .Thak] ∧
    gaNaAffixes "nyagrodha" = [.ka, .Thac, .ini] := by decide

/-! ## Subsequent operations on the same names

The samples of madhu, utkara and naḍa are kept separate to allow competing
analyses. The town and other locality examples include the open varaṇa class.
For janapadas, the name convention is taken from the positive and negative
examples at 4.2.81. Unknown janapada and river names yield no analysis.
-/

def extra (s : String) : List Plan :=
  (gaNaAffixes s).map Plan.add ++
  (if s == "śarkarā" then [.add .Thak, .add .cha] else []) ++
  (if ["madhu", "bisa", "sthāṇu", "ikṣu", "veṇu"].contains s then [.add .matup] else []) ++
  (if ["kumuda", "naḍa", "vetasa"].contains s then [.add .Dmatup] else []) ++
  (if ["naḍa", "śāda"].contains s then [.add .Dvalac] else []) ++
  (if s == "śikhā" then [.add .valac] else []) ++
  (if ["utkara", "śaphara", "pippala", "arka"].contains s then [.add .cha] else []) ++
  (if ["naḍa", "bilva", "veṇu", "vetra", "vetasa", "tṛṇa", "ikṣu", "kāṣṭha",
       "kapota", "kruñcā", "takṣan"].contains s then [.kukCha] else [])

def plans (s : String) (p : Site) : List Plan :=
  let a := ordinary s p
  match p with
  | .river =>
    if suvastuGroup.contains s then [.add .aN]
    else if ["udumbara", "maśaka", "puṣkara", "ikṣu", "dru"].contains s then [.add .matup]
    else []
  | .janapada =>
    if ["pañcāla", "kuru", "matsya", "aṅga", "vaṅga", "magadha"].contains s then [.lup a]
    else if ["udumbara", "vidiśā"].contains s then [.add a]
    else []
  | _ =>
    let more := extra s
    if ["varaṇa", "śṛṅgī", "śālmali", "śirīṣa", "kāñcī"].contains s then .lup a :: more
    else if s == "śarkarā" then .lup a :: .add a :: more
    else if more.isEmpty then [.add a] else more

-- coverage: 4.2.77 | suvastuException | Sampled members override river matup and the ordinary final-u and well triggers.
theorem suvastuException (s : String) (h : s ∈ suvastuGroup) (p : Site) :
    plans s .river = [.add .aN] ∧ ordinary s p = .aN := by
  simp [plans, ordinary, restoreAN, h]

-- coverage: 4.2.81 | districtNames | Janapada elision retains the underlying analysis for two conventional names and fails for the two counterexamples.
theorem districtNames :
    plans "pañcāla" .janapada = [.lup .aN] ∧ plans "kuru" .janapada = [.lup .aNj] ∧
    plans "udumbara" .janapada = [.add .aN] ∧ plans "vidiśā" .janapada = [.add .aN] := by
  decide

-- coverage: 4.2.82 | localElision | Varaṇa elision extends to town names and leaves three special śirīṣa options intact.
theorem localElision :
    plans "varaṇa" (.town .elsewhere false) = [.lup .aN] ∧
    plans "śirīṣa" .other = [.lup .aN, .add .vuNj, .add .Thac, .add .kak] := by
  constructor <;> rfl

-- coverage: 4.2.83 | optionalOrdinary | Śarkarā retains both ordinary aṇ outcomes and four audible special affixes.
theorem optionalOrdinary :
    plans "śarkarā" .other =
      [.lup .aN, .add .aN, .add .Thac, .add .kak, .add .Thak, .add .cha] := by
  decide

/-! ## Realizing the sample stems

The helpers combine the effects of vṛddhi, final-vowel deletion and
suffix replacement for these examples. The ḍ-marked affixes here follow
a-final bases. Simple matup and ḍmatup have different base operations.
For 4.2.91 the Kāśikā and Bālamanoramā supply the additional changes
for kruñcā and takṣan. The river example with long ā follows the Nyāsa
on 4.2.85. Gender marking is limited to the illustrated affixes.
-/

def raiseFirst : List Char → List Char
  | [] => []
  | 'a' :: 'i' :: cs => 'a' :: 'i' :: cs
  | 'a' :: 'u' :: cs => 'a' :: 'u' :: cs
  | 'a' :: cs | 'ā' :: cs => 'ā' :: cs
  | 'i' :: cs | 'ī' :: cs | 'e' :: cs => 'a' :: 'i' :: cs
  | 'u' :: cs | 'ū' :: cs | 'o' :: cs => 'a' :: 'u' :: cs
  | 'ṛ' :: cs | 'ṝ' :: cs => 'ā' :: 'r' :: cs
  | 'ḷ' :: cs => 'ā' :: 'l' :: cs
  | c :: cs => c :: raiseFirst cs

def strip (s : String) : String := String.mk s.toList.dropLast
def strong (s : String) : String := String.mk (raiseFirst s.toList)

def aStem (s : String) : String :=
  let t := strong s
  match t.toList.reverse with
  | 'u' :: _ | 'ū' :: _ => strip t ++ "ava"
  | 'a' :: _ | 'ā' :: _ | 'i' :: _ | 'ī' :: _ => strip t ++ "a"
  | _ => t ++ "a"

def withKuk (s : String) : String :=
  let t := if s == "kruñcā" then strip s ++ "a"
           else if s == "takṣan" then strip s else s
  t ++ "k"

def attach (s : String) : Affix → String
  | .aN | .aNj => aStem s
  | .vuNj | .kak => strip (strong s) ++ "aka"
  | .chaN => strip (strong s) ++ "īya"
  | .ka => s ++ "ka"
  | .Thac => strip s ++ "ika"
  | .ila => strip s ++ "ila"
  | .sa => s ++ "sa"
  | .ini => strip s ++ "in"
  | .ra => strip s ++ "ra"
  | .DhaNj => strip (strong s) ++ "eya"
  | .Nya => strip (strong s) ++ "ya"
  | .ya => strip s ++ "ya"
  | .phak => strip (strong s) ++ "āyaṇa"
  | .phiNj => strip (strong s) ++ "āyani"
  | .iNj => strip (strong s) ++ "i"
  | .Njya => strip (strip (strong s)) ++ "ya"
  | .Thak => strip (strong s) ++ "ika"
  | .cha => strip s ++ "īya"
  | .matup =>
    if uFinal s then s ++ "mat"
    else if 3 ≤ vowelCount s.toList then strip s ++ "āvat"
    else s ++ "vat"
  | .Dmatup => strip s ++ "vat"
  | .Dvalac => strip s ++ "vala"
  | .valac => s ++ "vala"

def feminine : Site → Bool
  | .river | .town _ true => true
  | _ => false

def realize (s : String) (p : Site) : Plan → String
  | .lup _ => s
  | .kukCha => withKuk s ++ "īya"
  | .add a =>
    let t := attach s a
    if feminine p then
      match a with
      | .aN | .aNj => strip t ++ "ī"
      | .matup => t ++ "ī"
      | _ => t
    else t

def forms (s : String) (p : Site) : List String :=
  (plans s p).map (realize s p)

theorem lupIdentity (s : String) (p : Site) (a : Affix) :
    realize s p (.lup a) = s := rfl

theorem sameSpelling (s : String) (p : Site) :
    realize s p (.add .aN) = realize s p (.add .aNj) := rfl

theorem wellContrast :
    plans "datta" (.well .north) = [.add .aNj] ∧
    plans "datta" (.well .south) = [.add .aN] ∧
    forms "datta" (.well .south) = ["dātta"] ∧
    forms "dīrghavaratra" (.well .south) = ["dairghavaratra"] := by
  repeat' apply And.intro
  all_goals rfl

theorem townExamples :
    forms "saṅkala" .other = ["sāṅkala"] ∧
    forms "puṣkala" .other = ["pauṣkala"] ∧
    forms "kakanda" (.town .east true) = ["kākandī"] ∧
    ordinary "kakanda" (.town .east false) = .aN ∧
    ordinary "kakanda" (.town .elsewhere true) = .aN := by
  repeat' apply And.intro
  all_goals rfl

theorem restoredStems :
    forms "roṇī" (.well .north) = ["rauṇa"] ∧
    forms "ajakaroṇī" (.well .south) = ["ājakaroṇa"] ∧
    plans "kṛkavāku" (.well .north) = [.add .aN] ∧
    forms "kṛkavāku" (.well .north) = ["kārkavākava"] ∧
    forms "śikhaṇḍin" (.well .south) = ["śaikhaṇḍina"] ∧
    kPenult "śikhā" = false := by
  repeat' apply And.intro
  all_goals rfl

/-- One representative of every paired row, including two outcomes for
kumuda. This tests the visible exponent independently of the lookup test. -/
def groupStems (s : String) : List String := (gaNaAffixes s).map (attach s)

theorem classStems :
    groupStems "arīhaṇa" = ["ārīhaṇaka"] ∧
    groupStems "kṛśāśva" = ["kārśāśvīya"] ∧
    groupStems "ṛśya" = ["ṛśyaka"] ∧
    groupStems "kumuda" = ["kumudika", "kaumudika"] ∧
    groupStems "kāśa" = ["kāśila"] ∧
    groupStems "tṛṇa" = ["tṛṇila", "tṛṇasa"] ∧
    groupStems "prekṣā" = ["prekṣin"] ∧
    groupStems "aśman" = ["aśmara"] ∧
    groupStems "sakhi" = ["sākheya"] ∧
    groupStems "saṅkāśa" = ["sāṅkāśya"] ∧
    groupStems "bala" = ["balasa", "balya"] ∧
    groupStems "pakṣa" = ["pākṣāyaṇa"] ∧
    groupStems "karṇa" = ["kārṇāyani"] ∧
    groupStems "sutaṅgama" = ["sautaṅgami"] ∧
    groupStems "pragadin" = ["prāgadya"] ∧
    groupStems "varāha" = ["vārāhaka"] := by
  repeat' apply And.intro
  all_goals rfl

-- coverage: 4.2.84 | sixStems | Ṭhak and cha add two distinct forms beyond the two gaṇa and two ordinary śarkarā outcomes.
theorem sixStems :
    forms "śarkarā" .other =
      ["śarkarā", "śārkara", "śarkarika", "śārkaraka", "śārkarika", "śarkarīya"] := by
  rfl

-- coverage: 4.2.85 | riverContrast | Sample conventional rivers take matup even after u, except for the suvāstu group.
theorem riverContrast :
    forms "ikṣu" .river = ["ikṣumatī"] ∧ forms "udumbara" .river = ["udumbarāvatī"] ∧
    forms "suvāstu" .river = ["sauvāstavī"] ∧ plans "bhagīratha" .river = [] := by
  repeat' apply And.intro
  all_goals rfl

-- coverage: 4.2.86 | nonRiverMatup | Madhu and bisa take simple matup outside river naming, with distinct visible exponents.
theorem nonRiverMatup :
    forms "madhu" .other = ["madhumat"] ∧ forms "bisa" .other = ["bisavat"] ∧
    plans "udumbara" .other = [.add .aN] := by
  repeat' apply And.intro
  all_goals rfl

-- coverage: 4.2.87 | threeTruncated | All three bases drop final a under ḍmatup and keep their independent alternatives.
theorem threeTruncated :
    forms "kumuda" .other = ["kumudika", "kaumudika", "kumudvat"] ∧
    forms "naḍa" .other = ["naḍasa", "naḍvat", "naḍvala", "naḍakīya"] ∧
    forms "vetasa" .other = ["vetasvat", "vetasakīya"] := by
  repeat' apply And.intro
  all_goals rfl

-- coverage: 4.2.88 | truncatedVala | Naḍa and śāda lose final a before ḍvalac, unlike the ordinary valac formation.
theorem truncatedVala :
    .add .Dvalac ∈ plans "naḍa" .other ∧
    forms "śāda" .other = ["śādvala"] ∧
    attach "naḍa" .Dvalac ≠ attach "naḍa" .valac := by
  decide

-- coverage: 4.2.89 | fullVala | Śikhā takes unmarked valac with the long final vowel retained.
theorem fullVala :
    forms "śikhā" .other = ["śikhāvala"] ∧ .add .Dvalac ∉ plans "śikhā" .other := by
  decide

-- coverage: 4.2.90 | plainCha | Utkara and śaphara take cha with final-vowel replacement and no kuk augment.
theorem plainCha :
    forms "utkara" .other = ["utkarīya"] ∧ forms "śaphara" .other = ["śapharīya"] ∧
    .kukCha ∉ plans "utkara" .other := by
  decide

-- coverage: 4.2.91 | augmentedCha | Naḍa class cha includes kuk, with shortening of kruñcā and n deletion for takṣan.
theorem augmentedCha :
    forms "bilva" .other = ["bilvakīya"] ∧
    forms "kruñcā" .other = ["kruñcakīya"] ∧
    forms "takṣan" .other = ["takṣakīya"] ∧
    plans "naḍa" .other = [.add .sa, .add .Dmatup, .add .Dvalac, .kukCha] := by
  repeat' apply And.intro
  all_goals rfl

/-! ## Governing meanings and cases

The first four relations are 4.2.67–70. The next two are earlier special
meanings which cannot re-enter as generic associations. The last three
sample the new scope under 4.2.92. The two bases from 4.2.93 illustrate
the reach of that heading across different meanings, including different
supporting cases. Only the heading function of śeṣe is represented.
-/

inductive Relation where
  | contains | madeBy | homeOf | near
  | descendant | collection
  | bornIn | presentIn | arrivedFrom
  deriving DecidableEq

inductive SupportingCase where
  | nominative | instrumental | genitive | locative | ablative
  deriving DecidableEq

def support : Relation → SupportingCase
  | .contains => .nominative
  | .madeBy => .instrumental
  | .homeOf | .near | .descendant | .collection => .genitive
  | .bornIn | .presentIn => .locative
  | .arrivedFrom => .ablative

def toponym : Relation → Bool
  | .contains | .madeBy | .homeOf | .near => true
  | _ => false

def earlier : Relation → Bool
  | .descendant | .collection => true
  | _ => false

def residual (s : String) (r : Relation) (c : SupportingCase) : List String :=
  if c ≠ support r ∨ earlier r ∨ toponym r then []
  else if s = "rāṣṭra" then [strip s ++ "iya"]
  else if s = "avārapāra" then [strip s ++ "īṇa"]
  else []

/-- Query by the meaning and case in the paraphrase. An empty result records
absence of an analysis in this fragment, including for earlier meanings. -/
def derive (s : String) (p : Site) (r : Relation) (c : SupportingCase) : List String :=
  if c = support r ∧ toponym r then forms s p else residual s r c

-- coverage: 4.2.92 | residualWindow | Exact domain of the following rāṣṭra operation across nine sample meanings and five supporting cases.
theorem residualWindow (r : Relation) (c : SupportingCase) :
    "rāṣṭriya" ∈ residual "rāṣṭra" r c ↔
      ((r = .bornIn ∨ r = .presentIn) ∧ c = .locative) ∨
      (r = .arrivedFrom ∧ c = .ablative) := by
  cases r <;> cases c <;> decide

theorem wrongCase (s : String) (p : Site) (r : Relation) (c : SupportingCase)
    (h : c ≠ support r) : derive s p r c = [] := by
  simp [derive, residual, h]

theorem priorExclusion (s : String) (p : Site) (c : SupportingCase) :
    derive s p .descendant c = [] ∧ derive s p .collection c = [] := by
  simp [derive, residual, toponym, earlier]

theorem fourCases :
    derive "ikṣu" .river .contains .nominative = ["ikṣumatī"] ∧
    derive "datta" (.well .north) .madeBy .instrumental = ["dātta"] ∧
    derive "pañcāla" .janapada .homeOf .genitive = ["pañcāla"] ∧
    derive "vidiśā" .janapada .near .genitive = ["vaidiśa"] ∧
    derive "datta" (.well .north) .madeBy .genitive = [] := by
  repeat' apply And.intro
  all_goals rfl

theorem residualExamples :
    derive "avārapāra" .other .bornIn .locative = ["avārapārīṇa"] ∧
    derive "rāṣṭra" .other .arrivedFrom .ablative = ["rāṣṭriya"] ∧
    derive "rāṣṭra" .other .arrivedFrom .locative = [] := by
  repeat' apply And.intro
  all_goals rfl

end Panini.Batch.B076
