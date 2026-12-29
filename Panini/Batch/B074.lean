import Std

/-!
# Selected taddhita derivations in 4.2.33–52

The input is a related nominal base in lower-case, precomposed IAST, its
case in the paraphrase, and the intended sense. Output pairs retain both
the grammatical affix and the unaccented derived stem. The case is that
of the source, not an ending added to the result. Lists enumerate the
derivational alternatives if a derivative is wanted. An empty list says
only that this fragment offers no derivation.

The lexical samples and their readings follow the Kāśikā on 4.2.33–52,
including its account of *ca*, *anyatarasyām*, and the closing of the
samūha heading. For the four nipātana forms of 4.2.36 we use the
commentary's vārttika analysis. For the two transfers we model examples
from 4.3.11,16–17 and 4.3.126,129. The sample deliberately omits ambiguous
overlaps of gaṇas, compounds subject to tadantavidhi, and supplementary
vārttikas. It presupposes the analysis of lineage, animacy and accent.
The spelling steps combine selected effects of later rules, including
the feminine endings in -tā, -yā, -inī, -trā and -kaṭyā. They are only
intended for the pairs actually licensed here. There is no general
sandhi, accent generation, inflection or analysis of free text.

* Text at https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
* Kāśikā at https://ashtadhyayi.com/kashika/15 and https://ashtadhyayi.com/kashika/16
* https://sanskritvidya.com/panini/4/2/36 on ṭi deletion and the kin terms
* https://avg-sanskrit.org/2019/05/20/धैनुकपालने-nls/ on dhenu and ṭhak
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.51.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.52.htm
-/

namespace Panini.Batch.B074

/-- In names of affixes capital N, J, D, T, A stand for ṇ, ñ, ḍ, ṭ, ā.
Thus aN is aṇ, aJ is añ, and yan is distinct from both ya and yaJ. -/
inductive Affix where
  | aN | aJ | vuJ | yaJ | ThaJ | yan | tal | Thak | cha
  | ya | ini | tra | kaTyac | Dhak | eNya | vyat | Dulac | DAmahac | Jya
  deriving DecidableEq, Repr

inductive SourceCase where
  | nom | gen | loc | other
  deriving DecidableEq, Repr

inductive Sense where
  | deity | existingAt | brother | father | collection | dharma
  | domain (isTerritory : Bool)
  deriving DecidableEq, Repr

/-- An atideśa can reuse an exceptional affix as well as a default one. -/
def temporalBhava (s : String) : List Affix :=
  if ["māsa", "ardhamāsa", "saṃvatsara"].contains s then [.ThaJ]
  else if s = "vasanta" then [.aN]
  else if s = "prāvṛṣ" then [.eNya]
  else []

def deityAffixes (s : String) : List Affix :=
  if temporalBhava s ≠ [] then temporalBhava s
  else if s = "agni" then [.Dhak]
  else if ["mahārāja", "proṣṭhapada"].contains s then [.ThaJ]
  else []

def schoolDharma (s : String) : List Affix :=
  if ["kaṭha", "kalāpa"].contains s then [.vuJ]
  else if ["chandoga", "aukthika"].contains s then [.Jya]
  else []

/-- A gotra here is a descent name in the wider sense of the commentary.
For the unlisted sentient bases we distinguish only high and low initials. -/
inductive Kind where
  | sentient | descent | inanimate
  deriving DecidableEq, Repr

def ordinary (kind : Kind) (initialLow : Bool) : Affix :=
  match kind with
  | .descent => .vuJ
  | .inanimate => .Thak
  | .sentient => if initialLow then .aJ else .aN

/-- Before word-specific provisions, with only the contrasts used here.
The Boolean for descent and inanimate words is immaterial. -/
def baseline (s : String) : List Affix :=
  if ["kāka", "baka", "aśva", "go"].contains s then [ordinary .sentient false]
  else if ["kapota", "mayūra"].contains s then [ordinary .sentient true]
  else if ["aupagava", "kāpaṭava"].contains s then [ordinary .descent true]
  else if ["apūpa", "śaṣkulī", "keśa", "kedāra", "bhikṣā", "kṣetra", "khaṇḍikā",
           "pāśa", "tṛṇa", "dhūma", "khala", "ratha"].contains s then
    [ordinary .inanimate false]
  else []

/-- Yathāsaṃkhya in 4.2.48 and 51. Consume both lists in lockstep. -/
def paired (s : String) : List String → List Affix → Option Affix
  | w :: ws, a :: as => if s = w then some a else paired s ws as
  | _, _ => none

theorem paired_sound (s : String) (ws : List String) (as : List Affix) (a : Affix)
    (h : paired s ws as = some a) : (s, a) ∈ ws.zip as := by
  induction ws generalizing as with
  | nil => simp [paired] at h
  | cons w ws ih =>
    cases as with
    | nil => simp [paired] at h
    | cons b bs =>
      by_cases eq : s = w
      · subst w
        simp [paired] at h
        subst b
        simp
      · simp [paired, eq] at h
        exact List.mem_cons_of_mem _ (ih bs h)

def names39 : List String :=
  ["ukṣan", "uṣṭra", "urabhra", "rājan", "rājanya", "rājaputra", "vatsa", "manuṣya", "aja"]

/-- 4.2.40 carries vuñ from 39. 41 also reaches kedāra, but the two
earlier affixes are not thereby passed to kavacin. -/
def fieldAffixes (s : String) : List Affix :=
  let earlier := if s = "kedāra" then [Affix.yaJ, .vuJ] else []
  if s = "kavacin" || s = "kedāra" then earlier ++ [.ThaJ] else []

/-- The two optional environments add to different baselines. The three
bases of 4.2.50 share ya with pāśādi, but only they get the extra series. -/
def lateGroup (s : String) : List Affix :=
  if ["hastin", "dhenu"].contains s then [.Thak]
  else match paired s ["keśa", "aśva"] [.yaJ, .cha] with
    | some a => a :: baseline s
    | none =>
      if ["pāśa", "tṛṇa", "dhūma"].contains s then [.ya]
      else match paired s ["khala", "go", "ratha"] [.ini, .tra, .kaTyac] with
        | some a => [.ya, a]
        | none => baseline s

def collection (s : String) : List Affix :=
  if schoolDharma s ≠ [] then schoolDharma s
  else if ["bhikṣā", "kṣetra", "yuvati"].contains s then [.aN]
  else if names39.contains s then [.vuJ]
  else if fieldAffixes s ≠ [] then fieldAffixes s
  else if ["brāhmaṇa", "māṇava", "vāḍava"].contains s then [.yan]
  else if ["grāma", "jana", "bandhu", "sahāya"].contains s then [.tal]
  else if ["khaṇḍikā", "vaḍavā"].contains s then [.aJ]
  else lateGroup s

/-- 4.2.52 keeps the genitive requirement and changes the relation. Only
two examples using the inherited aṇ are included in the territorial branch. -/
def license (c : SourceCase) (sense : Sense) (s : String) : List Affix :=
  match c, sense with
  | .nom, .deity => deityAffixes s
  | .loc, .existingAt => temporalBhava s
  | .gen, .brother =>
      if s = "pitṛ" then [.vyat] else if s = "mātṛ" then [.Dulac] else []
  | .gen, .father => if ["pitṛ", "mātṛ"].contains s then [.DAmahac] else []
  | .gen, .collection => collection s
  | .gen, .dharma => schoolDharma s
  | .gen, .domain true => if ["śibi", "uṣṭra"].contains s then [.aN] else []
  | _, _ => []

/-- Strengthen just the first vowel. Initial ai and au already have vṛddhi. -/
def strengthen : List Char → List Char
  | 'a' :: 'i' :: cs => 'a' :: 'i' :: cs
  | 'a' :: 'u' :: cs => 'a' :: 'u' :: cs
  | 'a' :: cs | 'ā' :: cs => 'ā' :: cs
  | 'i' :: cs | 'ī' :: cs | 'e' :: cs => 'a' :: 'i' :: cs
  | 'u' :: cs | 'ū' :: cs | 'o' :: cs => 'a' :: 'u' :: cs
  | 'ṛ' :: cs => 'ā' :: 'r' :: cs
  | c :: cs => c :: strengthen cs
  | [] => []

def hasVrddhi : Affix → Bool
  | .aN | .aJ | .vuJ | .yaJ | .ThaJ | .Thak | .Dhak | .Jya => true
  | _ => false

/-- On the selected bases, elide final -an, -in or a single final vowel
where the suffix requires it. This function receives the reversed stem. -/
def cut : List Char → List Char
  | 'n' :: 'a' :: cs | 'n' :: 'i' :: cs => cs
  | 'a' :: cs | 'ā' :: cs | 'i' :: cs | 'ī' :: cs | 'ṛ' :: cs => cs
  | cs => cs

def realize (s : String) (a : Affix) : String :=
  let full := if hasVrddhi a then String.mk (strengthen s.toList) else s
  let short := String.mk (cut full.toList.reverse).reverse
  match a with
  | .aN | .aJ => short ++ "a"
  | .vuJ => short ++ "aka"
  | .yaJ | .yan | .Jya => short ++ "ya"
  | .ThaJ | .Thak =>
      if full.toList.reverse.head? = some 'u' then full ++ "ka" else short ++ "ika"
  | .tal => full ++ "tā"
  | .cha => short ++ "īya"
  | .ya => (if full = "go" then "gav" else short) ++ "yā"
  | .ini => short ++ "inī"
  | .tra => full ++ "trā"
  | .kaTyac => full ++ "kaṭyā"
  | .Dhak => short ++ "eya"
  | .eNya => full ++ "eṇya"
  | .vyat => full ++ "vya"
  | .Dulac => short ++ "ula"
  | .DAmahac => short ++ "āmaha"

def derive (c : SourceCase) (sense : Sense) (s : String) : List (Affix × String) :=
  (license c sense s).map fun a => (a, realize s a)

def group (s : String) := derive .gen .collection s

theorem affixes_preserved (c : SourceCase) (sense : Sense) (s : String) :
    (derive c sense s).map Prod.fst = license c sense s := by
  simp [derive, Function.comp_def]

-- coverage: 4.2.33 | agni_deity | Agni in the nominative deity paraphrase gives āgneya with ḍhak.
theorem agni_deity :
    derive .nom .deity "agni" = [(.Dhak, "āgneya")] ∧
    derive .gen .deity "agni" = [] := by decide

-- coverage: 4.2.34 | time_transfer | Each supported time name keeps its bhava affix and stem across the change of case and sense.
theorem time_transfer (s : String) (h : temporalBhava s ≠ []) :
    derive .nom .deity s = derive .loc .existingAt s := by
  simp [derive, license, deityAffixes, h]

theorem time_contrasts :
    derive .nom .deity "māsa" = [(.ThaJ, "māsika")] ∧
    derive .nom .deity "vasanta" = [(.aN, "vāsanta")] ∧
    derive .nom .deity "prāvṛṣ" = [(.eNya, "prāvṛṣeṇya")] ∧
    derive .nom .existingAt "māsa" = [] := by decide

-- coverage: 4.2.35 | named_deities | Both stipulated names take ṭhañ with the corresponding initial vowel change.
theorem named_deities :
    derive .nom .deity "mahārāja" = [(.ThaJ, "māhārājika")] ∧
    derive .nom .deity "proṣṭhapada" = [(.ThaJ, "prauṣṭhapadika")] ∧
    temporalBhava "mahārāja" = [] := by decide

-- coverage: 4.2.36 | kinship | The four masculine kin stems follow from the parent, the relation, and the vārttika segmentation.
theorem kinship :
    derive .gen .brother "pitṛ" = [(.vyat, "pitṛvya")] ∧
    derive .gen .brother "mātṛ" = [(.Dulac, "mātula")] ∧
    derive .gen .father "mātṛ" = [(.DAmahac, "mātāmaha")] ∧
    derive .gen .father "pitṛ" = [(.DAmahac, "pitāmaha")] ∧
    derive .nom .father "pitṛ" = [] := by decide

-- coverage: 4.2.37 | collection_case | All represented collective alternatives require a genitive source, including default aṇ.
theorem collection_case (c : SourceCase) (s : String) :
    derive c .collection s ≠ [] ↔ c = .gen ∧ collection s ≠ [] := by
  cases c <;> simp [derive, license]

theorem ordinary_aN_iff (k : Kind) (low : Bool) :
    ordinary k low = .aN ↔ k = .sentient ∧ low = false := by
  cases k <;> cases low <;> decide

theorem unmarked_collection :
    group "kāka" = [(.aN, "kāka")] ∧ group "baka" = [(.aN, "bāka")] := by
  decide

-- coverage: 4.2.38 | bhiksha_blocks | Three bhikṣādi examples take aṇ, suppressing inanimate ṭhak for bhikṣā and kṣetra.
theorem bhiksha_blocks :
    baseline "bhikṣā" = [.Thak] ∧ group "bhikṣā" = [(.aN, "bhaikṣa")] ∧
    baseline "kṣetra" = [.Thak] ∧ group "kṣetra" = [(.aN, "kṣaitra")] ∧
    group "yuvati" = [(.aN, "yauvata")] := by decide

-- coverage: 4.2.39 | descent_and_named | Vuñ on a patronymic and each of the nine explicit names with selected stem changes.
theorem descent_and_named :
    group "aupagava" = [(.vuJ, "aupagavaka")] ∧
    names39.map group =
      [[(.vuJ, "aukṣaka")], [(.vuJ, "auṣṭraka")], [(.vuJ, "aurabhraka")],
       [(.vuJ, "rājaka")], [(.vuJ, "rājanyaka")], [(.vuJ, "rājaputraka")],
       [(.vuJ, "vātsaka")], [(.vuJ, "mānuṣyaka")], [(.vuJ, "ājaka")]] := by decide

theorem descent_over_accent (low : Bool) : ordinary .descent low = .vuJ := by
  rfl

-- coverage: 4.2.40 | kedara_alternatives | Kedāra blocks ordinary ṭhak, keeping yañ and transferred vuñ alongside 4.2.41.
theorem kedara_alternatives :
    baseline "kedāra" = [.Thak] ∧
    group "kedāra" =
      [(.yaJ, "kaidārya"), (.vuJ, "kaidāraka"), (.ThaJ, "kaidārika")] := by
  decide

-- coverage: 4.2.41 | kavacin_contrast | Ṭhañ reaches both bases but kavacin does not acquire the two earlier alternatives.
theorem kavacin_contrast :
    group "kavacin" = [(.ThaJ, "kāvacika")] ∧
    (.ThaJ, "kaidārika") ∈ group "kedāra" ∧
    .vuJ ∉ collection "kavacin" ∧ .yaJ ∉ collection "kavacin" := by decide

-- coverage: 4.2.42 | yan_stems | Three listed bases take yan with the final vowel elided.
theorem yan_stems :
    group "brāhmaṇa" = [(.yan, "brāhmaṇya")] ∧
    group "māṇava" = [(.yan, "māṇavya")] ∧
    group "vāḍava" = [(.yan, "vāḍavya")] := by decide

-- coverage: 4.2.43 | tal_stems | Each of the four named collectives preserves the base before feminine -tā.
theorem tal_stems (s : String) (h : s ∈ ["grāma", "jana", "bandhu", "sahāya"]) :
    group s = [(.tal, s ++ "tā")] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

-- coverage: 4.2.44 | ordinary_aJ_iff | Among ordinary bases only a sentient non-lineage word with a low initial gets añ.
theorem ordinary_aJ_iff (k : Kind) (low : Bool) :
    ordinary k low = .aJ ↔ k = .sentient ∧ low = true := by
  cases k <;> cases low <;> decide

theorem low_initial_examples :
    group "kapota" = [(.aJ, "kāpota")] ∧ group "mayūra" = [(.aJ, "māyūra")] := by
  decide

-- coverage: 4.2.45 | khandika_extension | Khaṇḍikā takes añ even against inanimate ṭhak, and vaḍavā also takes añ.
theorem khandika_extension :
    baseline "khaṇḍikā" = [.Thak] ∧
    group "khaṇḍikā" = [(.aJ, "khāṇḍika")] ∧ group "vaḍavā" = [(.aJ, "vāḍava")] := by
  decide

-- coverage: 4.2.46 | school_transfer | Collective derivation reuses the full dharma result for every supported Vedic school.
theorem school_transfer (s : String) (h : schoolDharma s ≠ []) :
    group s = derive .gen .dharma s := by
  simp [group, derive, license, collection, h]

theorem school_examples :
    group "kaṭha" = [(.vuJ, "kāṭhaka")] ∧ group "kalāpa" = [(.vuJ, "kālāpaka")] ∧
    group "chandoga" = [(.Jya, "chāndogya")] ∧
    group "aukthika" = [(.Jya, "aukthikya")] := by decide

-- coverage: 4.2.47 | thak_variants | Two inanimate examples and both named animal terms, including -ka after u.
theorem thak_variants :
    group "apūpa" = [(.Thak, "āpūpika")] ∧ group "śaṣkulī" = [(.Thak, "śāṣkulika")] ∧
    group "hastin" = [(.Thak, "hāstika")] ∧ group "dhenu" = [(.Thak, "dhainuka")] := by
  decide

theorem inanimate_over_accent (low : Bool) : ordinary .inanimate low = .Thak := by
  rfl

-- coverage: 4.2.48 | optional_pairs | Keśa and aśva take distinct optional affixes while retaining ṭhak and aṇ respectively.
theorem optional_pairs :
    group "keśa" = [(.yaJ, "kaiśya"), (.Thak, "kaiśika")] ∧
    group "aśva" = [(.cha, "aśvīya"), (.aN, "āśva")] ∧
    .cha ∉ collection "keśa" ∧ .yaJ ∉ collection "aśva" := by decide

-- coverage: 4.2.49 | pasha_limits | Pāśa, tṛṇa and dhūma give feminine ya stems without the additions of 4.2.51.
theorem pasha_limits :
    group "pāśa" = [(.ya, "pāśyā")] ∧ group "tṛṇa" = [(.ya, "tṛṇyā")] ∧
    group "dhūma" = [(.ya, "dhūmyā")] ∧ .ini ∉ collection "pāśa" := by decide

-- coverage: 4.2.50 | extended_ya | All three additional bases take ya, with gav- in gavyā.
theorem extended_ya :
    (.ya, "khalyā") ∈ group "khala" ∧ (.ya, "gavyā") ∈ group "go" ∧
    (.ya, "rathyā") ∈ group "ratha" := by decide

-- coverage: 4.2.51 | extra_pairs | The three added feminine stems follow the ordered correspondence and retain the shared ya.
theorem extra_pairs :
    group "khala" = [(.ya, "khalyā"), (.ini, "khalinī")] ∧
    group "go" = [(.ya, "gavyā"), (.tra, "gotrā")] ∧
    group "ratha" = [(.ya, "rathyā"), (.kaTyac, "rathakaṭyā")] ∧
    .kaTyac ∉ collection "go" := by decide

-- coverage: 4.2.52 | territorial_boundary | The genitive persists for a territorial domain but not the collective choice for uṣṭra.
theorem territorial_boundary :
    group "uṣṭra" = [(.vuJ, "auṣṭraka")] ∧
    derive .gen (.domain true) "uṣṭra" = [(.aN, "auṣṭra")] ∧
    derive .gen (.domain true) "śibi" = [(.aN, "śaiba")] ∧
    derive .gen (.domain false) "śibi" = [] ∧
    derive .loc (.domain true) "śibi" = [] := by decide

theorem domain_conditions {c : SourceCase} {s : String} {land : Bool}
    (h : derive c (.domain land) s ≠ []) : c = .gen ∧ land = true := by
  cases c <;> cases land <;> simp [derive, license] at *

end Panini.Batch.B074
