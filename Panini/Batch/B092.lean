import Std

/-!
# Local taddhita selection and stem formation, 4.4.80–99

The input is an analysed base in IAST, its case in the paraphrase and
a reading. An empty result means no derivation in this fragment. The
case is that of the base, hence nominative in both 87 and 88, even
though the derived word describes a location or a possessor. Rule 89
is a stipulated name and takes a citation form. We model 75's default
yat, 76's accusative object for carrying, the naming conditions and
the explicit changes of suffix only within this batch.

Sources
* Kāśikāvṛtti on 4.4.75–99, including the positive and negative examples
  https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/चतुर्थः_पादः
* Kāśikā on 81 (sairika), Nyāsa on possible bow use (83), ya as
  distinct from yat in 89, and the other fires in 90
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.81.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.83.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.89.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.90.htm
* Bālamanoramā on the repetition of mūla in 91, Tattvabodhinī on
  the physical path in 92, Nyāsa on the restrictions in 94, 96, 99
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.91.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.92.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.94.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.96.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.99.htm

The model recognizes specified examples and readings. It assumes
semantic compatibility outside the tested contrasts. It excludes
productive compound extensions, the rest of pratijanādi, competing
chapters, and accent. The renderer gives uninflected stems, retaining
the stated feminine ending for dhenuṣyā. It abbreviates subsequent
sound changes for this inventory only.
-/

namespace Panini.Batch.B092

inductive Case where
  | nom | acc | ins | dat | abl | gen | loc | citation
  deriving DecidableEq

/-- In order, yat, aṇ, ṭhak, ṇa, ya with inserted ṣ, ñya and khañ. -/
inductive Suffix where
  | yat | aN | Thak | Na | yaWithSh | nya | khanj
  deriving DecidableEq

inductive Carrier where
  | ox | groomFriend | other

inductive Piercing where
  | gravel | thorn | bow | humanAttack

inductive Ground where
  | runny | yielding | dry

inductive Fire where
  | household | southern | offering

/-- Conventional counterparts of the eight instrumental bases in 91.
The two age comparisons test the naming restriction. -/
inductive By where
  | crossable | friendSameAge | enemySameAge | attainable | punishable
  | subordinated | equalValue | joined | comparable
  deriving DecidableEq

inductive Of where
  | making | talk | ploughing
  deriving DecidableEq

inductive Product where
  | workOfWill | metricalWork | son | pleasure
  deriving DecidableEq

inductive Dear where
  | country | forest | son

inductive Good where
  | skilled | suitable | beneficial
  deriving DecidableEq

inductive Sense where
  | carries (agent : Carrier)
  | pierces (means : Piercing)
  | obtains
  | goneTo
  | leavesPrint (ground : Ground)
  | harvest (canGatherWithoutRoots : Bool)
  | given (toCreditor forMilking : Bool)
  | associated (fire : Fire)
  | byMeans (rel : By)
  | adheres (literalRoad : Bool)
  | produced (what : Product)
  | dear (what : Dear)
  | binds (vedicMantra : Bool)
  | genitive (rel : Of)
  | good (how : Good)

def source : Sense → Case
  | .carries _ | .pierces _ | .obtains | .goneTo => .acc
  | .leavesPrint _ | .harvest _ => .nom
  | .given .. => .citation
  | .associated _ | .byMeans _ | .produced _ => .ins
  | .adheres _ => .abl
  | .dear _ | .binds _ | .genitive _ => .gen
  | .good _ => .loc

/-- Yathāsaṃkhya. Pair the sequences before any membership test. -/
def pairs91 : List (String × By) :=
  ["nau", "vayas", "dharma", "viṣa", "mūla", "mūla", "sītā", "tulā"].zip
    [.crossable, .friendSameAge, .attainable, .punishable,
     .subordinated, .equalValue, .joined, .comparable]

def pairs97 : List (String × Of) :=
  ["mata", "jana", "hala"].zip [.making, .talk, .ploughing]

def yatIf (p : Prop) [Decidable p] : List Suffix :=
  if p then [.yat] else []

theorem yatIf_iff (p : Prop) [Decidable p] : yatIf p = [.yat] ↔ p := by
  by_cases h : p <;> simp [yatIf, h]

/-- In the Nyāsa's two named cases the relevant sādhutva is benefit.
We sample saṃyuga for the ordinary skill reading of the exception. -/
def locative (w : String) (how : Good) : List Suffix :=
  if w ∈ ["pratijana", "sarvajana"] then
    if how = .beneficial then [.khanj] else []
  else if how = .beneficial then []
  else if w = "saṃyuga" then [.khanj]
  else yatIf (w ∈ ["sāman", "karman", "śaraṇa"])

def select (w : String) : Sense → List Suffix
  | .carries a =>
    if w = "śakaṭa" then [.aN]
    else if w ∈ ["hala", "sīra"] then [.Thak]
    else match a with
      | .groomFriend => yatIf (w = "janī")
      | _ => []
  | .pierces .gravel | .pierces .thorn => yatIf (w ∈ ["pāda", "ūru"])
  | .pierces _ => []
  | .obtains =>
    if w = "anna" then [.Na] else yatIf (w ∈ ["dhana", "gaṇa"])
  | .goneTo => yatIf (w = "vaśa")
  | .leavesPrint .yielding => yatIf (w = "pada")
  | .harvest false => yatIf (w = "mūla")
  | .given true true => if w = "dhenu" then [.yaWithSh] else []
  | .associated .household => if w = "gṛhapati" then [.nya] else []
  | .byMeans r => yatIf ((w, r) ∈ pairs91)
  | .adheres false => yatIf (w ∈ ["dharma", "pathin", "artha", "nyāya"])
  | .produced .workOfWill => yatIf (w = "chandas")
  | .produced .son => if w = "uras" then [.aN, .yat] else []
  | .dear .country | .dear .forest | .binds true => yatIf (w = "hṛdaya")
  | .genitive r => yatIf ((w, r) ∈ pairs97)
  | .good q => locative w q
  | _ => []

def suffixes (w : String) (c : Case) (s : Sense) : List Suffix :=
  if c = source s then select w s else []

/-- First-vowel vṛddhi for the marked suffixes below, restricted to
the vowels reached by licensed pairs. Compare 7.2.117–118.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.118.htm -/
def strengthen : List Char → List Char
  | [] => []
  | 'a' :: xs => 'ā' :: xs
  | 'ī' :: xs => 'a' :: 'i' :: xs
  | 'u' :: xs => 'a' :: 'u' :: xs
  | 'ṛ' :: xs => 'ā' :: 'r' :: xs
  | x :: xs => x :: strengthen xs

def trimVowel (w : String) : String :=
  match w.toList.reverse with
  | 'a' :: xs | 'ā' :: xs | 'i' :: xs | 'ī' :: xs => String.mk xs.reverse
  | _ => w

/-- Local allomorphs after later operations. The hṛd and pad forms
are illustrated in the commentaries on hṛdayasya and on 4.4.83.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.50.htm -/
def beforeYat : String → String
  | "hṛdaya" => "hṛd"
  | "pāda" => "pad"
  | "ūru" => "ūrav"
  | "nau" => "nāv"
  | "pathin" => "path"
  | "karman" => "karmaṇ"
  | w => trimVowel w

def spell (w : String) (s : Suffix) : String :=
  let strong := trimVowel (String.mk (strengthen w.toList))
  match s with
  | .yat => beforeYat w ++ "ya"
  | .aN | .Na => strong ++ "a"
  | .Thak => strong ++ "ika"
  | .yaWithSh => w ++ "ṣyā"
  | .nya => strong ++ "ya"
  | .khanj => strong ++ "īna"

def forms (w : String) (c : Case) (s : Sense) : List String :=
  (suffixes w c s).map (spell w)

theorem licensedCase (w : String) (c : Case) (s : Sense)
    (h : forms w c s ≠ []) : c = source s := by
  by_cases e : c = source s
  · exact e
  · simp [forms, suffixes, e] at h

-- coverage: 4.4.80 | cartCarrier | Accusative śakaṭa selects aṇ and yields śākaṭa in the carrying frame.
theorem cartCarrier (a : Carrier) :
    suffixes "śakaṭa" .acc (.carries a) = [.aN] ∧
    forms "śakaṭa" .acc (.carries a) = ["śākaṭa"] ∧
    forms "śakaṭa" .ins (.carries a) = [] := by
  cases a <;> decide

-- coverage: 4.4.81 | ploughCarrier | Both accusative plough nouns produce ṭhak stems with distinct vowel grades.
theorem ploughCarrier :
    suffixes "hala" .acc (.carries .ox) = [.Thak] ∧
    forms "hala" .acc (.carries .ox) = ["hālika"] ∧
    forms "sīra" .acc (.carries .ox) = ["sairika"] ∧
    forms "sīra" .gen (.carries .ox) = [] := by decide

-- coverage: 4.4.82 | escortName | The groom's friend escorting the bride licenses janya in the naming example.
theorem escortName :
    forms "janī" .acc (.carries .groomFriend) = ["janya"] ∧
    forms "janī" .acc (.carries .other) = [] ∧
    forms "jana" .acc (.carries .groomFriend) = [] := by decide

-- coverage: 4.4.83 | nonBowPiercing | Gravel and thorn examples contrasted with actual and possible bow use.
theorem nonBowPiercing (w : String) :
    forms "pāda" .acc (.pierces .gravel) = ["padya"] ∧
    forms "ūru" .acc (.pierces .thorn) = ["ūravya"] ∧
    forms w .acc (.pierces .bow) = [] ∧
    forms w .acc (.pierces .humanAttack) = [] := by
  exact ⟨by decide, by decide, rfl, rfl⟩

-- coverage: 4.4.84 | gainsYat | Exact accusative bases selecting yat for the recipient reading.
theorem gainsYat (w : String) :
    suffixes w .acc .obtains = [.yat] ↔ w = "dhana" ∨ w = "gaṇa" := by
  by_cases h : w = "anna"
  · subst w
    decide
  · simp [suffixes, source, select, h, yatIf_iff]

-- coverage: 4.4.85 | foodException | Anna takes ṇa in the same acquisition frame as dhana and gaṇa.
theorem foodException :
    suffixes "anna" .acc .obtains = [.Na] ∧
    forms "anna" .acc .obtains = ["ānna"] ∧
    forms "dhana" .acc .obtains = ["dhanya"] ∧
    forms "gaṇa" .acc .obtains = ["gaṇya"] ∧
    forms "anna" .acc .goneTo = [] := by decide

-- coverage: 4.4.86 | underControl | Vaśa and accusative case are jointly necessary and sufficient for the gata reading.
theorem underControl (w : String) (c : Case) :
    suffixes w c .goneTo = [.yat] ↔ c = .acc ∧ w = "vaśa" := by
  by_cases h : c = .acc <;> simp [suffixes, source, select, yatIf, h]

-- coverage: 4.4.87 | footprint | A nominative footprint in mud capable of taking an impression yields padya.
theorem footprint :
    forms "pada" .nom (.leavesPrint .yielding) = ["padya"] ∧
    forms "pada" .acc (.leavesPrint .yielding) = [] ∧
    forms "pada" .nom (.leavesPrint .runny) = [] ∧
    forms "pada" .nom (.leavesPrint .dry) = [] := by decide

-- coverage: 4.4.88 | uprooting | Nominative mūla with crops requiring uprooting, excluding ordinary cutting.
theorem uprooting :
    forms "mūla" .nom (.harvest false) = ["mūlya"] ∧
    forms "mūla" .nom (.harvest true) = [] ∧
    forms "mūla" .gen (.harvest false) = [] := by decide

-- coverage: 4.4.89 | pledgedCow | The stipulated feminine dhenuṣyā requires both the creditor and milking conditions.
theorem pledgedCow (creditor milk : Bool) :
    forms "dhenu" .citation (.given creditor milk) = ["dhenuṣyā"] ↔
    creditor = true ∧ milk = true := by
  cases creditor <;> cases milk <;> decide

-- coverage: 4.4.90 | householdFire | Instrumental gṛhapati selects ñya for the household fire alone among three fires.
theorem householdFire :
    suffixes "gṛhapati" .ins (.associated .household) = [.nya] ∧
    forms "gṛhapati" .ins (.associated .household) = ["gārhapatya"] ∧
    forms "gṛhapati" .ins (.associated .southern) = [] ∧
    forms "gṛhapati" .ins (.associated .offering) = [] := by decide

-- coverage: 4.4.91 | eightPairs | Exact instrumental alignment including both mūla slots and the friend restriction.
theorem eightPairs (w : String) (r : By) :
    suffixes w .ins (.byMeans r) = [.yat] ↔
      (w = "nau" ∧ r = .crossable) ∨ (w = "vayas" ∧ r = .friendSameAge) ∨
      (w = "dharma" ∧ r = .attainable) ∨ (w = "viṣa" ∧ r = .punishable) ∨
      (w = "mūla" ∧ r = .subordinated) ∨ (w = "mūla" ∧ r = .equalValue) ∨
      (w = "sītā" ∧ r = .joined) ∨ (w = "tulā" ∧ r = .comparable) := by
  simp [suffixes, source, select, yatIf_iff, pairs91, List.zip, List.zipWith]

-- coverage: 4.4.92 | conforms | Ablative adherence on four bases distinguished from instrumental attainment and a physical road.
theorem conforms :
    (["dharma", "pathin", "artha", "nyāya"].map
      fun w => forms w .abl (.adheres false)) =
       [["dharmya"], ["pathya"], ["arthya"], ["nyāyya"]] ∧
    forms "pathin" .abl (.adheres true) = [] ∧
    forms "dharma" .ins (.byMeans .attainable) = ["dharmya"] ∧
    forms "dharma" .ins (.adheres false) = [] ∧
    forms "dharma" .abl (.byMeans .attainable) = [] := by decide

-- coverage: 4.4.93 | madeByWill | Instrumental chandas in the will reading, excluding metre.
theorem madeByWill :
    forms "chandas" .ins (.produced .workOfWill) = ["chandasya"] ∧
    forms "chandas" .ins (.produced .metricalWork) = [] ∧
    forms "chandas" .gen (.produced .workOfWill) = [] := by decide

-- coverage: 4.4.94 | twoSonStems | Both aṇ and yat retained for uras with the son reading, excluding pleasure.
theorem twoSonStems :
    suffixes "uras" .ins (.produced .son) = [.aN, .yat] ∧
    forms "uras" .ins (.produced .son) = ["aurasa", "urasya"] ∧
    forms "uras" .ins (.produced .pleasure) = [] := by decide

-- coverage: 4.4.95 | dearPlace | Genitive hṛdaya yields hṛdya for the two place examples and excludes a son.
theorem dearPlace :
    forms "hṛdaya" .gen (.dear .forest) = ["hṛdya"] ∧
    forms "hṛdaya" .gen (.dear .country) = ["hṛdya"] ∧
    forms "hṛdaya" .gen (.dear .son) = [] := by decide

-- coverage: 4.4.96 | bindingSpell | Genitive hṛdaya with a Vedic binding mantra against another binding agent.
theorem bindingSpell :
    forms "hṛdaya" .gen (.binds true) = ["hṛdya"] ∧
    forms "hṛdaya" .gen (.binds false) = [] ∧
    forms "hṛdaya" .ins (.binds true) = [] := by decide

-- coverage: 4.4.97 | threePairs | Exact genitive pairing of mata, jana and hala with their respective actions.
theorem threePairs (w : String) (r : Of) :
    suffixes w .gen (.genitive r) = [.yat] ↔
    (w = "mata" ∧ r = .making) ∨ (w = "jana" ∧ r = .talk) ∨
    (w = "hala" ∧ r = .ploughing) := by
  simp [suffixes, source, select, yatIf_iff, pairs97, List.zip, List.zipWith]

/-- Run both aligned lists through the full classifier and renderer.
The two different instrumental mūla readings coincide in spelling.
The genitive of hala has a different result from the accusative in 81. -/
theorem alignedStems :
    (pairs91.map fun p => forms p.1 .ins (.byMeans p.2)) =
      [["nāvya"], ["vayasya"], ["dharmya"], ["viṣya"], ["mūlya"],
       ["mūlya"], ["sītya"], ["tulya"]] ∧
    (pairs97.map fun p => forms p.1 .gen (.genitive p.2)) =
      [["matya"], ["janya"], ["halya"]] ∧
    forms "vayas" .ins (.byMeans .enemySameAge) = [] ∧
    forms "nau" .ins (.byMeans .attainable) = [] ∧
    forms "hala" .gen (.genitive .talk) = [] ∧
    forms "hala" .acc (.genitive .ploughing) = [] := by decide

/-- Exact boundary of free choice in the shared nirmita context. -/
theorem productionAlternation (w : String) (c : Case) (p : Product) :
    (forms w c (.produced p)).length = 2 ↔
    c = .ins ∧ w = "uras" ∧ p = .son := by
  cases p <;> by_cases hc : c = .ins <;>
    simp [forms, suffixes, source, select, hc, yatIf] <;>
    split <;> simp_all

-- coverage: 4.4.98 | ordinaryGood | Locative skill and suitability on a sample, excluding benefit alone.
theorem ordinaryGood :
    forms "sāman" .loc (.good .skilled) = ["sāmanya"] ∧
    forms "karman" .loc (.good .suitable) = ["karmaṇya"] ∧
    forms "śaraṇa" .loc (.good .suitable) = ["śaraṇya"] ∧
    forms "karman" .loc (.good .beneficial) = [] ∧
    forms "karman" .dat (.good .suitable) = [] := by decide

-- coverage: 4.4.99 | exceptionalGood | Khañ replaces yat on three pratijanādi examples including the special benefit reading.
theorem exceptionalGood :
    suffixes "pratijana" .loc (.good .beneficial) = [.khanj] ∧
    forms "pratijana" .loc (.good .beneficial) = ["prātijanīna"] ∧
    forms "sarvajana" .loc (.good .beneficial) = ["sārvajanīna"] ∧
    forms "saṃyuga" .loc (.good .skilled) = ["sāṃyugīna"] ∧
    forms "pratijana" .loc (.good .skilled) = [] := by decide

end Panini.Batch.B092
