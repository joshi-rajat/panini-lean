import Panini.RuleExact
import Panini.Certified.Materials
import Panini.Certified.OriginSense

/-!
# Two kinds of suffix loss

These questions arise after choosing derivation under 4.1.82.
The source lexeme, its independently chosen reading, and the incoming
suffix are upstream analyses. The outputs concern the suffix slot,
before accent, stem changes and inflection.

## The fruit rule

The Puṣpā Kāśikā on 4.3.167 specifically continues *phale*, and
does not carry forward the option of jambū. It gives fifteen names
(including dhvāṅkṣā with long ā) followed by two gaṇa instructions.
Include the productive class of plants that dry up upon ripening,
also treated under 4.3.166. A plant merely drying from drought is
insufficient. The independent extension to flowers and roots by
bahulam is discussed with the vārttikas on 4.3.166. It goes beyond
*phale* and is not the numbered fruit prescription examined here.

Use the suffix already supplied by the material rules. It can include
mayaṭ under the Tattvabodhinī analysis. The whole suffix disappears by
lup. The stem, including a feminine ending, is kept. The special
agreement instruction (vārttika on 1.2.51) gives the gender of
the source and the number of the intended referent, unlike ordinary
jambū. The number of source trees is thus irrelevant here.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.167.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.51.htm
-/

namespace Panini.Certified.OriginUsage

open Materials (Agreement Number)

inductive Event where
  | fruitRipens | plantDries | drought | other (id : Nat)
  deriving DecidableEq

def namedPlants : List String :=
  ["harītakī","kośātakī","nakharajanī","śaṣkaṇḍī","dāḍī","doḍī","dīḍī",
   "śvetapākī","arjunapākī","kālā","drākṣā","dhvāṅkṣā","gargarikā",
   "kaṇṭakārikā","śephālikā"]

/-- The causal pairs describe the life cycle of the species, independent
of any Sanskrit name. The argument of lup is the entire surviving base. -/
structure Harvest extends Materials.Fruiting where
  causes : List (Event × Event)
  plant : Agreement
  crop : Agreement
  reading : Agreement

def harvest (q : Harvest) :=
  let f := q.input
  let botanical := q.causes.contains (.fruitRipens,.plantDries)
  let newState := (Materials.Action.perform f.source (.lup f.stem),q.plant.1,q.crop.2)
  Materials.fruit f && (botanical || namedPlants.contains f.stem) &&
    (q.answer,q.reading) == newState

def FruitReading (q : Harvest) :=
  Materials.Material q.input ∧ q.input.target = .fruit ∧
    (q.input.stem ∈ namedPlants ∨ (Event.fruitRipens, Event.plantDries) ∈ q.causes) ∧
    Materials.Does q.toAsk (.lup q.input.stem) ∧
    q.reading.1 = q.plant.1 ∧ q.reading.2 = q.crop.2

private def nuts (n m : Number) : Harvest :=
  {input := {stem := "harītakī", target := .fruit}, introduced := .anj,
   answer := .perform 1 (.lup "harītakī"), causes := [],
   plant := (.feminine,n), crop := (.neuter,m), reading := (.feminine,m)}

-- coverage: 4.3.167 | exactHarvest | Apply lup in the fruit construction to all listed plants or species drying on ripening, keeping source gender and fruit number.
-- reading: 4.3.167 | exactHarvest | Puṣpā Kāśikā on phale with the agreement vārttika at 1.2.51, excluding the separate flower and root supplement at 4.3.166 | Prior material affix, stem and genitive relation, referent, botanical causal history and two agreement analyses | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactHarvest : RuleExact "4.3.167" harvest FruitReading := by
  constructor
  · intro q
    simp [harvest,Materials.fruit_iff,Materials.Fruit,FruitReading,Materials.Does,
      Prod.ext_iff,or_comm,and_assoc]
  · exact ⟨nuts .singular .plural,rfl⟩
  · exact ⟨{nuts .singular .plural with reading := (.feminine,.singular)},rfl⟩

theorem manyFruits (n m : Number) : harvest (nuts n m) = true := by
  simp [exactHarvest.iff_spec,FruitReading,nuts,Materials.Material,Materials.Does,
    Materials.Support,namedPlants]

private def barley (e : Event) : Harvest :=
  {nuts .plural .plural with
   input := {stem := "yava",target := .fruit},
   answer := .perform 1 (.lup "yava"),introduced := .an,plant := (.masculine,.plural),
   reading := (.masculine,.plural),causes := [(e,.plantDries)]}

example : harvest (barley .fruitRipens) = true ∧ harvest (barley .drought) = false :=
  ⟨rfl,rfl⟩

example : harvest {nuts .dual .plural with
    answer := .perform 1 (.luk "harītakī" .anj)} = false := by rfl

/-!
## Luk distributed over the nakṣatra times

The Padamañjarī on 4.3.34 and 37 makes two distinct points.
First, vā carries forward with a fixed distribution. Thus the
ordinary birth suffix has both outcomes (e.g. masculine rohiṇa
and rauhiṇa), except for the obligatory losses in 34 including
the feminine extension to citrā, revatī and rohiṇī. This includes
the optional nakṣatra cases of 36. Secondly, the purpose of
bahulam beyond this is *kvacid anyad eva*, a different affix in
particular cases. In the feminine of phalgunī and aṣāḍhā we therefore
take respectively ṭa and an in place of the ordinary derivation.
Neither special affix undergoes luk. The additional chaṇ after
śraviṣṭhā and aṣāḍhā is not limited to the feminine. This is a
choice of interpretation following the explanation of ṭa, an,
and chaṇ as consequences of 37 in Nyāsa and Padamañjarī.

The input prior is the ordinary birth affix before these options.
In particular the special suffixes below are new offers, never
inputs to a second round of optional deletion. The output records
which affix was actually elided or retained. The supplied time
classification distinguishes an asterism time from other uses of
its name. We use the lexical keys of OriginSense including svātī.
Loss of a separate feminine formative by 1.2.49 is downstream.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/padamanjarI/05/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.34.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.37.htm
-/

inductive Slot where
  | luk (m : OriginSense.Mark) | keep (m : OriginSense.Mark)
  | «ṭa» | an | «chaṇ»
  deriving DecidableEq

structure Birth where
  input : OriginSense.Frame
  prior : OriginSense.Mark
  gender : Materials.Gender
  result : Slot

def ordinary (q : Birth) : List Slot :=
  let k := q.input.stem
  let fem := q.gender == .feminine
  if fem && k == "phalgunī" then [.«ṭa»]
  else if fem && k == "aṣāḍhā" then [.an]
  else if ("svātī" :: Batch.B081.stars).contains k ||
      (fem && ["citrā","revatī","rohiṇī"].contains k) then [.luk q.prior]
  else [.luk q.prior,.keep q.prior]

def stars (q : Birth) :=
  let extra := if ["śraviṣṭhā","aṣāḍhā"].contains q.input.stem
    then [Slot.«chaṇ»] else []
  OriginSense.openFor .born q.input && q.input.time == .star &&
    (ordinary q ++ extra).contains q.result

def Listed (s : String) :=
  s = "śraviṣṭhā" ∨ s = "phalgunī" ∨ s = "anurādhā" ∨ s = "svāti" ∨
  s = "svātī" ∨ s = "tiṣya" ∨ s = "punarvasu" ∨ s = "hasta" ∨
  s = "viśākhā" ∨ s = "aṣāḍhā" ∨ s = "bahulā"

def NoRetention (q : Birth) :=
  Listed q.input.stem ∨ q.gender = .feminine ∧
    (q.input.stem = "citrā" ∨ q.input.stem = "revatī" ∨ q.input.stem = "rohiṇī")

def Special (q : Birth) (k : String) := q.gender = .feminine ∧ q.input.stem = k

def Primary (q : Birth) :=
  (Special q "phalgunī" ∧ q.result = .«ṭa») ∨
  (Special q "aṣāḍhā" ∧ q.result = .an) ∨
  (¬ Special q "phalgunī" ∧ ¬ Special q "aṣāḍhā" ∧
    (q.result = .luk q.prior ∨ q.result = .keep q.prior ∧ ¬ NoRetention q))

theorem ordinary_iff (q : Birth) : q.result ∈ ordinary q ↔ Primary q := by
  have listed (s : String) :
      ("svātī" :: Batch.B081.stars).contains s = true ↔ Listed s := by
    simp [Batch.B081.stars,Listed,or_assoc,or_comm,or_left_comm]
  unfold ordinary
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,listed]
  split
  · next h =>
      obtain ⟨g,s⟩ := h
      simp [Primary,Special,g,s]
  · next a =>
      split
      · next h =>
          obtain ⟨g,s⟩ := h
          simp [Primary,Special,g,s]
      · next b =>
          change ¬ Special q "phalgunī" at a
          change ¬ Special q "aṣāḍhā" at b
          split <;> simp_all [Primary,NoRetention]

def BirthReading (q : Birth) :=
  OriginSense.Born q.input ∧ q.input.time = .star ∧
    (Primary q ∨ q.result = .«chaṇ» ∧
      (q.input.stem = "śraviṣṭhā" ∨ q.input.stem = "aṣāḍhā"))

private def born (k : String) (g : Materials.Gender) (x : Slot) : Birth :=
  ⟨{stem := k,time := .star},.«aṇ»,g,x⟩

-- coverage: 4.3.37 | exactStars | Distribute loss or retention of an incoming nakṣatra birth affix, including mandatory losses and special ṭa, an and chaṇ prescriptions.
-- reading: 4.3.37 | exactStars | Padamañjarī and Nyāsa on 4.3.34 and 37 with distributed vā, feminine exceptions in place of the ordinary branch and additional chaṇ | Lexical identity, star-time analysis, locative birth construction, gender and ordinary affix before this choice | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/padamanjarI/05/
theorem exactStars : RuleExact "4.3.37" stars BirthReading := by
  constructor
  · intro q
    simp only [stars,Bool.and_eq_true,OriginSense.born_iff,beq_iff_eq,
      List.contains_iff_mem,List.mem_append,ordinary_iff,BirthReading]
    split <;> simp_all [and_assoc]
  · exact ⟨born "rohiṇī" .masculine (.keep .«aṇ»),rfl⟩
  · exact ⟨born "rohiṇī" .feminine (.keep .«aṇ»),rfl⟩

example : stars (born "rohiṇī" .masculine (.luk .«aṇ»)) := by rfl
example : stars (born "rohiṇī" .feminine (.luk .«aṇ»)) := by rfl
example : stars (born "phalgunī" .feminine .«ṭa») := by rfl
example : stars (born "phalgunī" .masculine .«ṭa») = false := by rfl
example : stars (born "aṣāḍhā" .feminine .an) := by rfl
example : stars (born "aṣāḍhā" .feminine .«chaṇ») := by rfl
example : stars (born "aṣāḍhā" .masculine .«chaṇ») := by rfl
example : stars (born "tiṣya" .masculine (.keep .«aṇ»)) = false := by rfl
example : stars (born "abhijit" .masculine (.keep .«aṇ»)) := by rfl
example : stars (born "abhijit" .masculine (.luk .«añ»)) = false := by rfl

end Panini.Certified.OriginUsage
