import Std

/-!
# Local kṛt selection at the boundary of 3.2 and 3.3

The numbering follows the project's text at
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

The readings below follow the Kāśikā, with details from the Nyāsa as cited.
https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/द्वितीयः_पादः
https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/तृतीयः_पादः

The input is an analysis. Strings are lexical keys in IAST, with markers
retained where needed to distinguish roots. Homonymous roots are understood
in the senses used by the commentary. The lists give the contributions of
these clauses alone. Absence from a list makes no claim about other rules,
vārttikas, or unrecorded usage. The order of alternatives carries no priority.
-/

namespace Panini.Batch.B048

inductive Time where
  | past | present | future
  deriving DecidableEq, Repr

inductive Role where
  | agent | patient | instrument | other
  deriving DecidableEq, Repr

inductive Affix where
  | najing | aaru | kru | klukan | varac | kvip | du | stran | itra
  | un | manin | ini
  deriving DecidableEq, Repr

private def offer {α : Type} (p : Prop) [Decidable p] (xs : List α) : List α :=
  if p then xs else []

@[simp] private theorem mem_offer {α : Type} {x : α} {p : Prop} [Decidable p]
    {xs : List α} : x ∈ offer p xs ↔ p ∧ x ∈ xs := by
  by_cases h : p <;> simp [offer, h]

/-!
## 3.2.172–178

Restrict the present agent to habit, characteristic function, or proficiency
(3.2.134). The Kāśikā on 3.2.172 ends the preceding Vedic restriction.
On 3.2.178 we use only the three initial examples of the Kāśikā in the
same characteristic-agent setting, without inferring that it is necessary
for every possible kvip. The special operations on vāc etc. are outside this
sample. For dyut in 3.2.177 we model the attested vi + dyut combination
only. See also the Nyāsa for the analysis of grāva + stu.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.134.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.177.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.178.htm
-/

inductive Predication where
  | occasion | habit | characteristic | proficiency
  deriving DecidableEq, Repr

structure Context where
  time : Time
  role : Role
  pred : Predication
  deriving Repr

def characteristicAgent (c : Context) : Bool :=
  decide (c.time = .present ∧ c.role = .agent ∧ c.pred ≠ .occasion)

theorem agent_context_iff (c : Context) :
    characteristicAgent c = true ↔ c.time = .present ∧ c.role = .agent ∧
      (c.pred = .habit ∨ c.pred = .characteristic ∨ c.pred = .proficiency) := by
  cases c with
  | mk t r s => cases s <;> simp [characteristicAgent]

/-- The preceding member may be a preverb or, for stu, the nominal grāva.
The only secondary base considered here is formed with yaṅ. -/
structure Base where
  root : String
  prior : String := ""
  yang : Bool := false
  deriving Repr

def varacRoots := ["sthā", "īś", "bhās", "pis", "kas"]
def otherKvipRoots := ["yuj", "chid", "bhid"]

def namedKvipBase (b : Base) : Bool :=
  decide (b.root ∈ ["bhrāj", "bhās", "dhurv", "ūrj", "pṝ", "ju"] ∨
    (b.root = "dyut" ∧ b.prior = "vi") ∨ (b.root = "stu" ∧ b.prior = "grāva"))

def agentAffixes (c : Context) (b : Base) : List Affix :=
  offer (characteristicAgent c = true)
    (offer (b.yang = false)
      (offer (b.root ∈ ["svap", "tṛṣ"]) [.najing] ++
       offer (b.root ∈ ["śṝ", "vand"]) [.aaru] ++
       offer (b.root = "bhī") [.kru, .klukan] ++
       offer (b.root ∈ varacRoots) [.varac] ++
       offer (namedKvipBase b = true ∨ b.root ∈ otherKvipRoots) [.kvip]) ++
     offer (b.yang = true ∧ b.root = "yā") [.varac])

-- coverage: 3.2.172 | najin_iff | Present characteristic agents of simple svap and tṛṣ, without the dhṛṣ extension.
theorem najin_iff (c : Context) (b : Base) :
    .najing ∈ agentAffixes c b ↔ characteristicAgent c = true ∧ b.yang = false ∧
      (b.root = "svap" ∨ b.root = "tṛṣ") := by
  simp [agentAffixes]

-- coverage: 3.2.173 | aru_iff | Selects āru for the two simple roots in the shared agent context.
theorem aru_iff (c : Context) (b : Base) :
    .aaru ∈ agentAffixes c b ↔ characteristicAgent c = true ∧ b.yang = false ∧
      (b.root = "śṝ" ∨ b.root = "vand") := by
  simp [agentAffixes]

-- coverage: 3.2.174 | bhi_alternatives | Both stated affixes are offered together for bhī, excluding the vārttika.
theorem bhi_alternatives (c : Context) (b : Base) :
    (.kru ∈ agentAffixes c b ↔ .klukan ∈ agentAffixes c b) ∧
    (.kru ∈ agentAffixes c b ↔
      characteristicAgent c = true ∧ b.yang = false ∧ b.root = "bhī") := by
  simp [agentAffixes]

-- coverage: 3.2.175 | simple_varac_iff | Five lexical roots for varac in the simple-base branch.
theorem simple_varac_iff (c : Context) (b : Base) (h : b.yang = false) :
    .varac ∈ agentAffixes c b ↔ characteristicAgent c = true ∧ b.root ∈ varacRoots := by
  simp [agentAffixes, h]

-- coverage: 3.2.176 | intensive_varac_iff | Yaṅ changes the varac test to yā alone, retaining the agent context.
theorem intensive_varac_iff (c : Context) (b : Base) (h : b.yang = true) :
    .varac ∈ agentAffixes c b ↔ characteristicAgent c = true ∧ b.root = "yā" := by
  simp [agentAffixes, h]

theorem intensive_exact (c : Context) (b : Base) (h : b.yang = true) :
    agentAffixes c b =
      if characteristicAgent c = true ∧ b.root = "yā" then [.varac] else [] := by
  cases e : characteristicAgent c <;> simp [agentAffixes, offer, h, e]

theorem agent_kvip_iff (c : Context) (b : Base) :
    .kvip ∈ agentAffixes c b ↔ characteristicAgent c = true ∧ b.yang = false ∧
      (namedKvipBase b = true ∨ b.root ∈ otherKvipRoots) := by
  simp [agentAffixes]

-- coverage: 3.2.177 | stu_needs_grava | A nominal preceding member conditions the stu branch of characteristic kvip.
theorem stu_needs_grava (c : Context) (b : Base) (h : b.root = "stu") :
    .kvip ∈ agentAffixes c b ↔ characteristicAgent c = true ∧ b.yang = false ∧
      b.prior = "grāva" := by
  simp [agent_kvip_iff, namedKvipBase, otherKvipRoots, h]

-- coverage: 3.2.178 | further_kvip | Kāśikā's yuj, chid and bhid supply an additional characteristic-agent branch.
theorem further_kvip (c : Context) (b : Base)
    (h : b.root = "yuj" ∨ b.root = "chid" ∨ b.root = "bhid") :
    namedKvipBase b = false ∧
    (.kvip ∈ agentAffixes c b ↔ characteristicAgent c = true ∧ b.yang = false) := by
  rcases h with h | h | h <;>
    simp [agent_kvip_iff, namedKvipBase, otherKvipRoots, h]

theorem agent_examples :
    let c : Context := ⟨.present, .agent, .habit⟩
    agentAffixes c {root := "bhās"} = [.varac, .kvip] ∧
    agentAffixes c {root := "bhī"} = [.kru, .klukan] ∧
    agentAffixes c {root := "yā"} = [] ∧
    agentAffixes c {root := "yā", yang := true} = [.varac] ∧
    agentAffixes {c with pred := .occasion} {root := "svap"} = [] ∧
    agentAffixes {c with time := .past} {root := "vand"} = [] := by
  decide

/-!
## 3.2.179–180

Fix √bhū in the present. The Nyāsa distinguishes a surety interposed
between creditor and debtor from a person simply standing between places.
For this reading of antara we use just the attested combination with prati.
For names the caller supplies a naming use, not an arbitrary noun.
The stem here is the local concatenation before external sandhi. In this
one-root fragment kvip leaves ū intact and ḍu replaces the final part by u.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.178.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.180.htm
-/

inductive BhuUse where
  | name | surety | ordinary
  deriving DecidableEq, Repr

def bhuForms (pre : String) (use : BhuUse) : List (Affix × String) :=
  offer (use = .name ∨ (pre = "prati" ∧ use = .surety)) [(.kvip, pre ++ "bhū")] ++
  offer (use = .ordinary ∧ pre ∈ ["vi", "pra", "sam"]) [(.du, pre ++ "bhu")]

-- coverage: 3.2.179 | bhu_long_iff | Kvip of bhū in names and the prati surety reading retains ū.
theorem bhu_long_iff (pre stem : String) (use : BhuUse) :
    (.kvip, stem) ∈ bhuForms pre use ↔
      (use = .name ∨ (pre = "prati" ∧ use = .surety)) ∧ stem = pre ++ "bhū" := by
  simp [bhuForms]

-- coverage: 3.2.180 | bhu_short_iff | Ordinary non-name use and one of three preverbs jointly license short u from ḍu.
theorem bhu_short_iff (pre stem : String) (use : BhuUse) :
    (.du, stem) ∈ bhuForms pre use ↔
      (use = .ordinary ∧ pre ∈ ["vi", "pra", "sam"]) ∧ stem = pre ++ "bhu" := by
  simp [bhuForms]

theorem incompatible_bhu_forms (pre a b : String) (use : BhuUse)
    (h : (.kvip, a) ∈ bhuForms pre use) : (.du, b) ∉ bhuForms pre use := by
  obtain ⟨h | ⟨rfl, _⟩, _⟩ := (bhu_long_iff ..).mp h
  · simp [bhu_short_iff, h]
  · simp [bhu_short_iff]

theorem bhu_contrast :
    bhuForms "vi" .name = [(.kvip, "vibhū")] ∧
    bhuForms "vi" .ordinary = [(.du, "vibhu")] ∧
    bhuForms "prati" .surety = [(.kvip, "pratibhū")] ∧
    bhuForms "prati" .ordinary = [] := by
  decide

/-!
## 3.2.181–186

Here the role belongs to what is denoted by the derivative. It is distinct
from an accompanying nominal. In particular, 3.2.183 requires a *part* of
a plough or boar used as a means. The categories below separate the cited
readings and do not decide overlaps between naming and other readings.

The roots dheṭ and ḍudhāñ are kept distinct. In the list under 3.2.182
dāp is the cutting root, yu denotes mixing, yuj joining and si binding.
For 3.2.184 sū denotes impelling. Both pūṅ and pūñ are considered.
For 3.2.186 we use the Kāśikā's ordered pairing. The Tattvabodhinī
reports a different analysis too.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.181.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.182.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.185.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.186.htm
-/

inductive Referent where
  | ordinary | ploughPart | boarPart | designation | sage | deity
  deriving DecidableEq, Repr

def dapGroup := ["dāp", "nī", "śas", "yu", "yuj", "stu", "tud", "si",
    "sic", "mih", "pat", "daṃś", "nah"]
def artiGroup := ["ṛ", "lū", "dhū", "sū", "khan", "sah", "car"]
def puGroup := ["pūṅ", "pūñ"]

def roleAffixes (root : String) (role : Role) (ref : Referent) : List Affix :=
  offer (role = .patient ∧ root ∈ ["dheṭ", "ḍudhāñ"]) [.stran] ++
  offer (role = .instrument)
    (offer (root ∈ dapGroup) [.stran] ++
     offer (root ∈ artiGroup) [.itra]) ++
  offer (root ∈ puGroup)
    (offer (role = .instrument ∧ ref ∈ [Referent.ploughPart, .boarPart]) [.stran] ++
     offer (role = .instrument ∧ ref ∈ [Referent.designation, .sage]) [.itra] ++
     offer (role = .agent ∧ ref = .deity) [.itra])

-- coverage: 3.2.181 | patient_iff | Only the two dhā analyses contribute patient ṣṭran in this fragment.
theorem patient_iff (root : String) (ref : Referent) (a : Affix) :
    a ∈ roleAffixes root .patient ref ↔
      (root = "dheṭ" ∨ root = "ḍudhāñ") ∧ a = .stran := by
  simp [roleAffixes]

-- coverage: 3.2.182 | ordinary_stran_iff | In the ordinary instrument reading ṣṭran tests the thirteen-root dāp group.
theorem ordinary_stran_iff (root : String) :
    .stran ∈ roleAffixes root .instrument .ordinary ↔ root ∈ dapGroup := by
  simp [roleAffixes]

-- coverage: 3.2.184 | ordinary_itra_iff | In the ordinary instrument reading itra tests the seven-root ṛ group.
theorem ordinary_itra_iff (root : String) :
    .itra ∈ roleAffixes root .instrument .ordinary ↔ root ∈ artiGroup := by
  simp [roleAffixes]

-- coverage: 3.2.183 | pu_stran_iff | For either pū, ṣṭran needs an instrumental part of a plough or boar.
theorem pu_stran_iff (root : String) (role : Role) (ref : Referent) (h : root ∈ puGroup) :
    .stran ∈ roleAffixes root role ref ↔
      role = .instrument ∧ (ref = .ploughPart ∨ ref = .boarPart) := by
  simp [puGroup] at h
  rcases h with rfl | rfl <;> simp [roleAffixes, puGroup, dapGroup]

-- coverage: 3.2.185 | pu_designation_iff | In a conventional designation both pū roots require the instrumental role for itra.
theorem pu_designation_iff (root : String) (role : Role) (a : Affix) (h : root ∈ puGroup) :
    a ∈ roleAffixes root role .designation ↔ role = .instrument ∧ a = .itra := by
  simp [puGroup] at h
  rcases h with rfl | rfl <;> simp [roleAffixes, puGroup, dapGroup, artiGroup]

-- coverage: 3.2.186 | sage_and_deity | In the Kāśikā reading the sage is instrumental and the deity agentive.
theorem sage_and_deity (root : String) (role : Role) (h : root ∈ puGroup) :
    (.itra ∈ roleAffixes root role .sage ↔ role = .instrument) ∧
    (.itra ∈ roleAffixes root role .deity ↔ role = .agent) := by
  simp [puGroup] at h
  rcases h with rfl | rfl <;> simp [roleAffixes, puGroup, artiGroup]

/-- In contrast with the two coexisting agent affixes of bhās, these
disjoint lexical lists and separated readings yield at most one affix. -/
theorem role_affix_unique (root : String) (role : Role) (ref : Referent) :
    (roleAffixes root role ref).length ≤ 1 := by
  by_cases hp : root ∈ puGroup
  · simp [puGroup] at hp
    rcases hp with rfl | rfl <;> cases role <;> cases ref <;> decide
  cases role with
  | agent | other => simp [roleAffixes, offer, hp]
  | patient =>
    simp [roleAffixes, offer, hp]
    split <;> decide
  | instrument =>
    by_cases hd : root ∈ dapGroup
    · have disjoint : ∀ r ∈ dapGroup, r ∉ artiGroup := by decide
      simp [roleAffixes, offer, hp, hd, disjoint root hd]
    · simp [roleAffixes, offer, hp, hd]
      split <;> decide

theorem role_examples :
    roleAffixes "dheṭ" .instrument .ordinary = [] ∧
    roleAffixes "dāp" .patient .ordinary = [] ∧
    roleAffixes "dāp" .instrument .ordinary = [.stran] ∧
    roleAffixes "khan" .instrument .ordinary = [.itra] ∧
    roleAffixes "pūṅ" .instrument .ordinary = [] ∧
    roleAffixes "pūṅ" .instrument .boarPart = [.stran] ∧
    roleAffixes "pūṅ" .instrument .designation = [.itra] ∧
    roleAffixes "pūñ" .agent .sage = [] ∧
    roleAffixes "pūñ" .instrument .deity = [] := by
  decide

/-!
## 3.2.187–188

This is the additional present interpretation of kta. A negative result
for the past leaves the ordinary past rule 3.2.102 untouched. Input sounds
come from an upadeśa before marker deletion, ignoring accent and vowel
nasality. A synthetic long-ī input below tests the marker boundary.
The initial ñi consists of ñ and short i. For 3.2.188 use the three explicit
senses as glossed by the Kāśikā, without its extensions inferred from ca.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.187.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.188.htm
-/

inductive Sense where
  | desire | knowledge | honour | other
  deriving DecidableEq, Repr

def initialNyi (sounds : List String) : Bool :=
  decide (sounds.take 2 = ["ñ", "i"])

def presentKta (t : Time) (sounds : List String) (sense : Sense) : Bool :=
  decide (t = .present ∧
    (initialNyi sounds = true ∨ sense ∈ [Sense.desire, .knowledge, .honour]))

theorem initialNyi_iff (sounds : List String) :
    initialNyi sounds = true ↔ ∃ rest, sounds = "ñ" :: "i" :: rest := by
  cases sounds with
  | nil => simp [initialNyi]
  | cons a tail => cases tail <;> simp [initialNyi]

-- coverage: 3.2.187 | kta_by_marker | Outside the three senses, the present extension reads the initial ñi marker.
theorem kta_by_marker (t : Time) (sounds : List String) :
    presentKta t sounds .other = true ↔
      t = .present ∧ ∃ rest, sounds = "ñ" :: "i" :: rest := by
  simp [presentKta, initialNyi_iff]

-- coverage: 3.2.188 | kta_by_sense | For roots without ñi, desire, knowledge or honour gives the present extension.
theorem kta_by_sense (t : Time) (sounds : List String) (s : Sense)
    (h : initialNyi sounds = false) :
    presentKta t sounds s = true ↔ t = .present ∧
      (s = .desire ∨ s = .knowledge ∨ s = .honour) := by
  simp [presentKta, h]

theorem kta_examples :
    presentKta .present ["ñ", "i", "m", "i", "d", "ā"] .other = true ∧
    presentKta .present ["ñ", "ī", "m", "i", "d", "ā"] .other = false ∧
    presentKta .present ["p", "ū", "j", "a"] .honour = true ∧
    presentKta .past ["p", "ū", "j", "a"] .honour = false := by
  decide

/-!
## 3.3.1–3

The Kāśikā treats these as usage-dependent. We generate selected stems
only, projecting the first uṇ series onto kṛ, vā and pā, and using its
three past examples with manin. For future gami-ādi we choose the ini
branch in the Nyāsa. The ā preverb changes the vowel of gam. The future
reading is assigned to the derivative, with no future inflection of the
input root. Grade changes below are local to these examples. No general
phonology, rule of unrestricted productivity, or inflection is intended.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.1.htm
https://ashtadhyayi.com/sutraani/3/3/2
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.3.htm
-/

def unadiForms (t : Time) (pre root : String) (designation : Bool) :
    List (Affix × String) :=
  match t with
  | .present =>
    let base := if root = "kṛ" then "kār" else root ++ "y"
    offer (designation = true ∧ pre = "" ∧ root ∈ ["kṛ", "vā", "pā"])
      [(.un, base ++ "u")]
  | .past =>
    let base := if root = "vṛt" then "vart" else root
    offer (pre = "" ∧ root ∈ ["vṛt", "car", "bhas"]) [(.manin, base ++ "man")]
  | .future =>
    let base := if root = "bhū" then "bhāv" else if pre = "ā" then "gām" else root
    offer ((root = "gam" ∧ pre ∈ ["", "ā"]) ∨ (root = "bhū" ∧ pre = ""))
      [(.ini, pre ++ base ++ "in")]

-- coverage: 3.3.1 | un_designation_iff | Present uṇ designations from the first three roots of the cited series.
theorem un_designation_iff (t : Time) (pre root : String) (name : Bool) :
    (∃ stem, (.un, stem) ∈ unadiForms t pre root name) ↔
      t = .present ∧ name = true ∧ pre = "" ∧ root ∈ ["kṛ", "vā", "pā"] := by
  cases t <;> simp [unadiForms]

-- coverage: 3.3.2 | past_manin_iff | The past extension uses only the three attested manin examples in this sample.
theorem past_manin_iff (t : Time) (pre root : String) (name : Bool) :
    (∃ stem, (.manin, stem) ∈ unadiForms t pre root name) ↔
      t = .past ∧ pre = "" ∧ root ∈ ["vṛt", "car", "bhas"] := by
  cases t <;> simp [unadiForms]

-- coverage: 3.3.3 | future_ini_iff | Future ini for gam, ā plus gam and bhū in the gami-ādi series.
theorem future_ini_iff (t : Time) (pre root : String) (name : Bool) :
    (∃ stem, (.ini, stem) ∈ unadiForms t pre root name) ↔
      t = .future ∧ ((root = "gam" ∧ pre ∈ ["", "ā"]) ∨ (root = "bhū" ∧ pre = "")) := by
  cases t <;> simp [unadiForms]

theorem unadi_examples :
    unadiForms .present "" "kṛ" true = [(.un, "kāru")] ∧
    unadiForms .present "" "vā" true = [(.un, "vāyu")] ∧
    unadiForms .present "" "pā" true = [(.un, "pāyu")] ∧
    unadiForms .present "" "kṛ" false = [] ∧
    unadiForms .past "" "kṛ" true = [] ∧
    unadiForms .past "" "vṛt" false = [(.manin, "vartman")] ∧
    unadiForms .past "" "car" false = [(.manin, "carman")] ∧
    unadiForms .past "" "bhas" false = [(.manin, "bhasman")] ∧
    unadiForms .future "" "gam" false = [(.ini, "gamin")] ∧
    unadiForms .future "ā" "gam" false = [(.ini, "āgāmin")] ∧
    unadiForms .future "" "bhū" false = [(.ini, "bhāvin")] ∧
    unadiForms .future "ā" "bhū" false = [] := by
  decide

end Panini.Batch.B048
