import Panini.RuleExact
import Panini.Batch.B096
import Panini.Batch.B097

/-!
# Taddhita grant, retention and loss in Aṣṭādhyāyī 5.1

The reference text used throughout for the local readings and the lists is
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/

Each input starts with a connected paraphrase and a decision to use a
derivative. We ask about a particular prescription. The case is that
of the supporting term. The operation is on the grammatical affix, with
markers, before sound changes, accent, gender and inflection.

There are three kinds of steps.

* A lexical prescription generates affixes in its semantic domain.
* A construction with *yathāvihitam* supplies the case and interpretation
  to affixes selected upstream. These queries transport an actual
  inherited affix choice. They do not infer which lexical prescription
  generated it. Different inherited alternatives may be passed separately.
* A luk rule takes an existing affix to a zero or visible realization,
  keeping its identity in either trace.

Defaults are tested before later specializations. A provision carrying
ca, vā or anyatarasyām includes the alternatives it retains. Separate
supplementary formations are excluded unless explicitly mentioned.

Lexical forms use IAST with citation stems before junction. For a
last-member test the base field gives the member itself. The Kāśikā on
5.1.20 permits earlier lexical grants on compounds ending in the named
word. From there the extension is to numeral-first compounds without
a previous luk. A lexical item can itself be complex, e.g. sarvabhūmi.
Form records further composition around such a lexical unit. This
also applies to the X-bhāra unit formed inside the query on 5.1.50.
-/

namespace Panini.Certified.Exchange

open Batch
open B097 (Vibhakti)

inductive Form where
  | direct
  | numerical (first : String)
  | dvigu (first : String)
  | previousLuk
  | otherCompound
  deriving DecidableEq

def Form.named : Form → Bool
  | .direct | .numerical _ | .dvigu _ => true
  | _ => false

def Named (f : Form) : Prop :=
  f = .direct ∨ (∃ n, f = .numerical n) ∨ (∃ n, f = .dvigu n)

theorem named_iff (f : Form) : f.named = true ↔ Named f := by
  cases f <;> simp [Form.named, Named]

def Form.count : Form → Option String
  | .dvigu n => some n
  | _ => none

def Dvigu (f : Form) := ∃ n, f = .dvigu n

theorem dvigu_iff (f : Form) : f.count.isSome = true ↔ Dvigu f := by
  cases f <;> simp [Form.count, Dvigu]

theorem count_iff (f : Form) (n : String) : f.count = some n ↔ f = .dvigu n := by
  cases f <;> simp [Form.count]

/-! ## Benefit, designated materials and potential

The three construction rules take the current affix of 5.1.1–4.
An analysis with both cha and yat can be passed as such. Specific
substitutions within the lexical rules are independent steps.

In a material paraphrase the dative names the later product. The
derivative denotes the matter transformed into it. A container for
the product or a place that produces it is insufficient. An explicit
purpose, excluding other uses, is distinct from mere possibility.
-/

inductive Prior where
  | cha | yat | either
  deriving DecidableEq

/-- cha, yat, thyan, kha, ṇa, ḍhañ, khañ, ñya, añ. -/
inductive EarlyAffix where
  | cha | yat | thyan | kha | na | dhanj | khanj | nya | anj | other
  deriving DecidableEq

def Prior.menu : Prior → List EarlyAffix
  | .cha => [.cha]
  | .yat => [.yat]
  | .either => [.yat, .cha]

def Carries (p : Prior) (a : EarlyAffix) : Prop :=
  (a = .cha ∧ p ≠ .yat) ∨ (a = .yat ∧ p ≠ .cha)

theorem carries_iff (p : Prior) (a : EarlyAffix) : a ∈ p.menu ↔ Carries p a := by
  cases p <;> simp [Prior.menu,Carries,or_comm]

inductive Material where
  | leather | otherMatter | sourceSite | accessory | unrelated
  deriving DecidableEq

inductive Earlier where
  | benefit
  | product (fromWhat : Material) (solePurpose : Bool)
  | potential (target : Vibhakti) (reading : B096.Reading)
  | other
  deriving DecidableEq

structure Early where
  base : String
  source : Vibhakti
  meaning : Earlier
  result : EarlyAffix
  inherited : Prior := .cha
  naming : Bool := false
  bodyPart : Bool := false
  compound : Bool := false
  karmadharaya : Bool := false
  bodyMeaning : Bool := false

def benefit (q : Early) := q.meaning == .benefit && q.source == .dat

def material (q : Early) := q.source == .dat &&
  match q.meaning with
  | .product m true => [Material.leather,.otherMatter].contains m
  | _ => false

def potential (q : Early) := q.source == .nom &&
  match q.meaning with
  | .potential t .possibleByFitness => [Vibhakti.gen,.loc].contains t
  | _ => false

def Benefit (q : Early) : Prop := q.source = .dat ∧ q.meaning = .benefit

def Product (q : Early) : Prop := q.source = .dat ∧
  (q.meaning = .product .leather true ∨ q.meaning = .product .otherMatter true)

def Fitness (q : Early) : Prop := q.source = .nom ∧
  (q.meaning = .potential .gen .possibleByFitness ∨
   q.meaning = .potential .loc .possibleByFitness)

theorem benefit_iff (q : Early) : benefit q = true ↔ Benefit q := by
  simp [benefit,Benefit,and_comm]

theorem material_iff (q : Early) : material q = true ↔ Product q := by
  cases h : q.meaning with
  | product m p => cases p <;> simp [material,Product,h]
  | _ => simp [material,Product,h]

theorem potential_iff (q : Early) : potential q = true ↔ Fitness q := by
  cases h : q.meaning with
  | potential t r => cases r <;> simp [potential,Fitness,h]
  | _ => simp [potential,Fitness,h]

def introduce (construction : Early → Bool) (q : Early) :=
  if construction q then q.inherited.menu.contains q.result else false

def Allowed (p : Early → Prop) (q : Early) := p q ∧ Carries q.inherited q.result

theorem introduce_iff (b : Early → Bool) (q : Early) :
    introduce b q = true ↔ b q = true ∧ Carries q.inherited q.result := by
  simp [introduce,carries_iff]


def blanketRun (q : Early) :=
  ["kambala"].contains q.base && q.naming &&
    (benefit q || material q || potential q) && q.result == .yat

-- coverage: 5.1.3 | exactBlanket | Yat from kambala in the three pre-purchase constructions only for a name
-- reading: 5.1.3 | exactBlanket | Kāśikā on saṃjñā as a condition on the derived expression, with 5.1.20 last-member scope | Lexical base, naming use, case, intended relation and proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactBlanket : RuleExact "5.1.3" blanketRun
    (fun q => q.base = "kambala" ∧ q.naming = true ∧
      (Benefit q ∨ Product q ∨ Fitness q) ∧ q.result = .yat) := by
  refine ⟨?_,⟨{base := "kambala",source := .dat,meaning := .product .otherMatter true,result := .yat,naming := true},rfl⟩,
    ⟨{base := "kambala",source := .dat,meaning := .product .otherMatter true,result := .yat},rfl⟩⟩
  intro q
  simp [blanketRun,benefit_iff,material_iff,potential_iff,and_assoc,or_assoc]

-- coverage: 5.1.5 | exactBenefit | Transfer the prescribed affix alternatives to a dative support for what benefits it
-- reading: 5.1.5 | exactBenefit | Kāśikā on tasmai as the supporting case and hita as the denotation, before the special lexical grants | Source case, semantic relation, upstream cha or yat choices and proposed affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactBenefit : RuleExact "5.1.5" (introduce benefit) (Allowed Benefit) := by
  refine ⟨?_,⟨{base := "apūpa",source := .dat,meaning := .benefit,result := .yat,inherited := .either},rfl⟩,
    ⟨{base := "apūpa",source := .gen,meaning := .benefit,result := .yat,inherited := .either},rfl⟩⟩
  intro q
  rw [introduce_iff,benefit_iff]
  rfl

-- coverage: 5.1.12 | exactProduct | Transfer the prescribed affix from a dative product to its actual material set apart for that product
-- reading: 5.1.12 | exactProduct | Kāśikā on the material cause and exclusivity of purpose, rejecting an accessory or production site | Source case, semantic relation, upstream cha or yat choices and proposed affix, material relation and intended exclusivity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactProduct : RuleExact "5.1.12" (introduce material) (Allowed Product) := by
  refine ⟨?_,⟨{base := "aṅgāra",source := .dat,meaning := .product .otherMatter true,result := .cha},rfl⟩,
    ⟨{base := "udaka",source := .dat,meaning := .product .sourceSite true,result := .cha},rfl⟩⟩
  intro q
  rw [introduce_iff,material_iff]
  rfl

-- coverage: 5.1.16 | exactFitness | Transfer the prescribed alternatives from a nominative possibility to a genitive or locative target on grounds of suitability
-- reading: 5.1.16 | exactFitness | Kāśikā on yogyatā, excluding mere acquisition or material purpose, in both formulations | Source case, semantic relation, upstream cha or yat choices and proposed affix, target case and reading of syāt | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactFitness : RuleExact "5.1.16" (introduce potential) (Allowed Fitness) := by
  refine ⟨?_,⟨{base := "prākāra",source := .nom,meaning := .potential .loc .possibleByFitness,result := .cha},rfl⟩,
    ⟨{base := "prāsāda",source := .nom,meaning := .potential .gen .prospectiveAcquisition,result := .cha},rfl⟩⟩
  intro q
  rw [introduce_iff,potential_iff]
  rfl

def earlyGrant (domain : Early → Bool) (lex : Early → Bool) (a : EarlyAffix) (q : Early) :=
  let available := if domain q && lex q then [a] else []
  available.contains q.result

theorem early_iff (d l : Early → Bool) (a : EarlyAffix) (q : Early) :
    earlyGrant d l a q = true ↔ d q = true ∧ l q = true ∧ q.result = a := by
  simp [earlyGrant, and_assoc]


-- coverage: 5.1.6 | exactPart | A term for a part of a living body takes yat in the dative benefit relation
-- reading: 5.1.6 | exactPart | Kāśikā on prāṇikāya, so a bodily nābhi is distinct from a hub under 5.1.2 | Canonical lexical member, case of support, semantic relation and proposed suffix, denotation of the member | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactPart : RuleExact "5.1.6" (earlyGrant benefit Early.bodyPart .yat)
    (fun q => Benefit q ∧ q.bodyPart = true ∧ q.result = .yat) := by
  refine ⟨?_,⟨{base := "nābhi",source := .dat,meaning := .benefit,result := .yat,bodyPart := true},rfl⟩,
    ⟨{base := "nābhi",source := .dat,meaning := .benefit,result := .yat},rfl⟩⟩
  intro q
  rw [early_iff,benefit_iff]

/-- Distinguish vṛṣa from vṛṣan, brahman from brāhmaṇa.
Kāśikā explains the last item ratha by ca. -/
def khalaList := ["khala","yava","māṣa","tila","vṛṣa","brahman","ratha"]

def Khala (s : String) := s = "khala" ∨ s = "yava" ∨ s = "māṣa" ∨ s = "tila" ∨
  s = "vṛṣa" ∨ s = "brahman" ∨ s = "ratha"

-- coverage: 5.1.7 | exactKhala | Yat in the benefit construction for the six named stems and ratha
-- reading: 5.1.7 | exactKhala | Kāśikā on ca adding ratha, with lexical vṛṣa and brahman distinguished from near neighbors | Canonical lexical member, case of support, semantic relation and proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactKhala : RuleExact "5.1.7"
    (earlyGrant benefit (fun q => khalaList.contains q.base) .yat)
    (fun q => Benefit q ∧ Khala q.base ∧ q.result = .yat) := by
  refine ⟨?_,⟨{base := "ratha",source := .dat,meaning := .benefit,result := .yat},rfl⟩,
    ⟨{base := "vṛṣan",source := .dat,meaning := .benefit,result := .yat},rfl⟩⟩
  intro q
  simp [early_iff,benefit_iff,khalaList,Khala]

-- coverage: 5.1.8 | exactFlock | Aja and avi take thyan in the dative benefit construction
-- reading: 5.1.8 | exactFlock | Kāśikā on the two lexical exceptions to cha under tasmai hitam | Canonical lexical member, case of support, semantic relation and proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactFlock : RuleExact "5.1.8"
    (earlyGrant benefit (fun q => ["aja","avi"].contains q.base) .thyan)
    (fun q => Benefit q ∧ (q.base = "aja" ∨ q.base = "avi") ∧ q.result = .thyan) := by
  refine ⟨?_,⟨{base := "avi",source := .dat,meaning := .benefit,result := .thyan},rfl⟩,
    ⟨{base := "aja",source := .dat,meaning := .benefit,result := .cha},rfl⟩⟩
  intro q
  simp [early_iff,benefit_iff]

/-- For this test the input is the whole lexical identity for ātman or
viśvajana, and the last member if bhoga. The compound analysis and
the sense 'body' belong to the input, independently of the affix. -/
def selfWords (q : Early) :=
  q.base == "ātman" || (q.base == "viśvajana" && q.karmadharaya) ||
    (q.compound && q.base == "bhoga" && q.bodyMeaning)

def SelfWords (q : Early) := q.base = "ātman" ∨
  (q.base = "viśvajana" ∧ q.karmadharaya = true) ∨
  (q.base = "bhoga" ∧ q.compound = true ∧ q.bodyMeaning = true)

-- coverage: 5.1.9 | exactBody | Kha for ātman, karmadhāraya viśvajana or a compound ending in bhoga meaning body under dative benefit
-- reading: 5.1.9 | exactBody | Kāśikā applies the explicit final-member condition only to bhoga and excludes separate lexical supplements | Canonical lexical member, case of support, semantic relation and proposed suffix, compound analysis and sense of bhoga | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactBody : RuleExact "5.1.9" (earlyGrant benefit selfWords .kha)
    (fun q => Benefit q ∧ SelfWords q ∧ q.result = .kha) := by
  refine ⟨?_,⟨{base := "bhoga",source := .dat,meaning := .benefit,result := .kha,compound := true,bodyMeaning := true},rfl⟩,
    ⟨{base := "bhoga",source := .dat,meaning := .benefit,result := .kha,bodyMeaning := true},rfl⟩⟩
  intro q
  simp [early_iff,benefit_iff,selfWords,SelfWords,or_assoc,and_assoc,and_left_comm]

def pairRun (q : Early) :=
  let ix := ["sarva","puruṣa"].idxOf q.base
  benefit q && [EarlyAffix.na,.dhanj][ix]? == some q.result

-- coverage: 5.1.10 | exactPair | Assign ṇa to sarva and ḍhañ to puruṣa in the dative benefit construction
-- reading: 5.1.10 | exactPair | Kāśikā on the ordered sūtra pair before the separate optionality and additional puruṣa senses | Canonical lexical member, case of support, semantic relation and proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactPair : RuleExact "5.1.10" pairRun
    (fun q => Benefit q ∧ ((q.base = "sarva" ∧ q.result = .na) ∨
      (q.base = "puruṣa" ∧ q.result = .dhanj))) := by
  refine ⟨?_,⟨{base := "sarva",source := .dat,meaning := .benefit,result := .na},rfl⟩,
    ⟨{base := "puruṣa",source := .dat,meaning := .benefit,result := .na},rfl⟩⟩
  intro q
  by_cases hs : q.base = "sarva"
  · simp [pairRun,benefit_iff,hs,List.idxOf_cons] <;> simp [eq_comm]
  by_cases hp : q.base = "puruṣa"
  · simp [pairRun,benefit_iff,hp,List.idxOf_cons] <;> simp [eq_comm]
  · have hn : q.base ∉ ["sarva","puruṣa"] := by simp [hs,hp]
    simp [pairRun, List.idxOf_eq_length hn, hs,hp]

-- coverage: 5.1.11 | exactStudent | Māṇava and caraka take khañ under the dative benefit reading
-- reading: 5.1.11 | exactStudent | Kāśikā on both stems receiving the same exception to cha | Canonical lexical member, case of support, semantic relation and proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactStudent : RuleExact "5.1.11"
    (earlyGrant benefit (fun q => ["māṇava","caraka"].contains q.base) .khanj)
    (fun q => Benefit q ∧ (q.base = "māṇava" ∨ q.base = "caraka") ∧ q.result = .khanj) := by
  refine ⟨?_,⟨{base := "māṇava",source := .dat,meaning := .benefit,result := .khanj},rfl⟩,
    ⟨{base := "caraka",source := .dat,meaning := .benefit,result := .kha},rfl⟩⟩
  intro q
  simp [early_iff,benefit_iff]


/-- The svārtha extension to upadhi itself is separate according to
Bālamanoramā. The requirement that the material be intended for
the product therefore remains in force in this sūtra query. -/
-- coverage: 5.1.13 | exactRoof | For material destined solely for chadis, upadhi or bali select ḍhañ
-- reading: 5.1.13 | exactRoof | Bālamanoramā on the dative material construction, treating the separate svārtha use of upadhi as a vārttika | Canonical lexical member, case of support, semantic relation and proposed suffix, link between matter and product | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.13.htm
theorem exactRoof : RuleExact "5.1.13"
    (earlyGrant material (fun q => ["chadis","upadhi","bali"].contains q.base) .dhanj)
    (fun q => Product q ∧ (q.base = "chadis" ∨ q.base = "upadhi" ∨ q.base = "bali") ∧
      q.result = .dhanj) := by
  refine ⟨?_,⟨{base := "chadis",source := .dat,meaning := .product .leather true,result := .dhanj},rfl⟩,
    ⟨{base := "bali",source := .dat,meaning := .product .otherMatter false,result := .dhanj},rfl⟩⟩
  intro q
  simp [early_iff,material_iff]

-- coverage: 5.1.14 | exactShoes | For the source of ṛṣabha or upānah select ñya even when the material is leather
-- reading: 5.1.14 | exactShoes | Kāśikā on the priority of ñya for footwear over the following leather provision | Canonical lexical member, case of support, semantic relation and proposed suffix, link between matter and product | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactShoes : RuleExact "5.1.14"
    (earlyGrant material (fun q => ["ṛṣabha","upānah"].contains q.base) .nya)
    (fun q => Product q ∧ (q.base = "ṛṣabha" ∨ q.base = "upānah") ∧ q.result = .nya) := by
  refine ⟨?_,⟨{base := "upānah",source := .dat,meaning := .product .leather true,result := .nya},rfl⟩,
    ⟨{base := "upānah",source := .dat,meaning := .product .leather true,result := .anj},rfl⟩⟩
  intro q
  simp [early_iff,material_iff]

/-- The *grant* of 5.1.15 before blocking by earlier, higher-priority
grants. The latter are real, e.g. the example for 5.1.14. The proposed
base names the manufactured item, never the supplying leather as such. -/
-- coverage: 5.1.15 | exactLeather | Select añ on the product word when the dedicated material denoted is leather
-- reading: 5.1.15 | exactLeather | Kāśikā reads carmaṇaḥ as genitive. This is its local grant before resolving pūrvavipratiṣedha with 5.1.2, 13 and 14 | Canonical lexical member, case of support, semantic relation and proposed suffix, link between matter and product | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactLeather : RuleExact "5.1.15"
    (earlyGrant material (fun q => q.meaning == .product .leather true) .anj)
    (fun q => q.source = .dat ∧ q.meaning = .product .leather true ∧ q.result = .anj) := by
  refine ⟨?_,⟨{base := "varatrā",source := .dat,meaning := .product .leather true,result := .anj},rfl⟩,
    ⟨{base := "carman",source := .dat,meaning := .product .otherMatter true,result := .anj},rfl⟩⟩
  intro q
  by_cases h : q.meaning = .product .leather true <;> simp [early_iff,material_iff,Product,h]

-- coverage: 5.1.17 | exactMoat | Parikhā selects ḍhañ for either relation expressing suitability
-- reading: 5.1.17 | exactMoat | Kāśikā on ḍhañ displacing cha under both potential constructions | Canonical lexical member, case of support, semantic relation and proposed suffix, relation of the potential target | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactMoat : RuleExact "5.1.17"
    (earlyGrant potential (fun q => q.base == "parikhā") .dhanj)
    (fun q => Fitness q ∧ q.base = "parikhā" ∧ q.result = .dhanj) := by
  refine ⟨?_,⟨{base := "parikhā",source := .nom,meaning := .potential .loc .possibleByFitness,result := .dhanj},rfl⟩,
    ⟨{base := "parikhā",source := .nom,meaning := .potential .gen .possibleByFitness,result := .cha},rfl⟩⟩
  intro q
  simp [early_iff,potential_iff]

/-! ## Ārhīya lexical selection

The construction context is independently identified. The inner heading
of 5.1.19 runs through "deserves", inclusive. These lexical rules apply
to any construction in that family, before sense-specific overrides.
The base field is a lexical stem, including its meaning where relevant,
e.g. pāda as a measure and śūrpa as a unit of capacity. Numeral status,
grammatical ending and the identity of a hundred in the derivative's
denotation are independent of final spelling.
-/

open B096 (Affix Ending)

inductive Use where
  | earlier | purchase | cause | ruler | known | field | payment | transport
  | capacity | sharePriceWage | measure | deserves | later
  deriving DecidableEq

def Use.inner : Use → Bool
  | .earlier | .later => false
  | _ => true

def Arhiya (u : Use) : Prop := u = .purchase ∨ u = .cause ∨ u = .ruler ∨
  u = .known ∨ u = .field ∨ u = .payment ∨ u = .transport ∨ u = .capacity ∨
  u = .sharePriceWage ∨ u = .measure ∨ u = .deserves

theorem inner_iff (u : Use) : u.inner = true ↔ Arhiya u := by
  cases u <;> simp [Use.inner,Arhiya]

structure Lexical where
  base : String
  use : Use
  proposal : Affix
  form : Form := .direct
  number : Option Ending := none
  sameHundred : Bool := false
  naming : Bool := false

def licenses (menu : Lexical → List Affix) (q : Lexical) :=
  if q.use.inner then (menu q).contains q.proposal else false

def Local (p : Lexical → Prop) (q : Lexical) := Arhiya q.use ∧ p q

theorem licenses_iff (m : Lexical → List Affix) (q : Lexical) :
    licenses m q = true ↔ Arhiya q.use ∧ q.proposal ∈ m q := by
  simp [licenses,inner_iff]

def offer {α : Type} (b : Bool) (xs : List α) := if b then xs else []

theorem offer_iff {α : Type} {x : α} {b : Bool} {xs : List α} :
    x ∈ offer b xs ↔ b = true ∧ x ∈ xs := by
  cases b <;> simp [offer]


/-- The class of the support is supplied independently of which
construction it enters. Project the inner grant of the two headings.
Position 37 represents the common heading in all ārhīya constructions. -/
def innerDefault (p : Lexical × B096.Class) :=
  licenses (fun _ => (B096.heading 37 p.2).filter (· == .thak)) p.1

-- coverage: 5.1.19 | exactInner | Prescribe ṭhak throughout the ārhīya constructions through deserving except for gopuccha, numerals and measures
-- reading: 5.1.19 | exactInner | Kāśikā on inclusive ā, before the lexical and relation-specific prescriptions | Construction family and classification of the supporting word, proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactInner : RuleExact "5.1.19" innerDefault
    (fun p => Arhiya p.1.use ∧ p.2 ≠ .gopuccha ∧ p.2 ≠ .numeral ∧ p.2 ≠ .measure ∧
      p.1.proposal = .thak) := by
  refine ⟨?_,⟨({base := "vastrayugma",use := .deserves,proposal := .thak},.ordinary),rfl⟩,
    ⟨({base := "prastha",use := .purchase,proposal := .thak},.measure),rfl⟩⟩
  rintro ⟨q,c⟩
  cases c <;> simp [innerDefault,licenses_iff,B096.heading]

def coins (q : Lexical) : List Affix :=
  offer (q.form == .direct &&
    ["niṣka","paṇa","pāda","māṣa","vāha","droṇa","ṣaṣṭi"].contains q.base) [.thak]

def Niska (w : String) := w = "niṣka" ∨ w = "paṇa" ∨ w = "pāda" ∨
  w = "māṣa" ∨ w = "vāha" ∨ w = "droṇa" ∨ w = "ṣaṣṭi"

-- coverage: 5.1.20 | exactCoins | Use ṭhak on the seven uncompounded niṣkādi bases under the ārhīya heading
-- reading: 5.1.20 | exactCoins | Kāśikā with the full seven-entry list and explicit asamāsa restriction | Construction family, canonical stem and compound analysis, proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactCoins : RuleExact "5.1.20" (licenses coins)
    (Local fun q => q.form = .direct ∧ Niska q.base ∧ q.proposal = .thak) := by
  refine ⟨?_,⟨{base := "niṣka",use := .purchase,proposal := .thak},rfl⟩,
    ⟨{base := "niṣka",use := .purchase,proposal := .thak,form := .dvigu "dvi"},rfl⟩⟩
  intro q
  simp [licenses_iff,Local,coins,offer_iff,Niska,and_assoc]

def hundred (q : Lexical) : List Affix :=
  offer (q.form == .direct && q.base == "śata" && !q.sameHundred) [.than,.yat]

-- coverage: 5.1.21 | exactHundred | Ṭhan and yat for uncompounded śata unless the derivative denotes the very hundred expressed by the base
-- reading: 5.1.21 | exactHundred | Kāśikā carries asamāsa by ca and does not block a distinct hundred in the context | Construction family, canonical stem and compound analysis, proposed suffix, identity of the hundred denoted | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactHundred : RuleExact "5.1.21" (licenses hundred)
    (Local fun q => q.base = "śata" ∧ q.form = .direct ∧ q.sameHundred = false ∧
      (q.proposal = .than ∨ q.proposal = .yat)) := by
  refine ⟨?_,⟨{base := "śata",use := .purchase,proposal := .yat},rfl⟩,
    ⟨{base := "śata",use := .measure,proposal := .yat,sameHundred := true},rfl⟩⟩
  intro q
  simp [licenses_iff,Local,hundred,offer_iff,and_assoc,and_left_comm]

/-- Endings classify the whole analyzed numeral. The ti of ḍati is
not the significant ti excluded here, so kati is in the other class. -/
def numberMenu (q : Lexical) : List Affix :=
  match q.number with
  | some .other | some .vatu => [.kan false]
  | _ => []

-- coverage: 5.1.22 | exactNumber | Kan on numerals except those ending in significant ti or śat, prior to optional iṭ
-- reading: 5.1.22 | exactNumber | Kāśikā excludes morphological ti rather than the incidental final syllable of kati | Construction, optional numeral analysis with its morphological ending, proposed affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactNumber : RuleExact "5.1.22" (licenses numberMenu)
    (Local fun q => (∃ e, q.number = some e ∧ e ≠ .ti ∧ e ≠ .sat) ∧ q.proposal = .kan false) := by
  refine ⟨?_,⟨{base := "kati",use := .purchase,number := some .other,proposal := .kan false},rfl⟩,
    ⟨{base := "saptati",use := .purchase,number := some .ti,proposal := .kan false},rfl⟩⟩
  intro q
  cases h : q.number with
  | none => simp [licenses_iff,Local,numberMenu,h]
  | some e => cases e <;> simp [licenses_iff,Local,numberMenu,h]

def itMenu (q : Lexical) : List Affix :=
  if q.number == some .vatu then Affix.kan true :: numberMenu q else []

-- coverage: 5.1.23 | exactAugment | After a vatu-final numeral permit kan both with and without iṭ
-- reading: 5.1.23 | exactAugment | Kāśikā treats the inherited suffix itself as the recipient of optional iṭ | Construction, numeral and morphological ending, proposed affix with augment status | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactAugment : RuleExact "5.1.23" (licenses itMenu)
    (Local fun q => q.number = some .vatu ∧
      (q.proposal = .kan false ∨ q.proposal = .kan true)) := by
  refine ⟨?_,⟨{base := "tāvat",use := .purchase,number := some .vatu,proposal := .kan true},rfl⟩,
    ⟨{base := "pañcan",use := .purchase,number := some .other,proposal := .kan true},rfl⟩⟩
  intro q
  by_cases h : q.number = some .vatu <;>
    simp [licenses_iff,Local,itMenu,numberMenu,h,or_comm]

def namedMenu (words : List String) (xs : List Affix) (q : Lexical) :=
  offer (q.form.named && words.contains q.base) xs

theorem menu_iff (words : List String) (xs : List Affix) (q : Lexical) :
    q.proposal ∈ namedMenu words xs q ↔
      Named q.form ∧ q.base ∈ words ∧ q.proposal ∈ xs := by
  simp [namedMenu,offer_iff,named_iff,and_assoc]

def decades (q : Lexical) :=
  namedMenu ["viṃśati","triṃśat"] [if q.naming then .kan false else .dvun] q

-- coverage: 5.1.24 | exactDecades | Viṃśati and triṃśat receive ḍvun outside naming use and kan in names
-- reading: 5.1.24 | exactDecades | Kāśikā yogavibhāga restoring kan for these two despite the preceding ending exclusions | Construction family, canonical stem and compound analysis, proposed suffix, naming use of derivative | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactDecades : RuleExact "5.1.24" (licenses decades)
    (Local fun q => Named q.form ∧ (q.base = "viṃśati" ∨ q.base = "triṃśat") ∧
      ((q.naming = false ∧ q.proposal = .dvun) ∨
       (q.naming = true ∧ q.proposal = .kan false))) := by
  refine ⟨?_,⟨{base := "viṃśati",use := .purchase,proposal := .dvun},rfl⟩,
    ⟨{base := "triṃśat",use := .purchase,proposal := .dvun,naming := true},rfl⟩⟩
  intro q
  cases h : q.naming <;> simp [licenses_iff,Local,decades,menu_iff,h]


-- coverage: 5.1.25 | exactKamsa | Kaṃsa takes ṭiṭhan under the ārhīya heading
-- reading: 5.1.25 | exactKamsa | Kāśikā on kaṃsa as unit, before luk and excluding the independent ardha and kārṣāpaṇa supplements | Construction family, canonical stem and compound analysis, proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactKamsa : RuleExact "5.1.25" (licenses (namedMenu ["kaṃsa"] [.tithan]))
    (Local fun q => Named q.form ∧ q.base = "kaṃsa" ∧ q.proposal = .tithan) := by
  refine ⟨?_,⟨{base := "kaṃsa",use := .purchase,proposal := .tithan},rfl⟩,
    ⟨{base := "kaṃsa",use := .purchase,proposal := .than},rfl⟩⟩
  intro q
  simp [licenses_iff,Local,menu_iff]

-- coverage: 5.1.26 | exactBasket | Śūrpa as a measure takes añ or ṭhañ in the ārhīya senses
-- reading: 5.1.26 | exactBasket | Kāśikā on anyatarasyām preserving ṭhañ and the prior-luk exclusion explained at 5.1.20 | Construction family, canonical stem and compound analysis, proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactBasket : RuleExact "5.1.26" (licenses (namedMenu ["śūrpa"] [.anj,.thanj]))
    (Local fun q => Named q.form ∧ q.base = "śūrpa" ∧
      (q.proposal = .anj ∨ q.proposal = .thanj)) := by
  refine ⟨?_,⟨{base := "śūrpa",use := .purchase,proposal := .anj},rfl⟩,
    ⟨{base := "śūrpa",use := .purchase,proposal := .anj,form := .previousLuk},rfl⟩⟩
  intro q
  simp [licenses_iff,Local,menu_iff]

-- coverage: 5.1.27 | exactFour | Śatamāna, viṃśatika, sahasra and vasana take aṇ before compound-specific changes
-- reading: 5.1.27 | exactFour | Kāśikā on the four aṇ grants overriding the ordinary selection | Construction family, canonical stem and compound analysis, proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactFour : RuleExact "5.1.27"
    (licenses (namedMenu ["śatamāna","viṃśatika","sahasra","vasana"] [.an]))
    (Local fun q => Named q.form ∧ (q.base = "śatamāna" ∨ q.base = "viṃśatika" ∨
      q.base = "sahasra" ∨ q.base = "vasana") ∧ q.proposal = .an) := by
  refine ⟨?_,⟨{base := "sahasra",use := .purchase,proposal := .an},rfl⟩,
    ⟨{base := "vasana",use := .purchase,proposal := .anj},rfl⟩⟩
  intro q
  simp [licenses_iff,Local,menu_iff]

/-! ## Compound-sensitive prescriptions

Here dvigu is the numeral compound being formed for this very
taddhita derivation. This differs from a numeral-initial compound
already used as a unit (Kāśikā on 5.1.20). The special first member
adhyardha is included even when the construction is not tagged dvigu.

For optional luk we take the reading that relaxes the mandatory
loss of 5.1.28 in its own domain. The saṃjñā test concerns the
derived expression. The proposals preserve the input suffix, so a
separate alternative such as prati for kārṣāpaṇa is external.
-/

def Form.eligible : Form → Bool
  | .numerical n => n == "adhyardha"
  | f => f.count.isSome

def Compound (f : Form) := f = .numerical "adhyardha" ∨ Dvigu f

theorem eligible_iff (f : Form) : f.eligible = true ↔ Compound f := by
  cases f <;> simp [Form.eligible,Compound,Dvigu,Form.count]

def Form.twoThree (f : Form) := [some "dvi",some "tri"].contains f.count

def TwoThree (f : Form) := f = .dvigu "dvi" ∨ f = .dvigu "tri"

theorem twoThree_iff (f : Form) : f.twoThree = true ↔ TwoThree f := by
  simp [Form.twoThree,TwoThree,count_iff]

inductive Trace where
  | visible (a : Affix)
  | luk (a : Affix)
  | sthan  -- visible ṣṭhan of the later lexical prescriptions
  deriving DecidableEq

/-- Unlike a particular lexical menu, luk ranges over any pending
ārhīya affix. The input is its grammatical citation with markers, e.g.
ṣṭhan, gha, ghan, khañ or ḍaṇ. Lexical authorization precedes this step.
The trace stores the exact citation, not a phonetic ending like -ika. -/
inductive LossTrace where
  | visible (source : String)
  | luk (source : String)
  deriving DecidableEq

structure Loss where
  form : Form
  base : String
  use : Use
  affix : String
  result : LossTrace
  naming : Bool := false

def processLoss (filterBase : Loss → Bool) (optional : Bool) (q : Loss) :=
  let xs := if optional then [LossTrace.visible q.affix] else []
  if q.use.inner && !q.naming && filterBase q then
    (LossTrace.luk q.affix :: xs).contains q.result
  else false

def LossScope (p : Loss → Prop) (q : Loss) :=
  Arhiya q.use ∧ q.naming = false ∧ p q

def Alternative (q : Loss) :=
  q.result = .luk q.affix ∨ q.result = .visible q.affix

theorem process_iff (b : Loss → Bool) (opt : Bool) (q : Loss) :
    processLoss b opt q = true ↔ Arhiya q.use ∧ q.naming = false ∧ b q = true ∧
      (q.result = .luk q.affix ∨ opt = true ∧ q.result = .visible q.affix) := by
  cases opt <;> simp [processLoss,inner_iff,and_assoc]

-- coverage: 5.1.28 | exactLoss | Delete an ārhīya affix after adhyardha-first bases and dvigus unless the product is a name
-- reading: 5.1.28 | exactLoss | Kāśikā on the two compound routes and naming status before narrower exceptions | Construction family, source of compound, current affix in full citation form, naming status and proposed trace | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactLoss : RuleExact "5.1.28" (processLoss (fun q => q.form.eligible) false)
    (LossScope fun q => Compound q.form ∧ q.result = .luk q.affix) := by
  refine ⟨?_,⟨⟨.numerical "adhyardha","śūrpa",.purchase,"añ",.luk "añ",false⟩,rfl⟩,
    ⟨⟨.dvigu "pañcan","kalāpa",.purchase,"ṭhak",.luk "ṭhak",true⟩,rfl⟩⟩
  intro q
  simp [process_iff,LossScope,eligible_iff]

/-- The ṣṭhan prescribed by 5.1.46 for a field is within the general
scope. The protection of the homonymous affix in 5.1.54 belongs to a
different construction. Loss preserves the identity of the source. -/
example :
    processLoss (fun q => q.form.eligible) false
      ⟨.dvigu "dvi","pātra",.field,"ṣṭhan",.luk "ṣṭhan",false⟩ = true ∧
    processLoss (fun q => q.form.eligible) false
      ⟨.dvigu "dvi","pātra",.field,"ṣṭhan",.luk "ṭhan",false⟩ = false := by decide

def coinLoss (q : Loss) := q.form.eligible && ["kārṣāpaṇa","sahasra"].contains q.base

-- coverage: 5.1.29 | exactCoinLoss | Kārṣāpaṇa or sahasra at the end of the relevant compound makes the existing luk optional
-- reading: 5.1.29 | exactCoinLoss | Kāśikā treats mandatory loss as relaxed, without the suvarṇa and śatamāna supplements | Construction and compound analysis, naming status, existing affix and proposed realization | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactCoinLoss : RuleExact "5.1.29" (processLoss coinLoss true)
    (LossScope fun q => Compound q.form ∧ (q.base = "kārṣāpaṇa" ∨ q.base = "sahasra") ∧
      Alternative q) := by
  refine ⟨?_,⟨⟨.dvigu "dvi","sahasra",.purchase,"aṇ",.visible "aṇ",false⟩,rfl⟩,
    ⟨⟨.direct,"sahasra",.purchase,"aṇ",.luk "aṇ",false⟩,rfl⟩⟩
  intro q
  simp [process_iff,LossScope,coinLoss,Alternative,eligible_iff,and_assoc]

def smallLoss (w : String) (q : Loss) := q.form.twoThree && w == q.base

theorem small_iff (w : String) (q : Loss) :
    processLoss (smallLoss w) true q = true ↔
    LossScope (fun x => TwoThree x.form ∧ x.base = w ∧ Alternative x) q := by
  simp [process_iff,smallLoss,LossScope,Alternative,twoThree_iff,and_assoc]
  rw [eq_comm (a := w)]
  exact fun _ _ _ _ => Iff.rfl

-- coverage: 5.1.30 | exactNiskaLoss | Optional luk on niṣka in a dvigu with dvi or tri
-- reading: 5.1.30 | exactNiskaLoss | Kāśikā drops the independent adhyardha route, excluding the separate bahu supplement | Construction and compound analysis, naming status, existing affix and proposed realization | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactNiskaLoss : RuleExact "5.1.30" (processLoss (smallLoss "niṣka") true)
    (LossScope fun q => TwoThree q.form ∧ q.base = "niṣka" ∧ Alternative q) := by
  exact ⟨small_iff _,⟨⟨.dvigu "dvi","niṣka",.purchase,"ṭhañ",.luk "ṭhañ",false⟩,rfl⟩,
    ⟨⟨.dvigu "catur","niṣka",.purchase,"ṭhañ",.visible "ṭhañ",false⟩,rfl⟩⟩

-- coverage: 5.1.31 | exactBistaLoss | Optional luk on bista in a dvigu with dvi or tri
-- reading: 5.1.31 | exactBistaLoss | Kāśikā on ca carrying dvi and tri, before extending the separate bahu supplement | Construction and compound analysis, naming status, existing affix and proposed realization | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactBistaLoss : RuleExact "5.1.31" (processLoss (smallLoss "bista") true)
    (LossScope fun q => TwoThree q.form ∧ q.base = "bista" ∧ Alternative q) := by
  exact ⟨small_iff _,⟨⟨.dvigu "tri","bista",.purchase,"ṭhañ",.visible "ṭhañ",false⟩,rfl⟩,
    ⟨⟨.numerical "adhyardha","bista",.purchase,"ṭhañ",.visible "ṭhañ",false⟩,rfl⟩⟩


/-- These special prescriptions would be idle under deletion. They
supply a new affix, which is heard. -/
def compoundChoice (names : List String) (a : Affix) (q : Lexical) :=
  offer (q.form.eligible && names.contains q.base) [a]

theorem compound_choice_iff (names : List String) (a : Affix) (q : Lexical) :
    licenses (compoundChoice names a) q = true ↔
      Local (fun x => Compound x.form ∧ x.base ∈ names ∧ x.proposal = a) q := by
  simp [licenses_iff,Local,compoundChoice,offer_iff,eligible_iff,and_assoc]

-- coverage: 5.1.32 | exactTwenty | Viṃśatika in an adhyardha-first base or dvigu takes kha
-- reading: 5.1.32 | exactTwenty | Kāśikā on the compound-specific kha displacing aṇ and escaping regular luk | Construction family, canonical stem and compound analysis, proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactTwenty : RuleExact "5.1.32" (licenses (compoundChoice ["viṃśatika"] .kha))
    (Local fun q => Compound q.form ∧ q.base = "viṃśatika" ∧ q.proposal = .kha) := by
  refine ⟨?_,⟨{base := "viṃśatika",use := .purchase,form := .dvigu "dvi",proposal := .kha},rfl⟩,
    ⟨{base := "viṃśatika",use := .purchase,proposal := .kha},rfl⟩⟩
  intro q
  simp [compound_choice_iff]

-- coverage: 5.1.33 | exactKhari | Khārī in an adhyardha-first base or dvigu takes īkan
-- reading: 5.1.33 | exactKhari | Kāśikā on inherited compound scope, excluding supplements for bare khārī and for kākiṇī | Construction family, canonical stem and compound analysis, proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactKhari : RuleExact "5.1.33" (licenses (compoundChoice ["khārī"] .ikan))
    (Local fun q => Compound q.form ∧ q.base = "khārī" ∧ q.proposal = .ikan) := by
  refine ⟨?_,⟨{base := "khārī",use := .purchase,form := .numerical "adhyardha",proposal := .ikan},rfl⟩,
    ⟨{base := "khārī",use := .purchase,proposal := .ikan},rfl⟩⟩
  intro q
  simp [compound_choice_iff]

-- coverage: 5.1.34 | exactCoinYat | Paṇa, pāda, māṣa and śata take yat in adhyardha-first bases and dvigus
-- reading: 5.1.34 | exactCoinYat | Kāśikā with the measure reading of pāda, before a separate śata supplement at 5.1.35 | Construction family, canonical stem and compound analysis, proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactCoinYat : RuleExact "5.1.34"
    (licenses (compoundChoice ["paṇa","pāda","māṣa","śata"] .yat))
    (Local fun q => Compound q.form ∧
      (q.base = "paṇa" ∨ q.base = "pāda" ∨ q.base = "māṣa" ∨ q.base = "śata") ∧
      q.proposal = .yat) := by
  refine ⟨?_,⟨{base := "māṣa",use := .purchase,form := .dvigu "tri",proposal := .yat},rfl⟩,
    ⟨{base := "māṣa",use := .purchase,proposal := .yat},rfl⟩⟩
  intro q
  simp [compound_choice_iff]

/-- The residual ṭhañ is the one subject to ordinary 5.1.28.
In a name the naming exception makes it audible. -/
structure Weight where
  use : Use
  form : Form
  base : String
  result : Trace
  naming : Bool := false

def weightMenu (addAn : Bool) (q : Weight) :=
  if q.use.inner && q.base == "śāṇa" &&
     (if addAn then q.form.twoThree else q.form.eligible) then
    let fallback := if q.naming then Trace.visible .thanj else Trace.luk .thanj
    let ordinary := [Trace.visible .yat, fallback]
    if addAn then Trace.visible .an :: ordinary else ordinary
  else []

def weightRun (addAn : Bool) (q : Weight) := (weightMenu addAn q).contains q.result

def WeightChoices (q : Weight) :=
  q.result = .visible .yat ∨
  (q.naming = false ∧ q.result = .luk .thanj) ∨
  (q.naming = true ∧ q.result = .visible .thanj)

-- coverage: 5.1.35 | exactWeight | Śāṇa in the two compound contexts permits yat or the ordinary ṭhañ trace
-- reading: 5.1.35 | exactWeight | Kāśikā on optional yat, resolving luk of the residual ṭhañ under 5.1.28 before adding the special aṇ | Construction, lexical base, compound analysis, naming status and proposed visible or deleted affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactWeight : RuleExact "5.1.35" (weightRun false)
    (fun q => Arhiya q.use ∧ q.base = "śāṇa" ∧ Compound q.form ∧ WeightChoices q) := by
  refine ⟨?_,⟨⟨.purchase,.numerical "adhyardha","śāṇa",.visible .yat,false⟩,rfl⟩,
    ⟨⟨.purchase,.dvigu "catur","śāṇa",.visible .thanj,false⟩,rfl⟩⟩
  intro q
  cases h : q.naming <;>
    simp [weightRun,weightMenu,inner_iff,eligible_iff,WeightChoices,h,and_assoc]

-- coverage: 5.1.36 | exactSmallWeight | For a śāṇa dvigu in dvi or tri add aṇ alongside yat and the regular ṭhañ trace
-- reading: 5.1.36 | exactSmallWeight | Kāśikā on the three branches, preserving the 5.1.28 treatment of the fallback | Construction, lexical base, compound analysis, naming status and proposed visible or deleted affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactSmallWeight : RuleExact "5.1.36" (weightRun true)
    (fun q => Arhiya q.use ∧ q.base = "śāṇa" ∧ TwoThree q.form ∧
      (q.result = .visible .an ∨ WeightChoices q)) := by
  refine ⟨?_,⟨⟨.purchase,.dvigu "dvi","śāṇa",.visible .an,false⟩,rfl⟩,
    ⟨⟨.purchase,.dvigu "catur","śāṇa",.visible .an,false⟩,rfl⟩⟩
  intro q
  cases h : q.naming <;>
    simp [weightRun,weightMenu,inner_iff,twoThree_iff,WeightChoices,h,and_assoc]


/-! ## Case and denotation of the ārhīya derivative

For nonspecific grants the procedure applies the inner or outer default
according to the class of the support. A previously specified affix
(overriding that default) can instead be supplied together with the
outcome of any prior luk. In either case the procedure checks the
case and interpretation independently. A trace for a specific lexical
grant replaces this general choice. For a basic affix grant the trace
precedes further loss unless an explicit luk decision is included.

The first field of a payment is its type. Revenue is the proprietor's
due share, profit the excess over cost, duty the royal levy for
protection, and upadā a bribe. The target is independently analyzed,
so a recipient construed as a locus counts as locative.
-/

inductive PriorChoice where
  | defaultChoice
  | given (a : Affix) (elided : Bool)

inductive Number where
  | singular | dual | plural
  deriving DecidableEq

/-- The number of price units is recoverable from the lexical expression
or evidence about the transaction, e.g. the impossibility of paying with
one mung bean. Morphological number alone supplies no such evidence. -/
inductive Evidence where
  | lexical | circumstantial | none
  deriving DecidableEq

inductive Act where
  | take | carry | bringAbout
  | contain | remove | cook
  | other
  deriving DecidableEq

inductive Amount where
  | share | price | wage | measure | other
  deriving DecidableEq

inductive Relation where
  | buys (role : B097.PurchaseRole)
  | indicates (kind : B097.Cause)
  | lord | known
  | sown (role : B097.SowingRole)
  | pays (kind : B097.Payment) (target : Vibhakti)
  | acts (verb : Act)
  | has (portion : Amount) (target : Vibhakti)
  | other
  deriving DecidableEq

structure Trade where
  base : String
  source : Vibhakti
  relation : Relation
  result : Trace
  form : Form := .direct
  classOf : B096.Class := .ordinary
  prior : PriorChoice := .defaultChoice
  number : Number := .singular
  evidence : Evidence := .none
  ordinal : Bool := false
  halfCoin : Bool := false
  naming : Bool := false

def current (q : Trade) : List Trace :=
  match q.prior with
  | .defaultChoice => (B096.heading 37 q.classOf).map Trace.visible
  | .given a true => [.luk a]
  | .given a false => [.visible a]

def Inherited (q : Trade) : Prop :=
  match q.prior with
  | .defaultChoice =>
      (q.classOf = .ordinary ∧ q.result = .visible .thak) ∨
      (q.classOf ≠ .ordinary ∧ q.result = .visible .thanj)
  | .given a b =>
      (b = true ∧ q.result = .luk a) ∨ (b = false ∧ q.result = .visible a)

theorem inherited_iff (q : Trade) : q.result ∈ current q ↔ Inherited q := by
  cases h : q.prior with
  | defaultChoice => cases hc : q.classOf <;> simp [current,h,Inherited,hc,B096.heading]
  | given a b => cases b <;> simp [current,h,Inherited]

def run (frame : Trade → Bool) (choices : Trade → List Trace) (q : Trade) :=
  if frame q then (choices q).contains q.result else false

theorem run_iff (f : Trade → Bool) (xs : Trade → List Trace) (q : Trade) :
    run f xs q = true ↔ f q = true ∧ q.result ∈ xs q := by
  simp [run]

def named (words : List String) (xs : List Trace) (q : Trade) :=
  offer (q.form.named && words.contains q.base) xs

theorem named_trade_iff (words : List String) (xs : List Trace) (q : Trade) :
    q.result ∈ named words xs q ↔ Named q.form ∧ q.base ∈ words ∧ q.result ∈ xs := by
  simp [named,offer_iff,named_iff,and_assoc]

def purchase (q : Trade) :=
  q.source == .ins && q.relation == .buys .price &&
    (q.number == .singular || q.evidence != .none)

def Price (q : Trade) := q.source = .ins ∧ q.relation = .buys .price ∧
  (q.number = .singular ∨ q.evidence = .lexical ∨ q.evidence = .circumstantial)


-- coverage: 5.1.37 | exactPrice | Apply the prescribed affix to the instrumental price of a purchase, requiring independent number evidence for a nonsingular price
-- reading: 5.1.37 | exactPrice | Kāśikā excludes the buyer and mere implement and allows plural goods or explicit numbers when identifiable | Case, relation and support class, any already selected affix and prior luk, proposed trace, source number and evidence | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactPrice : RuleExact "5.1.37" (run purchase current)
    (fun q => Price q ∧ Inherited q) := by
  refine ⟨?_,⟨{base := "dvi",source := .ins,relation := .buys .price,number := .dual,evidence := .lexical,prior := .given (.kan false) false,result := .visible (.kan false)},rfl⟩,
    ⟨{base := "prastha",source := .ins,relation := .buys .price,number := .dual,classOf := .measure,result := .visible .thanj},rfl⟩⟩
  intro q
  cases h : q.evidence <;> simp [run_iff,purchase,Price,inherited_iff,h,and_assoc]

/-- A connection to someone or something, or an occurrence portending
good or harm, is the sign or cause of the genitive support. -/
def sign (q : Trade) :=
  q.source == .gen && [Relation.indicates .connection,.indicates .portent].contains q.relation

def Sign (q : Trade) :=
  q.source = .gen ∧ (q.relation = .indicates .connection ∨ q.relation = .indicates .portent)

theorem sign_iff (q : Trade) : sign q = true ↔ Sign q := by
  simp [sign,Sign]

-- coverage: 5.1.38 | exactSign | Apply the prescribed suffix to a genitive support for a connection or portent serving as its nimitta
-- reading: 5.1.38 | exactSign | Kāśikā on the two qualifying types of nimitta, excluding independent medical supplements | Case, relation and support class, any already selected affix and prior luk, proposed trace | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactSign : RuleExact "5.1.38" (run sign current)
    (fun q => Sign q ∧ Inherited q) := by
  refine ⟨?_,⟨{base := "śata",source := .gen,relation := .indicates .portent,prior := .given .yat false,result := .visible .yat},rfl⟩,
    ⟨{base := "śata",source := .gen,relation := .indicates .other,prior := .given .yat false,result := .visible .yat},rfl⟩⟩
  intro q
  simp [run_iff,sign_iff,inherited_iff]


/-- The lexical field is IAST as before. For dvyac we separately
take the actual full stem in SLP1, one character per segment including
ai and au. We count sounds in the stem, not in the stem plus case ending. -/
structure Phonetic where
  request : Trade
  segments : String

def horseList := ["aśva","aśman","gaṇa","ūrṇā","umā","vasu","varṣa","bhaṅga"]

def Horse (w : String) := w = "aśva" ∨ w = "aśman" ∨ w = "gaṇa" ∨ w = "ūrṇā" ∨
  w = "umā" ∨ w = "vasu" ∨ w = "varṣa" ∨ w = "bhaṅga"

def twoVowels (s : String) : Prop :=
  ∃ a b, (s.toList.filter fun x => "aAiIuUfFxXeEoO".toList.contains x) = [a,b]

theorem two_iff (s : String) : B097.nuclei s = 2 ↔ twoVowels s := by
  unfold B097.nuclei twoVowels
  generalize s.toList.filter _ = xs
  cases xs with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b xs => simp

def signYat (x : Phonetic) :=
  let q := x.request
  let excluded := [B096.Class.numeral,.measure].contains q.classOf ||
    (q.form.named && horseList.contains q.base)
  sign q && !excluded &&
    ((q.form.named && q.base == "go") || B097.nuclei x.segments == 2) &&
    q.result == .visible .yat

def SignYat (x : Phonetic) :=
  let q := x.request
  Sign q ∧ q.classOf ≠ .numeral ∧ q.classOf ≠ .measure ∧
    ¬(Named q.form ∧ Horse q.base) ∧
    ((Named q.form ∧ q.base = "go") ∨ twoVowels x.segments) ∧ q.result = .visible .yat

-- coverage: 5.1.39 | exactTwoVowels | Nimitta gives yat for go or a two-vowel stem, excluding numbers, measures and all eight aśvādi entries
-- reading: 5.1.39 | exactTwoVowels | Kāśikā on the three exclusions and full lexical list before the brahmavarcas supplement | Canonical stem, compound structure, paraphrase relation and case, proposed suffix, class and full SLP1 stem | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
-- connects: Panini.Batch.B096 | Panini.Batch.B097 | exactTwoVowels | The support classification excludes numerals and measures independently of the count of vocalic segments
theorem exactTwoVowels : RuleExact "5.1.39" signYat SignYat := by
  refine ⟨?_,⟨⟨{base := "dhana",source := .gen,relation := .indicates .portent,result := .visible .yat},"Dana"⟩,rfl⟩,
    ⟨⟨{base := "ūrṇā",source := .gen,relation := .indicates .connection,result := .visible .yat},"UrRA"⟩,rfl⟩⟩
  intro x
  cases h : x.request.form <;>
    simp [signYat,SignYat,sign_iff,two_iff,h,Form.named,Named,horseList,Horse,not_or,and_assoc]

-- coverage: 5.1.40 | exactSon | In both nimitta readings putra takes cha or yat
-- reading: 5.1.40 | exactSon | Kāśikā on ca preserving the grant from two vowels | Canonical stem, compound structure, paraphrase relation and case, proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactSon : RuleExact "5.1.40" (run sign (named ["putra"] [.visible .cha,.visible .yat]))
    (fun q => Sign q ∧ Named q.form ∧ q.base = "putra" ∧
      (q.result = .visible .cha ∨ q.result = .visible .yat)) := by
  refine ⟨?_,⟨{base := "putra",source := .gen,relation := .indicates .connection,result := .visible .cha},rfl⟩,
    ⟨{base := "putra",source := .gen,relation := .lord,result := .visible .cha},rfl⟩⟩
  intro q
  simp [run_iff,sign_iff,named_trade_iff]

/-- All three rules use one ordered pair, although 42 ends the
nimitta condition and 43 changes the case. -/
def earth (q : Trade) :=
  let i := ["sarvabhūmi","pṛthivī"].idxOf q.base
  offer q.form.named (([Affix.an,.anj][i]?).toList.map Trace.visible)

def Earth (q : Trade) := Named q.form ∧
  ((q.base = "sarvabhūmi" ∧ q.result = .visible .an) ∨
   (q.base = "pṛthivī" ∧ q.result = .visible .anj))

theorem earth_iff (q : Trade) : q.result ∈ earth q ↔ Earth q := by
  by_cases h : q.base = "sarvabhūmi"
  · simp [earth,offer_iff,named_iff,Earth,h,List.idxOf_cons]
  by_cases ht : q.base = "pṛthivī"
  · simp [earth,offer_iff,named_iff,Earth,ht,List.idxOf_cons]
  · have hn : q.base ∉ ["sarvabhūmi","pṛthivī"] := by simp [h,ht]
    simp [earth,offer_iff,Earth,h,ht,List.idxOf_eq_length hn]

-- coverage: 5.1.41 | exactEarth | In the connection or portent construction choose aṇ for sarvabhūmi and añ for pṛthivī
-- reading: 5.1.41 | exactEarth | Kāśikā on ordered selection under the inherited genitive nimitta construction | Canonical stem, compound structure, paraphrase relation and case, proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactEarth : RuleExact "5.1.41" (run sign earth)
    (fun q => Sign q ∧ Earth q) := by
  refine ⟨?_,⟨{base := "pṛthivī",source := .gen,relation := .indicates .portent,result := .visible .anj},rfl⟩,
    ⟨{base := "sarvabhūmi",source := .gen,relation := .indicates .portent,result := .visible .anj},rfl⟩⟩
  intro q
  simp [run_iff,sign_iff,earth_iff]

def ruler (q : Trade) := q.source == .gen && q.relation == .lord
def known (q : Trade) := q.source == .loc && q.relation == .known

-- coverage: 5.1.42 | exactRuler | For the ruler of genitive sarvabhūmi or pṛthivī preserve the paired aṇ and añ assignments
-- reading: 5.1.42 | exactRuler | Kāśikā on the repeated genitive ending the nimitta restriction | Canonical stem, compound structure, paraphrase relation and case, proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactRuler : RuleExact "5.1.42" (run ruler earth)
    (fun q => q.source = .gen ∧ q.relation = .lord ∧ Earth q) := by
  refine ⟨?_,⟨{base := "sarvabhūmi",source := .gen,relation := .lord,result := .visible .an},rfl⟩,
    ⟨{base := "sarvabhūmi",source := .loc,relation := .lord,result := .visible .an},rfl⟩⟩
  intro q
  simp [run_iff,ruler,earth_iff,and_assoc]

-- coverage: 5.1.43 | exactFame | For being known in locative sarvabhūmi or pṛthivī retain the respective aṇ and añ
-- reading: 5.1.43 | exactFame | Kāśikā carries the ordered affixes with a change to locative support for vidita | Canonical stem, compound structure, paraphrase relation and case, proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactFame : RuleExact "5.1.43" (run known earth)
    (fun q => q.source = .loc ∧ q.relation = .known ∧ Earth q) := by
  refine ⟨?_,⟨{base := "pṛthivī",source := .loc,relation := .known,result := .visible .anj},rfl⟩,
    ⟨{base := "pṛthivī",source := .gen,relation := .known,result := .visible .anj},rfl⟩⟩
  intro q
  simp [run_iff,known,earth_iff,and_assoc]

-- coverage: 5.1.44 | exactWorld | In the fame reading locative loka and sarvaloka take ṭhañ
-- reading: 5.1.44 | exactWorld | Kāśikā on both stems in the tatravidita construction | Canonical stem, compound structure, paraphrase relation and case, proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactWorld : RuleExact "5.1.44" (run known (named ["loka","sarvaloka"] [.visible .thanj]))
    (fun q => q.source = .loc ∧ q.relation = .known ∧ Named q.form ∧
      (q.base = "loka" ∨ q.base = "sarvaloka") ∧ q.result = .visible .thanj) := by
  refine ⟨?_,⟨{base := "sarvaloka",source := .loc,relation := .known,result := .visible .thanj},rfl⟩,
    ⟨{base := "loka",source := .loc,relation := .known,result := .visible .thak},rfl⟩⟩
  intro q
  simp [run_iff,known,named_trade_iff,and_assoc]


/-! ## Sowing and payments -/

def sowing (q : Trade) := q.source == .gen && q.relation == .sown .seed

def Field (q : Trade) := q.source = .gen ∧ q.relation = .sown .seed

theorem field_iff (q : Trade) : sowing q = true ↔ Field q := by
  simp [sowing,Field]

-- coverage: 5.1.45 | exactSowing | Apply the prescribed suffix for a field sown with the amount expressed by the genitive base
-- reading: 5.1.45 | exactSowing | Kāśikā takes vāpa as the field and the support as what is sown rather than the sower | Case, relation and support class, any already selected affix and prior luk, proposed trace | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactSowing : RuleExact "5.1.45" (run sowing current)
    (fun q => Field q ∧ Inherited q) := by
  refine ⟨?_,⟨{base := "prastha",source := .gen,relation := .sown .seed,classOf := .measure,result := .visible .thanj},rfl⟩,
    ⟨{base := "prastha",source := .gen,relation := .sown .sower,classOf := .measure,result := .visible .thanj},rfl⟩⟩
  intro q
  simp [run_iff,field_iff,inherited_iff]

def vessel (q : Trade) :=
  if q.classOf == .measure then named ["pātra"] [.sthan] q else []

-- coverage: 5.1.46 | exactFieldVessel | Genitive pātra as a seed measure for a field takes ṣṭhan
-- reading: 5.1.46 | exactFieldVessel | Kāśikā on the measure sense of pātra, preserving the two affix markers | Canonical stem, compound structure, paraphrase relation and case, proposed suffix, lexical use as a measure | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactFieldVessel : RuleExact "5.1.46" (run sowing vessel)
    (fun q => Field q ∧ q.classOf = .measure ∧ Named q.form ∧ q.base = "pātra" ∧
      q.result = .sthan) := by
  refine ⟨?_,⟨{base := "pātra",source := .gen,relation := .sown .seed,classOf := .measure,result := .sthan},rfl⟩,
    ⟨{base := "pātra",source := .gen,relation := .sown .seed,classOf := .measure,result := .visible .than},rfl⟩⟩
  intro q
  by_cases h : q.classOf = .measure <;> simp [run_iff,field_iff,vessel,h,named_trade_iff]

def payment (q : Trade) :=
  q.source == .nom &&
  match q.relation with
  | .pays kind .loc => kind != .other
  | _ => false

def Payment (q : Trade) := q.source = .nom ∧
  (q.relation = .pays .interest .loc ∨ q.relation = .pays .revenue .loc ∨
   q.relation = .pays .profit .loc ∨ q.relation = .pays .duty .loc ∨
   q.relation = .pays .bribe .loc)

theorem payment_iff (q : Trade) : payment q = true ↔ Payment q := by
  cases h : q.relation with
  | pays k c =>
    by_cases hc : c = .loc
    · cases k <;> simp [payment,Payment,h,hc]
    · cases c <;> simp_all [payment,Payment]
  | _ => simp [payment,Payment,h]

-- coverage: 5.1.47 | exactPayment | Apply the prescribed suffix for the locus of a nominative payment of interest, revenue, profit, duty or bribe
-- reading: 5.1.47 | exactPayment | Kāśikā on five distributive readings, including recipients construed as loci, before a separate dative supplement | Case, relation and support class, any already selected affix and prior luk, proposed trace, target case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactPayment : RuleExact "5.1.47" (run payment current)
    (fun q => Payment q ∧ Inherited q) := by
  refine ⟨?_,⟨{base := "sahasra",source := .nom,relation := .pays .profit .loc,prior := .given .an false,result := .visible .an},rfl⟩,
    ⟨{base := "sahasra",source := .nom,relation := .pays .profit .dat,prior := .given .an false,result := .visible .an},rfl⟩⟩
  intro q
  simp [run_iff,payment_iff,inherited_iff]

def ordinalMenu (q : Trade) :=
  if q.ordinal then [.visible .than]
  else offer (q.halfCoin && q.form.named && q.base == "ardha") [Trace.visible .than]

-- coverage: 5.1.48 | exactFraction | Ordinals and ardha denoting half a rūpaka take ṭhan for the five payments
-- reading: 5.1.48 | exactFraction | Kāśikā treats pūraṇa as a class and ardha as a conventional monetary term | Canonical stem, compound structure, paraphrase relation and case, proposed suffix, ordinal status, target case and half-rūpaka meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactFraction : RuleExact "5.1.48" (run payment ordinalMenu)
    (fun q => Payment q ∧ (q.ordinal = true ∨
      (q.halfCoin = true ∧ Named q.form ∧ q.base = "ardha")) ∧ q.result = .visible .than) := by
  refine ⟨?_,⟨{base := "dvitīya",source := .nom,relation := .pays .interest .loc,ordinal := true,result := .visible .than},rfl⟩,
    ⟨{base := "ardha",source := .nom,relation := .pays .interest .loc,result := .visible .than},rfl⟩⟩
  intro q
  cases h : q.ordinal <;> simp [run_iff,payment_iff,ordinalMenu,h,offer_iff,named_iff,and_assoc]

def portionMenu (q : Trade) :=
  offer q.halfCoin (named ["bhāga"] [.visible .yat,.visible .than] q)

-- coverage: 5.1.49 | exactPortion | Bhāga in the half-rūpaka sense takes both yat and ṭhan for any of the five payments
-- reading: 5.1.49 | exactPortion | Kāśikā on the conventional half-unit and ca preserving ṭhan | Canonical stem, compound structure, paraphrase relation and case, proposed suffix, target case and half-rūpaka meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactPortion : RuleExact "5.1.49" (run payment portionMenu)
    (fun q => Payment q ∧ q.halfCoin = true ∧ Named q.form ∧ q.base = "bhāga" ∧
      (q.result = .visible .yat ∨ q.result = .visible .than)) := by
  refine ⟨?_,⟨{base := "bhāga",source := .nom,relation := .pays .duty .loc,halfCoin := true,result := .visible .yat},rfl⟩,
    ⟨{base := "bhāga",source := .nom,relation := .pays .bribe .loc,halfCoin := true,result := .visible .thanj},rfl⟩⟩
  intro q
  simp [run_iff,payment_iff,portionMenu,offer_iff,named_trade_iff]


/-! ## Loads and quantities

Haraṇa covers removing to another place or stealing, vahana bearing
up the thing, and āvahana bringing it about. There are two independent
ways in which the load can be expressed. In the word-based reading
the base is X-bhāra. In the meaning-based reading X itself denotes
the thing treated as a load. The list of X is shared.
-/

def transport (q : Trade) := q.source == .acc &&
  [Relation.acts .take,.acts .carry,.acts .bringAbout].contains q.relation

def Transport (q : Trade) := q.source = .acc ∧
  (q.relation = .acts .take ∨ q.relation = .acts .carry ∨ q.relation = .acts .bringAbout)

theorem transport_iff (q : Trade) : transport q = true ↔ Transport q := by
  simp [transport,Transport]

inductive Goods where
  | compound (first : String)
  | treatedAsLoad
  | other

def cargo (q : Trade) : Goods → Option String
  | .compound s => if q.base == "bhāra" then some s else none
  | .treatedAsLoad => some q.base
  | .other => none

def caneWords :=
  ["vaṃśa","kuṭaja","balvaja","mūla","akṣa","sthūṇā","aśman","aśva","ikṣu","khaṭvā"]

def CaneGroup (w : String) := w = "vaṃśa" ∨ w = "kuṭaja" ∨ w = "balvaja" ∨ w = "mūla" ∨
  w = "akṣa" ∨ w = "sthūṇā" ∨ w = "aśman" ∨ w = "aśva" ∨ w = "ikṣu" ∨ w = "khaṭvā"

def loadRun (p : Trade × Goods) :=
  let q := p.1
  run (fun x => transport x && x.form.named &&
    (cargo x p.2).any caneWords.contains) current q

def Load (q : Trade) : Goods → Prop
  | .compound w => q.base = "bhāra" ∧ CaneGroup w
  | .treatedAsLoad => CaneGroup q.base
  | .other => False

-- coverage: 5.1.50 | exactLoad | License all three accusative actions on a vaṃśādi load either expressed by final bhāra or construed as such
-- reading: 5.1.50 | exactLoad | Kāśikā explicitly accepts both analyses, using the complete ten-item vaṃśādi list | Case, relation and support class, any already selected affix and prior luk, proposed trace, lexical structure and the interpretation of the load | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactLoad : RuleExact "5.1.50" loadRun
    (fun p => Transport p.1 ∧ Named p.1.form ∧ Load p.1 p.2 ∧ Inherited p.1) := by
  refine ⟨?_,⟨({base := "bhāra",source := .acc,relation := .acts .carry,result := .visible .thak},.compound "vaṃśa"),rfl⟩,
    ⟨({base := "vrīhi",source := .acc,relation := .acts .take,result := .visible .thak},.treatedAsLoad),rfl⟩⟩
  rintro ⟨q,g⟩
  cases g <;> by_cases h : q.base = "bhāra" <;>
    simp [loadRun,run_iff,transport_iff,named_iff,cargo,h,Load,caneWords,CaneGroup,inherited_iff,and_assoc]

def carrierMenu (q : Trade) :=
  named ["vasna"] [.visible .than] q ++ named ["dravya"] [.visible (.kan false)] q

-- coverage: 5.1.51 | exactCapital | Pair vasna with ṭhan and dravya with kan under the three accusative actions
-- reading: 5.1.51 | exactCapital | Kāśikā on the two ordered lexical grants independent of the preceding load restriction | Canonical stem, compound structure, paraphrase relation and case, proposed suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactCapital : RuleExact "5.1.51" (run transport carrierMenu)
    (fun q => Transport q ∧ Named q.form ∧
      ((q.base = "vasna" ∧ q.result = .visible .than) ∨
       (q.base = "dravya" ∧ q.result = .visible (.kan false)))) := by
  refine ⟨?_,⟨{base := "vasna",source := .acc,relation := .acts .carry,result := .visible .than},rfl⟩,
    ⟨{base := "dravya",source := .acc,relation := .acts .carry,result := .visible .than},rfl⟩⟩
  intro q
  simp [run_iff,transport_iff,carrierMenu,named_trade_iff,and_or_left]

/-- Capacity means the contents fit within the specified amount.
Collecting or taking away and cooking are independent readings. -/
def quantity (q : Trade) := q.source == .acc &&
  [Relation.acts .contain,.acts .remove,.acts .cook].contains q.relation

def Quantity (q : Trade) := q.source = .acc ∧
  (q.relation = .acts .contain ∨ q.relation = .acts .remove ∨ q.relation = .acts .cook)

theorem quantity_iff (q : Trade) : quantity q = true ↔ Quantity q := by
  simp [quantity,Quantity]

-- coverage: 5.1.52 | exactQuantity | Transfer the prescribed affix from an accusative amount to the containment, removal or cooking reading
-- reading: 5.1.52 | exactQuantity | Kāśikā treats cooking independently of containment, before the separate droṇa supplement | Case, relation and support class, any already selected affix and prior luk, proposed trace | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactQuantity : RuleExact "5.1.52" (run quantity current)
    (fun q => Quantity q ∧ Inherited q) := by
  refine ⟨?_,⟨{base := "prastha",source := .acc,relation := .acts .cook,classOf := .measure,result := .visible .thanj},rfl⟩,
    ⟨{base := "prastha",source := .ins,relation := .acts .cook,classOf := .measure,result := .visible .thanj},rfl⟩⟩
  intro q
  simp [run_iff,quantity_iff,inherited_iff]

def units := ["āḍhaka","ācita","pātra"]

def UnitWord (w : String) := w = "āḍhaka" ∨ w = "ācita" ∨ w = "pātra"

def unitsMenu (q : Trade) :=
  offer (q.classOf == .measure) (named units [.visible .kha,.visible .thanj] q)

-- coverage: 5.1.53 | exactUnits | For all three actions on āḍhaka, ācita or pātra choose kha or ṭhañ
-- reading: 5.1.53 | exactUnits | Kāśikā on optional kha at affix selection before the special dvigu provision | Canonical stem, compound structure, paraphrase relation and case, proposed suffix, measure use | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactUnits : RuleExact "5.1.53" (run quantity unitsMenu)
    (fun q => Quantity q ∧ q.classOf = .measure ∧ Named q.form ∧ UnitWord q.base ∧
      (q.result = .visible .kha ∨ q.result = .visible .thanj)) := by
  refine ⟨?_,⟨{base := "ācita",source := .acc,relation := .acts .remove,classOf := .measure,result := .visible .kha},rfl⟩,
    ⟨{base := "pātra",source := .acc,relation := .acts .carry,classOf := .measure,result := .visible .kha},rfl⟩⟩
  intro q
  simp [run_iff,quantity_iff,unitsMenu,offer_iff,named_trade_iff,units,UnitWord]

/-- In the dvigu the explicitly prescribed ṣṭhan and kha remain
visible. Ordinary ṭhañ undergoes 5.1.28, with retention restored as
an alternative for kulija. As there, names escape ordinary luk. -/
def unitTraces (retain : Bool) (q : Trade) :=
  [Trace.sthan,.visible .kha] ++
    (if q.naming then [] else [.luk .thanj]) ++
    (if q.naming || retain then [.visible .thanj] else [])

def unitCompound (ws : List String) (retain : Bool) (q : Trade) :=
  offer (q.form.count.isSome && q.classOf == .measure && ws.contains q.base) (unitTraces retain q)

def Special (q : Trade) := q.result = .sthan ∨ q.result = .visible .kha

theorem unit_compound_iff (ws : List String) (r : Bool) (q : Trade) :
    run quantity (unitCompound ws r) q = true ↔
      Quantity q ∧ Dvigu q.form ∧ q.classOf = .measure ∧ q.base ∈ ws ∧
      (Special q ∨ (q.naming = false ∧ q.result = .luk .thanj) ∨
        ((q.naming = true ∨ r = true) ∧ q.result = .visible .thanj)) := by
  cases h : q.naming <;> cases r <;>
    simp [run_iff,quantity_iff,unitCompound,offer_iff,dvigu_iff,unitTraces,Special,h,and_assoc,or_assoc]

-- coverage: 5.1.54 | exactCompoundUnits | In dvigus ending in the three units, preserve ṣṭhan or kha, with ordinary luk on the remaining ṭhañ
-- reading: 5.1.54 | exactCompoundUnits | Kāśikā on the two protected suffixes and 5.1.28 for the default, with its naming exception | Canonical stem, compound structure, paraphrase relation and case, proposed suffix, measure use and naming status | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactCompoundUnits : RuleExact "5.1.54" (run quantity (unitCompound units false))
    (fun q => Quantity q ∧ Dvigu q.form ∧ q.classOf = .measure ∧ UnitWord q.base ∧
      (Special q ∨ (q.naming = false ∧ q.result = .luk .thanj) ∨
        (q.naming = true ∧ q.result = .visible .thanj))) := by
  refine ⟨?_,⟨{base := "āḍhaka",source := .acc,relation := .acts .contain,form := .dvigu "dvi",classOf := .measure,result := .luk .thanj},rfl⟩,
    ⟨{base := "āḍhaka",source := .acc,relation := .acts .contain,form := .dvigu "dvi",classOf := .measure,result := .luk .kha},rfl⟩⟩
  intro q
  simp [unit_compound_iff,units,UnitWord]

-- coverage: 5.1.55 | exactKulija | In kulija dvigus license ṣṭhan, kha or retained ṭhañ and allow ordinary ṭhañ loss outside names
-- reading: 5.1.55 | exactKulija | Kāśikā on four non-name outcomes, with inherited optionality applying also to luk | Canonical stem, compound structure, paraphrase relation and case, proposed suffix, measure use and naming status | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactKulija : RuleExact "5.1.55" (run quantity (unitCompound ["kulija"] true))
    (fun q => Quantity q ∧ Dvigu q.form ∧ q.classOf = .measure ∧ q.base = "kulija" ∧
      (Special q ∨ (q.naming = false ∧ q.result = .luk .thanj) ∨ q.result = .visible .thanj)) := by
  refine ⟨?_,⟨{base := "kulija",source := .acc,relation := .acts .cook,form := .dvigu "tri",classOf := .measure,result := .visible .thanj},rfl⟩,
    ⟨{base := "kulija",source := .acc,relation := .acts .cook,classOf := .measure,result := .sthan},rfl⟩⟩
  intro q
  simp [unit_compound_iff]


/-! ## The share, price or wage and the measure

Here the nominative denotes the amount, with a genitive target.
The measure relation repeats the construction. Kāśikā and Nyāsa
understand this as a fresh grant, preventing the loss of an otherwise
elided affix. The measure here may also be a count.
-/

def remuneration (q : Trade) := q.source == .nom &&
  match q.relation with
  | .has part .gen => [Amount.share,.price,.wage].contains part
  | _ => false

def Due (q : Trade) := q.source = .nom ∧
  (q.relation = .has .share .gen ∨ q.relation = .has .price .gen ∨
    q.relation = .has .wage .gen)

-- coverage: 5.1.56 | exactDue | Apply the prescribed suffix to the nominative amount of a share, price or wage with a genitive target
-- reading: 5.1.56 | exactDue | Kāśikā distributes the case relation over the three roles of the amount | Case, relation and support class, any already selected affix and prior luk, proposed trace, target case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactDue : RuleExact "5.1.56" (run remuneration current)
    (fun q => Due q ∧ Inherited q) := by
  refine ⟨?_,⟨{base := "sahasra",source := .nom,relation := .has .wage .gen,prior := .given .an false,result := .visible .an},rfl⟩,
    ⟨{base := "sahasra",source := .nom,relation := .has .measure .gen,prior := .given .an false,result := .visible .an},rfl⟩⟩
  intro q
  cases h : q.relation with
  | has a t => cases t <;> simp [run_iff,inherited_iff,remuneration,Due,h]
  | _ => simp [run_iff,inherited_iff,remuneration,Due,h]

def measure (q : Trade) :=
  q.source == .nom && q.relation == .has .measure .gen

def Measured (q : Trade) :=
  q.source = .nom ∧ q.relation = .has .measure .gen

def renew : Trace → Trace
  | .luk a => .visible a
  | t => t

def renewed (q : Trade) := (current q).map renew

def Reissued (q : Trade) : Prop :=
  match q.prior with
  | .defaultChoice =>
      (q.classOf = .ordinary ∧ q.result = .visible .thak) ∨
      (q.classOf ≠ .ordinary ∧ q.result = .visible .thanj)
  | .given a _ => q.result = .visible a

theorem reissue_iff (q : Trade) : q.result ∈ renewed q ↔ Reissued q := by
  cases h : q.prior with
  | defaultChoice => cases hc : q.classOf <;>
      simp [renewed,current,h,Reissued,hc,B096.heading,renew]
  | given a b => cases b <;> simp [renewed,current,h,Reissued,renew]

-- coverage: 5.1.57 | exactMeasure | Attach the suffix for a nominative measure of a genitive referent, making the suffix audible even after regular luk
-- reading: 5.1.57 | exactMeasure | Kāśikā on the renewed prescription defeating the 5.1.28 loss, before count-specific restrictions | Case, relation and support class, any already selected affix and prior luk, proposed trace, target case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactMeasure : RuleExact "5.1.57" (run measure renewed)
    (fun q => Measured q ∧ Reissued q) := by
  refine ⟨?_,⟨{base := "ṣaṣṭi",form := .dvigu "dvi",source := .nom,relation := .has .measure .gen,prior := .given .thanj true,result := .visible .thanj},rfl⟩,
    ⟨{base := "ṣaṣṭi",form := .dvigu "dvi",source := .nom,relation := .has .measure .gen,prior := .given .thanj true,result := .luk .thanj},rfl⟩⟩
  intro q
  simp [run_iff,measure,Measured,reissue_iff]

/-- The second explanation in Bālamanoramā reads even the naming use
as cardinality predicated of the things named. A saṅgha is an
association of living beings counted by members. A sūtra corpus is
counted by chapters and an act of study by repetitions. We explicitly
test the units instead of identifying every collective with saṅgha. -/
inductive Referent where
  | livingAssociation | sutraCorpus | study | other
  deriving DecidableEq

inductive UnitOfCount where
  | members | chapters | repetitions | other
  deriving DecidableEq

structure Count where
  request : Trade
  object : Referent
  units : UnitOfCount

def countRun (c : Count) :=
  let table : List (Referent × UnitOfCount) :=
    [(.livingAssociation,.members),(.sutraCorpus,.chapters),(.study,.repetitions)]
  let q := c.request
  q.classOf == .numeral && (q.naming || table.contains (c.object,c.units)) &&
    run measure renewed q

def CountUse (c : Count) :=
  c.request.naming = true ∨
  (c.object = .livingAssociation ∧ c.units = .members) ∨
  (c.object = .sutraCorpus ∧ c.units = .chapters) ∨
  (c.object = .study ∧ c.units = .repetitions)

-- coverage: 5.1.58 | exactCount | Restrict numerical measures to names, living associations by members, sūtra corpora by chapters and study by repetitions
-- reading: 5.1.58 | exactCount | Bālamanoramā second account of name formation with cardinality as measure, before supplementary stoma and Vedic grants | Case, relation and support class, any already selected affix and prior luk, proposed trace, target, naming status, type of referent and counting unit | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.58.htm
theorem exactCount : RuleExact "5.1.58" countRun
    (fun c => c.request.classOf = .numeral ∧ CountUse c ∧
      Measured c.request ∧ Reissued c.request) := by
  refine ⟨?_,⟨⟨{base := "aṣṭan",source := .nom,relation := .has .measure .gen,classOf := .numeral,prior := .given (.kan false) false,result := .visible (.kan false)},.sutraCorpus,.chapters⟩,rfl⟩,
    ⟨⟨{base := "aṣṭan",source := .nom,relation := .has .measure .gen,classOf := .numeral,prior := .given (.kan false) false,result := .visible (.kan false)},.sutraCorpus,.members⟩,rfl⟩⟩
  intro c
  simp [countRun,CountUse,run_iff,measure,Measured,reissue_iff,and_assoc]

end Panini.Certified.Exchange
