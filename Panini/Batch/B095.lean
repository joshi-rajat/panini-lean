import Panini.IASTFinal

/-!
# 4.4.140–144 and 5.1.1–15 • two domains of taddhita selection

Text and inherited headings come from the pinned ashtadhyayi-com data, rows
44140–44144 and 51001–51015. The interpretive source is the Kāśikāvṛtti,
especially the changes of sense at 4.4.141–142, the priority examples at
5.1.2 and 5.1.14, the compound restrictions at 5.1.9 and the counterexamples
at 5.1.12.

* https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/चतुर्थः_पादः
* https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/प्रथमः_पादः
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.1.15.htm

The outputs are lists of available technical suffixes within the fragment.
The empty list means that this fragment supplies no derivation. A singleton
does not exclude an analytic paraphrase. Inputs are parsed stems in NFC IAST,
with case supplied independently of the stem. Semantic and compound analyses
are inputs. No general stemming, accent, inflection or sandhi is inferred.
Only the first two senses of the prāk krītāt section are considered. Lexical
lists and material transformations are samples. Unlisted words may be used
as regular controls only when their exceptional readings are excluded.
-/

namespace Panini.Batch.B095

inductive Affix where
  | yat | gha | tatil | cha | thyan | kha | naRetro | dhan | khan | nya | anAff
  deriving DecidableEq, Repr

inductive Register where
  | vedic | ordinary
  deriving DecidableEq

inductive VedicSense where
  | collection | madeOf | sameSense | maker | state
  deriving DecidableEq

/-- The restricted Vedic readings. The same-sense rules reset the preceding
collection sense. The two final rules share a base list and a suffix.
Assume an appropriate case relation, including the genitive in 4.4.143.
The supplementary svārtha reading of vasu in the vārttika is outside scope. -/
def vedic (r : Register) (s : String) (sense : VedicSense) : List Affix :=
  if r = .vedic then
    match sense with
    | .collection | .madeOf => if s = "vasu" then [.yat] else []
    | .sameSense =>
      if s = "nakṣatra" then [.gha]
      else if s ∈ ["sarva", "deva"] then [.tatil] else []
    | .maker | .state =>
      if s ∈ ["śiva", "śam", "ariṣṭa"] then [.tatil] else []
  else []

/-- Unaccented stems only on the domain of `vedic`. Final u becomes av
before ya, final a drops before iya, and m assimilates to a dental before t. -/
def vedicStems (r : Register) (s : String) (sense : VedicSense) : List String :=
  let shortened := String.mk s.toList.dropLast
  (vedic r s sense).filterMap fun a =>
    match a with
    | .yat => some (shortened ++ "avya")
    | .gha => some (shortened ++ "iya")
    | .tatil => some ((if s.toList.getLast? = some 'm' then shortened ++ "n" else s) ++ "tāti")
    | _ => none

theorem ordinaryExclusion (s : String) (sense : VedicSense) :
    vedicStems .ordinary s sense = [] := by
  simp [vedicStems, vedic]

-- coverage: 4.4.140 | vasuReadings | In Vedic usage collection and composition both yield vasavya exactly for vasu in this fragment.
theorem vasuReadings (r : Register) (s : String) :
    (vedic r s .collection = [.yat] ↔ r = .vedic ∧ s = "vasu") ∧
    vedicStems r s .madeOf = vedicStems r s .collection ∧
    vedicStems .vedic "vasu" .collection = ["vasavya"] := by
  refine ⟨?_, rfl, by decide⟩
  cases r <;> by_cases h : s = "vasu" <;> simp [vedic, h]

-- coverage: 4.4.141 | nakshatraReset | The Vedic gha reading preserves the base sense and does not inherit the collection sense.
theorem nakshatraReset (sense : VedicSense) :
    (vedic .vedic "nakṣatra" sense = [.gha] ↔ sense = .sameSense) ∧
    vedicStems .vedic "nakṣatra" .sameSense = ["nakṣatriya"] ∧
    vedic .vedic "nakṣatra" .collection = [] := by
  cases sense <;> decide

-- coverage: 4.4.142 | separateBases | Vedic same-sense tatil selects sarva and deva separately, excluding their concatenation.
theorem separateBases (s : String) :
    (vedic .vedic s .sameSense = [.tatil] ↔ s = "sarva" ∨ s = "deva") ∧
    vedicStems .vedic "sarvadeva" .sameSense = [] := by
  refine ⟨?_, by decide⟩
  by_cases h : s = "nakṣatra"
  · subst s
    decide
  · by_cases hs : s = "sarva" <;> simp [vedic, h, hs]

-- coverage: 4.4.143 | makerDomain | In an assumed genitive construction the Vedic maker reading takes tatil exactly on the three named stems.
theorem makerDomain (r : Register) (s : String) :
    (vedic r s .maker = [.tatil] ↔
      r = .vedic ∧ (s = "śiva" ∨ s = "śam" ∨ s = "ariṣṭa")) ∧
    vedicStems .vedic "śam" .maker = ["śantāti"] := by
  refine ⟨?_, by decide⟩
  cases r <;> simp [vedic]
  by_cases hs : s = "śiva" <;> by_cases hm : s = "śam" <;> simp [hs, hm]

-- coverage: 4.4.144 | stateExtension | State and maker have identical Vedic derivations, distinct in scope from the same-sense rule.
theorem stateExtension (r : Register) (s : String) :
    vedicStems r s .state = vedicStems r s .maker ∧
    (vedic r s .state = [.tatil] ↔
      r = .vedic ∧ (s = "śiva" ∨ s = "śam" ∨ s = "ariṣṭa")) ∧
    vedicStems .vedic "śiva" .state = ["śivatāti"] ∧
    vedicStems .vedic "ariṣṭa" .state = ["ariṣṭatāti"] ∧
    vedic .vedic "deva" .state = [] := by
  exact ⟨rfl, (makerDomain r s).1, by decide⟩

/-! ## 5.1.1–4. Shared exceptions to cha

Only uncomplicated gavadi members are used. In particular the literal
word havis is distinct from names of particular offerings. The finite
optional group includes caru and saktu to exercise pūrvavipratiṣedha.
The only use of the designation flag is the technical use of kambala.
-/

def uFinal (s : String) : Bool := IASTFinal.matchesEnd s 'u' || IASTFinal.matchesEnd s 'ū'

def gavadi : List String :=
  ["go", "havis", "yuga", "medhā", "udara", "akṣara", "viṣa"]

def offerings : List String := ["āmikṣā", "puroḍāśa", "caru"]

def apupadi : List String := ["apūpa", "taṇḍula", "sūpa", "musala", "saktu"]

/-- `localRule` is supplied by the selected sense. The precedence of
u-final bases over the optional group and the leather rule is intentional.
No order is inferred for unattested intersections outside the sample. -/
def preKrita (s : String) (designation : Bool) (localRule : Option Affix) : List Affix :=
  if uFinal s = true ∨ s ∈ gavadi then [.yat]
  else if s = "kambala" ∧ designation = true then [.yat]
  else match localRule with
    | some a => [a]
    | none => if s ∈ offerings ∨ s ∈ apupadi then [.yat, .cha] else [.cha]

-- coverage: 5.1.1 | chaDefault | In either modeled pre-krita sense cha alone remains after excluding the shared exceptions and any local override.
theorem chaDefault (s : String) (d : Bool)
    (hu : uFinal s = false) (hg : s ∉ gavadi)
    (hk : ¬(s = "kambala" ∧ d = true))
    (ho : s ∉ offerings) (ha : s ∉ apupadi) :
    preKrita s d none = [.cha] := by
  simp [preKrita, hu, hg, hk, ho, ha]

theorem preKritaNonempty (s : String) (d : Bool) (a : Option Affix) :
    preKrita s d a ≠ [] := by
  unfold preKrita
  split
  · simp
  split
  · simp
  cases a <;> simp
  split <;> simp

-- coverage: 5.1.2 | priorityOfYat | Final u or long u and sampled gavadi take obligatory yat even at the caru, saktu and sanangu overlaps.
theorem priorityOfYat (s : String) (d : Bool) (a : Option Affix)
    (h : uFinal s = true ∨ s ∈ gavadi) :
    preKrita s d a = [.yat] ∧
    preKrita "havis" false none = [.yat] ∧
    preKrita "caru" false none = [.yat] ∧
    preKrita "saktu" false none = [.yat] ∧
    preKrita "sanaṅgu" false (some .anAff) = [.yat] := by
  refine ⟨?_, by decide⟩
  rcases h with h | h <;> simp [preKrita, h]

-- coverage: 5.1.3 | kambalaDesignation | Designation alone switches ordinary kambala from cha to yat with no sense-specific override.
theorem kambalaDesignation (d : Bool) :
    preKrita "kambala" d none = (if d then [.yat] else [.cha]) := by
  cases d <;> decide

-- coverage: 5.1.4 | optionalAlternatives | Precisely the sampled offerings or apupadi outside obligatory yat allow both suffixes when no local override applies.
theorem optionalAlternatives (s : String) (d : Bool) :
    (preKrita s d none = [.yat, .cha] ↔
      uFinal s = false ∧ s ∉ gavadi ∧
      ¬(s = "kambala" ∧ d = true) ∧
      (s ∈ offerings ∨ s ∈ apupadi)) ∧
    preKrita "āmikṣā" false none = [.yat, .cha] ∧
    preKrita "apūpa" false none = [.yat, .cha] := by
  refine ⟨?_, by decide⟩
  by_cases hk : s = "kambala" ∧ d = true <;>
    by_cases hg : s ∈ gavadi <;> cases hu : uFinal s <;>
    simp [preKrita, hk, hg, hu]
  by_cases ho : s ∈ offerings <;> simp [ho]

/-! ## 5.1.5–11. The beneficiary construction

The analysis of viśva + jana is retained even though the concatenated
characters are identical in all three analyses. For bhoga in second
position assume its bodily reading and a qualifying first member.
The sample takes nābhi in the anatomical sense. Two unproductive readings
in the commentary on 5.1.7 are kept distinct from vṛṣa and brahman.
For sarva this layer follows the main rule and omits the vārttika adding
cha as an option. Affix names naRetro, dhan and khan stand for ṇa, ḍhañ
and khañ respectively.
-/

inductive CaseRole where
  | dative | genitive | other
  deriving DecidableEq

inductive Compound where
  | karmadharaya | genitive | bahuvrihi
  deriving DecidableEq

inductive Nominal where
  | bare (stem : String)
  | joined (kind : Compound) (first last : String)
  deriving DecidableEq

def Nominal.stem : Nominal → String
  | .bare s => s
  | .joined _ first last => first ++ last

def parts : List String := ["danta", "kaṇṭha", "oṣṭha", "nābhi"]
def khalaGroup : List String := ["khala", "yava", "māṣa", "tila", "vṛṣa", "brahman"]

/-- A sense-specific exception may be absent even when the beneficiary
construction itself is well formed. In that case the shared rules apply. -/
def benefitOverride : Nominal → Option Affix
  | .bare s =>
    if s ∈ parts ∨ s ∈ khalaGroup then some .yat
    else if s ∈ ["aja", "avi"] then some .thyan
    else if s = "ātman" then some .kha
    else if s = "sarva" then some .naRetro
    else if s = "puruṣa" then some .dhan
    else if s ∈ ["māṇava", "caraka"] then some .khan
    else none
  | .joined k first last =>
    if (first = "viśva" ∧ last = "jana" ∧ k = .karmadharaya) ∨
        (first ≠ "" ∧ last = "bhoga") then some .kha
    else none

def benefit (c : CaseRole) (b : Nominal) (designation : Bool := false) : List Affix :=
  if c = .dative ∧ b.stem ∉ ["vṛṣan", "brāhmaṇa"] then
    preKrita b.stem designation (benefitOverride b)
  else []

-- coverage: 5.1.5 | benefitGate | The dative licenses the beneficial sense across defaults, options and exceptions, apart from two excluded readings in the sample.
theorem benefitGate (c : CaseRole) (b : Nominal) (d : Bool) :
    (benefit c b d ≠ [] ↔ c = .dative ∧ b.stem ∉ ["vṛṣan", "brāhmaṇa"]) ∧
    benefit .dative (.bare "vatsa") = [.cha] ∧
    benefit .dative (.bare "go") = [.yat] ∧
    benefit .dative (.bare "apūpa") = [.yat, .cha] ∧
    benefit .genitive (.bare "aja") = [] := by
  refine ⟨?_, by decide⟩
  unfold benefit
  split
  · exact iff_of_true (preKritaNonempty _ _ _) (by assumption)
  · simp_all

-- coverage: 5.1.6 | anatomicalYat | For each sampled anatomical stem the dative benefit reading takes yat, with the genitive rejected.
theorem anatomicalYat (s : String) (h : s ∈ parts) :
    benefit .dative (.bare s) = [.yat] ∧
    benefit .genitive (.bare s) = [] ∧ preKrita s false none = [.cha] := by
  simp [parts] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

-- coverage: 5.1.7 | sixBeneficiaries | All six named beneficiary bases override cha, while vrshan and brahmana have no synthetic result in the sample.
theorem sixBeneficiaries (s : String) (h : s ∈ khalaGroup) :
    (benefit .dative (.bare s) = [.yat] ∧ preKrita s false none = [.cha]) ∧
    benefit .dative (.bare "vṛṣan") = [] ∧
    benefit .dative (.bare "brāhmaṇa") = [] := by
  refine ⟨?_, by decide⟩
  simp [khalaGroup] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- coverage: 5.1.8 | goatSheep | Aja and avi switch from default cha to thyan only in a licensed beneficiary construction.
theorem goatSheep (c : CaseRole) (s : String) (h : s = "aja" ∨ s = "avi") :
    (benefit c (.bare s) = [.thyan] ↔ c = .dative) ∧
    preKrita s false none = [.cha] := by
  rcases h with rfl | rfl <;> cases c <;> decide

-- coverage: 5.1.9 | compoundScope | Kha for atman, karmadharaya visva-jana and two bhoga-final compounds, with contrasts for compound type and bare stems.
theorem compoundScope (k : Compound) :
    (benefit .dative (.joined k "viśva" "jana") =
      if k = .karmadharaya then [.kha] else [.cha]) ∧
    benefit .dative (.bare "ātman") = [.kha] ∧
    benefit .dative (.joined .genitive "mātṛ" "bhoga") = [.kha] ∧
    benefit .dative (.joined .genitive "pitṛ" "bhoga") = [.kha] ∧
    benefit .dative (.bare "mātṛ") = [.cha] ∧
    benefitOverride (.bare "bhoga") = none := by
  refine ⟨?_, by decide⟩
  cases k <;> decide

/-- The second member alone cannot make a simple nominal into a compound. -/
theorem bhogaStructure (k : Compound) (first : String) :
    benefitOverride (.joined k first "bhoga") = some .kha ↔ first ≠ "" := by
  have h : "bhoga" ≠ "jana" := by decide
  by_cases he : first = "" <;> simp [benefitOverride, h, he]

-- coverage: 5.1.10 | orderedPair | The main-text dative mapping gives retroflex na only to sarva of the pair and dhanj to purusha, distinct from Vedic same-sense sarva.
theorem orderedPair (s : String) (h : s = "sarva" ∨ s = "puruṣa") :
    (benefit .dative (.bare s) = [.naRetro] ↔ s = "sarva") ∧
    (benefit .dative (.bare s) = [.dhan] ↔ s = "puruṣa") ∧
    vedicStems .vedic "sarva" .sameSense = ["sarvatāti"] := by
  rcases h with rfl | rfl <;> decide

-- coverage: 5.1.11 | khanContrast | Both manava and caraka select khanj instead of the default or the unmarked kha in the benefit sense.
theorem khanContrast (s : String) (h : s = "māṇava" ∨ s = "caraka") :
    benefit .dative (.bare s) = [.khan] ∧
    Affix.kha ∉ benefit .dative (.bare s) ∧ preKrita s false none = [.cha] := by
  rcases h with rfl | rfl <;> decide

/-! ## 5.1.12–15. Designated material

A pair in `changes` is ordered (underlying material, resulting product).
The lexical base of the derivative is the second coordinate. The first
coordinate is what the derivative describes. For this fragment an exclusive
purpose is represented by a singleton list of intended products with no
duplicates. An empty list represents no purpose and two distinct entries
represent divided purposes. This is independent of physical convertibility.
Use the dative reading of 5.1.12 in the Kāśikā. For upadhi we restrict
attention to wood intended for the chariot part. The self-sense discussion
and broader extensions are outside scope.
-/

def changes : List (String × String) := [
  ("kāṣṭha", "aṅgāra"), ("iṣṭakā", "prākāra"), ("dāru", "śaṅku"),
  ("ūrṇā", "kambala"), ("taṇḍula", "caru"), ("dhānā", "saktu"),
  ("dadhi", "āmikṣā"), ("taṇḍula", "puroḍāśa"), ("ayas", "asi"),
  ("tṛṇa", "chadis"), ("dāru", "upadhi"), ("taṇḍula", "bali"),
  ("vatsa", "ṛṣabha"), ("muñja", "upānah"), ("carman", "upānah"),
  ("carman", "varatrā"), ("carman", "sanaṅgu")]

def materialOverride (raw product : String) : Option Affix :=
  if product ∈ ["chadis", "upadhi", "bali"] then some .dhan
  else if product ∈ ["ṛṣabha", "upānah"] then some .nya
  else if raw = "carman" then some .anAff
  else none

def material (c : CaseRole) (raw product : String) (purposes : List String)
    (designation : Bool := false) : List Affix :=
  if c = .dative ∧ (raw, product) ∈ changes ∧ purposes = [product] then
    preKrita product designation (materialOverride raw product)
  else []

-- coverage: 5.1.12 | materialGate | Dative product, listed transformation and exclusive purpose are jointly necessary and sufficient in the finite material model.
theorem materialGate (c : CaseRole) (raw p : String) (goals : List String) (d : Bool) :
    material c raw p goals d ≠ [] ↔
      c = .dative ∧ (raw, p) ∈ changes ∧ goals = [p] := by
  unfold material
  split
  · exact iff_of_true (preKritaNonempty _ _ _) (by assumption)
  · simp_all

/-- The sword can be made from metal. Its sheath can be intended for
it without physically becoming a sword. An exclusive purpose must
also be expressed, even if the material can transform into the product. -/
theorem materialContrasts :
    material .dative "ayas" "asi" ["asi"] = [.cha] ∧
    material .dative "kośī" "asi" ["asi"] = [] ∧
    material .dative "kūpa" "udaka" ["udaka"] = [] ∧
    material .dative "dhānā" "saktu" [] = [] ∧
    material .dative "dhānā" "saktu" ["saktu"] = [.yat] ∧
    material .dative "taṇḍula" "bali" ["bali", "caru"] = [] ∧
    material .dative "taṇḍula" "bali" ["caru"] = [] := by decide

/-- The first four rules control both sense sections. -/
theorem sharedRulesOnMaterial :
    material .dative "kāṣṭha" "aṅgāra" ["aṅgāra"] = [.cha] ∧
    material .dative "dāru" "śaṅku" ["śaṅku"] = [.yat] ∧
    material .dative "ūrṇā" "kambala" ["kambala"] true = [.yat] ∧
    material .dative "ūrṇā" "kambala" ["kambala"] false = [.cha] ∧
    material .dative "dadhi" "āmikṣā" ["āmikṣā"] = [.yat, .cha] ∧
    material .dative "taṇḍula" "puroḍāśa" ["puroḍāśa"] = [.yat, .cha] ∧
    material .dative "taṇḍula" "caru" ["caru"] = [.yat] := by decide

-- coverage: 5.1.13 | roofWheelOffering | Dhanj on the three product bases with corresponding materials, rejecting reversed roles and non-dative input.
theorem roofWheelOffering (raw p : String)
    (h : (raw, p) ∈ [("tṛṇa", "chadis"), ("dāru", "upadhi"), ("taṇḍula", "bali")]) :
    material .dative raw p [p] = [.dhan] ∧
    material .genitive raw p [p] = [] ∧
    material .dative p raw [raw] = [] ∧
    preKrita p false none = [.cha] := by
  simp at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

-- coverage: 5.1.14 | sandalPrecedence | Nya for bull from calf and sandal from grass or leather, overriding the leather affix for the latter.
theorem sandalPrecedence (raw : String) (h : raw = "muñja" ∨ raw = "carman") :
    material .dative raw "upānah" ["upānah"] = [.nya] ∧
    Affix.anAff ∉ material .dative raw "upānah" ["upānah"] ∧
    material .dative "vatsa" "ṛṣabha" ["ṛṣabha"] = [.nya] ∧
    material .dative "carman" "upānah" [] = [] := by
  rcases h with rfl | rfl <;> decide

-- coverage: 5.1.15 | leatherProducts | Among sampled leather products anj is available only for varatra, unlike u-final sanangu and upanah.
theorem leatherProducts (p : String) (h : ("carman", p) ∈ changes) :
    (material .dative "carman" p [p] = [.anAff] ↔ p = "varatrā") ∧
    material .dative "carman" "sanaṅgu" ["sanaṅgu"] = [.yat] ∧
    material .dative "varatrā" "carman" ["carman"] = [] := by
  refine ⟨?_, by decide⟩
  simp [changes] at h
  rcases h with rfl | rfl | rfl <;> decide

end Panini.Batch.B095
