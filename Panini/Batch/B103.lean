import Std

/-!
# Aṣṭādhyāyī 5.2.20–39 — restricted taddhita derivations

Text from the pinned sūtrapāṭha in `.tools/panini-3983.json`. Interpretations,
examples and restrictions follow the Kāśikāvṛtti ad 5.2.20–39
<https://ashtadhyayi.com/kashika/19> and the individual entries at Sanskrit
Documents, for example
<https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.24.htm>
and <https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.37.htm>.

Inputs are already analysed. A case is the role in the explanatory phrase.
Strings use unaccented IAST. Lists collect the licensed positive alternatives
of this fragment, with no ranking. An empty result makes no claim about other
rules. We omit inflection, productive compounding, metaphorical extensions,
optional non-derivation, additional vārttika forms and general phonology.
-/

namespace Panini.Batch.B103

inductive Role where
  | nom | acc | inst | gen | loc | other
  deriving DecidableEq, Repr

/-- First-vowel strengthening for the vowel inventory needed by these stems. -/
def strengthen : List Char → List Char
  | [] => []
  | 'a' :: rest => 'ā' :: rest
  | 'ā' :: rest => 'ā' :: rest
  | 'i' :: rest => 'a' :: 'i' :: rest
  | 'u' :: rest | 'ū' :: rest => 'a' :: 'u' :: rest
  | x :: rest => x :: strengthen rest

/-- Each selected khañ base ends in a or ā. The vowel gives way to īna. -/
def khaStem (s : String) : String :=
  String.mk (strengthen s.toList).dropLast ++ "īna"

inductive Dairy where
  | ghee | udasvit
  deriving DecidableEq, Repr

inductive UseMode where
  | designation | description
  deriving DecidableEq, Repr

inductive KhaSense where
  | modest | improper | livelihood | friendship
  | product (kind : Dairy) (mode : UseMode)
  deriving DecidableEq, Repr

def licenseKha (p : Prop) [Decidable p] (s : String) : Option String :=
  if p then some (khaStem s) else none

private theorem kha_iff (p : Prop) [Decidable p] (s t : String) (h : khaStem s = t) :
    licenseKha p s = some t ↔ p := by
  by_cases hp : p <;> simp [licenseKha, hp, h]

/--
5.2.20–23. The Kāśikā's analyses of the first two conventional expressions
drop the second compound member. In 5.2.22 the seven steps jointly supply
the base. The milk product in 5.2.23 requires the exceptional hiyaṅgava
substitution and the conventional ghee designation. The competing glosses
of vrāta are left open. See also the Mahābhāṣya ad 5.2.20, 21 and 23
<https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/mahA-bhAShyam/sarva-prastutiH/5/02/>.
-/
def kha (parts : List String) (c : Role) : KhaSense → Option String
  | .modest => licenseKha (parts = ["śālā", "praveśana"] ∧ c = .acc) "śālā"
  | .improper => licenseKha (parts = ["kūpa", "avatāra"] ∧ c = .acc) "kūpa"
  | .livelihood => licenseKha (parts = ["vrāta"] ∧ c = .inst) "vrāta"
  | .friendship => licenseKha (parts = ["sapta", "pada"] ∧ c = .inst) ("sapta" ++ "pada")
  | .product kind mode =>
    licenseKha (parts = ["hyas", "godoha"] ∧ c = .gen ∧ kind = .ghee ∧
      mode = .designation) "hiyaṅgava"

-- coverage: 5.2.20 | droppedSecond | Two accusative compounds in the Kāśikā analysis, with separate senses and reduced khañ stems
theorem droppedSecond (xs : List String) (c : Role) :
    (kha xs c .modest = some "śālīna" ↔ xs = ["śālā", "praveśana"] ∧ c = .acc) ∧
    (kha xs c .improper = some "kaupīna" ↔ xs = ["kūpa", "avatāra"] ∧ c = .acc) := by
  constructor <;> apply kha_iff <;> decide

-- coverage: 5.2.21 | livingByVrata | Instrumental vrāta with livelihood reading and inherited khañ
theorem livingByVrata (xs : List String) (c : Role) :
    kha xs c .livelihood = some "vrātīna" ↔ xs = ["vrāta"] ∧ c = .inst := by
  apply kha_iff
  decide

-- coverage: 5.2.22 | sevenSteps | Instrumental seven-step analysis for the friendship stem only
theorem sevenSteps (xs : List String) (c : Role) :
    kha xs c .friendship = some "sāptapadīna" ↔ xs = ["sapta", "pada"] ∧ c = .inst := by
  apply kha_iff
  decide

-- coverage: 5.2.23 | gheeName | Substitution in the conventional ghee name, excluding udaśvit and generic description
theorem gheeName (xs : List String) (c : Role) (k : Dairy) (m : UseMode) :
    kha xs c (.product k m) = some "haiyaṅgavīna" ↔
      xs = ["hyas", "godoha"] ∧ c = .gen ∧ k = .ghee ∧ m = .designation := by
  apply kha_iff
  decide

example : kha ["hyas", "godoha"] .gen (.product .udasvit .designation) = none ∧
    kha ["śālā", "praveśana"] .acc .improper = none := by decide

/-- Affix identities remain distinct even where their segmental outputs coincide. -/
inductive Affix where
  | kunap | jahac | ti | cuncup | canap
  | na | nan | salac | sankatac | katac | kutarac
  | titac | natac | bhratac | bidac | birisac | inac | pitac | tyakan
  | athac | itac | dvayasac | daghnac | matrac | an | vatup
  deriving DecidableEq, Repr

/-- Local surface exponents. The two geographical names include feminine ā.
The symbols ṭīṭac, dvayasac and daghnac follow the commentary's split
of the sandhied affix lists in 5.2.31 and 5.2.37. -/
def exponent : Affix → String
  | .kunap => "kuṇa" | .jahac => "jāha" | .ti => "ti"
  | .cuncup => "cuñcu" | .canap => "caṇa"
  | .na | .nan => "nā"
  | .salac => "śāla" | .sankatac => "śaṅkaṭa"
  | .katac => "kaṭa" | .kutarac => "kuṭāra"
  | .titac => "ṭīṭa" | .natac => "nāṭa" | .bhratac => "bhraṭa"
  | .bidac => "biḍa" | .birisac => "birīsa"
  | .inac => "ina" | .pitac => "piṭa" | .tyakan => "tyakā"
  | .athac => "aṭha" | .itac => "ita"
  | .dvayasac => "dvayasa" | .daghnac => "daghna" | .matrac => "mātra"
  | .an => "a" | .vatup => "vat"

abbrev Plan := String × Affix

def stems (plans : List Plan) : List String :=
  plans.map fun pair => pair.1 ++ exponent pair.2

def grant (p : Prop) [Decidable p] (ls : List Plan) : List Plan :=
  if p then ls else []

private theorem mem_grant (p : Prop) [Decidable p] (ls : List Plan) (x : Plan) :
    x ∈ grant p ls ↔ p ∧ x ∈ ls := by
  by_cases hp : p <;> simp [grant, hp]

/-- Sample lexical groups from Kāśikā 5.2.24. Membership here does not
classify words missing from the samples in the full grammatical tradition. -/
def piluGroup := ["pīlu", "karkandhu", "śamī", "karīra", "kuvala", "badara", "aśvattha", "khadira"]
def earGroup := ["karṇa", "akṣi", "nakha", "mukha", "keśa", "pāda", "gulpha", "danta", "oṣṭha", "pṛṣṭha"]

inductive Relation where
  | ripening | root | famousBy | exertion
  deriving DecidableEq, Repr

/-- 5.2.24–26, 35. The unrestricted string in the fame reading represents
an already suitable nominal. There we decide affixes only, with a spelling
test on vidyā following the example at
<https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.2.26.htm>. -/
def nominal (b : String) (c : Role) : Relation → List Plan
  | .ripening => grant (c = .gen ∧ b ∈ piluGroup) [(b, .kunap)]
  | .root => grant (c = .gen ∧ b ∈ earGroup) [(b, .jahac)] ++
      grant (c = .gen ∧ b = "pakṣa") [(b, .ti)]
  | .famousBy => grant (c = .inst) [(b, .cuncup), (b, .canap)]
  | .exertion => grant (c = .loc ∧ b = "karman") [("karm", .athac)]

-- coverage: 5.2.24 | pairedGenitives | Sample pīlu and karṇa groups paired with ripening and root, respectively
theorem pairedGenitives (b : String) (c : Role) :
    ((b, .kunap) ∈ nominal b c .ripening ↔ c = .gen ∧ b ∈ piluGroup) ∧
    ((b, .jahac) ∈ nominal b c .root ↔ c = .gen ∧ b ∈ earGroup) ∧
    (b, .jahac) ∉ nominal b c .ripening ∧ (b, .kunap) ∉ nominal b c .root := by
  simp [nominal, mem_grant]

-- coverage: 5.2.25 | paksaRoot | Only mūla carries over with the genitive for pakṣa and ti
theorem paksaRoot (b : String) (c : Role) :
    ((b, .ti) ∈ nominal b c .root ↔ c = .gen ∧ b = "pakṣa") ∧
    (b, .ti) ∉ nominal b c .ripening := by
  simp [nominal, mem_grant]

-- coverage: 5.2.26 | famePair | Both alternatives after a suitable instrumental nominal in the known-by reading
theorem famePair (b : String) (c : Role) (a : Affix) :
    (b, a) ∈ nominal b c .famousBy ↔ c = .inst ∧ (a = .cuncup ∨ a = .canap) := by
  simp [nominal, mem_grant]

-- coverage: 5.2.35 | workEffort | Locative karman with ghaṭate, selecting aṭhac and deriving karmaṭha
theorem workEffort (b : String) (c : Role) :
    (("karm", .athac) ∈ nominal b c .exertion ↔ c = .loc ∧ b = "karman") ∧
    stems (nominal "karman" .loc .exertion) = ["karmaṭha"] := by
  constructor
  · simp [nominal, mem_grant]
  · decide

example : stems (nominal "pīlu" .gen .ripening) = ["pīlukuṇa"] ∧
    stems (nominal "karṇa" .gen .root) = ["karṇajāha"] ∧
    stems (nominal "pakṣa" .gen .root) = ["pakṣati"] ∧
    nominal "pakṣa" .gen .ripening = [] ∧
    stems (nominal "vidyā" .inst .famousBy) = ["vidyācuñcu", "vidyācaṇa"] := by decide

inductive Particle where
  | vi | neg | sam | pra | ud | ava | ni | upa | adhi | other
  deriving DecidableEq, Repr

inductive Organ where
  | nose | other
  deriving DecidableEq, Repr

inductive Landmark where
  | mountain | other
  deriving DecidableEq, Repr

inductive Position where
  | near | upon
  deriving DecidableEq, Repr

inductive Reading where
  | apart | ownSense
  | bend (part : Organ) (mode : UseMode)
  | place (landmark : Landmark) (side : Position) (mode : UseMode)
  deriving DecidableEq, Repr

/-- 5.2.28–30. The local upasarga sense is presupposed (e.g. extension
for vi in 5.2.28). The two ca clauses enlarge the domain of kaṭac.
The sam and ud allomorphs record only the sandhi before k. -/
def sharedKata : Particle → List Plan
  | .vi => [("vi", .katac)]
  | .sam => [("saṅ", .katac)]
  | .pra => [("pra", .katac)]
  | .ud => [("ut", .katac)]
  | .ava => [("ava", .katac)]
  | _ => []

def individual (p : Particle) : List Plan :=
  match p with
  | .vi => [("vi", .salac), ("vi", .sankatac)]
  | .ava => [("ava", .kutarac)]
  | _ => []

/-- 5.2.31–33. For ni the last two plans each replace the base, as in
the Kāśikā and Bālamanoramā ad 5.2.33
<https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.2.33.htm>.
The final a of the cited cika is for pronunciation. We restrict all three
rules to the naming context. The further k-affix proposal is excluded. -/
def nasalPlans : Particle → List Plan
  | .ava => [("ava", .titac), ("ava", .natac), ("ava", .bhratac)]
  | .ni => [("ni", .bidac), ("ni", .birisac), ("cik", .inac), ("ci", .pitac)]
  | _ => []

def terrain : Particle → Position → List Plan
  | .upa, .near => [("upa", .tyakan)]
  | .adhi, .upon => [("adhi", .tyakan)]
  | _, _ => []

/-- `neg` denotes nañ. Its output in the apart reading uses the local
lengthened allomorph. In 5.2.34 we follow the geographical examples in
the Kāśikā and the Nyāsa's exclusion of proximity to an ordinary tree. -/
def particles (p : Particle) : Reading → List Plan
  | .apart => match p with
    | .vi => [("vi", .na)]
    | .neg => [("nā", .nan)]
    | _ => []
  | .ownSense => individual p ++ sharedKata p
  | .bend part mode => grant (part = .nose ∧ mode = .designation) (nasalPlans p)
  | .place land side mode =>
    grant (land = .mountain ∧ mode = .designation) (terrain p side)

def affixes (plans : List Plan) : List Affix := plans.map Prod.snd

-- coverage: 5.2.27 | separationPairs | vi and nañ in the apart sense have distinct affixes despite equal suffix spelling
theorem separationPairs (p : Particle) :
    (.na ∈ affixes (particles p .apart) ↔ p = .vi) ∧
    (.nan ∈ affixes (particles p .apart) ↔ p = .neg) ∧
    .katac ∉ affixes (particles p .apart) := by
  cases p <;> decide

-- coverage: 5.2.28 | expansionPair | vi alone gets both śālac and śaṅkaṭac among the modeled own-sense prefixes
theorem expansionPair (p : Particle) :
    (.salac ∈ affixes (particles p .ownSense) ↔ p = .vi) ∧
    (.sankatac ∈ affixes (particles p .ownSense) ↔ p = .vi) ∧
    .na ∉ affixes (particles p .ownSense) := by
  cases p <;> decide

-- coverage: 5.2.29 | kataDomain | kaṭac for sam, pra, ud and carried vi, with ava from the following rule
theorem kataDomain (p : Particle) :
    .katac ∈ affixes (particles p .ownSense) ↔
      p = .sam ∨ p = .pra ∨ p = .ud ∨ p = .vi ∨ p = .ava := by
  cases p <;> decide

-- coverage: 5.2.30 | downAlternatives | ava adds kuṭārac while retaining kaṭac
theorem downAlternatives (p : Particle) :
    (.kutarac ∈ affixes (particles p .ownSense) ↔ p = .ava) ∧
    (p = .ava → affixes (particles p .ownSense) = [.kutarac, .katac]) := by
  cases p <;> decide

example : stems (particles .vi .apart) = ["vinā"] ∧
    stems (particles .neg .apart) = ["nānā"] ∧
    stems (particles .vi .ownSense) = ["viśāla", "viśaṅkaṭa", "vikaṭa"] ∧
    stems (particles .sam .ownSense) = ["saṅkaṭa"] ∧
    stems (particles .pra .ownSense) = ["prakaṭa"] ∧
    stems (particles .ud .ownSense) = ["utkaṭa"] ∧
    stems (particles .ava .ownSense) = ["avakuṭāra", "avakaṭa"] := by decide

-- coverage: 5.2.31 | avaBend | Exactly three ava alternatives under both the nasal bend and designation conditions
theorem avaBend (part : Organ) (m : UseMode) (a : Affix) :
    ("ava", a) ∈ particles .ava (.bend part m) ↔
      (part = .nose ∧ m = .designation) ∧ (a = .titac ∨ a = .natac ∨ a = .bhratac) := by
  simp [particles, mem_grant, nasalPlans]

-- coverage: 5.2.32 | niBend | The two unchanged ni alternatives inherit the nasal and naming restrictions
theorem niBend (part : Organ) (m : UseMode) (a : Affix) :
    ("ni", a) ∈ particles .ni (.bend part m) ↔
      (part = .nose ∧ m = .designation) ∧ (a = .bidac ∨ a = .birisac) := by
  simp [particles, mem_grant, nasalPlans]

-- coverage: 5.2.33 | niSubstitution | Under the same naming conditions inac requires cik and piṭac requires ci
theorem niSubstitution (s : String) (part : Organ) (m : UseMode) :
    ((s, .inac) ∈ particles .ni (.bend part m) ↔
       (part = .nose ∧ m = .designation) ∧ s = "cik") ∧
    ((s, .pitac) ∈ particles .ni (.bend part m) ↔
       (part = .nose ∧ m = .designation) ∧ s = "ci") := by
  simp [particles, mem_grant, nasalPlans]

-- coverage: 5.2.34 | mountainNames | tyakan in conventional mountain terms with paired upa-near and adhi-upon
theorem mountainNames (p : Particle) (l : Landmark) (s : Position) (m : UseMode) :
    particles p (.place l s m) ≠ [] ↔
      (l = .mountain ∧ m = .designation) ∧
      ((p = .upa ∧ s = .near) ∨ (p = .adhi ∧ s = .upon)) := by
  by_cases h : l = .mountain ∧ m = .designation
  · simp only [particles, grant, if_pos h, h, true_and]
    cases p <;> cases s <;> decide
  · simp [particles, grant, h]

example : stems (particles .ava (.bend .nose .designation)) =
      ["avaṭīṭa", "avanāṭa", "avabhraṭa"] ∧
    stems (particles .ni (.bend .nose .designation)) =
      ["nibiḍa", "nibirīsa", "cikina", "cipiṭa"] ∧
    particles .ni (.bend .nose .description) = [] ∧
    stems (particles .upa (.place .mountain .near .designation)) = ["upatyakā"] ∧
    stems (particles .adhi (.place .mountain .upon .designation)) = ["adhityakā"] ∧
    particles .upa (.place .mountain .upon .designation) = [] := by decide

/-!
## The shared tad asya construction

Kāśikā ad 5.2.36–39 takes the first nominal as a nominative and the
related possessor or measured thing in the genitive. The first two measure
affixes have the vertical restriction stated ad 5.2.37. For 5.2.38 we take
the non-dvigu examples in <https://ashtadhyayi.com/kashika/19>. For 5.2.39
we give the vat-final stem before nominative inflection, using the local
vowel replacement explained in the Nyāsa at
<https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.39.htm>.
-/

/-- An a/ā-final sample of the open tārakādi group, avoiding conditional entries. -/
def tarakaGroup := ["tārakā", "puṣpa", "mukula", "kaṇṭaka", "pipāsā", "sukha", "duḥkha",
  "kuḍmala", "roga", "vicāra", "kisalaya", "kusuma"]

def heightUnits := ["ūru", "jānu", "puruṣa", "hastin"]

inductive Dimension where
  | height | capacity
  deriving DecidableEq, Repr

inductive PredicateKind where
  | arisen | merePresence
  | measure (dimension : Dimension)
  | quantity
  deriving DecidableEq, Repr

def ordinaryBase (b : String) : String := if b = "hastin" then "hasti" else b

/-- Only puruṣa drops the final a here. In hāstina the n is retained. -/
def anBase (b : String) : String :=
  let graded := strengthen b.toList
  String.mk (if b = "puruṣa" then graded.dropLast else graded)

def vatBase (b : String) : String := String.mk b.toList.dropLast.dropLast ++ "ā"

def measures (b : String) (d : Dimension) : List Plan :=
  let x := ordinaryBase b
  grant (d = .height ∧ b ∈ heightUnits) [(x, .dvayasac), (x, .daghnac)] ++
  grant ((d = .height ∧ b ∈ heightUnits) ∨ (d = .capacity ∧ b = "prastha"))
    [(x, .matrac)] ++
  grant (d = .height ∧ (b = "puruṣa" ∨ b = "hastin")) [(anBase b, .an)]

def asyaPlans (b : String) : PredicateKind → List Plan
  | .arisen => grant (b ∈ tarakaGroup) [(String.mk b.toList.dropLast, .itac)]
  | .merePresence => []
  | .measure d => measures b d
  | .quantity =>
    grant (b = "yad" ∨ b = "tad" ∨ b = "etad") [(vatBase b, .vatup)]

def tadAsya (b : String) (source possessor : Role) (k : PredicateKind) : List Plan :=
  grant (source = .nom ∧ possessor = .gen) (asyaPlans b k)

theorem asyaRoles (b : String) (s r : Role) (k : PredicateKind) (x : Plan)
    (h : x ∈ tadAsya b s r k) : s = .nom ∧ r = .gen :=
  ((mem_grant _ _ _).mp h).1

-- coverage: 5.2.36 | newAppearance | itac on a sampled tārakādi group requires the two case roles and emergence
theorem newAppearance (b : String) (s r : Role) :
    ((String.mk b.toList.dropLast, .itac) ∈ tadAsya b s r .arisen ↔
      (s = .nom ∧ r = .gen) ∧ b ∈ tarakaGroup) ∧
    tadAsya b s r .merePresence = [] := by
  constructor
  · simp [tadAsya, asyaPlans, mem_grant]
  · simp [tadAsya, asyaPlans, grant]

-- coverage: 5.2.37 | measureDistribution | Two height-only affixes and mātrac for both heights and prastha capacity
theorem measureDistribution (b : String) (d : Dimension) :
    ((ordinaryBase b, .dvayasac) ∈ tadAsya b .nom .gen (.measure d) ↔
      d = .height ∧ b ∈ heightUnits) ∧
    ((ordinaryBase b, .daghnac) ∈ tadAsya b .nom .gen (.measure d) ↔
      d = .height ∧ b ∈ heightUnits) ∧
    ((ordinaryBase b, .matrac) ∈ tadAsya b .nom .gen (.measure d) ↔
      (d = .height ∧ b ∈ heightUnits) ∨ (d = .capacity ∧ b = "prastha")) := by
  simp [tadAsya, asyaPlans, measures, mem_grant]

-- coverage: 5.2.38 | additionalAn | Simple puruṣa and hastin height measures allow aṇ in addition to all three inherited options
theorem additionalAn (b : String) (d : Dimension) :
    ((anBase b, .an) ∈ tadAsya b .nom .gen (.measure d) ↔
      d = .height ∧ (b = "puruṣa" ∨ b = "hastin")) ∧
    (b = "puruṣa" ∨ b = "hastin" →
      affixes (tadAsya b .nom .gen (.measure .height)) =
        [.dvayasac, .daghnac, .matrac, .an]) := by
  constructor
  · simp [tadAsya, asyaPlans, measures, mem_grant]
  · rintro (rfl | rfl) <;> decide

-- coverage: 5.2.39 | pronounQuantity | vatup restricted to nominative yad, tad and etad with genitive correlate for quantity
theorem pronounQuantity (b : String) (s r : Role) :
    (vatBase b, .vatup) ∈ tadAsya b s r .quantity ↔
      (s = .nom ∧ r = .gen) ∧ (b = "yad" ∨ b = "tad" ∨ b = "etad") := by
  simp [tadAsya, asyaPlans, mem_grant]

example : stems (tadAsya "tārakā" .nom .gen .arisen) = ["tārakita"] ∧
    stems (tadAsya "puṣpa" .nom .gen .arisen) = ["puṣpita"] ∧
    tadAsya "puṣpa" .gen .nom .arisen = [] ∧
    tadAsya "puṣpa" .nom .gen .merePresence = [] := by decide

example : stems (tadAsya "ūru" .nom .gen (.measure .height)) =
      ["ūrudvayasa", "ūrudaghna", "ūrumātra"] ∧
    stems (tadAsya "prastha" .nom .gen (.measure .capacity)) = ["prasthamātra"] ∧
    stems (tadAsya "puruṣa" .nom .gen (.measure .height)) =
      ["puruṣadvayasa", "puruṣadaghna", "puruṣamātra", "pauruṣa"] ∧
    stems (tadAsya "hastin" .nom .gen (.measure .height)) =
      ["hastidvayasa", "hastidaghna", "hastimātra", "hāstina"] := by decide

example : stems (tadAsya "yad" .nom .gen .quantity) = ["yāvat"] ∧
    stems (tadAsya "tad" .nom .gen .quantity) = ["tāvat"] ∧
    stems (tadAsya "etad" .nom .gen .quantity) = ["etāvat"] ∧
    tadAsya "tad" .nom .gen (.measure .height) = [] ∧
    tadAsya "puruṣa" .nom .gen .quantity = [] := by decide

end Panini.Batch.B103
