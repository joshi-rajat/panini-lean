import Std

/-!
# Compound number and gender, Aṣṭādhyāyī 2.4.7–26

Numbering follows ashtadhyayi-com/data, revision 1ad4bfdf66bf73763e4be689d37382e46288bfe4.
The examples and restrictions below follow the Kāśikā on each rule, including
its vārttika on bahuprakṛti under 2.4.12. See
https://ashtadhyayi.com/kashika/9 and the individual references below.

Inputs are already licensed, analysed compounds. Lexical keys use IAST before
junction. A human supplies the intended sense, the two lexical genders, and
the interpretation of number. No parser, complete gaṇapāṭha, formation of
inflected words or general conflict resolution is asserted. The outputs are
alternatives, ordered with the collective or neuter choice first when present.
-/

namespace Panini.Batch.B028

inductive Gender where
  | masc | fem | neuter
  deriving DecidableEq, Repr

inductive Number where
  | singular | dual | plural
  deriving DecidableEq, Repr

structure Agreement where
  number : Number
  gender : Gender
  deriving DecidableEq, Repr

/-!
## Binary dvandvas

The two nouns must denote distinct particulars or kinds in the same domain.
Mixed domains, synonyms and the special pairs at the end of 2.4.12 are out of
scope. In particular this fragment excludes aśva-vaḍavā with its later
gender exception. The five domains using the bahuprakṛti condition distinguish
one of each from two populations. The same restriction applies to small
creatures. Explicit counts are analysed only for concrete referents in the
many reading, using ten as in the commentary.

https://avg-sanskrit.org/sutras/2-4-7.html
https://avg-sanskrit.org/sutras/2-4-8.html
https://avg-sanskrit.org/sutras/2-4-9.html
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.12.htm
-/

inductive Domain where
  | river | territory | village | mountain
  | smallCreature | historicalName
  | tree | wildAnimal | grass | grain | condiment | domesticAnimal | bird
  | abstractQuality | concreteThing | bodyPart
  deriving DecidableEq, Repr

structure Member where
  stem : String
  domain : Domain
  gender : Gender
  deriving Repr

inductive Quantity where
  | oneEach | groups | exactlyTen | aboutTen
  deriving DecidableEq, Repr

inductive Reading where
  | collective | coordinate
  deriving DecidableEq, Repr

/-- Silence means that the fragment makes no prediction. A prohibition
retains the coordinate reading and excludes the collective. -/
inductive Policy where
  | silent | required | forbidden | optional
  deriving DecidableEq, Repr

def Policy.readings : Policy → List Reading
  | .silent => []
  | .required => [.collective]
  | .forbidden => [.coordinate]
  | .optional => [.collective, .coordinate]

/-- A small symmetric lexicon for the traditional examples of enduring
hostility (2.4.9). Mere incompatibility of qualities belongs to 2.4.13. -/
def paired (a b : String) (pairs : List (String × String)) : Bool :=
  pairs.contains (a, b) || pairs.contains (b, a)

def enemies (a b : String) : Bool :=
  paired a b [("aśva", "mahiṣa"), ("kāka", "ulūka")]

def incompatible (a b : String) : Bool :=
  paired a b [("śīta", "uṣṇa"), ("sukha", "duḥkha"), ("jīvita", "maraṇa")]

/-!
The small list for 2.4.10 records historical *word uses* in the two
affirmative examples of the Kāśikā. It makes no classification of people.
For 2.4.11 the junction flag records the avaṅ realization in gavāśva.
The lexicalized form is distinguished from go 'śva. The first three entries
of the list under 2.4.14 block an otherwise optional condiment collective.

https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.10.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.11.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.13.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.14.htm
-/

def historicalKeys : List String := ["takṣan", "ayaskāra", "rajaka", "tantuvāya"]

def gavashvaList (a b : String) (avang : Bool) : Bool :=
  (avang && a == "go" && b == "aśva") || (a == "uṣṭra" && b == "khara")

def dadhipayasList (a b : String) : Bool :=
  [("dadhi", "payas"), ("sarpis", "madhu"), ("madhu", "sarpis")].contains (a, b)

/-- Unquantified result. A body-part compound is included as the earlier
2.4.2 input needed for the contrast under 2.4.15–16. -/
def uncounted (a b : Member) (many avang : Bool) : Policy :=
  if a.domain ≠ b.domain then .silent else
  match a.domain with
  | .river | .territory => if a.gender ≠ b.gender then .required else .silent
  | .village | .mountain | .concreteThing => .silent
  | .smallCreature => if many then .required else .forbidden
  | .historicalName =>
      if historicalKeys.contains a.stem && historicalKeys.contains b.stem then
        .required else .silent
  | .domesticAnimal =>
      if enemies a.stem b.stem || gavashvaList a.stem b.stem avang then
        .required else .optional
  | .bird =>
      if enemies a.stem b.stem then .required
      else if many then .optional else .forbidden
  | .tree | .wildAnimal | .grass | .grain =>
      if many then .optional else .forbidden
  | .condiment => if dadhipayasList a.stem b.stem then .forbidden else .optional
  | .abstractQuality => if incompatible a.stem b.stem then .optional else .silent
  | .bodyPart => .required

/-!
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.15.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.16.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.17.htm

The count refers to what the constituents denote. In the approximate case
an existing collective becomes optional. The expression of the accompanying
numeral itself is not modelled. We apply 2.4.17 only to dvandvas.
-/

def quantify (q : Quantity) (p : Policy) : Policy :=
  match p, q with
  | .silent, _ => .silent
  | _, .exactlyTen => .forbidden
  | .required, .aboutTen => .optional
  | _, _ => p

def collective : Agreement := ⟨.singular, .neuter⟩

def agreement (q : Quantity) (last : Gender) : Reading → Agreement
  | .collective => collective
  | .coordinate => ⟨if q = .oneEach then .dual else .plural, last⟩

def dvandva (a b : Member) (q : Quantity) (avang : Bool := false) : List Agreement :=
  let p := uncounted a b (decide (q ≠ .oneEach)) avang
  (quantify q p).readings.map (agreement q b.gender)

-- coverage: 2.4.7 | geographical_iff | Two rivers or two territories with dissimilar genders, excluding villages and mountains.
theorem geographical_iff (k : Domain) (a b : String) (g h : Gender)
    (hk : k = .river ∨ k = .territory ∨ k = .village ∨ k = .mountain) :
    dvandva ⟨a, k, g⟩ ⟨b, k, h⟩ .oneEach = [collective] ↔
      (k = .river ∨ k = .territory) ∧ g ≠ h := by
  rcases hk with rfl | rfl | rfl | rfl <;>
    by_cases heq : g = h <;>
    simp [dvandva, uncounted, heq, quantify, Policy.readings, agreement]

example :
    dvandva ⟨"gaṅgā", .river, .fem⟩ ⟨"śoṇa", .river, .masc⟩ .oneEach = [collective] ∧
    dvandva ⟨"gaṅgā", .river, .fem⟩ ⟨"yamunā", .river, .fem⟩ .oneEach = [] ∧
    dvandva ⟨"jāmbava", .village, .masc⟩ ⟨"śālūkinī", .village, .fem⟩ .oneEach = [] := by
  decide

-- coverage: 2.4.8 | small_creatures | Two groups of small creatures versus one of each under the bahuprakṛti qualification.
theorem small_creatures (a b : String) (g h : Gender) :
    dvandva ⟨a, .smallCreature, g⟩ ⟨b, .smallCreature, h⟩ .groups = [collective] ∧
    dvandva ⟨a, .smallCreature, g⟩ ⟨b, .smallCreature, h⟩ .oneEach = [⟨.dual, h⟩] := by
  exact ⟨rfl, rfl⟩

-- coverage: 2.4.9 | enmity_precedence | Horse and buffalo, crow and owl override animal and bird optionality in group readings.
theorem enmity_precedence :
    dvandva ⟨"aśva", .domesticAnimal, .masc⟩ ⟨"mahiṣa", .domesticAnimal, .masc⟩
        .groups = [collective] ∧
    dvandva ⟨"go", .domesticAnimal, .fem⟩ ⟨"mahiṣa", .domesticAnimal, .masc⟩
        .groups = [collective, ⟨.plural, .masc⟩] ∧
    dvandva ⟨"kāka", .bird, .masc⟩ ⟨"ulūka", .bird, .masc⟩ .groups = [collective] ∧
    dvandva ⟨"tittiri", .bird, .masc⟩ ⟨"kapiñjala", .bird, .masc⟩
        .groups = [collective, ⟨.plural, .masc⟩] := by
  decide

-- coverage: 2.4.10 | historical_both | Both lexical uses must belong to the restricted historical list from the two positive examples.
theorem historical_both (a b : String) :
    dvandva ⟨a, .historicalName, .masc⟩ ⟨b, .historicalName, .masc⟩ .groups =
      [collective] ↔ a ∈ historicalKeys ∧ b ∈ historicalKeys := by
  by_cases ha : a ∈ historicalKeys <;> by_cases hb : b ∈ historicalKeys <;>
    simp [dvandva, uncounted, ha, hb, quantify, Policy.readings, agreement]

example :
    dvandva ⟨"takṣan", .historicalName, .masc⟩ ⟨"ayaskāra", .historicalName, .masc⟩
        .groups = [collective] ∧
    dvandva ⟨"caṇḍāla", .historicalName, .masc⟩ ⟨"mṛtapa", .historicalName, .masc⟩
        .groups = [] := by
  decide

-- coverage: 2.4.11 | avang_contrast | Gavāśva is fixed as recited, while go 'śva retains livestock optionality.
theorem avang_contrast :
    dvandva ⟨"go", .domesticAnimal, .fem⟩ ⟨"aśva", .domesticAnimal, .masc⟩
        .oneEach true = [collective] ∧
    dvandva ⟨"go", .domesticAnimal, .fem⟩ ⟨"aśva", .domesticAnimal, .masc⟩
        .oneEach false = [collective, ⟨.dual, .masc⟩] ∧
    dvandva ⟨"uṣṭra", .domesticAnimal, .masc⟩ ⟨"khara", .domesticAnimal, .masc⟩
        .groups = [collective] := by
  decide

-- coverage: 2.4.12 | population_contrast | Optional collective for groups of trees, wild animals, grasses and grains, versus dual individuals.
theorem population_contrast (k : Domain) (a b : String) (g h : Gender)
    (hk : k = .tree ∨ k = .wildAnimal ∨ k = .grass ∨ k = .grain) :
    dvandva ⟨a, k, g⟩ ⟨b, k, h⟩ .groups = [collective, ⟨.plural, h⟩] ∧
    dvandva ⟨a, k, g⟩ ⟨b, k, h⟩ .oneEach = [⟨.dual, h⟩] := by
  rcases hk with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

-- coverage: 2.4.13 | qualities_only | Opposed abstractions allow two readings, excluding concrete bearers and a non-opposed pair from this rule.
theorem qualities_only :
    dvandva ⟨"śīta", .abstractQuality, .neuter⟩ ⟨"uṣṇa", .abstractQuality, .neuter⟩
        .oneEach = [collective, ⟨.dual, .neuter⟩] ∧
    dvandva ⟨"śīta", .concreteThing, .neuter⟩ ⟨"uṣṇa", .concreteThing, .neuter⟩
        .oneEach = [] ∧
    dvandva ⟨"kāma", .abstractQuality, .masc⟩ ⟨"krodha", .abstractQuality, .masc⟩
        .oneEach = [] := by
  decide

-- coverage: 2.4.14 | condiment_exception | Three listed pairs block the collective otherwise available for a pair of condiments.
theorem condiment_exception :
    let food := fun s => Member.mk s .condiment .neuter
    dvandva (food "dadhi") (food "payas") .oneEach = [⟨.dual, .neuter⟩] ∧
    dvandva (food "sarpis") (food "madhu") .oneEach = [⟨.dual, .neuter⟩] ∧
    dvandva (food "madhu") (food "sarpis") .oneEach = [⟨.dual, .neuter⟩] ∧
    dvandva (food "dadhi") (food "ghṛta") .oneEach = [collective, ⟨.dual, .neuter⟩] := by
  decide

-- coverage: 2.4.15 | exact_ten | Stating ten concrete referents leaves only plural agreement on covered pairs.
theorem exact_ten (a b : Member) (v : Bool) (h : dvandva a b .groups v ≠ []) :
    dvandva a b .exactlyTen v = [⟨.plural, b.gender⟩] := by
  unfold dvandva at h ⊢
  cases hp : uncounted a b true v <;>
    simp [hp, quantify, Policy.readings, agreement] at h ⊢

-- coverage: 2.4.16 | about_ten | Approximate ten preserves a licensed collective and admits plural agreement as well.
theorem about_ten (a b : Member) (v : Bool) (h : collective ∈ dvandva a b .groups v) :
    dvandva a b .aboutTen v = [collective, ⟨.plural, b.gender⟩] := by
  unfold dvandva at h ⊢
  cases hp : uncounted a b true v <;>
    simp [hp, quantify, Policy.readings, agreement, collective] at h ⊢

example :
    let danta := Member.mk "danta" .bodyPart .masc
    let ostha := Member.mk "oṣṭha" .bodyPart .masc
    dvandva danta ostha .groups = [collective] ∧
    dvandva danta ostha .exactlyTen = [⟨.plural, .masc⟩] ∧
    dvandva danta ostha .aboutTen = [collective, ⟨.plural, .masc⟩] := by
  decide

-- coverage: 2.4.17 | singular_neuter | Every singular output of the restricted dvandva system is neuter, including optional readings.
theorem singular_neuter (a b : Member) (q : Quantity) (v : Bool) (g : Gender)
    (h : Agreement.mk .singular g ∈ dvandva a b q v) : g = .neuter := by
  obtain ⟨m, _, hm⟩ := List.mem_map.mp h
  cases m <;> cases q <;> simp [agreement, collective] at hm <;> exact hm.symm

/-!
## Avyayībhāva and tatpuruṣa

2.4.19 sets the domain of 2.4.20–25. In this fragment an ordinary
tatpuruṣa is a non-nañ, non-karmadhāraya compound with no further exception
to final-member gender. Excluded throughout are dvigu, gati and the other
exceptions discussed at 2.4.26. Bahuvrīhi adjective agreement lies outside
this model. The generic head stands for a lexical item outside these lists.

https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.18.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.19.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.20.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.22.htm
-/

inductive Head where
  | kantha | upajna | upakrama | chaya | sabha | sena | sura | shala | nisha
  | other (gender : Gender)
  deriving DecidableEq, Repr

def Head.lexicalGender : Head → Gender
  | .upakrama => .masc
  | .other g => g
  | _ => .fem

inductive TatKind where
  | ordinary | nan | karmadharaya
  deriving DecidableEq, Repr

/-- Only the fields relevant to a given head are consulted. For chāyā
abundance concerns the sources of the shade. For sabhā the sense is either
an assembly of persons or a hall. The first member is its lexical stem. -/
structure Context where
  first : String := ""
  properName : Bool := false
  inUsinara : Bool := false
  intendsOrigin : Bool := false
  manySources : Bool := false
  assembly : Bool := false
  deriving Repr

inductive Formation where
  | avyayibhava
  | tat (kind : TatKind) (context : Context)
  deriving Repr

/-!
For 2.4.23 we use only the royal synonyms and the conventional amanuṣya
terms exemplified in the Kāśikā. The word rājan itself and ordinary
inanimate objects are negative controls. For 2.4.24 the collective sense
of sabhā removes the need for a special first member.

https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.23.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.24.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.25.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.26.htm
-/

def hallKeys : List String := ["ina", "īśvara", "rakṣas", "piśāca"]

def mandatory (c : Context) : Head → Bool
  | .kantha => c.properName && c.inUsinara
  | .upajna | .upakrama => c.intendsOrigin
  | .chaya => c.manySources
  | .sabha => c.assembly || hallKeys.contains c.first
  | _ => false

def admitsOption : Head → Bool
  | .sena | .sura | .chaya | .shala | .nisha => true
  | _ => false

def genders (f : Formation) (h : Head) : List Gender :=
  match f with
  | .avyayibhava => [.neuter]
  | .tat .ordinary c =>
      if mandatory c h then [.neuter]
      else if admitsOption h then [.neuter, h.lexicalGender]
      else [h.lexicalGender]
  | .tat .nan _ | .tat .karmadharaya _ => [h.lexicalGender]

/-- A small downstream test of 2.4.18 using the final ī case of 1.2.47.
The caller supplies the joined stem up to the final vowel. The lexical
head is feminine in ī and no competing shortening applies.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.47.htm -/
def feminineIStems (f : Formation) (base : String) : List String :=
  (genders f (.other .fem)).map fun g => base ++ (if g = .neuter then "i" else "ī")

-- coverage: 2.4.18 | avyayibhava_shortening | Neuter assignment and its effect on final ī, contrasted with ordinary tatpuruṣa.
theorem avyayibhava_shortening (h : Head) (base : String) (c : Context) :
    genders .avyayibhava h = [.neuter] ∧
    feminineIStems .avyayibhava base = [base ++ "i"] ∧
    feminineIStems (.tat .ordinary c) base = [base ++ "ī"] := by
  exact ⟨rfl, rfl, rfl⟩

example :
    feminineIStems .avyayibhava "adhistr" = ["adhistri"] ∧
    feminineIStems .avyayibhava "upakumār" = ["upakumāri"] ∧
    feminineIStems (.tat .ordinary {}) "ardhapippal" = ["ardhapippalī"] := by
  decide

-- coverage: 2.4.19 | scope_iff | Exactly the ordinary tatpuruṣa class can depart from the last member via the rules through 2.4.25.
theorem scope_iff (k : TatKind) (c : Context) :
    (∃ h : Head, genders (.tat k c) h ≠ [h.lexicalGender]) ↔ k = .ordinary := by
  constructor
  · rintro ⟨h, hh⟩
    cases k
    · rfl
    · exact (hh rfl).elim
    · exact (hh rfl).elim
  · rintro rfl
    exact ⟨.sena, by simp [genders, mandatory, admitsOption, Head.lexicalGender]⟩

-- coverage: 2.4.20 | kantha_iff | A kanthā ending requires an eligible tatpuruṣa, proper name and Uśīnara location together.
theorem kantha_iff (k : TatKind) (c : Context) :
    genders (.tat k c) .kantha = [.neuter] ↔
      k = .ordinary ∧ c.properName = true ∧ c.inUsinara = true := by
  cases k <;> simp [genders, mandatory, admitsOption, Head.lexicalGender] <;>
    split <;> simp_all

-- coverage: 2.4.21 | origination | Upajñā and upakrama converge to neuter when conveying origination despite distinct lexical genders.
theorem origination (c : Context) :
    (genders (.tat .ordinary c) .upajna, genders (.tat .ordinary c) .upakrama) =
    if c.intendsOrigin then ([.neuter], [.neuter]) else ([.fem], [.masc]) := by
  cases ho : c.intendsOrigin <;>
    simp [genders, mandatory, ho, admitsOption, Head.lexicalGender]

-- coverage: 2.4.22 | abundant_shade | Abundance of shade sources removes the feminine alternative otherwise available under 2.4.25.
theorem abundant_shade (c : Context) :
    .neuter ∈ genders (.tat .ordinary c) .chaya ∧
    (.fem ∈ genders (.tat .ordinary c) .chaya ↔ c.manySources = false) := by
  cases hm : c.manySources <;>
    simp [genders, mandatory, hm, admitsOption, Head.lexicalGender]

-- coverage: 2.4.23 | hall_iff | In the hall sense of sabhā test two royal synonyms and two conventional amanuṣya terms.
theorem hall_iff (first : String) :
    genders (.tat .ordinary { first := first }) .sabha = [.neuter] ↔
      first ∈ hallKeys := by
  by_cases h : first ∈ hallKeys <;>
    simp [genders, mandatory, admitsOption, Head.lexicalGender, h]

example :
    genders (.tat .ordinary { first := "īśvara" }) .sabha = [.neuter] ∧
    genders (.tat .ordinary { first := "piśāca" }) .sabha = [.neuter] ∧
    genders (.tat .ordinary { first := "rājan" }) .sabha = [.fem] ∧
    genders (.tat .ordinary { first := "kāṣṭha" }) .sabha = [.fem] := by
  decide

-- coverage: 2.4.24 | assembly_contrast | With any unlisted first member, sabhā as a group is neuter while the hall is feminine.
theorem assembly_contrast (first : String) (h : first ∉ hallKeys) :
    genders (.tat .ordinary { first := first, assembly := true }) .sabha = [.neuter] ∧
    genders (.tat .ordinary { first := first, assembly := false }) .sabha = [.fem] := by
  simp [genders, mandatory, admitsOption, Head.lexicalGender, h]

-- coverage: 2.4.25 | optional_heads_iff | Characterize the five optional heads subject to the overriding abundance condition on chāyā.
theorem optional_heads_iff (h : Head) (c : Context) :
    genders (.tat .ordinary c) h = [.neuter, .fem] ↔
    h = .sena ∨ h = .sura ∨ (h = .chaya ∧ c.manySources = false) ∨
      h = .shala ∨ h = .nisha := by
  cases h <;> simp [genders, mandatory, admitsOption, Head.lexicalGender] <;>
    split <;> simp_all

-- coverage: 2.4.26 | final_member | All nonsingular dvandva outputs and unrestricted tatpuruṣa heads inherit final gender in this fragment.
theorem final_member (a b : Member) (q : Quantity) (v : Bool) (k : TatKind) (c : Context) :
    (∀ z ∈ dvandva a b q v, z.number ≠ .singular → z.gender = b.gender) ∧
    genders (.tat k c) (.other b.gender) = [b.gender] := by
  constructor
  · intro z hz hn
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hz
    cases m
    · exact (hn rfl).elim
    · rfl
  · cases k <;> rfl

/-- Reversing the pair in the Kāśikā example changes its dual agreement. -/
example :
    let cock := Member.mk "kukkuṭa" .bird .masc
    let peahen := Member.mk "mayūrī" .bird .fem
    dvandva cock peahen .oneEach = [⟨.dual, .fem⟩] ∧
    dvandva peahen cock .oneEach = [⟨.dual, .masc⟩] := by
  decide

end Panini.Batch.B028
