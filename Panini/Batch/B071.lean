import Std

/-!
# Descendants and their designations, 4.1.151–170

Reading and examples follow the Kāśikāvṛtti on these twenty rules, including
its examples contrasting 4.1.151 and 154, the generation counts at 162–165,
and the exception to 171 in 169.
https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/प्रथमः_पादः

See also the Bālamanoramā and Padamañjarī on sena and the barber example
https://ashtadhyayi.com/sutraani/4/1/152
and the Nyāsa on the generation shift and exclusion of a second designation
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.163.htm

All lexical inputs are bare stems in SLP1, prior to retroflexion of sena.
Each vowel is one character, with A E O for ā ai au. The first-vowel test
uses 1.1.1 and 1.1.73, excluding the extra lexical definitions of vṛddha.
The gaṇa samples and other finite lists bound the claims to the uses given
below. Derivations stop at the choice of base, augment and affix, except
for the small stem calculation for Manu. There is no accent, inflection,
subsequent luk, general conflict resolver or reconstruction of a family tree.
-/

namespace Panini.Batch.B071

def vowels (w : String) : List Char :=
  w.toList.filter fun c => "aAiIuUfFxXeEoO".toList.contains c

def vrddha (w : String) : Bool :=
  match (vowels w).head? with
  | some c => "AEO".toList.contains c
  | none => false

def twoVowels (w : String) : Bool := (vowels w).length == 2

def ends (w t : String) : Bool :=
  w.toList.drop (w.toList.length - t.toList.length) == t.toList

theorem endsAppended (p t : String) : ends (p ++ t) t = true := by
  change ((p.toList ++ t.toList).drop
    ((p.toList ++ t.toList).length - t.toList.length) == t.toList) = true
  simp [List.drop_left]

/-- Affixes retain markers. In particular phiñ and phin are distinct. -/
inductive Affix where
  | «ṇya» | «iñ» | «phiñ» | phin | «aṇ» | «añ» | yat | «ñyaṅ» | «yañ» | phak
  deriving DecidableEq, Repr

inductive Augment where
  | bare | kuk | «ṣuk»
  deriving DecidableEq, Repr

structure Step where
  base : String
  affix : Affix
  augment : Augment := .bare
  deriving DecidableEq, Repr

def add (w : String) (a : Affix) : Step := ⟨w, a, .bare⟩

def withK (w : String) : Step := ⟨w, .«phiñ», .kuk⟩

/-! ## Regional choices used by the personal-name selector -/

/-- For 157–159 this returns just the northern branch. The input flag
distinguishes an existing gotra expression from a similarly spelled name.
The two sampled vākina stems are used as personal names only. -/
def northern (w : String) (isGotra : Bool) : List Step :=
  if ["vAkina", "gAreDa"].contains w then [withK w]
  else if vrddha w && !isGotra then
    if ends w "putra" then [withK w, add w .«phiñ»] else [add w .«phiñ»]
  else []

/-- The small eastern sample implements bahulam conservatively. Only the
two positive examples are licensed, even among non-vṛddha stems. -/
def eastern (w : String) : List Step :=
  if !vrddha w && ["glucuka", "ahicumbaka"].contains w then [add w .phin]
  else []

inductive Use where
  | ordinary | artisan | «kṣatriya»
  deriving DecidableEq, Repr

/-- The occupation is semantic. For rathakāra the ordinary reading here
denotes the jāti, as distinct from a chariot maker by occupation. -/
def extended (w : String) (u : Use) : Bool :=
  ends w "sena" || w == "lakzaRa" || u == .artisan

theorem everySena (p : String) (u : Use) : extended (p ++ "sena") u = true := by
  simp [extended, endsAppended]

def kurvadi (w : String) (u : Use) : Bool :=
  ["kuru", "garga", "keSinI", "raTakAra"].contains w && u == .ordinary

def tikadi (w : String) (u : Use) : Bool :=
  ["tika", "kitava", "yamunda"].contains w ||
  (w == "kOravya" && u == .«kṣatriya»)

/-- The ordinary and northern choices for the extended class. The Kāśikā
on 153 keeps ṇya for takṣan but substitutes aṇ for the iñ branch. In
the vṛddha case (nāpita) the later northern phiñ takes precedence. -/
def artisanOrSena (w : String) : List Step :=
  add w .«ṇya» ::
    (if w == "takzan" then [add w .«aṇ»]
     else if vrddha w then northern w false else [add w .«iñ»])

/-- Personal-name choices for the sampled primary stems, 151–155 and
157–160. Apart from explicit entries use regular a-final non-gotra
stems without intervening exceptions. Kauravya is distinguished by its
meaning and derivation. The ordinary ṇya-derived form takes iñ before
luk. The initial s of kausalya here follows the pinned sūtra text. -/
def personal (w : String) (u : Use) : List Step :=
  if w == "kosala" then [add "kOsalya" .«phiñ»]
  else if w == "karmAra" then [add "kArmArya" .«phiñ»]
  else if tikadi w u then [add w .«phiñ»]
  else if w == "kOravya" then [add w .«iñ»]
  else if kurvadi w u then [add w .«ṇya»]
  else if extended w u then artisanOrSena w
  else if ends w "a" then northern w false ++ eastern w ++ [add w .«iñ»]
  else []

-- coverage: 4.1.151 | kurvadiAndOccupation | Sampled kurvādi ṇya and the two readings of rathakāra in the combined selector
theorem kurvadiAndOccupation :
    personal "kuru" .ordinary = [add "kuru" .«ṇya»] ∧
    personal "garga" .ordinary = [add "garga" .«ṇya»] ∧
    personal "keSinI" .ordinary = [add "keSinI" .«ṇya»] ∧
    personal "raTakAra" .ordinary = [add "raTakAra" .«ṇya»] ∧
    personal "raTakAra" .artisan = [add "raTakAra" .«ṇya», add "raTakAra" .«iñ»] := by
  decide

-- coverage: 4.1.152 | extendedCases | Suffix sena versus exact lakṣaṇa and semantic artisan uses with negative controls
theorem extendedCases :
    (personal "harisena" .ordinary).head? = some (add "harisena" .«ṇya») ∧
    (personal "lakzaRa" .ordinary).head? = some (add "lakzaRa" .«ṇya») ∧
    (personal "kumBakAra" .artisan).head? = some (add "kumBakAra" .«ṇya») ∧
    extended "sulakzaRa" .ordinary = false ∧
    extended "senapati" .ordinary = false ∧
    extended "kumBakAra" .ordinary = false := by
  decide

-- coverage: 4.1.153 | northernIn | Regular extended class adds iñ and retains ṇya, before the separately treated takṣan and vṛddha cases
theorem northernIn (w : String) (h : w ≠ "takzan") (hv : vrddha w = false) :
    artisanOrSena w = [add w .«ṇya», add w .«iñ»] ∧
    personal "takzan" .artisan = [add "takzan" .«ṇya», add "takzan" .«aṇ»] ∧
    personal "nApita" .artisan = [add "nApita" .«ṇya», add "nApita" .«phiñ»] := by
  constructor
  · simp [artisanOrSena, h, hv]
  · decide

-- coverage: 4.1.154 | tikadiDisambiguation | Tika and kitava take phiñ with Kauravya restricted to its kṣatriya use
theorem tikadiDisambiguation :
    personal "tika" .ordinary = [add "tika" .«phiñ»] ∧
    personal "kitava" .ordinary = [add "kitava" .«phiñ»] ∧
    personal "kOravya" .«kṣatriya» = [add "kOravya" .«phiñ»] ∧
    personal "kOravya" .ordinary = [add "kOravya" .«iñ»] := by
  decide

-- coverage: 4.1.155 | specialBases | Primary kosala and karmāra undergo the stipulated base changes with phiñ in place of regular iñ
theorem specialBases :
    personal "kosala" .ordinary = [add "kOsalya" .«phiñ»] ∧
    personal "karmAra" .ordinary = [add "kArmArya" .«phiñ»] ∧
    add "kosala" .«iñ» ∉ personal "kosala" .ordinary ∧
    add "karmAra" .«iñ» ∉ personal "karmAra" .ordinary := by
  decide

/-- A gotra stem and the affix which produced it. Only aṇ, iñ and yañ
are in scope here. The latter two use phak under 4.1.101. -/
inductive GotraSource where
  | «aṇ» | «iñ» | «yañ»
  deriving DecidableEq, Repr

def younger (w : String) : GotraSource → Step
  | .«aṇ» => add w (if twoVowels w then .«phiñ» else .«iñ»)
  | .«iñ» | .«yañ» => add w .phak

-- coverage: 4.1.156 | youngerPhinIff | Exact vowel-count and aṇ derivation test on three kinds of gotra base
theorem youngerPhinIff (w : String) (s : GotraSource) :
    (younger w s).affix = .«phiñ» ↔ s = .«aṇ» ∧ (vowels w).length = 2 := by
  cases s <;> simp [younger, add, twoVowels]

example :
    younger "yAska" .«aṇ» = add "yAska" .«phiñ» ∧
    younger "Opagava" .«aṇ» = add "Opagava" .«iñ» ∧
    younger "dAkzi" .«iñ» = add "dAkzi" .phak := by decide

-- coverage: 4.1.157 | northernEligibility | Vṛddha and absence of gotra use jointly control the regional branch outside the sampled vākinādi
theorem northernEligibility (w : String)
    (h : ["vAkina", "gAreDa"].contains w = false) (g : Bool) :
    northern w g ≠ [] ↔ vrddha w = true ∧ g = false := by
  unfold northern
  rw [h]
  cases g <;> cases hv : vrddha w <;> cases hp : ends w "putra" <;>
    simp

example :
    personal "Amragupta" .ordinary = [add "Amragupta" .«phiñ», add "Amragupta" .«iñ»] ∧
    northern "Opagava" true = [] ∧ northern "yajYadatta" false = [] := by decide

-- coverage: 4.1.158 | mandatoryKuk | Kuk must accompany the sampled vākinādi phiñ branch while iñ stays bare
theorem mandatoryKuk (w : String) (h : w = "vAkina" ∨ w = "gAreDa") :
    personal w .ordinary = [withK w, add w .«iñ»] ∧
    add w .«phiñ» ∉ personal w .ordinary := by
  rcases h with rfl | rfl <;> decide

-- coverage: 4.1.159 | putraOptions | Optional kuk on the vṛddha non-gotra putra branch with separate bare iñ fallback
theorem putraOptions (w : String) (hv : vrddha w = true)
    (hp : ends w "putra" = true) :
    northern w false = [withK w, add w .«phiñ»] ∧
    personal "gArgIputra" .ordinary =
      [withK "gArgIputra", add "gArgIputra" .«phiñ», add "gArgIputra" .«iñ»] ∧
    northern "gArgIputra" true = [] ∧ northern "devaputra" false = [] := by
  constructor
  · have h : ["vAkina", "gAreDa"].contains w = false := by
      simp
      constructor <;> intro heq <;> rw [heq] at hp <;> revert hp <;> decide
    unfold northern
    rw [h, hv, hp]
    rfl
  · decide

-- coverage: 4.1.160 | easternContrast | Two attested non-vṛddha phin options and exclusion of vṛddha and unattested non-vṛddha cases
theorem easternContrast (w : String) (hv : vrddha w = true) :
    eastern w = [] ∧
    personal "glucuka" .ordinary = [add "glucuka" .phin, add "glucuka" .«iñ»] ∧
    eastern "ahicumbaka" = [add "ahicumbaka" .phin] ∧
    vrddha "dakza" = false ∧ eastern "dakza" = [] ∧ eastern "plakza" = [] := by
  constructor
  · simp [eastern, hv]
  · decide

/-! ## Manu, 4.1.161 -/

inductive Sense where
  | species | descendant
  deriving DecidableEq, Repr

def manu : Sense → List Step
  | .species => [⟨"manu", .«añ», .«ṣuk»⟩, ⟨"manu", .yat, .«ṣuk»⟩]
  | .descendant => [add "manu" .«aṇ»]

/-- Compute only the three regular stems from manu. Strengthen the first
a for the two marked a affixes. The ṣ of ṣuk intervenes before the
suffix, so the final u becomes av only on the unaugmented branch. -/
def manuStem (s : Step) : String :=
  let base := if s.affix == .yat then s.base
    else String.mk (s.base.toList.map (fun c => if c == 'a' then 'A' else c))
  let stem := if s.augment == .«ṣuk» then base ++ "z"
    else String.mk base.toList.dropLast ++ "av"
  stem ++ (if s.affix == .yat then "ya" else "a")

-- coverage: 4.1.161 | manuDistinction | Two ṣuk species designations versus the regular unaugmented descendant stem of Manu
theorem manuDistinction :
    (manu .species).map manuStem = ["mAnuza", "manuzya"] ∧
    (manu .descendant).map manuStem = ["mAnava"] ∧
    (manu .species).all (fun s => s.augment == .«ṣuk») = true ∧
    (manu .descendant).any (fun s => s.augment == .«ṣuk») = false := by
  decide

/-! ## Lineage, 4.1.162–167

Count links from the original ancestor. Depth one is a son, depth two a
grandson. Following the Kāśikā's genitive interpretation at 163, the
ordinary yuvan rules start with the offspring of a grandson (depth three).
Assume a male descendant (4.1.94) and coherent, exhaustive kinship lists.
Birth times increase from earlier to later. The caller supplies sapiṇḍa
membership and the collateral's level measured from the same ancestor.
For 165 this model covers collaterals whose seniority in relation follows
from belonging to a strictly earlier generation. No civil-law test of
sapiṇḍa membership or historical validation of the family is performed.

Results are lists of alternative designations. The list containing both
names offers two choices. Each individual derivation takes only one.
An empty list leaves the immediate child or founder outside this classifier.
-/

structure Person where
  born : Nat
  alive : Bool
  deriving DecidableEq, Repr

structure Collateral where
  person : Person
  depth : Nat
  deriving DecidableEq, Repr

structure Family where
  subject : Person
  ancestors : List Person
  brothers : List Person := []
  others : List Collateral := []
  deriving DecidableEq, Repr

def Family.depth (f : Family) : Nat := f.ancestors.length

def Family.livingAncestor (f : Family) : Bool := f.ancestors.any (·.alive)

def Family.elderBrother (f : Family) : Bool :=
  f.brothers.any fun b => b.alive && decide (b.born < f.subject.born)

def Family.seniorKin (f : Family) : Bool :=
  f.subject.alive && f.others.any fun k =>
    k.person.alive && decide (k.person.born < f.subject.born) && decide (k.depth < f.depth)

inductive Designation where
  | gotra | yuvan
  deriving DecidableEq, Repr

def ordinary (f : Family) : List Designation :=
  if f.depth < 2 then []
  else if f.depth < 3 then [.gotra]
  else if f.livingAncestor || f.elderBrother then [.yuvan]
  else if f.seniorKin then [.gotra, .yuvan]
  else [.gotra]

-- coverage: 4.1.162 | grandsonThreshold | Ordinary designations begin exactly two links down and the grandson remains gotra even with a living father
theorem grandsonThreshold (f : Family) :
    (ordinary f ≠ [] ↔ 2 ≤ f.depth) ∧
    (f.depth = 2 → ordinary f = [.gotra]) := by
  constructor
  · unfold ordinary
    split
    · simp only [ne_eq, not_true_eq_false, false_iff]
      omega
    · have h : 2 ≤ f.depth := by omega
      split
      · simp [h]
      · split
        · simp [h]
        · split <;> simp [h]
  · intro h
    simp [ordinary, h]

theorem fourthOnward (f : Family) (h : 3 ≤ f.depth) :
    ordinary f =
      if f.livingAncestor || f.elderBrother then [.yuvan]
      else if f.seniorKin then [.gotra, .yuvan] else [.gotra] := by
  have h₂ : ¬ f.depth < 2 := by omega
  have h₃ : ¬ f.depth < 3 := by omega
  simp only [ordinary, if_neg h₂, if_neg h₃]

-- coverage: 4.1.163 | livingAncestorExcludesGotra | From the fourth generation any living direct ancestor forces yuvan alone in ordinary reference
theorem livingAncestorExcludesGotra (f : Family) (h : 3 ≤ f.depth)
    (a : Person) (hm : a ∈ f.ancestors) (ha : a.alive = true) :
    ordinary f = [.yuvan] := by
  have hab : f.livingAncestor = true := List.any_eq_true.mpr ⟨a, hm, ha⟩
  rw [fourthOnward f h, hab]
  rfl

-- coverage: 4.1.164 | elderBrotherSuffices | A living strictly older brother suffices from the fourth generation independently of surviving ancestors
theorem elderBrotherSuffices (f : Family) (h : 3 ≤ f.depth)
    (b : Person) (hm : b ∈ f.brothers) (ha : b.alive = true)
    (hb : b.born < f.subject.born) :
    ordinary f = [.yuvan] := by
  have heb : f.elderBrother = true :=
    List.any_eq_true.mpr ⟨b, hm, by simp [ha, hb]⟩
  rw [fourthOnward f h, heb]
  simp

-- coverage: 4.1.165 | optionalCollateralIff | With mandatory triggers absent, both parties must live and the supplied other sapiṇḍa must outrank by age and generation
theorem optionalCollateralIff (f : Family) (h : 3 ≤ f.depth)
    (ha : f.livingAncestor = false) (hb : f.elderBrother = false) :
    ordinary f = [.gotra, .yuvan] ↔
      f.subject.alive = true ∧ ∃ k ∈ f.others,
        k.person.alive = true ∧ k.person.born < f.subject.born ∧ k.depth < f.depth := by
  have hs : (if f.seniorKin then [Designation.gotra, .yuvan] else [.gotra]) =
      [.gotra, .yuvan] ↔ f.seniorKin = true := by
    cases f.seniorKin <;> decide
  rw [fourthOnward f h, ha, hb]
  change (if f.seniorKin then [Designation.gotra, .yuvan] else [.gotra]) =
    [.gotra, .yuvan] ↔ _
  rw [hs]
  simp [Family.seniorKin, and_assoc]

/-- Three deceased ancestors, including the original ancestor. -/
private def fourth : Family :=
  { subject := ⟨90, true⟩, ancestors := [⟨62, false⟩, ⟨27, false⟩, ⟨0, false⟩] }

example :
    ordinary { fourth with brothers := [⟨87, true⟩] } = [.yuvan] ∧
    ordinary { fourth with brothers := [⟨87, false⟩, ⟨93, true⟩] } = [.gotra] ∧
    ordinary { fourth with others := [⟨⟨63, true⟩, 2⟩] } = [.gotra, .yuvan] ∧
    ordinary { fourth with others := [⟨⟨63, true⟩, 3⟩] } = [.gotra] ∧
    ordinary { fourth with others := [⟨⟨91, true⟩, 2⟩] } = [.gotra] ∧
    ordinary { fourth with others := [⟨⟨63, false⟩, 2⟩] } = [.gotra] ∧
    ordinary { fourth with subject := ⟨90, false⟩,
                           others := [⟨⟨63, true⟩, 2⟩] } = [.gotra] := by
  decide

inductive Tone where
  | neutral | respect | censure
  deriving DecidableEq, Repr

/-- The vṛddha of 166 denotes an ordinary gotra, independently of the
first-vowel test used by 157. Respect and censure can add a choice. -/
def address (f : Family) (t : Tone) : List Designation :=
  match t, ordinary f with
  | .respect, [.gotra] | .censure, [.yuvan] => [.gotra, .yuvan]
  | _, ds => ds

-- coverage: 4.1.166 | respectfulChoice | Respect adds yuvan to ordinary gotra, with no such change under neutral or censuring use
theorem respectfulChoice (f : Family) (h : ordinary f = [.gotra]) :
    address f .respect = [.gotra, .yuvan] ∧
    address f .neutral = [.gotra] ∧ address f .censure = [.gotra] := by
  simp [address, h]

-- coverage: 4.1.167 | censuringChoice | Censure permits retreat to gotra while keeping yuvan when yuvan alone was ordinary
theorem censuringChoice (f : Family) (h : ordinary f = [.yuvan]) :
    address f .censure = [.gotra, .yuvan] ∧
    address f .neutral = [.yuvan] ∧ address f .respect = [.yuvan] := by
  simp [address, h]

/-- Starting from the appropriate gotra stem, return the further affixing
operations. None means that this derivation retains the stem as given. -/
def continuations (f : Family) (t : Tone) (w : String) (s : GotraSource) :
    List (Option Step) :=
  (address f t).map fun d =>
    match d with
    | .gotra => none
    | .yuvan => some (younger w s)

/-- 163 and 167 feed the affix test of 156. A disyllabic aṇ stem requires
phiñ under neutral reference, whereas censure also allows no extension. -/
theorem lineageFeedsAffixing (f : Family) (h : 3 ≤ f.depth) (a : Person)
    (hm : a ∈ f.ancestors) (ha : a.alive = true)
    (w : String) (hv : (vowels w).length = 2) :
    continuations f .neutral w .«aṇ» = [some (add w .«phiñ»)] ∧
    continuations f .censure w .«aṇ» = [none, some (add w .«phiñ»)] := by
  have hy := livingAncestorExcludesGotra f h a hm ha
  simp [continuations, address, hy, younger, twoVowels, hv]

example :
    continuations fourth .respect "gArgya" .«yañ» =
      [none, some (add "gArgya" .phak)] ∧
    continuations { fourth with brothers := [⟨85, true⟩] } .neutral "yAska" .«aṇ» =
      [some (add "yAska" .«phiñ»)] := by decide

/-! ## Country names used of kṣatriyas, 4.1.168–170

The finite lexicon isolates the defaults and exceptions in the Kāśikā
examples. It includes Sauvīra to exhibit the competing vṛddha provision
of 171. Only the descendant sense is considered. We omit the vārttika
extending the outcome to kings and names subject to further special rules.
-/

def countries : List String :=
  ["paYcAla", "videha", "ikzvAku", "sAlveya", "gAnDAri", "sOvIra",
   "aNga", "vaNga", "magaDa", "kaliNga", "sUramasa"]

def longExceptions : List String := ["magaDa", "kaliNga", "sUramasa"]

/-- The relevant part of 171 would supersede the default añ on these
vṛddha bases in the absence of the explicit restoration under 169. -/
def competing (w : String) : Affix :=
  if vrddha w || ends w "i" then .«ñyaṅ» else .«añ»

def royalAffix (w : String) : Affix :=
  if twoVowels w = true ∨ w ∈ longExceptions then .«aṇ»
  else if w ∈ ["sAlveya", "gAnDAri"] then .«añ»
  else competing w

def countryChoice (w : String) (u : Use) : Option Affix :=
  if w ∈ countries ∧ u = .«kṣatriya» then some (royalAffix w) else none

-- coverage: 4.1.168 | countryGate | The sampled janapada branch requires the country name and kṣatriya reading together and defaults to añ on ordinary longer names
theorem countryGate (w : String) (u : Use) :
    (countryChoice w u ≠ none ↔ w ∈ countries ∧ u = .«kṣatriya») ∧
    countryChoice "paYcAla" .«kṣatriya» = some .«añ» ∧
    countryChoice "videha" .«kṣatriya» = some .«añ» ∧
    countryChoice "paYcAla" .ordinary = none ∧
    countryChoice "druhyu" .«kṣatriya» = none := by
  constructor
  · unfold countryChoice
    split <;> simp_all
  · decide

-- coverage: 4.1.169 | restoreAn | Both named vṛddha stems restore añ in the kṣatriya branch where the competing provision would supply ñyaṅ
theorem restoreAn (w : String) (h : w = "sAlveya" ∨ w = "gAnDAri") :
    vrddha w = true ∧ competing w = .«ñyaṅ» ∧
    countryChoice w .«kṣatriya» = some .«añ» ∧
    countryChoice w .ordinary = none ∧
    countryChoice "sOvIra" .«kṣatriya» = some .«ñyaṅ» := by
  rcases h with rfl | rfl <;> decide

-- coverage: 4.1.170 | countryAnIff | Among sampled kṣatriya country names, aṇ replaces añ exactly for two vowels or the three named longer stems
theorem countryAnIff (w : String) (u : Use) :
    countryChoice w u = some .«aṇ» ↔
    (w ∈ countries ∧ u = .«kṣatriya») ∧
      ((vowels w).length = 2 ∨ w ∈ longExceptions) := by
  have hc : competing w ≠ .«aṇ» := by
    unfold competing
    split <;> decide
  unfold countryChoice
  split
  · rename_i hg
    rw [Option.some.injEq]
    unfold royalAffix
    split
    · rename_i h
      exact ⟨fun _ => ⟨hg, by simpa [twoVowels] using h⟩, fun _ => rfl⟩
    · rename_i hn
      have hnot : ¬ ((vowels w).length = 2 ∨ w ∈ longExceptions) := by
        simpa [twoVowels] using hn
      refine iff_of_false ?_ (fun h => hnot h.2)
      split
      · decide
      · exact hc
  · rename_i hg
    exact iff_of_false (by decide) (fun h => hg h.1)

example :
    twoVowels "aNga" = true ∧
    countryChoice "aNga" .«kṣatriya» = some .«aṇ» ∧
    longExceptions.all (fun w => !twoVowels w) = true ∧
    longExceptions.map (fun w => countryChoice w .«kṣatriya») =
      [some .«aṇ», some .«aṇ», some .«aṇ»] := by decide

end Panini.Batch.B071
