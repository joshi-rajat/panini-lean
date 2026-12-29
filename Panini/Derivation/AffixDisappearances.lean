import Panini.Batch.B030
import Panini.Batch.B031
import Panini.Batch.B068
import Panini.Batch.B070
import Panini.Batch.B071
import Panini.Batch.B072
import Panini.Batch.B197
import Panini.Grammar.Paradigm

/-!
# Two sites of luk in descent names

Compare an already licensed yuvan formation with a separate use of
the gotra name for its own bearers. We never apply plural loss to the
inner suffix underneath a further affix. We follow the Kāśikā on the
following rules and the sampled gaṇa memberships in B030 and B031.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.59.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.60.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.61.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.62.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.63.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.69.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.156.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.174.htm
* https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/प्रथमः_पादः

Stem outputs are IAST without accent. The word projection uses only
the ordinary masculine short-a nominative plural ending at pause.
We admit the two listed coordinate pairs in their cited order and
make no inference about mixed optional deletions in other pairs.
-/

namespace Panini.Derivation.AffixDisappearances

open Batch
open B030 (Taddhita Origin)
open B031 (Action)

/-! ## The younger suffix

Use SLP1 for B071's vowel count and B197's scan. The mapping only
needs the contrasts of the following sample. The n under test is the
penultimate character of a newly realized āyana or āyani. -/

private def slp : List Char → List Char
  | [] => []
  | 'a' :: 'i' :: cs => 'E' :: slp cs
  | 'a' :: 'u' :: cs => 'O' :: slp cs
  | 'ā' :: cs => 'A' :: slp cs
  | 'ṣ' :: cs => 'z' :: slp cs
  | c :: cs => c :: slp cs

private def nasal (s : String) : String :=
  match s.toList.reverse with
  | c :: 'n' :: rev =>
    let left := rev.reverse
    let n := if B197.inPada (slp left) = 'R' then 'ṇ' else 'n'
    String.mk (left ++ [n, c])
  | _ => s

def translate : B071.Affix → Option (Taddhita × B070.Affix)
  | .«iñ» => some (.iJ, .inj)
  | .«phiñ» => some (.phiJ, .phinj)
  | .phak => some (.phak, .phak)
  | _ => none

structure Young where
  proposed : B071.Affix
  visible : List Taddhita
  stem : String
  deriving DecidableEq

/-- Only proposals on the actual gotra base enter. Apply the outer
boundary operations only in the presence of a surviving suffix. -/
def applyYoung (g : B030.Gotra) (step : B071.Step) : Option Young := do
  guard (step.augment = .bare ∧ step.base = String.mk (slp g.name.toList))
  let (a, aff) ← translate step.affix
  let remaining := B030.afterGotra g .young a []
  let text := if remaining = [g.inner] then g.name else nasal (B070.render g.name aff)
  return ⟨step.affix, remaining, text⟩

def kauravya (warrior : Bool) : List Young :=
  let g : B030.Gotra :=
    ⟨"kauravya", .Nya, if warrior then .warrior else .other, .other⟩
  (B071.personal "kOravya" (if warrior then .«kṣatriya» else .ordinary)).filterMap
    (applyYoung g)

-- coverage: 2.4.58 | kauravya_contrast | Iñ on the ordinary ṇya-derived name disappears. The kṣatriya formation instead keeps phiñ.
-- coverage: 4.1.154 | kauravya_contrast | The two lexical readings of kauravya select different outer affixes before the luk test.
-- connects: Panini.Batch.B071 | Panini.Batch.B030 | kauravya_contrast | The lexical choice of outer affix controls its survival on the same stem.
-- connects: Panini.Batch.B070 | Panini.Batch.B197 | kauravya_contrast | The surviving āyani exponent receives the nasal change in the joined stem.
theorem kauravya_contrast :
    kauravya false = [⟨.«iñ», [.Nya], "kauravya"⟩] ∧
    kauravya true = [⟨.«phiñ», [.Nya, .phiJ], "kauravyāyaṇi"⟩] := by decide

def afterAn (s : String) : Option Young :=
  applyYoung ⟨s, .aN, .other, .other⟩ (B071.younger (String.mk (slp s.toList)) .«aṇ»)

-- coverage: 2.4.59 | disyllables | Paila loses the very suffix realized after Yāska.
-- coverage: 4.1.156 | disyllables | Both disyllabic aṇ stems propose phiñ before the Paila test.
-- connects: Panini.Batch.B071 | Panini.Batch.B030 | disyllables | The same affix proposal survives in only one of these two lineages.
theorem disyllables :
    afterAn "paila" = some ⟨.«phiñ», [.aN], "paila"⟩ ∧
    afterAn "yāska" = some ⟨.«phiñ», [.aN, .phiJ], "yāskāyani"⟩ := by decide

def afterIn (stem : String) (o : Origin) : Option Young :=
  applyYoung ⟨stem, .iJ, .other, o⟩ (B071.younger (String.mk (slp stem.toList)) .«iñ»)

-- coverage: 2.4.60 | after_in | Phak disappears on an eastern iñ formation outside the exceptions, or independently in the Paila sample.
-- coverage: 2.4.61 | after_in | Taulvali membership disables the eastern route to loss of phak.
-- connects: Panini.Batch.B071 | Panini.Batch.B030 | after_in | Compute the phak proposal first and retain both its identity and its final visibility.
theorem after_in (stem : String) (o : Origin) :
    afterIn stem o =
      if stem ∈ B030.paila ∨ (o = .east ∧ stem ∉ B030.taulvali)
      then some ⟨.phak, [.iJ], stem⟩
      else some ⟨.phak, [.iJ, .phak], nasal (B070.render stem .phak)⟩ := by
  by_cases h : stem ∈ B030.paila <;>
    by_cases e : o = .east ∧ stem ∉ B030.taulvali <;>
    simp [afterIn, applyYoung, B071.younger, B071.add, translate, B030.afterGotra,
      B030.byLineage, B030.luk, h, e, guard]

theorem controls :
    afterIn "taulvali" .east = some ⟨.phak, [.iJ, .phak], "taulvalāyana"⟩ ∧
    afterIn "dākṣi" .other = some ⟨.phak, [.iJ, .phak], "dākṣāyaṇa"⟩ := by decide

/-! ## Plurality of the descendants themselves

For the tadrāja test use B072's descent selection, including the
independent feminine and Kamboja decisions. Restrict the comparison
to actual marker-bearing aṇ and añ. Instrumental formations with an
identical suffix have no tadrāja designation. -/

def useOf (k : Nat) (b : B030.Bearer) (g : B072.Gender) : B030.Use :=
  ⟨k, b, if g = .masculine then .masculine else .feminine⟩

def country (s : B072.Source) (k : Nat) (b : B030.Bearer) (g : B072.Gender)
    (a : B072.Affix) : B072.Result :=
  let earlier := s.finish g a
  match s.tadRaja? with
  | none => earlier
  | some land =>
    if a.bareA ∧ B030.plural land.spelling .other .tadraja
          (if a = .«aṇ» then .aN else .aJ) (useOf k b g) [] = []
    then .luk a else earlier

def countryForms (n : B072.Land) (k : Nat) (b : B030.Bearer) (g : B072.Gender) :=
  let source := B072.select .genitive (.land n .ksatriya) .offspring
  source.toList.flatMap fun s => s.affixes.map (country s k b g)

-- coverage: 2.4.62 | country_luk | For the sampled bare-a tadrājas, intrinsic masculine plurality adds luk to B072's independent lexical and feminine decisions.
-- coverage: 4.1.174 | country_luk | The designation flows from the actual land offspring derivation.
-- connects: Panini.Batch.B072 | Panini.Batch.B030 | country_luk | Combine plural and independent deletion conditions while retaining the selected affix label.
theorem country_luk (n : B072.Land) (ha : n.affix.bareA = true)
    (k : Nat) (b : B030.Bearer) (g : B072.Gender) :
    countryForms n k b g = [.luk n.affix] ↔
      n.delete g n.affix = true ∨ (3 ≤ k ∧ b = .stem ∧ g = .masculine) := by
  cases g <;> by_cases h : 3 ≤ k ∧ b = .stem <;>
    simp [countryForms, B072.select, B072.Source.affixes, country, B072.Source.tadRaja?,
      B072.Source.finish, B030.plural, B030.pluralClass, B030.luk, ha, useOf, h] <;>
      split <;> simp_all

theorem instrumental_unchanged (r : B072.InstrumentReading) (k : Nat)
    (b : B030.Bearer) (g : B072.Gender) (a : B072.Affix) :
    country (.byInstrument r) k b g a ≠ .luk a :=
  B072.no_instrumental_luk r g a a

/-! ## Single names and listed pairs

These are masculine uses with no further taddhita. The closed sample
combines the ordinary selector with the lexical cases recorded in the
Kāśikā. In particular the phak of Upaka and Lamaka is itself the gotra
suffix, whereas phak after iñ was a second suffix above. -/

inductive Name where
  | yaska | garga | gotama | pannagara | arjuna | harita | gopavana
  | tika | kitava | upaka | lamaka
  deriving DecidableEq

def Name.key : Name → String
  | .yaska => "yaska" | .garga => "garga" | .gotama => "gotama"
  | .pannagara => "pannāgāra" | .arjuna => "arjuna"
  | .harita => "harita" | .gopavana => "gopavana"
  | .tika => "tika" | .kitava => "kitava" | .upaka => "upaka" | .lamaka => "lamaka"

def Name.origin : Name → Origin
  | .pannagara => .east
  | .arjuna => .bharata
  | _ => .other

def Name.special : Name → Option B031.Founder
  | .harita => some .harita | .gopavana => some .gopavana
  | .tika => some .tika | .kitava => some .kitava
  | .upaka => some .upaka | .lamaka => some .lamaka
  | _ => none

def selected (n : Name) : List Taddhita :=
  match n with
  | .yaska | .garga | .harita => (B068.gotra n.key {}).filterMap fun a =>
    match a with
    | .«aṇ» => some .aN | .«yañ» => some .yaJ | .«añ» => some .aJ
    | _ => none
  | .tika | .kitava =>
    (B071.personal n.key .ordinary).filterMap fun s => (translate s.affix).map Prod.fst
  | .gopavana => [.aJ]
  | .gotama => [.aN]
  | .pannagara | .arjuna => [.iJ]
  | .upaka | .lamaka => [.phak]

def retained (name : String) : Taddhita → Option String
  | .aN => some (B070.render name .an)
  | .aJ => some (B070.render name .anj)
  | .iJ => some (B070.render name .inj)
  | .phak => some (B070.render name .phak)
  | .phiJ => some (B070.render name .phinj)
  | .yaJ => some (String.mk (B070.raiseFirst name.toList.dropLast) ++ "ya")
  | _ => none

def older (n : Name) : List String :=
  (selected n).filterMap (retained n.key)

/-- The eastern and Bharata examples are both trisyllabic or longer
before iñ. Only the eastern example loses an outer phak. -/
def youngerIn (n : Name) : List Young :=
  (selected n).flatMap fun a =>
    if a = .iJ then ((retained n.key a).toList).filterMap (fun s => afterIn s n.origin)
    else []

def number (k : Nat) : Option B031.Num := B014.select (.sg, .du, .pl) k

def general (n : Name) (a : Taddhita) (k : Nat) : Bool :=
  decide (B030.plural n.key n.origin .gotra a ⟨k, .stem, .masculine⟩ [] = [])

/-- On the overlapping añ class B031 tests a restriction on B030's
proposal. The Upaka option is independent of that proposal. -/
def singleActions (n : Name) (a : Taddhita) (k : Nat) : List Action :=
  (number k).toList.flatMap fun v =>
    match n.special with
    | none => if general n a k then [.luk] else [.keep]
    | some f =>
      if B031.hasAnj f && !general n a k then [.keep]
      else B031.gotraActions f v false

def applyAction (n : Name) (a : Taddhita) : Action → Option String
  | .luk => some n.key
  | .keep => retained n.key a
  | _ => none

def stems (n : Name) (k : Nat) : List String :=
  (selected n).flatMap fun a => (singleActions n a k).filterMap (applyAction n a)

def optional : Name → Bool
  | .upaka | .lamaka => true
  | _ => false

def unchanged : Name → Bool
  | .tika | .kitava | .gopavana => true
  | _ => false

private theorem number_eq (k : Nat) :
    number k = if k = 0 then none else if k = 1 then some .sg else
      if k = 2 then some .du else some .pl := by
  match k with
  | 0 | 1 | 2 => rfl
  | _ + 3 => rfl

-- coverage: 2.4.63 | single_stems | The aṇ of Yaska is lost on the intrinsic plural branch only.
-- coverage: 2.4.64 | single_stems | Plural loss of yañ on Garga and añ on Harita contrasts with exempt Gopavana.
-- coverage: 2.4.65 | single_stems | Gotama loses the seer suffix aṇ on this masculine gotra plural.
-- coverage: 2.4.66 | single_stems | Both Pannāgāra and Arjuna lose iñ in the intrinsic plural.
-- coverage: 2.4.67 | single_stems | Gopavana keeps añ where Harita loses it.
-- coverage: 2.4.69 | single_stems | Upaka and Lamaka alone allow both retention and loss in the plural within this single-name sample.
-- connects: Panini.Batch.B068 | Panini.Batch.B030 | single_stems | Affix selection and intrinsic number jointly control the visible name.
-- connects: Panini.Batch.B030 | Panini.Batch.B031 | single_stems | Resolve the ordinary plural proposal against the lexical restriction and the optional group.
theorem single_stems (n : Name) (k : Nat) :
    stems n k =
      if k = 0 then [] else if k < 3 ∨ unchanged n then older n
      else if optional n then older n ++ [n.key] else [n.key] := by
  match k with
  | 0 | 1 | 2 => cases n <;> decide
  | j + 3 =>
    have hg (a : Taddhita) (m : Nat) : general n a (m + 3) = general n a 3 := by
      simp [general, B030.plural]
    simp only [stems, singleActions, number_eq, hg]
    simp [show ¬ j + 3 < 3 by omega]
    cases n <;> decide

-- coverage: 2.4.60 | two_sites | Pānnāgāri retains its shape in the younger use. Ārjuni gains āyana despite loss of iñ in the separate plural.
-- coverage: 2.4.66 | two_sites | The eastern and Bharata iñ examples agree on plural loss while disagreeing on the outer phak.
-- connects: Panini.Batch.B070 | Panini.Batch.B030 | two_sites | Compare disappearance of two different affixes on the same underlying descent name.
theorem two_sites (n : Name) (h : .iJ ∈ selected n) (k : Nat) :
    ((youngerIn n).map Young.stem = older n ↔ n.origin = .east) ∧
    ((youngerIn n).map Young.stem = ["ārjunāyana"] ↔ n.origin = .bharata) ∧
    (stems n k = [n.key] ↔ 3 ≤ k) := by
  have pair : n = .pannagara ∨ n = .arjuna := by
    revert h
    cases n <;> decide
  rw [single_stems]
  rcases pair with rfl | rfl
  all_goals
    refine ⟨by decide, by decide, ?_⟩
    by_cases hk : 3 ≤ k
    · simp [hk, show k ≠ 0 by omega, show ¬ k < 3 by omega, optional, unchanged]
    · simp only [hk, show k < 3 by omega, true_or, if_true]
      split <;> decide

/-- Only apply the plural template at an actual short-a ending.
For example this projection will not inflect the i-final taikāyani. -/
def nominate (s : String) : List String :=
  match s.toList.reverse with
  | 'a' :: rev =>
    (Grammar.Paradigm.endings .masc .nom .pl).map (String.mk rev.reverse ++ ·)
  | _ => []

def singles (n : Name) (k : Nat) : List String :=
  if number k = some .pl then (stems n k).flatMap nominate else []

private theorem pl_iff (k : Nat) : number k = some .pl ↔ 3 ≤ k := by
  match k with
  | 0 | 1 | 2 => decide
  | _ + 3 => exact ⟨fun _ => by omega, fun _ => rfl⟩

private theorem singles_eq (n : Name) (k : Nat) :
    singles n k = if 3 ≤ k then singles n 3 else [] := by
  by_cases h : 3 ≤ k
  · have he : stems n k = stems n 3 := by
      rw [single_stems, single_stems]
      simp [show k ≠ 0 by omega, show ¬ k < 3 by omega]
    simp [singles, pl_iff, h, he]
  · simp [singles, pl_iff, h]

-- connects: Panini.Batch.B031 | Panini.Grammar.Paradigm | two_spellings | The optional stem decisions yield distinct overt plural alternatives at pause.
theorem two_spellings (n : Name) (k : Nat) :
    (singles n k).Nodup ∧
    ((singles n k).length = 2 ↔ 3 ≤ k ∧ (n = .upaka ∨ n = .lamaka)) := by
  rw [singles_eq]
  by_cases h : 3 ≤ k <;> simp only [h, if_true, if_false] <;> cases n <;> decide

def siteStems (n : Name) (xs : List Action) : List String :=
  (selected n).flatMap fun a => xs.filterMap (applyAction n a)

/-- Only the two listed pairs pass the guard. Both actions are
obligatory on this branch. Attach a single ending to the joined stem. -/
def paired (x y : Name) (k : Nat) : List String :=
  match x.special, y.special, number k with
  | some l, some r, some .pl =>
    let pair := B031.GotraForm.pair l r
    if pair.listedPair then
      match B031.gotra pair .pl with
      | [a, b] =>
        (siteStems x a).flatMap fun first =>
          (siteStems y b).flatMap fun last => nominate (first ++ last)
      | _ => []
    else []
  | _, _, _ => []

-- coverage: 2.4.68 | pair_forms | Both members lose their respective suffixes in each of the two listed plural pairs.
-- connects: Panini.Batch.B031 | Panini.Grammar.Paradigm | pair_forms | Local obligations at each position feed the nominative plural ending of the joined stem.
theorem pair_forms (x y : Name) (k : Nat) :
    paired x y k =
      if 3 ≤ k then
        if x = .tika ∧ y = .kitava then ["tikakitavāḥ"]
        else if x = .upaka ∧ y = .lamaka then ["upakalamakāḥ"] else []
      else [] := by
  simp only [← pl_iff k, paired]
  cases number k with
  | none => cases x.special <;> cases y.special <;> rfl
  | some n =>
    cases n with
    | sg | du => cases x.special <;> cases y.special <;> rfl
    | pl => cases x <;> cases y <;> decide

/-- The compound choice cannot be computed by combining the free
alternatives at the two positions. Both individual names have two
spellings, but the listed dvandva has exactly one. -/
theorem forced_pair (a b : Nat) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    singles .upaka a = ["aupakāyanāḥ", "upakāḥ"] ∧
    singles .lamaka b = ["lāmakāyanāḥ", "lamakāḥ"] ∧
    paired .upaka .lamaka (a + b) = ["upakalamakāḥ"] := by
  rw [singles_eq, if_pos ha, singles_eq .lamaka, if_pos hb, pair_forms,
    if_pos (show 3 ≤ a + b by omega)]
  decide

theorem nominative_controls :
    singles .yaska 3 = ["yaskāḥ"] ∧ singles .garga 3 = ["gargāḥ"] ∧
    singles .gotama 3 = ["gotamāḥ"] ∧ singles .arjuna 4 = ["arjunāḥ"] ∧
    singles .pannagara 5 = ["pannāgārāḥ"] ∧
    singles .gopavana 6 = ["gaupavanāḥ"] ∧ singles .harita 6 = ["haritāḥ"] ∧
    singles .upaka 3 = ["aupakāyanāḥ", "upakāḥ"] ∧
    singles .lamaka 3 = ["lāmakāyanāḥ", "lamakāḥ"] ∧
    paired .upaka .lamaka 6 = ["upakalamakāḥ"] := by decide

theorem country_controls :
    countryForms .anga 3 .stem .masculine = [.luk .«aṇ»] ∧
    countryForms .anga 3 .external .masculine = [.keep .«aṇ»] ∧
    countryForms .anga 3 .stem .feminine = [.keep .«aṇ»] ∧
    countryForms .kamboja 1 .stem .masculine = [.luk .«añ»] := by decide

end Panini.Derivation.AffixDisappearances
