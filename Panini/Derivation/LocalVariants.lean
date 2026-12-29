import Panini.Batch.B004
import Panini.Batch.B013
import Panini.Batch.B064
import Panini.Batch.B077
import Panini.Batch.B078
import Panini.Batch.B080
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B171
import Panini.Batch.B173
import Panini.Batch.B187

/-!
# Distinguishing śaiṣika derivatives, 4.2.105–118

Inputs are lexical analyses already in the residual domain, with a
decision to derive. Keep the provenance of earlier taddhitas and the
identity of each new suffix, even when their unaccented exponents agree.
All executable spellings use SLP1. Outputs are stems, before inflection.
We compute the feminine continuation specifically for the geographical
ṭhañ / ñiṭha comparison, including optional cha. No complete lexical
classes, accent outputs or unrestricted order of exceptions are assumed.
The lexical domain is Source. The open Domain operations model one
boundary at a time with the indicated assumptions, excluding other
gaṇa overlaps. Naitakī and
paladī use the long-ī reading, as in the list under 4.2.110.

Kāśikāvṛtti with the examples and controls in the individual entries.
The numbering in headings of other commentaries sometimes differs.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.105.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.106.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.107.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.108.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.109.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.110.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.111.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.112.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.117.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.118.htm
-/

namespace Panini.Derivation.LocalVariants

open Batch

inductive Source where
  | thisYear | yesterday | tomorrow
  | lakeBank | shivaRupya | bahuc | hall | madra | easternName
  | shivapura | dhvaji | paladi | nilinaka | naitaki
  | kanva | garga | dakshi | paingi | kashiClan | sautangami
  | honorific | participle
  | kashiLand | eastDevadatta | westDevadatta | shakala | saudarshana
  deriving DecidableEq, Repr

/-- The two suffixes beginning with ṭyu retain their tuṭ. The other
augmented suffix is ṭhañ of 4.3.15, specific here to śvas. -/
inductive Path where
  | aN | aY | nya | cha | chas | thak | thaY | yiTha
  | tyap | tyu | tyul | augmentedThaY
  deriving DecidableEq, Repr

inductive Domain where
  | time (s : String)
  | member (m : B077.Structure) (name : Bool)
  | northern (m : B077.Structure) (accent : Nat)
  | prior (h : B077.History) (clan : B078.Clan)
  | personal (entry : B004.Citation)
  | listed (s : String) (area : B078.Area)
  | vahika (s : String) (usinara : Bool)

def Source.reading : Source → Domain
  | .thisYear => .time "Ezamas"
  | .yesterday => .time "hyas"
  | .tomorrow => .time "Svas"
  | .lakeBank => .member (.compound "palvala" "tIra") false
  | .shivaRupya => .member (.compound "Siva" "rUpya") false
  | .bahuc => .member (.bahuc "rUpya") false
  | .hall => .member (.compound "pUrva" "SAlA") false
  | .madra => .member (.compound "pUrva" "madra") true
  | .easternName => .member (.compound "pUrva" "izukAmaSamI") true
  | .shivapura => .northern (.compound "Siva" "pura") 4
  | .dhvaji => .northern (.simple "DvajI") 2
  | .paladi => .northern (.simple "paladI") 3
  | .nilinaka => .northern (.simple "nilInaka") 4
  | .naitaki => .vahika "nEtakI" false
  | .kanva => .prior ⟨"kaRva", .yan, .gotra⟩ .other
  | .garga => .prior ⟨"garga", .yan, .gotra⟩ .other
  | .dakshi => .prior ⟨"dakza", .inAffix, .gotra⟩ .other
  | .paingi => .prior ⟨"piNga", .inAffix, .gotra⟩ .eastern
  | .kashiClan => .prior ⟨"kASa", .inAffix, .gotra⟩ .bharata
  | .sautangami => .prior ⟨"sutaNgama", .inAffix, .place⟩ .other
  | .honorific => .personal B004.honorific
  | .participle => .personal (B004.bare "Bavat")
  | .kashiLand => .listed "kASi" .eastern
  | .eastDevadatta => .listed "devadatta" .eastern
  | .westDevadatta => .vahika "devadatta" false
  | .shakala => .vahika "SAkala" false
  | .saudarshana => .vahika "sOdarSana" true

def Domain.base : Domain → String
  | .time s | .listed s _ | .vahika s _ => s
  | .member m _ | .northern m _ => m.text
  | .prior h _ => B077.priorStem h
  | .personal c => String.mk (B004.pronounced c)

/-- Translate only the alternatives reached from the two local selectors. -/
def from77 : B077.Affix → Option Path
  | .aN => some .aN
  | .aY => some .aY
  | .nya => some .nya
  | .cha => some .cha
  | _ => none

def from78 : B078.Affix → Option Path
  | .aN => some .aN
  | .cha => some .cha
  | .Thak => some .thak
  | .chas => some .chas
  | .ThaY => some .thaY
  | .YiTha => some .yiTha
  | _ => none

def fromTime : B080.Plan → Option Path
  | ⟨.thaJ,.tuT⟩ => some .augmentedThaY
  | ⟨.tyap,.keep⟩ => some .tyap
  | ⟨.tyu,.tuT⟩ => some .tyu
  | ⟨.tyuL,.tuT⟩ => some .tyul
  | _ => none

/-- The Kāśikā uses short i in both analyses of Kāśi. B078 indexes
the geographical entry as Kāśī. Normalize its lookup key here only.
No vowel is changed on the input to the spelling operations. -/
def placeKey (s : String) := if s = "kASi" then "kASI" else s

/-- As a listed member of paladyādi, Naitakī overrides even the Vāhīka
village rule (Kāśikā 4.2.110). No extension of this priority to an
arbitrary k-upadha word is intended. -/
def localVillage (s : String) (u : Bool) : List Path :=
  if s = "nEtakI" then [.aN]
  else (B078.village s.toList true u).filterMap from78

def fromHistory (h : B077.History) (c : B078.Clan) : List Path :=
  if h.prior = .inAffix ∧ h.purpose = .gotra then
    (B078.gotra (B077.priorStem h).toList c).filterMap from78
  else (from77 (B077.secondary h)).toList

def choose : Domain → List Path
  | .time s =>
    (if s = "Svas" then B080.timePlans "śvas" .ordinary .other
     else if s ∈ ["Ezamas", "hyas"] then B080.plain .tyap :: B080.augmentedPair
     else []).filterMap fromTime
  | .member m n => (from77 (B077.memberAffix m n)).toList
  | .northern m a => (from77 (B077.villageAffix m true a)).toList
  | .prior h c => fromHistory h c
  | .personal b =>
    (B078.personal (B004.pronounced b) (B004.tyadadi.contains b)).filterMap from78
  | .listed s a => (B078.kasyadi (placeKey s).toList a).filterMap from78
  | .vahika s u => localVillage s u

def paths (x : Source) := choose x.reading

-- coverage: 4.2.117 | village_choices | In the restricted Vāhīka domain both ṭh suffixes require vṛddha and are blocked by the named exception.
-- coverage: 4.2.118 | village_choices | Returning to cha alongside the two suffixes additionally requires Uśīnara.
theorem village_choices (s : String) (u : Bool) :
    let allowed := s ≠ "nEtakI" ∧ B078.vrddha s.toList .otherPlace = true
    ((.thaY ∈ localVillage s u ∧ .yiTha ∈ localVillage s u) ↔ allowed) ∧
    (.cha ∈ localVillage s u ↔ allowed ∧ u = true) ∧
    (.aN ∈ localVillage s u ↔ ¬ allowed) := by
  by_cases hs : s = "nEtakI"
  · simp [hs, localVillage]
  · cases hv : B078.vrddha s.data .otherPlace <;> cases u <;>
      simp [localVillage, hs, B078.village, B078.basic, hv, from78]

-- coverage: 4.2.109 | north_iff | On the northern branch añ requires final accent, more than two vowels and no veto.
-- coverage: 4.2.110 | north_iff | The three veto tests are applied before admitting the northern añ branch.
theorem north_iff (m : B077.Structure) (a : Nat) :
    .aY ∈ choose (.northern m a) ↔
      B077.exception110 m = false ∧ 2 < B077.vowelCount m ∧ a = B077.vowelCount m := by
  have h := B077.villageCriterion m true a
  simp only [true_and] at h
  rw [← h, choose]
  cases B077.villageAffix m true a <;> decide

-- coverage: 4.2.112 | history_iff | Within the iñ gotra domain the default aṇ gives way only when ordinary cha is restored.
-- coverage: 4.2.113 | history_iff | Eastern or Bharata affiliation and two vowels jointly reopen cha on an iñ gotra with the vṛddha designation.
-- connects: Panini.Batch.B077 | Panini.Batch.B078 | history_iff | Count the vowels of the computed iñ derivative and apply the clan restriction there.
theorem history_iff (b : String) (c : B078.Clan) :
    let h : B077.History := ⟨b,.inAffix,.gotra⟩
    let s := (B077.priorStem h).toList
    .cha ∈ fromHistory h c ↔
      (B078.vowels s).length = 2 ∧ (c = .eastern ∨ c = .bharata) ∧
      B078.vrddha s .nonPlace = true := by
  dsimp only
  rw [← B078.gotraCha]
  simp [fromHistory, List.mem_filterMap, from78]
  constructor
  · rintro ⟨p, hp, h⟩
    cases p <;> first | contradiction | exact hp
  · exact fun h => ⟨.cha, h, rfl⟩

/-!
## Realizing the selected affix

On the temporal branch the Bālamanoramā ad 4.2.105 and 7.3.4 gives
śauvastika. We apply the ik replacement before the tuṭ augment as in
Nyāsa ad 4.3.15. In the directional branch retain a member boundary up
to grading. Only the junction a + ai occurs here. For chas take the
initial ī of īya as i in the short-vowel inventory of the status test.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.151.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.39.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.51.htm
-/

def Path.marker : Path → B170.Marker
  | .aN => .nit
  | .aY | .nya | .thaY | .yiTha | .augmentedThaY => .nyit
  | .thak => .kit
  | _ => .plain

/-- The compound API represents marker classes by final consonants.
For ña we pass the same ñit class as for añ. -/
def gradeMembers (l r : String) (p : Path) : String × String :=
  let key := match p.marker with
    | .nyit => "aY" | .nit => "aR" | .kit => "Wak" | .plain => "a"
  B171.compound l r key (if B077.direction l then .direction else .ordinary)

def join (pair : String × String) : List Char :=
  let l := pair.1.toList
  let r := pair.2.toList
  if l.getLast? = some 'a' ∧ r.head? = some 'E' then l.dropLast ++ r else l ++ r

def grade (d : Domain) (p : Path) : List Char :=
  match d with
  | .member (.compound l r) _ => join (gradeMembers l r p)
  | .time "Svas" => if p = .augmentedThaY then B171.insertAic d.base.toList else d.base.toList
  | _ => B170.strengthen (.taddhita p.marker false) d.base.toList

def edge (d : Domain) (p : Path) : List Char :=
  let cs := grade d p
  match d with
  | .prior ⟨_,.yan,.gotra⟩ _ =>
    B158.yaEdit .patronymic (.tad (if p = .cha then .cha else .other)) cs
  | .time _ => cs
  | _ => B158.aiEdit (.tad .other) cs

def iyaStatus (s : String) (sit : Bool) : B013.Status :=
  B013.svadiStatus s ⟨.i, if sit then some .s else none, false⟩

def addIya (xs : List Char) (sit : Bool) : List Char :=
  let right := B159.expandInitial ['C','a']
  match xs.reverse with
  | [] => right
  | c :: back =>
    let word := iyaStatus (String.mk xs) sit == .pada
    (B187.wordVoice {padaEnd := word} ⟨back.reverse, c, right⟩).sounds

def attach (d : Domain) (p : Path) : List Char :=
  let cs := edge d p
  let tha := B173.thaSuffix d.base "" ['W','a']
  match p with
  | .aN | .aY | .nya => cs ++ ['a']
  | .thak | .thaY | .yiTha => cs ++ tha
  | .cha | .chas => addIya cs (p == .chas)
  | .tyap => cs ++ "tya".toList
  | .tyu | .tyul => cs ++ 't' :: B159.glideAffix true ['y','u']
  | .augmentedThaY => cs ++ 't' :: tha

def stem (x : Source) (p : Path) := String.mk (attach x.reading p)

def forms (x : Source) := (paths x).map (stem x)

-- coverage: 1.4.16 | sit_effect | On a t-final input, chas assigns pada before the vowel-initial exponent shared with cha.
-- coverage: 8.2.39 | sit_effect | Voicing of final t depends on pada status before the same īya.
-- connects: Panini.Batch.B013 | Panini.Batch.B187 | sit_effect | The s marker supplies the boundary condition for final voicing before īya.
theorem sit_effect (pre : List Char) (s : Bool) :
    addIya (pre ++ ['t']) s = pre ++ (if s then 'd' else 't') :: "Iya".toList := by
  cases s <;> simp only [addIya, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.reverse_reverse] <;> rfl

-- coverage: 4.2.115 | personal_forms | Homophonous honorific and participial bhavat have disjoint output sets, with k versus īya in the former.
-- coverage: 7.3.51 | personal_forms | After t, ṭhak contributes ka rather than ika on the honorific branch.
-- connects: Panini.Batch.B004 | Panini.Batch.B078 | personal_forms | The marked honorific controls both suffixes independently of the pronounced base.
-- connects: Panini.Batch.B078 | Panini.Batch.B173 | personal_forms | Personal ṭhak reaches the k-only branch after final t.
theorem personal_forms :
    Source.honorific.reading.base = Source.participle.reading.base ∧
    paths .honorific = [.thak,.chas] ∧ forms .honorific = ["BAvatka", "BavadIya"] ∧
    stem .honorific .cha = "BavatIya" ∧ forms .participle = ["BAvata"] := by decide

/-! ## What is lost by stopping at the earlier batch? -/

-- coverage: 4.2.105 | time_agreement | All three adverbs have tyap and the two -tana paths. Only śvas adds the -tika result.
-- coverage: 4.3.15 | time_agreement | Śvas selects the augmented ṭhañ branch. The ik replacement precedes tuṭ.
-- coverage: 4.3.23 | time_agreement | The two augmented suffixes give the same unaccented -tana after each temporal adverb.
-- coverage: 7.3.4 | time_agreement | The selected śvas derivative inserts au before v instead of grading the a.
-- connects: Panini.Batch.B077 | Panini.Batch.B080 | time_agreement | Compare both earlier temporal lists with the new formation after merging coincident output spellings.
-- connects: Panini.Batch.B171 | Panini.Batch.B173 | time_agreement | In śauvastika aic insertion on the left combines with ik substitution on the right.
theorem time_agreement (x : Source) (hx : x ∈ [.thisYear,.yesterday,.tomorrow]) :
    (forms x).eraseDups =
      (if x = .tomorrow then ["SOvastika"] else []) ++
        B077.adverbForms (.simple x.reading.base) ∧
    (paths x).length = (forms x).eraseDups.length + 1 ∧
    (.augmentedThaY ∈ paths x ↔ x = .tomorrow) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> decide

-- coverage: 4.2.106 | member_forms | The tīra and rūpya compounds retain different ñit affixes while bahuc plus rūpya takes aṇ.
-- coverage: 4.2.107 | member_forms | Contrasting a hall with an eastern proper name changes both the selected affix and the site of strengthening.
-- coverage: 4.2.108 | member_forms | Direction plus Madra keeps añ on the name reading and grades pūrva.
-- coverage: 7.3.13 | member_forms | Madra is excluded from second-member strengthening following a direction.
-- coverage: 7.3.14 | member_forms | Eastern iṣukāmaśamī strengthens internally before a + ai becomes ai.
-- connects: Panini.Batch.B077 | Panini.Batch.B171 | member_forms | Pass member structure and the selected marker to the grade-site decision before vowel junction.
theorem member_forms :
    paths .lakeBank = [.aY] ∧ forms .lakeBank = ["pAlvalatIra"] ∧
    paths .shivaRupya = [.nya] ∧ forms .shivaRupya = ["SEvarUpya"] ∧
    paths .bahuc = [.aN] ∧ forms .bahuc = ["bAhurUpya"] ∧
    paths .hall = [.nya] ∧ forms .hall = ["pOrvaSAla"] ∧
    paths .madra = [.aY] ∧ forms .madra = ["pOrvamadra"] ∧
    paths .easternName = [.aN] ∧ forms .easternName = ["pUrvEzukAmaSama"] ∧
    B077.memberStem (.compound "pUrva" "izukAmaSamI") true ∉ forms .easternName := by
  decide

/-- Compare with applying the earlier renderer without either the eastern
and Bharata disyllable test or the extension of patronymic y loss to cha. -/
def earlier (x : Source) : List String :=
  match x.reading with
  | .prior h _ => [B077.secondaryStem h]
  | _ => []

-- coverage: 4.2.111 | prior_difference | The Kaṇva sample uses aṇ at kāṇvya, as opposed to cha on the ordinary yañ derivative gārgya.
-- coverage: 4.2.112 | prior_difference | Dākṣi retains aṇ. Place iñ in sautaṅgami leaves cha active.
-- coverage: 4.2.113 | prior_difference | Eastern Paiṅgi and Bharata Kāśi are precisely the two changes of suffix in the iñ sample.
-- coverage: 4.2.114 | prior_difference | The restored cha is realized as īya, including after the patronymic y loss on gārgya.
-- coverage: 6.4.151 | prior_difference | The same y deletion on kāṇvya and gārgya feeds two different outer exponents.
-- connects: Panini.Batch.B077 | Panini.Batch.B158 | prior_difference | Test the earlier rendering against explicit patronymic y deletion for both selected yañ bases.
-- connects: Panini.Batch.B078 | Panini.Batch.B159 | prior_difference | The eastern and Bharata exceptions feed the īy expansion of cha.
theorem prior_difference (x : Source) (h : x ∈ [.kanva,.garga,.dakshi,.paingi,.kashiClan,.sautangami]) :
    (forms x ≠ earlier x ↔ x ∈ [.garga,.paingi,.kashiClan]) ∧
    (paths x = [.aN] ↔ x = .kanva ∨ x = .dakshi) ∧
    forms x = [match (generalizing := false) x with
      | .kanva => "kARva" | .garga => "gArgIya" | .dakshi => "dAkza"
      | .paingi => "pENgIya" | .kashiClan => "kASIya" | _ => "sOtaNgamIya"] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- coverage: 4.2.110 | village_priority | Naitakī is a listed exception even to the two Vāhīka suffixes. Two other exclusions block northern añ.
-- coverage: 4.2.117 | village_priority | Removing the list override for Naitakī would incorrectly offer both village suffixes.
theorem village_priority :
    paths .shivapura = [.aY] ∧ forms .shivapura = ["SEvapura"] ∧
    paths .dhvaji = [.aN] ∧ forms .dhvaji = ["DvAja"] ∧
    paths .paladi = [.aN] ∧ forms .paladi = ["pAlada"] ∧
    paths .nilinaka = [.aN] ∧ forms .nilinaka = ["nElInaka"] ∧
    B078.village Source.naitaki.reading.base.toList true false = [.ThaY,.YiTha] ∧
    paths .naitaki = [.aN] ∧ forms .naitaki = ["nEtaka"] := by decide

-- coverage: 4.2.113 | same_base | On identical input sounds Kāśi of the Bharata lineage resists iñ-aṇ and takes cha.
-- coverage: 4.2.116 | same_base | The territory receives the paired ṭh affixes, with the same final-i loss as the gotra base.
-- connects: Panini.Batch.B077 | Panini.Batch.B078 | same_base | The calculated iñ derivative and the territory share sounds but have disjoint suffix lists.
theorem same_base :
    Source.kashiClan.reading.base = Source.kashiLand.reading.base ∧
    paths .kashiClan = [.cha] ∧ paths .kashiLand = [.thaY,.yiTha] ∧
    forms .kashiClan = ["kASIya"] ∧ forms .kashiLand = ["kASika","kASika"] ∧
    Source.eastDevadatta.reading.base = Source.westDevadatta.reading.base ∧
    forms .eastDevadatta = ["dEvadattika","dEvadattika"] ∧
    forms .westDevadatta = ["dEvadatta"] := by decide

/-! ## Recovery of the source and suffix -/

def sources : List Source := [
  .thisYear, .yesterday, .tomorrow, .lakeBank, .shivaRupya, .bahuc, .hall,
  .madra, .easternName, .shivapura, .dhvaji, .paladi, .nilinaka, .naitaki,
  .kanva, .garga, .dakshi, .paingi, .kashiClan, .sautangami, .honorific,
  .participle, .kashiLand, .eastDevadatta, .westDevadatta, .shakala, .saudarshana]

abbrev Reading := Source × Path

def inventory : List Reading := sources.flatMap fun x => (paths x).map (x, ·)

theorem source_mem (x : Source) : x ∈ sources := by cases x <;> decide

theorem path_count (x : Source) :
    (paths x).Nodup ∧ (paths x).length =
      if x = .tomorrow then 4
      else if x ∈ [.thisYear,.yesterday,.saudarshana] then 3
      else if x ∈ [.honorific,.kashiLand,.eastDevadatta,.shakala] then 2
      else 1 := by
  cases x <;> decide

theorem inventory_iff (x : Source) (p : Path) :
    (x,p) ∈ inventory ↔ p ∈ paths x := by
  simp [inventory, source_mem]

def recover (s : String) : List Reading :=
  inventory.filter fun a => stem a.1 a.2 == s

theorem recover_iff (s : String) (x : Source) (p : Path) :
    (x,p) ∈ recover s ↔ p ∈ paths x ∧ stem x p = s := by
  simp [recover, inventory_iff]

theorem inverse (s : String) (x : Source) :
    s ∈ forms x ↔ ∃ p, (x,p) ∈ recover s := by
  simp only [forms, List.mem_map, recover_iff]

/-- Two kinds of suffix ambiguity after ignoring accent. This quotient
is asserted only on paths licensed at one of the given sources. -/
def shape : Path → Path
  | .tyul => .tyu
  | .yiTha => .thaY
  | p => p

private theorem separate :
    inventory.Pairwise (fun a b =>
      stem a.1 a.2 = stem b.1 b.2 ↔ a.1 = b.1 ∧ shape a.2 = shape b.2) := by
  decide

theorem collision {x y : Source} {p q : Path} (hp : p ∈ paths x) (hq : q ∈ paths y) :
    stem x p = stem y q ↔ x = y ∧ shape p = shape q := by
  refine List.Pairwise.forall_of_forall_of_flip (fun _ _ => by simp)
    separate ?_ ((inventory_iff _ _).mpr hp) ((inventory_iff _ _).mpr hq)
  apply separate.imp
  intro a b h
  exact ⟨fun e => ⟨(h.mp e.symm).1.symm, (h.mp e.symm).2.symm⟩,
    fun e => (h.mpr ⟨e.1.symm, e.2.symm⟩).symm⟩

/-- The bare stem still determines the analyzed source. -/
theorem unique_source {s : String} {x y : Source} (hx : s ∈ forms x) (hy : s ∈ forms y) :
    x = y := by
  obtain ⟨p,hp,hs⟩ := List.mem_map.mp hx
  obtain ⟨q,hq,ht⟩ := List.mem_map.mp hy
  exact ((collision hp hq).mp (hs.trans ht.symm)).1

/-!
## Recovering the two ṭh suffixes by feminine agreement

In the four selected place contexts there is no subordinate trigger.
For an a-stem the named ṭhañ gives ṅīp. Ñiṭha has no ṭ marker and
takes ṭāp, as does cha on the optional branch. The ordinary merger
of short a and ā is incorporated in the final replacement below.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
-/

def paired : List Source := [.kashiLand, .eastDevadatta, .shakala, .saudarshana]

theorem pair_iff (x : Source) :
    (.thaY ∈ paths x ↔ x ∈ paired) ∧
    (.yiTha ∈ paths x ↔ x ∈ paired) ∧
    (.thaY ∈ paths x ∧ .cha ∈ paths x ↔ x = .saudarshana) := by
  cases x <;> decide

def feminine? (x : Source) (p : Path) : Option String := do
  guard (x ∈ paired)
  let name ← match p with
    | .thaY => some "ṭhañ"
    | .yiTha => some "ñiṭha"
    | .cha => some "cha"
    | _ => none
  let cs := (stem x p).toList
  guard (cs.getLast? = some 'a')
  match B064.fromSuffix name false with
  | .ngip => return String.mk (B158.aiEdit .feminineI cs ++ ['I'])
  | .tap => return String.mk (cs.dropLast ++ ['A'])
  | _ => none

def feminines (x : Source) := (paths x).filterMap (feminine? x)

def recoverFem (s : String) : List Reading :=
  inventory.filter fun e => feminine? e.1 e.2 == some s

theorem female_inverse (s : String) (x : Source) (p : Path) :
    (x,p) ∈ recoverFem s ↔ p ∈ paths x ∧ feminine? x p = some s := by
  simp [recoverFem, inventory_iff]

-- coverage: 4.1.15 | paired_forms | On the paired geographical suffixes ṭhañ selects ṅīp, which reveals an otherwise inaudible difference from ñiṭha.
-- coverage: 4.2.116 | paired_forms | The two Kāśyādi place analyses yield distinct feminine derivatives from the same bare stem.
-- coverage: 4.2.117 | paired_forms | The Śākala example has exactly the two feminine stems in ikī and ikā.
-- coverage: 4.2.118 | paired_forms | The village in Uśīnara has a third feminine derivative in īyā.
-- coverage: 7.3.50 | paired_forms | The paired ṭh suffixes have the same ik substitution before feminine formation.
-- connects: Panini.Batch.B078 | Panini.Batch.B064 | paired_forms | Selection among the two ṭh suffixes and optional cha controls the feminine affix.
-- connects: Panini.Batch.B173 | Panini.Batch.B064 | paired_forms | The common ik exponent leaves suffix identity available for distinct feminine endings.
theorem paired_forms :
    feminines .kashiLand = ["kASikI","kASikA"] ∧
    feminines .eastDevadatta = ["dEvadattikI","dEvadattikA"] ∧
    feminines .shakala = ["SAkalikI","SAkalikA"] ∧
    feminines .saudarshana = ["sOdarSanikI","sOdarSanikA","sOdarSanIyA"] ∧
    forms .saudarshana = ["sOdarSanika","sOdarSanika","sOdarSanIya"] := by decide

-- connects: Panini.Batch.B064 | Panini.Batch.B158 | removes_ambiguity | Loss of a before ṅīp separates the two histories for every paired geographical stem.
theorem removes_ambiguity (x : Source) (h : x ∈ paired) :
    stem x .thaY = stem x .yiTha ∧
    recover (stem x .thaY) = [(x,.thaY),(x,.yiTha)] ∧
    (feminines x).length = (paths x).length ∧
    (feminines x).Nodup ∧
    (feminines x).map recoverFem = (paths x).map (fun p => [(x,p)]) := by
  simp only [paired, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem rejected_shortcuts :
    recover "pOrvaizukAmaSama" = [] ∧ recover "BavatIya" = [] ∧
    recover "BAvatika" = [] ∧ recover "nEtakika" = [] ∧
    recover "Svastana" = [(.tomorrow,.tyu),(.tomorrow,.tyul)] ∧
    recoverFem "SAkalIyA" = [] ∧
    recoverFem "sOdarSanIyA" = [(.saudarshana,.cha)] := by decide

end Panini.Derivation.LocalVariants
