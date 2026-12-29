import Panini.Batch.B085
import Panini.Batch.B086
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B173
import Panini.Derivation.Patronymic
import Panini.Derivation.Feminine
import Panini.Grammar.Paradigm

/-!
# Genitive relations, names of lineages and schools, 4.3.120–133

Kāśikā on 4.3.120–133 including the ghoṣa extension in both 127 and 128
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
Nyāsa on feminine -ikā and Bālamanoramā on the devāsura distinction
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.125.htm
For the patronymic y loss and pupil restriction
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.151.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.130.htm

This comparison assumes the parses of the first members, the dvandvas
and the listed school names. Four patronymics are generated from the
founder's name and the earlier suffix. We use ordinary property only in
the stated examples, including a family (kula) for Chandoga. The pupil
contrast is restricted to Dākṣi. No claim of universal absence follows
from an empty list. Spelling is unaccented. Agreement models the cited
heads at pause in the two direct cases. The gloss ghoṣa is assigned to
the association branch because both have the same affix and gender.
-/

namespace Panini.Derivation.PropertyForms

open Panini.Batch Panini.Grammar
open B085 (Vibhakti Draught FirstMember Corporate Part)
open B160 (Direct Count)

inductive Founder where
  | bida | garga | daksa | upagu
  deriving DecidableEq, Repr

def Founder.name : Founder → String
  | .bida => "bida" | .garga => "garga" | .daksa => "dakṣa" | .upagu => "upagu"

inductive School where
  | katha | kalapa | sakala | chandoga | aukthika | yajnika | bahvrca | atharvanika
  deriving DecidableEq, Repr

def School.slp : School → String
  | .katha => "kaWa" | .kalapa => "kalApa" | .sakala => "SAkala"
  | .chandoga => "Candoga" | .aukthika => "OkTika" | .yajnika => "yAjYika"
  | .bahvrca => "bahvfca" | .atharvanika => "ATarvaRika"

inductive Special where
  | raivatika | svapisi | kaupinjala | hastipada
  deriving DecidableEq, Repr

def Special.slp : Special → String
  | .raivatika => "rEvatika" | .svapisi => "svApiSi"
  | .kaupinjala => "kOpiYjala" | .hastipada => "hAstipada"

inductive Item where
  | upagu | ratha (first : FirstMember) | animal (d : Draught)
  | adhvaryu | council | hala | sira | owls | gods | atri | kutsa
  deriving DecidableEq, Repr

def draughtCode : Draught → String
  | .«aśva» => "aSva" | .«uṣṭra» => "uzwra" | .gardabha => "gardaBa"

def first : FirstMember → String
  | .bare => "" | .parama => "parama" | .uttama => "uttama" | .animal d => draughtCode d

def Item.entry : Item → String × B085.Base
  | .upagu => ("upagu",.upagu)
  | .ratha f => (first f ++ "raTa",.ratha f)
  | .animal d => (draughtCode d,.draught d)
  | .adhvaryu => ("aDvaryu",.adhvaryu)
  | .council => ("parizad",.«pariṣad»)
  | .hala => ("hala",.hala)
  | .sira => ("sIra",.«sīra»)
  | .owls => ("kAkolUka", .dvandva .«kākaUlūka»)
  | .gods => ("devAsura", .dvandva .devaAsura)
  | .atri => ("atriBaradvAja", .dvandva .«atriBharadvāja»)
  | .kutsa => ("kutsakuSika", .dvandva .«kutsaKuśika»)

inductive Source where
  | simple (i : Item)
  | line (f : Founder)
  | school (s : School)
  | listed (s : Special)
  deriving DecidableEq, Repr

structure Input where
  slp : String
  early : Option B085.Base
  deriving DecidableEq, Repr

/-- Only these IAST contrasts occur in the generated inner names. -/
def encode : List Char → List Char
  | 'a' :: 'i' :: cs => 'E' :: encode cs
  | 'a' :: 'u' :: cs => 'O' :: encode cs
  | 'ā' :: cs => 'A' :: encode cs
  | 'ṣ' :: cs => 'z' :: encode cs
  | c :: cs => c :: encode cs
  | [] => []

def prior : B068.Affix → Option B085.Prior
  | .«añ» => some .«añ» | .«yañ» => some .«yañ»
  | .«iñ» => some .«iñ» | .«aṇ» => some .«aṇ» | _ => none

def inner (f : Founder) (a : B068.Affix) : Option Input := do
  let e ← prior a
  let name ← match f with
    | .bida => if a = .«añ» then some (String.mk (B069.strengthen f.name.toList)) else none
    | .garga => (Patronymic.base .garga a).map Patronymic.Base.stem
    | .daksa => (Patronymic.base .daksa a).map Patronymic.Base.stem
    | .upagu => (Patronymic.base .upagu a).map Patronymic.Base.stem
  return ⟨String.mk (encode name.toList), some (.gotra e)⟩

def inputs : Source → List Input
  | .simple i => [⟨i.entry.1, some i.entry.2⟩]
  | .line f => (B068.gotra f.name {}).filterMap (inner f)
  | .school s => [⟨s.slp, some .«caraṇa»⟩]
  | .listed s => [⟨s.slp, none⟩]

inductive Use where
  | property | part (p : Part) | load | marriage | hostility
  | dharma | recitation | corporate (k : Corporate) | pupil | staffStudent
  deriving DecidableEq, Repr

def earlyUse : Use → Option B085.Referent
  | .property => some .property | .part p => some (.part p)
  | .load => some .load | .marriage => some .marriage | .hostility => some .hostility
  | .dharma => some .dharma | .recitation => some .recitation
  | .corporate k => some (.corporate k) | _ => none

def lateUse : Use → Option B086.Referent
  | .property => some .family
  | .corporate .association | .corporate .settlementByGloss => some .assembly
  | .corporate .externalBrand => some .brand
  | .corporate .intrinsicMark => some .sign
  | .dharma => some .dharma | .recitation => some .recitation
  | .pupil => some .pupil | .staffStudent => some .staffStudent
  | _ => none

/-- Vun with dental n and vuñ with palatal ñ have different effects. -/
inductive Suffix where
  | an | anj | yat | thak | vun | vunj | nya | cha
  deriving DecidableEq, Repr

def from85 : B085.Affix → Option Suffix
  | .«aṇ» => some .an | .«añ» => some .anj | .yat => some .yat | .«ṭhak» => some .thak
  | .vun => some .vun | .«vuñ» => some .vunj | _ => none

def from86 : B086.Affix → Option Suffix
  | .an => some .an | .vun => some .vunj | .nya => some .nya | .cha => some .cha
  | _ => none

def earlier (i : Input) (u : Use) : List Suffix :=
  match i.early, earlyUse u with
  | some b, some r => (B085.select .genitive (.belonging b r)).filterMap from85
  | _, _ => []

def later (i : Input) (u : Use) : List Suffix :=
  match lateUse u with
  | none => []
  | some r =>
    if B086.student r && i.slp != "dAkzi" then []
    else (B086.belonging i.slp r).filterMap from86

def choose (i : Input) (u : Use) : List Suffix :=
  let xs := later i u
  if xs.isEmpty then earlier i u else xs

def proposals (c : Vibhakti) (x : Source) (u : Use) : List (Input × Suffix) :=
  if c = .genitive then (inputs x).flatMap fun i => (choose i u).map (i, ·) else []

-- coverage: 4.3.120 | genitive | The property proposal needs a genitive source across both sets of rules.
theorem genitive (c : Vibhakti) (x : Source) (u : Use) (i : Input) (a : Suffix) :
    (i,a) ∈ proposals c x u ↔ c = .genitive ∧ i ∈ inputs x ∧ a ∈ choose i u := by
  by_cases h : c = .genitive <;> simp [proposals,h,List.mem_flatMap,List.mem_map]


/-! ## Sound changes shared by both sets of rules -/

def marker : Suffix → B170.Marker
  | .an => .nit
  | .anj | .vunj | .nya => .nyit
  | .thak => .kit
  | _ => .plain

def core (i : Input) (a : Suffix) : List Char :=
  let before := if a = .an then B086.prepared i.slp .an else i.slp.toList
  let grade := B170.strengthen (.taddhita (marker a) false) before
  let origin := if i.early = some (.gotra .«yañ») then B158.YSource.patronymic else .lexical
  let short := B158.yaEdit origin (.tad .other) (B158.uEdit (.tad .other) grade)
  if short.getLast? = some 'o' ∧ B126.beforeVowel (.p .o) = [.p .a,.p .v] then
    short.dropLast ++ ['a','v']
  else short

/-- The two vu suffixes first give aka. Only the dental-n suffix here
has obligatory feminine formation, with the regular pre-k edit. -/
def ending (i : Input) (a : Suffix) : List Char :=
  match a with
  | .an | .anj => ['a']
  | .yat | .nya => ['y','a']
  | .thak => B173.thaSuffix i.slp "" ['W','a']
  | .cha => B159.expandInitial ['C','a']
  | .vunj => B159.glideAffix true ['v','u']
  | .vun =>
    match B159.glideAffix true ['v','u'] with
    | [v,k,'a'] =>
      B173.preK .variants {left := String.mk (core i a), vowel := v, next := k} ++ [k,'A']
    | other => other

def spell (xs : List Char) : String := String.join (xs.map fun c => match c with
  | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'E' => "ai" | 'O' => "au"
  | 'Y' => "ñ" | 'R' => "ṇ" | 'S' => "ś" | 'z' => "ṣ" | 'f' => "ṛ"
  | 'B' => "bh" | 'D' => "dh" | 'T' => "th" | 'w' => "ṭ" | 'W' => "ṭh"
  | 'C' => "ch" | _ => String.singleton c)

def body (i : Input) (a : Suffix) := spell (core i a ++ (ending i a).dropLast)
def stem (i : Input) (a : Suffix) := spell (core i a ++ ending i a)
def derive (x : Source) (u : Use) : List (Suffix × String) :=
  (proposals .genitive x u).map fun (i,a) => (a,stem i a)

-- coverage: 4.3.120 | property | The simple genitive property of Upagu receives aṇ.
-- coverage: 4.3.123 | property | Adhvaryu and pariṣad form the two non-load añ examples.
-- coverage: 4.3.124 | property | Both plough nouns select ṭhak.
-- coverage: 6.4.146 | property | Guṇa of final u in upagu and adhvaryu feeds av before the vowel.
-- coverage: 6.1.78 | property | Final o at the vowel-initial affix gives av on these two bases.
-- coverage: 7.2.118 | property | Kit ṭhak triggers initial grade even on sīra.
-- coverage: 7.3.50 | property | The two a-final plough nouns take the ika realization.
-- connects: Panini.Batch.B085 | Panini.Batch.B158 | property | Ordinary and exceptional property suffixes share the final u process.
-- connects: Panini.Batch.B170 | Panini.Batch.B173 | property | Strengthening and the ṭhak realization jointly give the two plough forms.
theorem property :
    derive (.simple .upagu) .property = [(.an,"aupagava")] ∧
    derive (.simple .adhvaryu) .property = [(.anj,"ādhvaryava")] ∧
    derive (.simple .council) .property = [(.anj,"pāriṣada")] ∧
    derive (.simple .hala) .property = [(.thak,"hālika")] ∧
    derive (.simple .sira) .property = [(.thak,"sairika")] := by decide

def draughtBody : Draught → String
  | .«aśva» => "āśva" | .«uṣṭra» => "auṣṭra" | .gardabha => "gārdabha"

-- coverage: 4.3.121 | chariot | Both chariot parts receive yat from bare ratha or after parama and uttama.
-- coverage: 4.3.122 | chariot | An animal first member displaces yat with añ.
-- coverage: 4.3.123 | chariot | The same animal alone supplies añ for its load but never the chariot-part analysis here.
-- connects: Panini.Batch.B085 | Panini.Batch.B170 | chariot | Only the animal-first compound strengthens. Its first member coincides with the separately derived load stem.
theorem chariot (d : Draught) (p : Part) :
    derive (.simple (.ratha .bare)) (.part p) = [(.yat,"rathya")] ∧
    derive (.simple (.ratha .parama)) (.part p) = [(.yat,"paramarathya")] ∧
    derive (.simple (.ratha .uttama)) (.part p) = [(.yat,"uttamarathya")] ∧
    derive (.simple (.ratha (.animal d))) (.part p) = [(.anj,draughtBody d ++ "ratha")] ∧
    derive (.simple (.animal d)) .load = [(.anj,draughtBody d)] ∧
    derive (.simple (.animal d)) (.part p) = [] ∧
    derive (.simple (.ratha (.animal d))) .load = [] := by
  cases d <;> cases p <;> decide

-- coverage: 4.3.125 | dvandva | Vun forms feminine -ikā. The devāsura prohibition affects hostility only.
-- coverage: 7.1.1 | dvandva | The vu expansion supplies aka before the feminine edit.
-- coverage: 7.3.44 | dvandva | The vowel before affixal k becomes i with feminine āp.
-- connects: Panini.Batch.B085 | Panini.Batch.B173 | dvandva | The semantic switch on devāsura removes the affixal k site in the hostility reading.
theorem dvandva :
    derive (.simple .owls) .hostility = [(.vun,"kākolūkikā")] ∧
    derive (.simple .atri) .marriage = [(.vun,"atribharadvājikā")] ∧
    derive (.simple .kutsa) .marriage = [(.vun,"kutsakuśikikā")] ∧
    derive (.simple .gods) .hostility = [(.an,"daivāsura")] ∧
    derive (.simple .gods) .marriage = [(.vun,"devāsurikā")] := by decide

/-- The independent B085 implementation includes a spelling on both
branches of devāsura and on all represented chariot inputs. -/
theorem early_agreement (d : Draught) (p : Part) :
    B085.stems .genitive (.belonging (.ratha (.animal d)) (.part p)) =
      some ((derive (.simple (.ratha (.animal d))) (.part p)).map Prod.snd) ∧
    B085.stems .genitive (.belonging (.dvandva .devaAsura) .marriage) =
      some ((derive (.simple .gods) .marriage).map Prod.snd) ∧
    B085.stems .genitive (.belonging (.dvandva .devaAsura) .hostility) =
      some ((derive (.simple .gods) .hostility).map Prod.snd) := by
  cases d <;> cases p <;> decide


/-! ## Earlier suffixes determine which rule survives -/

def Founder.word : Founder → String
  | .bida => "baid" | .garga => "gārg" | .daksa => "dākṣ" | .upagu => "aupagav"

def Founder.expected : Founder → Input
  | .bida => ⟨"bEda",some (.gotra .«añ»)⟩
  | .garga => ⟨"gArgya",some (.gotra .«yañ»)⟩
  | .daksa => ⟨"dAkzi",some (.gotra .«iñ»)⟩
  | .upagu => ⟨"Opagava",some (.gotra .«aṇ»)⟩

-- coverage: 4.1.104 | founder_input | The inner gotra reading of Bida supplies añ, carried to the next derivation.
-- coverage: 4.1.105 | founder_input | The yañ of Garga is retained as history alongside the generated stem gārgya.
-- connects: Panini.Batch.B068 | Panini.Derivation.Patronymic | founder_input | Gotra suffix choice and the inner name renderer feed the genitive property classifier.
theorem founder_input (f : Founder) : inputs (.line f) = [f.expected] := by
  cases f <;> decide

-- coverage: 4.3.126 | lineage | Ordinary belonging has vuñ on the four generated lineage names, including an outer suffix on Aupagava.
-- coverage: 4.3.127 | lineage | All four association readings use aṇ for añ, yañ and iñ inputs, preserving vuñ after aṇ.
-- coverage: 6.4.151 | lineage | Both outer exponents delete the patronymic y in gārgya.
-- connects: Panini.Batch.B068 | Panini.Batch.B085 | lineage | The earlier suffix is computed from the founder before the corporate exception is tested.
-- connects: Panini.Batch.B085 | Panini.Batch.B158 | lineage | Both the ordinary and special suffix choices follow the patronymic y deletion.
theorem lineage (f : Founder) (k : Corporate) :
    derive (.line f) .property = [(.vunj,f.word ++ "aka")] ∧
    derive (.line f) (.corporate k) =
      [if f = .upagu then (.vunj,f.word ++ "aka") else (.an,f.word ++ "a")] := by
  simp only [derive, proposals, founder_input]
  cases f <;> cases k <;> decide

-- coverage: 4.3.128 | sakala | Śākala gives aṇ as well as vuñ in all three readings and the ghoṣa extension, with only vuñ for dharma.
-- connects: Panini.Batch.B085 | Panini.Batch.B086 | sakala | The corporate alternatives include the settlement gloss by the same association rule.
theorem sakala (k : Corporate) :
    derive (.school .sakala) (.corporate k) =
      [(.an,"śākala"),(.vunj,"śākalaka")] ∧
    derive (.school .sakala) .dharma = [(.vunj,"śākalaka")] := by
  cases k <;> decide

def School.result : School → Suffix × String
  | .katha => (.vunj,"kāṭhaka") | .kalapa => (.vunj,"kālāpaka")
  | .sakala => (.vunj,"śākalaka")
  | .chandoga => (.nya,"chāndogya") | .aukthika => (.nya,"aukthikya")
  | .yajnika => (.nya,"yājñikya") | .bahvrca => (.nya,"bāhvṛcya")
  | .atharvanika => (.an,"ātharvaṇa")

-- coverage: 4.3.129 | schools | Four named school terms use ñya for dharma and recitation. The Chandoga family reading instead has aṇ.
-- coverage: 4.3.133 | schools | In both school readings aṇ is coupled to the loss of ika in Ātharvaṇika.
-- connects: Panini.Batch.B085 | Panini.Batch.B086 | schools | The eight teaching names have one common default, with ñya and loss-bearing aṇ taking priority locally.
theorem schools (s : School) (recite : Bool) :
    let u := if recite then Use.recitation else .dharma
    earlier ⟨s.slp,some .«caraṇa»⟩ u = [.vunj] ∧
    derive (.school s) u = [s.result] ∧
    derive (.school .chandoga) .property = [(.an,"chāndoga")] ∧
    B086.prepared "ATarvaRika" .an = "ATarvaR".toList ∧
    B086.prepared "ATarvaRika" .vun = "ATarvaRika".toList := by
  cases s <;> cases recite <;> decide

-- coverage: 4.3.130 | pupils | The two pupil meanings remove Dākṣi's ordinary vuñ. They give the stem of the sign reading by a different semantic route.
-- connects: Panini.Derivation.Patronymic | Panini.Batch.B086 | pupils | The generated iñ stem qualifies for the pupil restriction and returns to aṇ.
theorem pupils (staff : Bool) :
    let u := if staff then Use.staffStudent else .pupil
    derive (.line .daksa) u = [(.an,"dākṣa")] ∧
    derive (.line .daksa) u = derive (.line .daksa) (.corporate .intrinsicMark) ∧
    derive (.line .daksa) .property = [(.vunj,"dākṣaka")] := by
  cases staff <;> decide

-- coverage: 4.3.131 | listed | Cha yields īya on Raivatika and Svāpiśi.
-- coverage: 4.3.132 | listed | Aṇ leaves the original spelling on the other two listed lineage names.
-- coverage: 7.1.2 | listed | The cha affix expands before the edited stem and suffix are joined.
-- connects: Panini.Batch.B086 | Panini.Batch.B159 | listed | The two cha and two aṇ outputs agree with an independent realization after translating the SLP1 result.
theorem listed (s : Special) :
    (derive (.listed s) .property).map Prod.snd =
      (B086.belongedForms s.slp .family).map (fun z => spell z.toList) ∧
    derive (.listed s) .property = [match s with
      | .raivatika => (.cha,"raivatikīya") | .svapisi => (.cha,"svāpiśīya")
      | .kaupinjala => (.an,"kaupiñjala") | .hastipada => (.an,"hāstipada")] := by
  cases s <;> decide


/-! ## Agreement with the referent

Choose masculine saṅgha, aṅka and ghoṣa and neuter lakṣaṇa. The pupil
examples are masculine. Use the masculine nouns dharma and āmnāya for
the two school readings. The four specially listed gotras use masculine
heads. Plain property elsewhere uses the neuter, as do the parts, loads
and the residual aṇ hostility form. Vun itself requires the feminine.
-/

def gender (i : Input) : Use → Paradigm.Gender
  | .corporate .intrinsicMark => .neuter
  | .corporate _ | .pupil | .staffStudent | .dharma | .recitation => .masc
  | .property => if i.early.isNone then .masc else .neuter
  | _ => .neuter

def inflect (i : Input) (u : Use) (a : Suffix) (d : Direct) (n : Count) : List String :=
  if a = .vun then Feminine.inflect (body i a) .tap d n
  else Paradigm.forms (body i a) (gender i u) (Feminine.row d) (Feminine.column n)

def forms (c : Vibhakti) (x : Source) (u : Use) (d : Direct) (n : Count) :=
  (proposals c x u).flatMap fun (i,a) => inflect i u a d n

theorem corporate_plan (f : Founder) (k : Corporate) :
    proposals .genitive (.line f) (.corporate k) =
      [(f.expected, if f = .upagu then .vunj else .an)] := by
  simp only [proposals, founder_input]
  cases f <;> cases k <;> decide

-- connects: Panini.Batch.B085 | Panini.Grammar.Paradigm | corporate_agreement | A common corporate stem permits a masculine head and a neuter mark. Only the accusative singular is identical in matching direct cells.
theorem corporate_agreement (f : Founder) (k : Corporate) (hk : k ≠ .intrinsicMark)
    (d : Direct) (n : Count) :
    forms .genitive (.line f) (.corporate k) d n =
      forms .genitive (.line f) (.corporate .intrinsicMark) d n ↔
      d = .acc ∧ n = .sg := by
  have h : gender f.expected (.corporate k) = .masc := by
    cases k <;> first | rfl | contradiction
  have ha : (if f = .upagu then Suffix.vunj else .an) ≠ .vun := by split <;> decide
  simp only [forms, corporate_plan, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    inflect, if_neg ha, h, show gender f.expected (.corporate .intrinsicMark) = .neuter from rfl,
    Paradigm.gender_agreement_iff]
  cases d <;> cases n <;> decide

-- connects: Panini.Batch.B086 | Panini.Batch.B085 | pupil_association | A pupil restriction and the corporate aṇ rule converge in the masculine Dākṣa paradigm.
theorem pupil_association (staff : Bool) (d : Direct) (n : Count) :
    forms .genitive (.line .daksa) (if staff then .staffStudent else .pupil) d n =
      forms .genitive (.line .daksa) (.corporate .association) d n := by
  have p : proposals .genitive (.line .daksa) (if staff then .staffStudent else .pupil) =
      [(Founder.daksa.expected, .an)] := by cases staff <;> decide
  rw [forms, forms, p, corporate_plan]
  cases staff <;> rfl

structure Parse where
  source : Source
  meaning : Use
  input : Input
  suffix : Suffix
  row : Direct
  count : Count
  deriving DecidableEq, Repr

def slots : List (Direct × Count) :=
  [(.nom,.sg),(.acc,.sg),(.nom,.du),(.acc,.du),(.nom,.pl),(.acc,.pl)]

/-- Candidate pairs allow either a fixed lexical input with competing
meanings or a comparison across several proposed histories. -/
def recover (pool : List (Source × Use)) (c : Vibhakti) (w : String) : List Parse :=
  pool.flatMap fun pair =>
    (proposals c pair.1 pair.2).flatMap fun route =>
      (slots.filter fun z => decide (w ∈ inflect route.1 pair.2 route.2 z.1 z.2)).map
        fun z => ⟨pair.1,pair.2,route.1,route.2,z.1,z.2⟩

theorem recover_iff (pool : List (Source × Use)) (c : Vibhakti) (w : String)
    (x : Source) (u : Use) (i : Input) (a : Suffix) (d : Direct) (n : Count) :
    Parse.mk x u i a d n ∈ recover pool c w ↔
      (x,u) ∈ pool ∧ (i,a) ∈ proposals c x u ∧ w ∈ inflect i u a d n := by
  have hz : ∀ z, z ∈ slots := by rintro ⟨e,k⟩; cases e <;> cases k <;> decide
  simp only [recover, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists,
    decide_eq_true_eq, hz, true_and, Parse.mk.injEq]
  constructor
  · rintro ⟨_,_,hx,_,_,hq,_,_,hw,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨hx,hq,hw⟩
  · rintro ⟨hx,hq,hw⟩
    exact ⟨x,u,hx,i,a,hq,d,n,hw,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem round_trip (pool : List (Source × Use)) (c : Vibhakti) (w : String)
    (x : Source) (u : Use) (d : Direct) (n : Count) :
    (∃ i a, Parse.mk x u i a d n ∈ recover pool c w) ↔
      (x,u) ∈ pool ∧ w ∈ forms c x u d n := by
  simp [recover_iff, forms, List.mem_flatMap, Prod.exists]

theorem school_examples :
    forms .genitive (.school .sakala) (.corporate .association) .nom .sg =
      ["śākalaḥ","śākalakaḥ"] ∧
    forms .genitive (.school .sakala) (.corporate .intrinsicMark) .nom .sg =
      ["śākalam","śākalakam"] ∧
    forms .genitive (.school .atharvanika) .dharma .nom .sg = ["ātharvaṇaḥ"] ∧
    forms .genitive (.school .chandoga) .property .nom .sg = ["chāndogam"] := by
  decide +kernel

-- connects: Panini.Batch.B085 | Panini.Derivation.Feminine | marriage_examples | The semantic prohibition replaces both the vun derivation and its feminine endings in the hostility reading.
theorem marriage_examples :
    forms .genitive (.simple .gods) .marriage .nom .sg = ["devāsurikā"] ∧
    forms .genitive (.simple .gods) .marriage .acc .sg = ["devāsurikām"] ∧
    forms .genitive (.simple .gods) .hostility .nom .sg = ["daivāsuram"] ∧
    forms .genitive (.simple .owls) .hostility .nom .sg = ["kākolūkikā"] := by
  decide +kernel

def daksis : List (Source × Use) :=
  [.property, .pupil, .staffStudent, .corporate .association, .corporate .intrinsicMark].map
    (fun u => (Source.line .daksa, u))

theorem recovered_students :
    recover daksis .genitive "dākṣāḥ" =
      [⟨.line .daksa,.pupil,Founder.daksa.expected,.an,.nom,.pl⟩,
       ⟨.line .daksa,.staffStudent,Founder.daksa.expected,.an,.nom,.pl⟩,
       ⟨.line .daksa,.corporate .association,Founder.daksa.expected,.an,.nom,.pl⟩] ∧
    recover daksis .instrumental "dākṣāḥ" = [] ∧
    recover [(.line .daksa,.pupil)] .genitive "dākṣakāḥ" = [] := by
  decide +kernel

end Panini.Derivation.PropertyForms
