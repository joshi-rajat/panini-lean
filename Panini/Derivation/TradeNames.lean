import Panini.Batch.B018
import Panini.Batch.B019
import Panini.Batch.B064
import Panini.Batch.B089
import Panini.Batch.B090
import Panini.Batch.B118
import Panini.Batch.B131
import Panini.Batch.B158
import Panini.Batch.B170
import Panini.Batch.B173
import Panini.Derivation.Feminine
import Panini.Grammar.Paradigm

/-!
# Agents, membership and conventional designations in 4.4.33–46

The input is an analysed, connected paraphrase with a chosen sense.
The supporting accusative is independent of the eventual inflection
of the derived noun. It can be adverbial. The senses need not denote
occupations. The lexicon is restricted to examples, contrasts and
analyses identified below. No claim about the availability of other
phrases or other taddhita senses is intended. Accent is inspected in
the ākranda alternation at the stem stage only.

Kāśikā with Nyāsa and the accompanying teaching examples
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.33.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.34.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.35.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.36.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.37.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.38.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.39.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.40.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.41.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.42.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.43.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.44.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.45.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.46.htm

For the compound, grade and accent calculations
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.1.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.13.htm
  (the Kāśikā heading there numbers the facing rule 2.1.14)
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.4.74.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.144.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.118.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.165.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
-/

namespace Panini.Derivation.TradeNames

open Batch Grammar
open B090 (Support Referent)

/-- Transliterate the SLP1 letters in this sample only. -/
def iast (xs : List Char) : String :=
  String.join (xs.map fun c => match c with
    | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'f' => "ṛ" | 'E' => "ai" | 'O' => "au"
    | 'S' => "ś" | 'z' => "ṣ" | 'R' => "ṇ" | 'T' => "th" | 'D' => "dh" | 'W' => "ṭh"
    | 'w' => "ṭ" | 'q' => "ḍ" | 'B' => "bh" | c => String.singleton c)

/-! In the two prati expressions the Nyāsa gives distribution and
facing as ways to obtain the required avyayībhāva. We select the
compound branch where optional. The rejected tatpuruṣa input is a
supplied analysis. No claim is made that every string has that parse. -/
inductive Member where
  | kantha | pathin
  deriving DecidableEq, Repr

inductive Parse where
  | distribution | facing (landmark : Bool) | tatpurusa
  deriving DecidableEq, Repr

def Member.slp : Member → String
  | .kantha => "kaRWa" | .pathin => "paTin"

def isAvyaya : Parse → Bool
  | .distribution => B018.propose .prati .distribution == some .ordinary
  | .facing landmark => (B019.oriented .prati .facing landmark).contains (.joined .avyayibhava)
  | .tatpurusa => false

def inner (m : Member) : B118.Compound :=
  { first := B018.Particle.prati.name, last := iast m.slp.toList, kind := .avyayibhava }

/-- The zero-length list of proposals at kaṇṭha means that the member
is unchanged in this limited samāsānta lookup. Pathin receives a and
loses ṭi. The stem thus obtained still awaits the agent suffix. -/
def pratiBase (m : Member) : String :=
  let right := if some B118.Suffix.a ∈ B118.choices (inner m) then
      B158.nEdit (.tad .other) m.slp.toList ++ ['a']
    else m.slp.toList
  (inner m).first ++ String.mk right

-- coverage: 5.4.74 | prati_stems | Pathin in the avyayībhāva takes the compound-final a before the agent suffix.
-- connects: Panini.Batch.B118 | Panini.Batch.B158 | prati_stems | The selected samāsānta triggers loss of in from pathin. The kaṇṭha control remains unchanged.
theorem prati_stems :
    B118.choices (inner .pathin) = [some .a] ∧ B118.choices (inner .kantha) = [] ∧
    iast (pratiBase .pathin).toList = "pratipatha" ∧
    iast (pratiBase .kantha).toList = "pratikaṇṭha" := by decide

inductive Target where
  | paksin | sakuna | mayura | matsya | mina | mrga | harina | sukara
  | animisa | paripantha
  deriving DecidableEq, Repr

def Target.slp : Target → String
  | .paksin => "pakzin" | .sakuna => "Sakuna" | .mayura => "mayUra"
  | .matsya => "matsya" | .mina => "mIna" | .mrga => "mfga"
  | .harina => "hariRa" | .sukara => "sUkara" | .animisa => "animiza"
  | .paripantha => "paripanTa"

inductive Track where
  | matha | dandaMatha | sulkaMatha | padavi | after | nearby | akranda
  deriving DecidableEq, Repr

inductive Unit where
  | pada | bahuc | purva | uttara
  deriving DecidableEq, Repr

def Track.base : Track → B089.Base
  | .dandaMatha => .compound "daṇḍa" "mātha"
  | .sulkaMatha => .compound "śulka" "mātha"
  | .matha => .simple "mātha" | .padavi => .simple "padavī"
  | .after | .nearby => .compound "anu" "pada"
  | .akranda => .simple "ākranda"

def Track.slp : Track → String
  | .dandaMatha => "daRqamATa" | .sulkaMatha => "SulkamATa"
  | .matha => "mATa" | .padavi => "padavI"
  | .after | .nearby => "anupada" | .akranda => "Akranda"

def Unit.base : Unit → B089.Base
  | .pada => .simple "pada" | .bahuc => .bahuc "pada"
  | .purva => .compound "pūrva" "pada" | .uttara => .compound "uttara" "pada"

def Unit.slp : Unit → String
  | .pada => "pada" | .bahuc => "bahupada"
  | .purva => "pUrvapada" | .uttara => "uttarapada"

inductive Assembly where
  | samaja | samavaya | samuha | sannivesa | parisad | sena
  deriving DecidableEq, Repr

def Assembly.slp : Assembly → String
  | .samaja => "samAja" | .samavaya => "samavAya" | .samuha => "samUha"
  | .sannivesa => "sanniveSa" | .parisad => "parizad" | .sena => "senA"

inductive Product where
  | sabda | dardura
  deriving DecidableEq, Repr

inductive Sight where
  | lalata | kukkuti
  deriving DecidableEq, Repr

inductive Task where
  | guard
  | make (p : Product) (w : B089.Work)
  | strike (t : Target)
  | stand (t : Target)
  | run (t : Track)
  | takeUnit (u : Unit)
  | takeArtha | takeLalama
  | take (m : Member) (p : Parse)
  | go (m : Member) (p : Parse)
  | practise (habitual : Bool)
  | join (g : Assembly) (member : Bool)
  | see (s : Sight) (who : Referent)
  deriving DecidableEq, Repr

def Task.slp : Task → String
  | .guard => Assembly.samaja.slp
  | .make .sabda _ => "Sabda" | .make .dardura _ => "dardura"
  | .strike t | .stand t => t.slp
  | .run t => t.slp
  | .takeUnit u => u.slp
  | .takeArtha => "arTa" | .takeLalama => "lalAma"
  | .take m _ | .go m _ => pratiBase m
  | .practise _ => "Darma"
  | .join g _ => g.slp
  | .see .lalata _ => "lalAwa" | .see .kukkuti _ => "kukkuwI"

def Task.key (j : Task) := iast j.slp.toList

inductive Affix where
  | thak | thanj | than | nya
  deriving DecidableEq, Repr

def early (steps : List B089.Step) : List Affix :=
  steps.filterMap fun
    | .keep .thak => some .thak
    | .keep .thanj => some .thanj
    | _ => none

def later (xs : List B090.Affix) : List Affix :=
  xs.filterMap fun
    | .«ṭhak» => some .thak
    | .special .«ṭhan» => some .than
    | .special .«ṇya» => some .nya
    | _ => none

/-- In the two anupada analyses the actual second member is the same.
Only the after reading supplies the sense required for running. -/
def follows (t : Track) : Bool :=
  t == .after && B018.propose .anu .after == some .ordinary

def select (c : Support) (j : Task) : List Affix :=
  let k : B089.Source := if c = .acc then .acc else .other
  let a := fun v => early (B089.action k j.key v)
  let b := fun r => later (B090.affixes j.key c r)
  match j with
  | .guard => a .guard
  | .make _ w => a (.make w)
  | .strike _ => a .strike
  | .stand _ => a .stand
  | .run t => early (B089.running k t.base (follows t))
  | .takeUnit u => early (B089.taking k u.base)
  | .takeArtha | .takeLalama => b (.takes false)
  | .take _ p => b (.takes (isAvyaya p))
  | .go _ p => b (.goes (isAvyaya p))
  | .practise h => b (.practices h)
  | .join _ member => b (.joins member)
  | .see _ who => b (.sees who)

/-- Independent expectations for the selected senses. Contrast the two
readings of śabda, the descriptive epithet animiṣa and a genuine fish
name, or the same group approached with and without membership. -/
def permitted : Task → List Affix
  | .guard | .takeArtha | .takeLalama | .practise true => [.thak]
  | .make .sabda .grammar | .make .dardura .pottery => [.thak]
  | .strike .animisa => []
  | .strike _ | .stand .paripantha => [.thak]
  | .run .akranda => [.thanj, .thak]
  | .run .matha | .run .nearby => []
  | .run _ | .takeUnit .purva | .takeUnit .uttara => [.thak]
  | .take .kantha .distribution | .take .kantha (.facing true) => [.thak]
  | .go .pathin .distribution | .go .pathin (.facing true) => [.than, .thak]
  | .join .parisad true => [.nya]
  | .join .sena true => [.nya, .thak]
  | .join _ true => [.thak]
  | .see .lalata .inattentiveServant | .see .kukkuti .downcastMendicant => [.thak]
  | _ => []

private theorem for_acc (j : Task) : select .acc j = permitted j := by
  cases j with
  | make p w => cases p <;> cases w <;> decide +kernel
  | strike t | stand t => cases t <;> decide +kernel
  | run t => cases t <;> decide +kernel
  | takeUnit u => cases u <;> decide +kernel
  | take m p | go m p =>
    cases m <;> cases p <;> try decide +kernel
    all_goals rename_i x; cases x <;> decide +kernel
  | join g b => cases g <;> cases b <;> decide +kernel
  | practise h => cases h <;> decide
  | see s w => cases s <;> cases w <;> decide +kernel
  | _ => decide

-- coverage: 4.4.34 | selection | Only grammatical analysis of śabda and manufacture of dardura pass the creation test, excluding noise and crossed objects.
-- coverage: 4.4.35 | selection | Bird, fish and game terms in the sampled hunting vocabulary admit ṭhak, excluding the epithet animiṣa.
-- coverage: 4.4.41 | selection | Habitual conduct with dharma licenses ṭhak while performance on one occasion fails.
-- coverage: 4.4.46 | selection | The two objects of seeing must denote their respective designated figures. Literal seeing and the exchanged referents fail.
-- connects: Panini.Batch.B089 | Panini.Batch.B090 | selection | A single source-case test and typed semantic table account for both selection procedures and all alternatives.
theorem selection (c : Support) (j : Task) :
    select c j = if c = .acc then permitted j else [] := by
  cases c with
  | acc => exact for_acc j
  | _ => cases j <;> rfl

def marker : Affix → B170.Marker
  | .thak => .kit | .thanj => .nyit | .than => .plain | .nya => .nit

def front (j : Task) (a : Affix) : List Char :=
  let strong := B170.strengthen (.taddhita (marker a) false) j.slp.toList
  B158.aiEdit (.tad .other) (B158.nEdit (.tad .other) strong)

def ending (j : Task) : Affix → List Char
  | .nya => ['y','a']
  | _ => B173.thaSuffix j.slp "" ['W','a']

def stem (j : Task) (a : Affix) := iast (front j a ++ ending j a)

def derive (c : Support) (j : Task) : List (Affix × String) :=
  (select c j).map fun a => (a, stem j a)

theorem derive_iff (c : Support) (j : Task) (a : Affix) (s : String) :
    (a, s) ∈ derive c j ↔ c = .acc ∧ a ∈ permitted j ∧ stem j a = s := by
  by_cases h : c = .acc <;> simp [derive, selection, h, and_left_comm, and_assoc]

def stems (j : Task) : List String := (derive .acc j).map Prod.snd

theorem no_fallback (j : Task) : stems j = [] ↔ permitted j = [] := by
  simp [stems, derive, selection]

theorem creation (p : Product) (w : B089.Work) :
    stems (.make p w) = match p, w with
      | .sabda, .grammar => ["śābdika"]
      | .dardura, .pottery => ["dārdurika"]
      | _, _ => [] := by
  cases p <;> cases w <;> decide

def targets : List Target :=
  [.paksin, .sakuna, .mayura, .matsya, .mina, .mrga, .harina, .sukara]

-- coverage: 6.4.144 | hunting | Ṭi is lost on pakṣin before ika.
-- connects: Panini.Batch.B089 | Panini.Batch.B158 | hunting | All eight quarry names enter the same bha operations, including n loss for pakṣin and retention of y in matsya.
-- connects: Panini.Batch.B089 | Panini.Batch.B170 | hunting | Initial vocalic ṛ is strengthened to ār in the mṛga example.
theorem hunting :
    targets.map (fun t => iast t.slp.toList) = B089.birds ++ B089.fish ++ B089.game ∧
    targets.flatMap (fun t => stems (.strike t)) =
      ["pākṣika", "śākunika", "māyūrika", "mātsyika", "mainika", "mārgika", "hāriṇika", "saukarika"] ∧
    stems (.strike .animisa) = [] := by decide +kernel

theorem designations (w : Referent) :
    stems (.see .lalata w) = (if w = .inattentiveServant then ["lālāṭika"] else []) ∧
    stems (.see .kukkuti w) = (if w = .downcastMendicant then ["kaukkuṭika"] else []) ∧
    stems (.practise true) = ["dhārmika"] := by cases w <;> decide

-- coverage: 4.4.37 | routes | Two compounds with final mātha, padavī and following anupada take ṭhak. Simple mātha and the proximity sense fail.
-- connects: Panini.Batch.B018 | Panini.Batch.B089 | routes | The interpretation of anu retained in a permissible compound is needed at the derivative stage.
-- connects: Panini.Batch.B019 | Panini.Batch.B089 | routes | Even a licensed proximity compound with the same two members fails the running test.
theorem routes :
    [Track.dandaMatha, .sulkaMatha, .padavi, .after].flatMap (fun t => stems (.run t)) =
      ["dāṇḍamāthika", "śaulkamāthika", "pādavika", "ānupadika"] ∧
    stems (.run .matha) = [] ∧
    B019.Form.joined .avyayibhava ∈ B019.oriented .anu .near true ∧
    Track.after.base = Track.nearby.base ∧
    Task.key (.run .after) = Task.key (.run .nearby) ∧ stems (.run .nearby) = [] := by
  decide +kernel

-- coverage: 4.4.39 | units | Two compounds with second member pada succeed where simple pada and the affixed bahuc analysis fail.
theorem units (u : Unit) :
    stems (.takeUnit u) = match u with
      | .purva => ["paurvapadika"] | .uttara => ["auttarapadika"] | _ => [] := by
  cases u <;> decide

def valid (p : Parse) : Bool :=
  p == .distribution || p == .facing true

-- coverage: 2.1.6 | two_readings | The distribution reading of prati supplies both compounds used by the later rules.
-- coverage: 2.1.14 | two_readings | In the facing reading the noun must function as a landmark for these two avyayībhāvas.
-- coverage: 4.4.40 | two_readings | Taking admits distributive or facing pratikaṇṭha, artha and lalāma. A tatpuruṣa with the same sounds fails.
-- coverage: 4.4.42 | two_readings | Pratipatha with eti has one ungraded ṭhan and one graded ṭhak path. The reversed pairings are rejected.
-- connects: Panini.Batch.B018 | Panini.Batch.B090 | two_readings | Prati distribution supplies the required compound analysis for both verbs.
-- connects: Panini.Batch.B019 | Panini.Batch.B090 | two_readings | The facing proposal from the spatial selector controls the downstream eligibility check.
-- connects: Panini.Batch.B118 | Panini.Batch.B170 | two_readings | The output with compound-final a is the input of the two distinct grading operations.
theorem two_readings (p : Parse) :
    stems (.take .kantha p) = (if valid p then ["prātikaṇṭhika"] else []) ∧
    stems (.take .pathin p) = [] ∧ stems (.go .kantha p) = [] ∧
    derive .acc (.go .pathin p) = (if valid p then
      [(.than, "pratipathika"), (.thak, "prātipathika")] else []) ∧
    stems .takeArtha = ["ārthika"] ∧ stems .takeLalama = ["lālāmika"] := by
  cases p with
  | facing b => cases b <;> decide +kernel
  | _ => decide +kernel

def groupForms : Assembly → List (Affix × String)
  | .samaja => [(.thak, "sāmājika")] | .samavaya => [(.thak, "sāmavāyika")]
  | .samuha => [(.thak, "sāmūhika")] | .sannivesa => [(.thak, "sānniveśika")]
  | .parisad => [(.nya, "pāriṣadya")] | .sena => [(.nya, "sainya"), (.thak, "sainika")]

def as90 : Affix → B090.Affix
  | .thak => .«ṭhak» | .thanj => .special .«ṭhañ»
  | .than => .special .«ṭhan» | .nya => .special .«ṇya»

-- coverage: 4.4.43 | membership | Four ordinary collectives take ṭhak only on joining as a member.
-- coverage: 4.4.44 | membership | Pariṣad displaces ṭhak and gives pāriṣadya.
-- coverage: 4.4.45 | membership | Senā instead permits both sainya and sainika.
-- connects: Panini.Batch.B090 | Panini.Batch.B170 | membership | Both the ṇya and ṭhak branches of the independent IAST model agree with the marked SLP1 calculation.
theorem membership (g : Assembly) (b : Bool) :
    derive .acc (.join g b) = (if b then groupForms g else []) ∧
    (derive .acc (.join g b)).map (fun f => (as90 f.1, f.2)) =
      B090.derive (iast g.slp.toList) .acc (.joins b) := by
  cases g <;> cases b <;> decide +kernel

/-- The form of each of the two ākranda derivatives has four vowels.
The marker is still available when assigning the lexical high vowel. -/
def pitch (j : Task) (a : Affix) : Option B131.Trace :=
  let its : List B131.It := match a with
    | .thak => [.k] | .thanj => [.nya] | _ => []
  B131.marked .taddhita its (B131.nuclei (String.mk (front j a)))
    (B131.nuclei (String.mk (ending j a)))

def first : B131.Trace := [('A', true), ('a', false), ('i', false), ('a', false)]
def last : B131.Trace := [('A', false), ('a', false), ('i', false), ('a', true)]

def cry := Task.run .akranda

-- coverage: 4.4.38 | accent_split | Running to ākranda has distinct ṭhañ and ṭhak analyses, with one visible stem and two lexical contours.
-- coverage: 6.1.165 | accent_split | The k marker assigns the final vowel of ākrandika the high pitch.
-- coverage: 6.1.197 | accent_split | The ñ marker assigns the initial vowel of the same sequence the high pitch.
-- connects: Panini.Batch.B089 | Panini.Batch.B131 | accent_split | The two alternatives feed different accent assignments while the computed vowels are identical.
theorem accent_split :
    derive .acc cry = [(.thanj, "ākrandika"), (.thak, "ākrandika")] ∧
    (select .acc cry).map (pitch cry) = [some first, some last] ∧
    first.map Prod.fst = last.map Prod.fst ∧ first ≠ last := by decide +kernel

def feminineCry (a : Affix) : List String :=
  let s := stem cry a
  let label := match a with
    | .thak => "ṭhak" | .thanj => "ṭhañ" | _ => ""
  if B064.aChoice false .general .ordinary {stem := s, suffixName := label} = .ngip then
    Feminine.inflect (s.dropRight 1) .ngip .nom .sg
  else []

-- coverage: 4.1.15 | feminine_merger | Both ākranda affixes license ṅīp and give the same unaccented feminine nominative singular.
-- connects: Panini.Batch.B064 | Panini.Derivation.Feminine | feminine_merger | Each marker-preserving affix decision determines a feminine suffix and passes through the direct singular ending.
theorem feminine_merger :
    (select .acc cry).flatMap feminineCry = ["ākrandikī", "ākrandikī"] := by decide +kernel

/-! Inverse search over masculine a-stems. The optional pitch is
evidence about the lexical stem, independently of the case form.
Only the competing ṭhañ and ṭhak accents are used. A missing pitch
observation imposes no extra requirement. -/

open B063 (Case Count)

abbrev Analysis := Task × Affix

def words (h : Analysis) (c : Case) (n : Count) : List String :=
  Paradigm.forms ((stem h.1 h.2).dropRight 1) .masc c n

def observed (h : Analysis) (t : Option B131.Trace) : Prop :=
  t = none ∨ pitch h.1 h.2 = t

instance (h : Analysis) (t : Option B131.Trace) : Decidable (observed h t) :=
  inferInstanceAs (Decidable (t = none ∨ pitch h.1 h.2 = t))

def recover (pool : List Task) (src : Support) (c : Case) (n : Count) (w : String)
    (t : Option B131.Trace := none) : List Analysis :=
  pool.flatMap fun j =>
    ((select src j).filter fun a => decide (w ∈ words (j, a) c n ∧ observed (j, a) t)).map (j, ·)

theorem recover_iff (pool : List Task) (src : Support) (c : Case) (n : Count)
    (w : String) (t : Option B131.Trace) (h : Analysis) :
    h ∈ recover pool src c n w t ↔ h.1 ∈ pool ∧ src = .acc ∧ h.2 ∈ permitted h.1 ∧
      w ∈ words h c n ∧ observed h t := by
  rcases h with ⟨j, a⟩
  simp only [recover, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, hj, _, ⟨ha, hw⟩, rfl, rfl⟩
    rw [selection] at ha
    split at ha
    · exact ⟨hj, by assumption, ha, hw⟩
    · contradiction
  · rintro ⟨hj, rfl, ha, hw⟩
    exact ⟨j, hj, a, ⟨by rwa [for_acc], hw⟩, rfl, rfl⟩

/-- Each comparison fixes a pair of distinct derivations. For the
road there is one comparison for each of the two vowel grades. -/
inductive Comparison where
  | assembly | roadside | neck | road (graded : Bool) | cry
  deriving DecidableEq, Repr

def pair : Comparison → Analysis × Analysis
  | .assembly => ((.guard, .thak), (.join .samaja true, .thak))
  | .roadside => ((.strike .paripantha, .thak), (.stand .paripantha, .thak))
  | .neck => ((.take .kantha .distribution, .thak), (.take .kantha (.facing true), .thak))
  | .road graded =>
    let a := if graded then Affix.thak else Affix.than
    ((.go .pathin .distribution, a), (.go .pathin (.facing true), a))
  | .cry => ((cry, .thanj), (cry, .thak))

def shared : Comparison → String
  | .assembly => "sāmājika" | .roadside => "pāripanthika"
  | .neck => "prātikaṇṭhika" | .road true => "prātipathika"
  | .road false => "pratipathika" | .cry => "ākrandika"

-- coverage: 4.4.33 | collision | Guarding samāja and joining it yield the same agent stem with different derivations.
-- coverage: 4.4.36 | collision | The tiṣṭhati and hanti paraphrases of paripantha are indistinguishable in the visible derivative.
-- connects: Panini.Batch.B089 | Panini.Batch.B090 | collision | On samāja the guard result agrees with the separately licensed membership result, down to affix identity.
theorem collision (k : Comparison) :
    let l := (pair k).1
    let r := (pair k).2
    l ≠ r ∧ (l.2, shared k) ∈ derive .acc l.1 ∧ (r.2, shared k) ∈ derive .acc r.1 ∧
    (l.2 = r.2 ↔ k ≠ .cry) ∧
    (observed r (pitch l.1 l.2) ↔ k ≠ .cry) := by
  cases k with
  | road b => cases b <;> decide +kernel
  | _ => decide +kernel

/-- The two histories are available for *every* output cell and every
pause variant of the shared stem. Only the ākranda pair can be
disambiguated by adding the first analysis's lexical pitch data. -/
-- connects: Panini.Batch.B131 | Panini.Grammar.Paradigm | all_cells | Both histories survive inflection. Supplying the marker-sensitive contour isolates the first ākranda path.
theorem all_cells (k : Comparison) (pool : List Task) (c : Case) (n : Count)
    (hl : (pair k).1.1 ∈ pool) (hr : (pair k).2.1 ∈ pool) (w : String)
    (hw : w ∈ Paradigm.forms ((shared k).dropRight 1) .masc c n) :
    let l := (pair k).1
    let r := (pair k).2
    l ∈ recover pool .acc c n w ∧ r ∈ recover pool .acc c n w ∧
    l ∈ recover pool .acc c n w (pitch l.1 l.2) ∧
    (r ∈ recover pool .acc c n w (pitch l.1 l.2) ↔ k ≠ .cry) := by
  obtain ⟨_, h₁, h₂, _, ho⟩ := collision k
  obtain ⟨_, ha, hf⟩ := (derive_iff ..).mp h₁
  obtain ⟨_, hb, hg⟩ := (derive_iff ..).mp h₂
  simp only [recover_iff, hl, hr, ha, hb, words, hf, hg, hw, ho, true_and, eq_self_iff_true]
  simp [observed]

theorem inverse_examples :
    recover [.guard, .join .samaja false, .join .samaja true] .acc .nom .sg "sāmājikaḥ" =
      [(.guard, .thak), (.join .samaja true, .thak)] ∧
    recover [cry] .acc .nom .sg "ākrandikaḥ" = [(cry, .thanj), (cry, .thak)] ∧
    recover [cry] .acc .nom .sg "ākrandikaḥ" (some last) = [(cry, .thak)] ∧
    recover [cry] .gen .nom .sg "ākrandikaḥ" = [] ∧
    recover [.join .sena true] .acc .nom .sg "sainyaḥ" = [(.join .sena true, .nya)] ∧
    recover [.join .sena true] .acc .nom .sg "sainikaḥ" = [(.join .sena true, .thak)] ∧
    recover [.join .parisad true] .acc .nom .sg "pāriṣadikaḥ" = [] := by
  decide +kernel

end Panini.Derivation.TradeNames
