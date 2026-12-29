import Panini.RuleExact
import Panini.Batch.B168

/-!
# The iṭ boundary in chapter 7

Follow Kāśikā, compared by wording with the pinned edition.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
The unit is the prescription at a particular boundary. A prohibition
selects the unchanged affix. A vikalpa admits both the unchanged affix
and the augmented affix. Length operates on an already supplied iṭ.
The latter is represented separately from the following suffix text.
These are steps before further junction, stem strengthening or changes
of voice. Special rules and their general predecessors are queried
separately. A rejection concerns this rule alone.

The analysis supplies well-formed SLP1 segment strings and lexical
identities. In particular root is the marker-free citation of the
dhātu, never the string including a preverb, reduplicant or augment.
Where a homonym matters, gaṇa, markers or meaning distinguish it.
The affix has both its grammatical identity and its actual onset and
tail, stripped of markers, at the rule's application point. An original
identity survives subsequent substitutions when the analysis requires
it. A proposed output must account for every segment of this suffix.
-/
namespace Panini.Certified.AugmentChoices

open Batch
abbrev Text := List Char

inductive Category where
  | ardha | sarva | other
  deriving DecidableEq

inductive Affix where
  | sic | san | kta | ktavatu | ktva | tas | sya | thal | vasu
  | se | dhve | other
  deriving DecidableEq

/-- Lakāra status of the immediate affix itself. A more distant ending
does not e.g. make an intervening san a liṭ affix. -/
inductive Lakara where
  | lit | ling | other
  deriving DecidableEq

inductive Pada where
  | para | atma | other
  deriving DecidableEq

inductive Prior where
  | absent | ordinary | cinvat | other
  deriving DecidableEq

inductive MiddleCause where
  | thisRoot | elsewhere | absent
  deriving DecidableEq

inductive Sense where
  | desire | dwell | worship | confusion | gain | other
  deriving DecidableEq

structure Query where
  root : String
  onset : Char
  out : Text
  tail : Text := []
  affix : Affix := .other
  category : Category := .ardha
  pada : Pada := .other
  lakara : Lakara := .other
  prior : Prior := .absent
  preverb : String := ""
  gana : Nat := 0
  markers : Text := []
  sense : Sense := .other
  anga : Text := []
  tas : List Text := []
  middleCause : MiddleCause := .absent

def body (q : Query) : Text := q.onset :: q.tail

/-- Encode a choice as a list of possible left extensions. This
enumerator never rewrites or truncates the supplied ending. -/
inductive Mode where
  | prohibit | requireIt | optionalIt | requireLong | optionalLong

def extensions : Mode → List (Option Char)
  | .prohibit => [none]
  | .requireIt => [some 'i']
  | .optionalIt => [none, some 'i']
  | .requireLong => [some 'I']
  | .optionalLong => [some 'i', some 'I']

def realize (m : Mode) (q : Query) : List Text :=
  (extensions m).map fun a => a.toList ++ body q

def run (m : Mode) (eligible : Bool) (q : Query) : Bool :=
  eligible && (realize m q).contains q.out

def Bare (q : Query) : Prop := q.out = q.onset :: q.tail
def Short (q : Query) : Prop := q.out = 'i' :: q.onset :: q.tail
def Long (q : Query) : Prop := q.out = 'I' :: q.onset :: q.tail

def Result (m : Mode) (q : Query) : Prop :=
  match m with
  | .prohibit => Bare q
  | .requireIt => Short q
  | .optionalIt => Bare q ∨ Short q
  | .requireLong => Long q
  | .optionalLong => Short q ∨ Long q

theorem realizes (m : Mode) (b : Bool) (q : Query) :
    run m b q = true ↔ b = true ∧ Result m q := by
  cases m <;> simp [run, realize, extensions, body, Result, Bare, Short, Long]

/-- The Śivasūtra segment from v through the final marker l. -/
def Val (c : Char) : Prop := c ∈ "vrlYmNRnJBGQDjbgqdKPCWTcwtkpSzsh".toList

def site (q : Query) : Bool :=
  q.prior == .absent && q.category == .ardha && B168.valSound q.onset

def Site (q : Query) : Prop :=
  q.prior = .absent ∧ q.category = .ardha ∧ Val q.onset

theorem site_iff (q : Query) : site q = true ↔ Site q := by
  simp [site, B168.valSound, Site, Val, and_assoc]

def defaultRun (q : Query) : Bool := run .requireIt (site q) q

def DefaultIt (q : Query) : Prop := Site q ∧ Short q

-- coverage: 7.2.35 | exactDefault | Insert short i before the entire val-initial ārdhadhātuka affix in the general rule.
-- reading: 7.2.35 | exactDefault | Kāśikā lifts the Vedic restriction and previous prohibition. This is the positive prescription before specific overrides. | Affix class and visible onset at the unaugmented boundary | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
theorem exactDefault : RuleExact "7.2.35" defaultRun DefaultIt := by
  refine ⟨?_, ⟨{ root := "lU", onset := 't', tail := ['u','m'], out := "itum".toList }, rfl⟩,
    ⟨{ root := "lU", onset := 'y', tail := ['a'], out := "iya".toList }, rfl⟩⟩
  intro q
  simp only [defaultRun, realizes, site_iff, Result, DefaultIt]


/-- This cause is supplied by the analysis of ātmanepada, including
inheritance across san. The separate proposal about agentive kṛt in
the absence of an actual middle ending is outside this niyama. -/
def snuKramRun (q : Query) : Bool :=
  run (if q.middleCause == .thisRoot then .prohibit else .requireIt)
    (site q && ["snu", "kram"].contains q.root) q

def SnuKram (q : Query) : Prop :=
  Site q ∧ (q.root = "snu" ∨ q.root = "kram") ∧
    ((q.middleCause = .thisRoot ∧ Bare q) ∨
     (q.middleCause ≠ .thisRoot ∧ Short q))

-- coverage: 7.2.36 | exactSnuKram | For snu and kram the general iṭ step is suppressed precisely when that root accounts for the actual middle.
-- reading: 7.2.36 | exactSnuKram | Kāśikā takes nimitta seriously, including the distinction between a middle dependent on this root and one dependent on an outer formation. | Root, analysis of the source of ātmanepada and general augment boundary | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactSnuKram : RuleExact "7.2.36" snuKramRun SnuKram := by
  refine ⟨?_, ⟨{ root := "snu", onset := 's', tail := ['y','a'], out := "sya".toList,
                  middleCause := .thisRoot, pada := .atma }, rfl⟩,
    ⟨{ root := "kram", onset := 't', tail := ['f'], out := "tf".toList }, rfl⟩⟩
  intro q
  cases h : q.middleCause <;> simp [snuKramRun, realizes, Result, SnuKram, site_iff, h, and_assoc]

/-! ## Length and the two vṛ roots

The ṝ is the lexical final. The special markers ṅ and ñ pick out the
two short-vṛ entries. Restrictive rules 39–40 address the same already
present ordinary iṭ as 38. Rules 41–43 decide the logically earlier
question whether to insert it at all.
-/
def vrGroup (q : Query) : Bool :=
  (q.root == "vf" && (q.markers.contains 'N' || q.markers.contains 'Y')) ||
    q.root.toList.getLast? == some 'F'

def VrGroup (q : Query) : Prop :=
  (q.root = "vf" ∧ ('N' ∈ q.markers ∨ 'Y' ∈ q.markers)) ∨
    ∃ stem, q.root.toList = stem ++ ['F']

theorem vrGroup_iff (q : Query) : vrGroup q = true ↔ VrGroup q := by
  simp [vrGroup, VrGroup, List.getLast?_eq_some_iff]

def existing (q : Query) : Bool :=
  q.prior == .ordinary && q.category == .ardha && B168.valSound q.onset

def Existing (q : Query) : Prop :=
  q.prior = .ordinary ∧ q.category = .ardha ∧ Val q.onset

theorem existing_iff (q : Query) : existing q = true ↔ Existing q := by
  simp [existing, Existing, B168.valSound, Val, and_assoc]

def grahLengthRun (q : Query) : Bool :=
  run .requireLong (existing q && q.lakara != .lit && q.root == "grah") q

def GrahLength (q : Query) : Prop :=
  Existing q ∧ q.lakara ≠ .lit ∧ q.root = "grah" ∧ Long q

-- coverage: 7.2.37 | exactGrahLength | Lengthen existing ordinary iṭ after grah outside liṭ.
-- reading: 7.2.37 | exactGrahLength | Kāśikā excludes ciṇvat iṭ, even when the visible segment is identical. | Root, immediate liṭ status and source of existing augment | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactGrahLength : RuleExact "7.2.37" grahLengthRun GrahLength := by
  refine ⟨?_, ⟨{ root := "grah", onset := 't', tail := "um".toList, out := "Itum".toList, prior := .ordinary }, rfl⟩,
    ⟨{ root := "grah", onset := 't', tail := "a".toList, out := "Ita".toList, prior := .cinvat }, rfl⟩⟩
  intro q
  simp [grahLengthRun, realizes, site_iff, Result, existing_iff, GrahLength, and_assoc]

def vrLengthsRun (q : Query) : Bool :=
  run .optionalLong (existing q && q.lakara != .lit && vrGroup q) q

def VrLengths (q : Query) : Prop :=
  Existing q ∧ q.lakara ≠ .lit ∧ VrGroup q ∧ (Short q ∨ Long q)

-- coverage: 7.2.38 | exactVrLengths | Admit both i and ī for ordinary iṭ after vṛṅ, vṛñ and all lexical ṝ finals outside liṭ.
-- reading: 7.2.38 | exactVrLengths | Kāśikā gives the length option before the local prohibitions in 39 and 40. | Citation, markers, immediate lakāra and augment source | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactVrLengths : RuleExact "7.2.38" vrLengthsRun VrLengths := by
  refine ⟨?_, ⟨{ root := "tF", onset := 't', tail := "um".toList, out := "Itum".toList, prior := .ordinary }, rfl⟩,
    ⟨{ root := "vf", onset := 'T', tail := "a".toList, out := "ITa".toList, markers := ['Y'], lakara := .lit, prior := .ordinary }, rfl⟩⟩
  intro q
  simp [vrLengthsRun, realizes, site_iff, Result, existing_iff, VrLengths, vrGroup_iff, and_assoc]

def lingShortRun (q : Query) : Bool :=
  run .requireIt (existing q && q.lakara == .ling && vrGroup q) q

def LingShort (q : Query) : Prop :=
  Existing q ∧ q.lakara = .ling ∧ VrGroup q ∧ Short q

-- coverage: 7.2.39 | exactLingShort | Keep the existing short iṭ of the vṛ and ṝ group in liṅ.
-- reading: 7.2.39 | exactLingShort | Kāśikā continues the length operation and its root class under negation. | Citation with markers, liṅ analysis and augment source | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactLingShort : RuleExact "7.2.39" lingShortRun LingShort := by
  refine ⟨?_, ⟨{ root := "stF", onset := 's', tail := "Izwa".toList, out := "isIzwa".toList, lakara := .ling, prior := .ordinary, pada := .atma }, rfl⟩,
    ⟨{ root := "stF", onset := 's', tail := "Izwa".toList, out := "IsIzwa".toList, lakara := .ling, prior := .ordinary, pada := .atma }, rfl⟩⟩
  intro q
  simp [lingShortRun, realizes, site_iff, Result, existing_iff, LingShort, vrGroup_iff, and_assoc]

def sicShortRun (q : Query) : Bool :=
  run .requireIt (existing q && q.affix == .sic && q.pada == .para && vrGroup q) q

def SicShort (q : Query) : Prop :=
  Existing q ∧ q.affix = .sic ∧ q.pada = .para ∧ VrGroup q ∧ Short q

-- coverage: 7.2.40 | exactSicShort | Keep the existing short iṭ of the vṛ and ṝ group before sic followed by parasmaipada.
-- reading: 7.2.40 | exactSicShort | Kāśikā extends the prohibition of lengthening specifically to the active sic environment. | Citation with markers, affix, following pada and source of augment | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactSicShort : RuleExact "7.2.40" sicShortRun SicShort := by
  refine ⟨?_, ⟨{ root := "tF", onset := 's', out := "is".toList, prior := .ordinary, affix := .sic, pada := .para }, rfl⟩,
    ⟨{ root := "tF", onset := 's', out := "Is".toList, prior := .ordinary, affix := .sic, pada := .para }, rfl⟩⟩
  intro q
  simp [sicShortRun, realizes, site_iff, Result, existing_iff, SicShort, vrGroup_iff, and_assoc]

def sanVrRun (q : Query) : Bool :=
  run .optionalIt (site q && q.affix == .san && vrGroup q) q

def SanVr (q : Query) : Prop :=
  Site q ∧ q.affix = .san ∧ VrGroup q ∧ (Bare q ∨ Short q)

-- coverage: 7.2.41 | exactSanVr | Offer both bare and iṭ-augmented san for vṛṅ, vṛñ or lexical ṝ.
-- reading: 7.2.41 | exactSanVr | Kāśikā restores the iṭ option despite 7.2.12. A later length decision can yield the third realization. | Original citation before any lengthening, markers and unaugmented san site | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactSanVr : RuleExact "7.2.41" sanVrRun SanVr := by
  refine ⟨?_, ⟨{ root := "tF", onset := 's', tail := "a".toList, out := "isa".toList, affix := .san }, rfl⟩,
    ⟨{ root := "kf", onset := 's', tail := "a".toList, out := "isa".toList, affix := .san }, rfl⟩⟩
  intro q
  simp [sanVrRun, realizes, site_iff, Result, SanVr, vrGroup_iff, and_assoc]


def midSite (q : Query) : Bool :=
  site q && q.pada == .atma && (q.lakara == .ling || q.affix == .sic)

def MidSite (q : Query) : Prop :=
  Site q ∧ q.pada = .atma ∧ (q.lakara = .ling ∨ q.affix = .sic)

theorem midSite_iff (q : Query) : midSite q = true ↔ MidSite q := by
  simp [midSite, MidSite, site_iff, and_assoc]

def vrMiddleRun (q : Query) : Bool :=
  run .optionalIt (midSite q && vrGroup q) q

def VrMiddle (q : Query) : Prop :=
  MidSite q ∧ VrGroup q ∧ (Bare q ∨ Short q)

-- coverage: 7.2.42 | exactVrMiddle | Insert iṭ optionally for the vṛ and ṝ group in middle ārdhadhātuka liṅ and sic.
-- reading: 7.2.42 | exactVrMiddle | Kāśikā carries forward the insertion option of san, with both environments limited by ātmanepada. | Citation, markers, immediate suffix and following pada | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactVrMiddle : RuleExact "7.2.42" vrMiddleRun VrMiddle := by
  refine ⟨?_, ⟨{ root := "tF", onset := 's', out := "is".toList, affix := .sic, pada := .atma }, rfl⟩,
    ⟨{ root := "tF", onset := 's', out := "s".toList, affix := .sic, pada := .para }, rfl⟩⟩
  intro q
  simp [vrMiddleRun, realizes, site_iff, Result, VrMiddle, midSite_iff, vrGroup_iff, and_assoc]

/-- On the supplied segment inventory, hal is the complement of ac. -/
def cluster : Text → Bool
  | x :: y :: _ => !B168.ac x && !B168.ac y
  | _ => false

def Cluster (t : Text) : Prop :=
  ∃ x y rest, t = x :: y :: rest ∧ x ∉ "aAiIuUfFxXeEoO".toList ∧ y ∉ "aAiIuUfFxXeEoO".toList

theorem cluster_iff (t : Text) : cluster t = true ↔ Cluster t := by
  match t with
  | [] | [_] | _ :: _ :: _ => simp [cluster, Cluster, B168.ac, and_assoc]

def clusterRRun (q : Query) : Bool :=
  run .optionalIt (midSite q && cluster q.root.toList && q.root.toList.getLast? == some 'f') q

def ClusterR (q : Query) : Prop :=
  MidSite q ∧ Cluster q.root.toList ∧ (∃ a, q.root.toList = a ++ ['f']) ∧ (Bare q ∨ Short q)

-- coverage: 7.2.43 | exactClusterR | Extend the middle liṅ and sic option to original cluster-initial roots ending in short ṛ.
-- reading: 7.2.43 | exactClusterR | Kāśikā tests the upadeśa. A conjunction produced by suṭ at a preverb boundary cannot supply the cluster. | Unprefixed lexical sounds, immediate suffix classification and pada | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactClusterR : RuleExact "7.2.43" clusterRRun ClusterR := by
  refine ⟨?_, ⟨{ root := "smf", onset := 's', out := "s".toList, affix := .sic, pada := .atma }, rfl⟩,
    ⟨{ root := "kf", onset := 's', out := "is".toList, affix := .sic, pada := .atma, preverb := "sam" }, rfl⟩⟩
  intro q
  simp [clusterRRun, realizes, site_iff, Result, ClusterR, midSite_iff, cluster_iff, List.getLast?_eq_some_iff, and_assoc]

def svaratiRun (q : Query) : Bool :=
  run .optionalIt (site q &&
    (q.root == "svf" || (q.root == "sU" && [2,4].contains q.gana) ||
     (q.root == "DU" && q.markers.contains 'Y' && [5,9].contains q.gana) || q.markers.contains 'U')) q

def Svarati (q : Query) : Prop :=
  Site q ∧ (q.root = "svf" ∨ (q.root = "sU" ∧ (q.gana = 2 ∨ q.gana = 4)) ∨
    (q.root = "DU" ∧ 'Y' ∈ q.markers ∧ (q.gana = 5 ∨ q.gana = 9)) ∨ 'U' ∈ q.markers) ∧ (Bare q ∨ Short q)

/-
Nyāsa identifies the two eligible dhūñ entries as svādi and kryādi.
The causative class-ten formation is excluded.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.44.htm
The gaṇa series in 45, 59 and 75 can also be checked at
https://sanskritdocuments.org/doc_z_misc_major_works/dhatupatha.html
-/
-- coverage: 7.2.44 | exactSvarati | Give both iṭ outcomes for svarati, sūti, sūyati, dhūñ and every ūdit root.
-- reading: 7.2.44 | exactSvarati | Kāśikā drops the liṅ and sic restriction. Vikaraṇa and markers exclude the other sū and dhū. This is the general option before specific rules such as 70. | Lexical citation, gaṇa, it markers and val-initial ārdhadhātuka boundary | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactSvarati : RuleExact "7.2.44" svaratiRun Svarati := by
  refine ⟨?_, ⟨{ root := "sU", onset := 't', tail := "f".toList, out := "itf".toList, gana := 2 }, rfl⟩,
    ⟨{ root := "sU", onset := 't', tail := "f".toList, out := "tf".toList, gana := 6 }, rfl⟩⟩
  intro q
  simp [svaratiRun, realizes, site_iff, Result, Svarati, or_assoc, and_assoc]


def radhadiRun (q : Query) : Bool :=
  run .optionalIt (site q && q.gana == 4 &&
    ["raD","naS","tfp","dfp","druh","muh","snuh","snih"].contains q.root) q

def Radhadi (q : Query) : Prop :=
  Site q ∧ q.gana = 4 ∧
    (q.root = "raD" ∨ q.root = "naS" ∨ q.root = "tfp" ∨ q.root = "dfp" ∨
     q.root = "druh" ∨ q.root = "muh" ∨ q.root = "snuh" ∨ q.root = "snih") ∧ (Bare q ∨ Short q)

-- coverage: 7.2.45 | exactRadhadi | Offer both iṭ outcomes to exactly the eight divādi entries from radh through snih.
-- reading: 7.2.45 | exactRadhadi | Kāśikā gives eight items. Follow the reported reading retaining this later option even in competition with the krādi restriction at liṭ. | Lexical root and gaṇa, val-initial ārdhadhātuka site | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.45.htm
theorem exactRadhadi : RuleExact "7.2.45" radhadiRun Radhadi := by
  refine ⟨?_, ⟨{ root := "tfp", onset := 't', tail := "f".toList, out := "itf".toList, gana := 4 }, rfl⟩,
    ⟨{ root := "tfp", onset := 't', tail := "f".toList, out := "itf".toList, gana := 6 }, rfl⟩⟩
  intro q
  simp [radhadiRun, realizes, site_iff, Result, Radhadi, and_assoc]

/-- Both niṣṭhā affixes have an initial t after marker removal. -/
def nistha (q : Query) : Bool := [Affix.kta, .ktavatu].contains q.affix

def Nistha (q : Query) : Prop := q.affix = .kta ∨ q.affix = .ktavatu

theorem nistha_iff (q : Query) : nistha q = true ↔ Nistha q := by
  simp [nistha, Nistha]

def nirKusRun (q : Query) : Bool :=
  run .optionalIt (site q && q.preverb == "nir" && q.root == "kuz") q

def NirKus (q : Query) : Prop :=
  Site q ∧ q.preverb = "nir" ∧ q.root = "kuz" ∧ (Bare q ∨ Short q)

-- coverage: 7.2.46 | exactNirKus | Permit bare and augmented val-initial ārdhadhātuka after nir-kuṣ.
-- reading: 7.2.46 | exactNirKus | Kāśikā takes nir as the preverb in the analysis before the surface change in niṣkoṣita. The niṣṭhā exception follows separately. | Immediate preverb, root and general iṭ site | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactNirKus : RuleExact "7.2.46" nirKusRun NirKus := by
  refine ⟨?_, ⟨{ root := "kuz", onset := 't', tail := "um".toList, out := "tum".toList, preverb := "nir" }, rfl⟩,
    ⟨{ root := "kuz", onset := 't', tail := "um".toList, out := "tum".toList }, rfl⟩⟩
  intro q
  simp [nirKusRun, realizes, site_iff, Result, NirKus, and_assoc]

def nirKusNisthaRun (q : Query) : Bool :=
  run .requireIt (site q && q.preverb == "nir" && q.root == "kuz" && nistha q) q

def NirKusNistha (q : Query) : Prop :=
  Site q ∧ q.preverb = "nir" ∧ q.root = "kuz" ∧ Nistha q ∧ Short q

-- coverage: 7.2.47 | exactNirKusNistha | Require iṭ for both niṣṭhā affixes after nir-kuṣ.
-- reading: 7.2.47 | exactNirKusNistha | Kāśikā takes the repeated iṭ as obligatory, displacing the prohibition of 7.2.15 and the option of 46 here. | Immediate preverb, lexical root and affix analysis at the unaugmented site | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactNirKusNistha : RuleExact "7.2.47" nirKusNisthaRun NirKusNistha := by
  refine ⟨?_, ⟨{ root := "kuz", onset := 't', tail := "a".toList, out := "ita".toList, preverb := "nir", affix := .kta }, rfl⟩,
    ⟨{ root := "kuz", onset := 't', tail := "avat".toList, out := "tavat".toList, preverb := "nir", affix := .ktavatu }, rfl⟩⟩
  intro q
  simp [nirKusNisthaRun, realizes, site_iff, Result, NirKusNistha, nistha_iff, and_assoc]

def dentalRun (q : Query) : Bool :=
  run .optionalIt (site q && q.onset == 't' &&
    ((q.root == "iz" && q.sense == .desire) || ["sah","luB","ruz","riz"].contains q.root)) q

def Dental (q : Query) : Prop :=
  Site q ∧ q.onset = 't' ∧
    ((q.root = "iz" ∧ q.sense = .desire) ∨ q.root = "sah" ∨ q.root = "luB" ∨
     q.root = "ruz" ∨ q.root = "riz") ∧ (Bare q ∨ Short q)

-- coverage: 7.2.48 | exactDental | Offer the iṭ option before t-initial ārdhadhātuka for iṣ in desire and for sah, lubh, ruṣ and riṣ.
-- reading: 7.2.48 | exactDental | Kāśikā excludes the other iṣ roots and does not carry forward the restriction to niṣṭhā. Special senses can override this local option. | Lexical root, meaning, visible initial and suffix class | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.48.htm
theorem exactDental : RuleExact "7.2.48" dentalRun Dental := by
  refine ⟨?_, ⟨{ root := "iz", onset := 't', tail := "f".toList, out := "tf".toList, sense := .desire }, rfl⟩,
    ⟨{ root := "iz", onset := 't', tail := "f".toList, out := "tf".toList }, rfl⟩⟩
  intro q
  simp [dentalRun, realizes, site_iff, Result, Dental, and_assoc]

/-- In the named list, jYapi denotes the ṇic formation jñapi
identified by Nyāsa, and san includes both roots. For the separate
productive condition, test the actual final pair of the citation.
The alternate recension adding tan, pat and daridrā is not used. -/
def specialSan (q : Query) : Bool :=
  ['i','v'].isSuffixOf q.root.toList ||
    ["fD","Brasj","damB","Sri","svf","yu","UrRu","jYapi","san"].contains q.root ||
    (q.root == "Bf" && q.gana == 1)

def SpecialSan (q : Query) : Prop :=
  (∃ a, a ++ ['i','v'] = q.root.toList) ∨ q.root = "fD" ∨ q.root = "Brasj" ∨
    q.root = "damB" ∨ q.root = "Sri" ∨ q.root = "svf" ∨ q.root = "yu" ∨
    q.root = "UrRu" ∨ q.root = "jYapi" ∨ q.root = "san" ∨ (q.root = "Bf" ∧ q.gana = 1)

theorem specialSan_iff (q : Query) : specialSan q = true ↔ SpecialSan q := by
  simp [specialSan, SpecialSan, List.IsSuffix, or_assoc]

def sanOptionRun (q : Query) : Bool :=
  run .optionalIt (site q && q.affix == .san && specialSan q) q

def SanOption (q : Query) : Prop :=
  Site q ∧ q.affix = .san ∧ SpecialSan q ∧ (Bare q ∨ Short q)

-- coverage: 7.2.49 | exactSanOption | Offer iṭ with san for every iv-final root and the ten named entries from ṛdh through san.
-- reading: 7.2.49 | exactSanOption | Kāśikā uses the short recension, with bhara identifying bhvādi bhṛ. Nyāsa supplies the lexical distinctions. | Marker-free citation including the derived lexeme jñapi, gaṇa and immediate san site | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.49.htm
theorem exactSanOption : RuleExact "7.2.49" sanOptionRun SanOption := by
  refine ⟨?_, ⟨{ root := "div", onset := 's', tail := "a".toList, out := "sa".toList, affix := .san }, rfl⟩,
    ⟨{ root := "Bf", onset := 's', tail := "a".toList, out := "isa".toList, affix := .san, gana := 3 }, rfl⟩⟩
  intro q
  simp [sanOptionRun, realizes, site_iff, Result, SanOption, specialSan_iff, and_assoc]


/-! ## The ktvā and niṣṭhā window -/

def kSite (q : Query) : Bool := site q && (q.affix == .ktva || nistha q)

def KSite (q : Query) : Prop := Site q ∧ (q.affix = .ktva ∨ Nistha q)

theorem kSite_iff (q : Query) : kSite q = true ↔ KSite q := by
  simp [kSite, KSite, site_iff, nistha_iff]

def klisRun (q : Query) : Bool :=
  run .optionalIt (kSite q && q.root == "kliS") q

def Klis (q : Query) : Prop :=
  KSite q ∧ q.root = "kliS" ∧ (Bare q ∨ Short q)

-- coverage: 7.2.50 | exactKlis | Both kliś roots allow bare and augmented ktvā, kta and ktavatu.
-- reading: 7.2.50 | exactKlis | Kāśikā includes both senses despite their different default augments and the general niṣṭhā prohibition. | Lexical root and unaugmented affix identity with segments | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactKlis : RuleExact "7.2.50" klisRun Klis := by
  refine ⟨?_, ⟨{ root := "kliS", onset := 't', tail := "a".toList, out := "ta".toList, affix := .kta }, rfl⟩,
    ⟨{ root := "kliS", onset := 't', tail := "um".toList, out := "tum".toList }, rfl⟩⟩
  intro q
  simp [klisRun, realizes, site_iff, Result, Klis, kSite_iff, and_assoc]

def pungRun (q : Query) : Bool :=
  run .optionalIt (kSite q && q.root == "pU" && q.markers.contains 'N') q

def Pung (q : Query) : Prop :=
  KSite q ∧ q.root = "pU" ∧ 'N' ∈ q.markers ∧ (Bare q ∨ Short q)

-- coverage: 7.2.51 | exactPung | Admit both forms of ktvā and both niṣṭhā suffixes specifically after pūṅ.
-- reading: 7.2.51 | exactPung | Kāśikā restores the option against the kit prohibition of 7.2.11. | Root with its markers and unaugmented affix analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactPung : RuleExact "7.2.51" pungRun Pung := by
  refine ⟨?_, ⟨{ root := "pU", onset := 't', tail := "vA".toList, out := "itvA".toList, affix := .ktva, markers := ['N'] }, rfl⟩,
    ⟨{ root := "pU", onset := 't', tail := "vA".toList, out := "itvA".toList, affix := .ktva, markers := ['Y'] }, rfl⟩⟩
  intro q
  simp [pungRun, realizes, site_iff, Result, Pung, kSite_iff, and_assoc]

def vasKsudhRun (q : Query) : Bool :=
  run .requireIt (kSite q && ((q.root == "vas" && q.sense == .dwell) || q.root == "kzuD")) q

def VasKsudh (q : Query) : Prop :=
  KSite q ∧ ((q.root = "vas" ∧ q.sense = .dwell) ∨ q.root = "kzuD") ∧ Short q

-- coverage: 7.2.52 | exactVasKsudh | Require iṭ for ktvā and niṣṭhā after vas meaning dwell and after kṣudh.
-- reading: 7.2.52 | exactVasKsudh | Kāśikā takes vasati to identify one lexical entry and the repeated iṭ to end optionality. The other vas has its own source of iṭ. | Root identity, sense and affix analysis | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.52.htm
theorem exactVasKsudh : RuleExact "7.2.52" vasKsudhRun VasKsudh := by
  refine ⟨?_, ⟨{ root := "vas", onset := 't', tail := "a".toList, out := "ita".toList, affix := .kta, sense := .dwell }, rfl⟩,
    ⟨{ root := "kzuD", onset := 't', tail := "vA".toList, out := "tvA".toList, affix := .ktva }, rfl⟩⟩
  intro q
  simp [vasKsudhRun, realizes, site_iff, Result, VasKsudh, kSite_iff, and_assoc]

def ancWorshipRun (q : Query) : Bool :=
  run .requireIt (kSite q && q.root == "aYc" && q.sense == .worship) q

def AncWorship (q : Query) : Prop :=
  KSite q ∧ q.root = "aYc" ∧ q.sense = .worship ∧ Short q

-- coverage: 7.2.53 | exactAncWorship | Require iṭ for ktvā and niṣṭhā after añc in the sense of honoring.
-- reading: 7.2.53 | exactAncWorship | Kāśikā makes the augment obligatory despite the ktvā option and niṣṭhā prohibition otherwise applicable. | Citation, sense of pūjā and unaugmented affix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.53.htm
theorem exactAncWorship : RuleExact "7.2.53" ancWorshipRun AncWorship := by
  refine ⟨?_, ⟨{ root := "aYc", onset := 't', tail := "a".toList, out := "ita".toList, affix := .kta, sense := .worship }, rfl⟩,
    ⟨{ root := "aYc", onset := 't', tail := "a".toList, out := "ita".toList, affix := .kta }, rfl⟩⟩
  intro q
  simp [ancWorshipRun, realizes, site_iff, Result, AncWorship, kSite_iff, and_assoc]

def lubhConfusionRun (q : Query) : Bool :=
  run .requireIt (kSite q && q.root == "luB" && q.sense == .confusion) q

def LubhConfusion (q : Query) : Prop :=
  KSite q ∧ q.root = "luB" ∧ q.sense = .confusion ∧ Short q

-- coverage: 7.2.54 | exactLubhConfusion | Require iṭ after lubh in the sense of throwing into disorder with ktvā and niṣṭhā.
-- reading: 7.2.54 | exactLubhConfusion | Kāśikā glosses vimohana as ākulīkaraṇa and leaves greed to its usual rules. Differences of stem grade are outside iṭ insertion. | Lexical root, sense and unaugmented affix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.54.htm
theorem exactLubhConfusion : RuleExact "7.2.54" lubhConfusionRun LubhConfusion := by
  refine ⟨?_, ⟨{ root := "luB", onset := 't', tail := "a".toList, out := "ita".toList, affix := .kta, sense := .confusion }, rfl⟩,
    ⟨{ root := "luB", onset := 't', tail := "vA".toList, out := "tvA".toList, affix := .ktva, sense := .confusion }, rfl⟩⟩
  intro q
  simp [lubhConfusionRun, realizes, site_iff, Result, LubhConfusion, kSite_iff, and_assoc]

def jrVrascRun (q : Query) : Bool :=
  run .requireIt (site q && q.affix == .ktva && ((q.root == "jF" && q.gana == 9) || q.root == "vraSc")) q

def JrVrasc (q : Query) : Prop :=
  Site q ∧ q.affix = .ktva ∧ ((q.root = "jF" ∧ q.gana = 9) ∨ q.root = "vraSc") ∧ Short q

-- coverage: 7.2.55 | exactJrVrasc | Require insertion with ktvā alone for kryādi jṝ and vraśc.
-- reading: 7.2.55 | exactJrVrasc | Kāśikā drops niṣṭhā. Nyāsa distinguishes the divādi jṝ and treats the long realization of the inserted iṭ separately under 38. | Citation and gaṇa of the root, unaugmented affix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.55.htm
theorem exactJrVrasc : RuleExact "7.2.55" jrVrascRun JrVrasc := by
  refine ⟨?_, ⟨{ root := "jF", onset := 't', tail := "vA".toList, out := "itvA".toList, gana := 9, affix := .ktva }, rfl⟩,
    ⟨{ root := "jF", onset := 't', tail := "vA".toList, out := "itvA".toList, gana := 4, affix := .ktva }, rfl⟩⟩
  intro q
  simp [jrVrascRun, realizes, site_iff, Result, JrVrasc, and_assoc]

def uditRun (q : Query) : Bool :=
  run .optionalIt (site q && q.affix == .ktva && q.markers.contains 'u') q

def Udit (q : Query) : Prop :=
  Site q ∧ q.affix = .ktva ∧ 'u' ∈ q.markers ∧ (Bare q ∨ Short q)

-- coverage: 7.2.56 | exactUdit | Permit bare and augmented ktvā after a root marked with short u.
-- reading: 7.2.56 | exactUdit | Kāśikā takes u as an it marker and carries only ktvā forward from 55. | Root markers independent of the citation vowels and unaugmented suffix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.56.htm
theorem exactUdit : RuleExact "7.2.56" uditRun Udit := by
  refine ⟨?_, ⟨{ root := "Sam", onset := 't', tail := "vA".toList, out := "tvA".toList, affix := .ktva, markers := ['u'] }, rfl⟩,
    ⟨{ root := "gAh", onset := 't', tail := "vA".toList, out := "tvA".toList, affix := .ktva, markers := ['U'] }, rfl⟩⟩
  intro q
  simp [uditRun, realizes, site_iff, Result, Udit, and_assoc]


/-! ## Initial dental s

For 58–60 use the same-word analysis of parasmaipadeṣu in Kāśikā,
amplified by Nyāsa. An actual ātmanepada ending sharing the word
prevents application. A kṛt formation and loss of an active ending
both count as absence of this impediment. The alternative opinion
about the abstract verbal domain is excluded. For these rules root
denotes the immediate lexical item, including substitute gam. Keep
the sic exclusion in the s-initial series, as Nyāsa states at 58.
-/

def sSite (q : Query) : Bool := site q && q.onset == 's' && q.affix != .sic

def SSite (q : Query) : Prop := Site q ∧ q.onset = 's' ∧ q.affix ≠ .sic

theorem sSite_iff (q : Query) : sSite q = true ↔ SSite q := by
  simp [sSite, SSite, site_iff, and_assoc]

def fiveSRun (q : Query) : Bool :=
  run .optionalIt (sSite q && ["kft","cft","Cfd","tfd","nft"].contains q.root) q

def FiveS (q : Query) : Prop :=
  SSite q ∧
    (q.root = "kft" ∨ q.root = "cft" ∨ q.root = "Cfd" ∨ q.root = "tfd" ∨ q.root = "nft") ∧ (Bare q ∨ Short q)

-- coverage: 7.2.57 | exactFiveS | Admit both iṭ choices before every s-initial ārdhadhātuka except sic after kṛt, cṛt, chṛd, tṛd and nṛt.
-- reading: 7.2.57 | exactFiveS | Kāśikā takes the initial literally, with both kṛt homonyms included as in Nyāsa. | Root, affix class, identity and initial | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.57.htm
theorem exactFiveS : RuleExact "7.2.57" fiveSRun FiveS := by
  refine ⟨?_, ⟨{ root := "nft", onset := 's', tail := "ya".toList, out := "isya".toList, affix := .sya }, rfl⟩,
    ⟨{ root := "nft", onset := 's', out := "is".toList, affix := .sic }, rfl⟩⟩
  intro q
  simp [fiveSRun, realizes, site_iff, Result, FiveS, sSite_iff, and_assoc]

def gamSRun (q : Query) : Bool :=
  run .requireIt (sSite q && q.pada != .atma && q.root == "gam") q

def GamS (q : Query) : Prop :=
  SSite q ∧ q.pada ≠ .atma ∧ q.root = "gam" ∧ Short q

-- coverage: 7.2.58 | exactGamS | Require iṭ after gam in the s-initial non-sic series outside same-word middle use.
-- reading: 7.2.58 | exactGamS | Kāśikā and Nyāsa include substitute gam, kṛt and loss of the active ending on the same-word reading. | Immediate root, unaugmented affix and presence or absence of a middle ending within the word | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.58.htm
theorem exactGamS : RuleExact "7.2.58" gamSRun GamS := by
  refine ⟨?_, ⟨{ root := "gam", onset := 's', tail := "ya".toList, out := "isya".toList, affix := .sya, pada := .para }, rfl⟩,
    ⟨{ root := "gam", onset := 's', tail := "ya".toList, out := "isya".toList, affix := .sya, pada := .atma, preverb := "sam" }, rfl⟩⟩
  intro q
  simp [gamSRun, realizes, site_iff, Result, GamS, sSite_iff, and_assoc]

def fourSRun (q : Query) : Bool :=
  run .prohibit (sSite q && q.pada != .atma && q.gana == 1 &&
    ["vft","vfD","SfD","syand"].contains q.root) q

def FourS (q : Query) : Prop :=
  SSite q ∧ q.pada ≠ .atma ∧ q.gana = 1 ∧
    (q.root = "vft" ∨ q.root = "vfD" ∨ q.root = "SfD" ∨ q.root = "syand") ∧ Bare q

-- coverage: 7.2.59 | exactFourS | Keep the bare affix for four bhvādi vṛdādi roots in the s series outside same-word middle use.
-- reading: 7.2.59 | exactFourS | Kāśikā and Nyāsa apply the environment of 58 with the opposite result, overriding even the ūdit option of syand. | Root and gaṇa, affix analysis and same-word pada | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.59.htm
theorem exactFourS : RuleExact "7.2.59" fourSRun FourS := by
  refine ⟨?_, ⟨{ root := "syand", onset := 's', tail := "ya".toList, out := "sya".toList, gana := 1, markers := ['U'], affix := .sya, pada := .para }, rfl⟩,
    ⟨{ root := "vft", onset := 's', tail := "a".toList, out := "isa".toList, gana := 1, affix := .san, pada := .para }, rfl⟩⟩
  intro q
  simp [fourSRun, realizes, site_iff, Result, FourS, sSite_iff, and_assoc]

def klpRun (q : Query) : Bool :=
  run .prohibit ((sSite q || (site q && q.affix == .tas)) && q.pada != .atma && q.root == "kxp") q

def Klp (q : Query) : Prop :=
  (SSite q ∨ (Site q ∧ q.affix = .tas)) ∧ q.pada ≠ .atma ∧ q.root = "kxp" ∧ Bare q

-- coverage: 7.2.60 | exactKlp | Block iṭ for kḷp both in the inherited s series and before tās outside same-word middle use.
-- reading: 7.2.60 | exactKlp | Kāśikā takes ca to retain the s environment and extends the same-word contrast to kḷp. The added tās does not extend to the four previous roots. | Conventional lexical key kxp for kṛpū in sāmarthya, affix analysis and same-word pada | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.60.htm
theorem exactKlp : RuleExact "7.2.60" klpRun Klp := by
  refine ⟨?_, ⟨{ root := "kxp", onset := 't', tail := "As".toList, out := "tAs".toList, affix := .tas, pada := .para }, rfl⟩,
    ⟨{ root := "kxp", onset := 't', tail := "As".toList, out := "tAs".toList, affix := .tas, pada := .atma }, rfl⟩⟩
  intro q
  simp [klpRun, realizes, site_iff, Result, Klp, sSite_iff, and_assoc]


/-! ## Perfect thal

The comparison input tas is the complete list of suffix realizations
available at the parallel tās boundary after deciding iṭ but before
further changes of the suffix. Absence of any such derivation cannot
witness nityam aniṭ, nor can a single bare form among alternatives.
The first two rules below are prohibitions prior to the teacher-specific
restriction. We model that restriction over their joint domain and
take the union of the two schools' results there.
-/

def comparable (q : Query) : Bool :=
  site q && q.lakara == .lit && q.affix == .thal &&
    !q.tas.isEmpty && q.tas.all (· == ['t','A','s'])

def Comparable (q : Query) : Prop :=
  Site q ∧ q.lakara = .lit ∧ q.affix = .thal ∧ q.tas ≠ [] ∧
    ∀ realization ∈ q.tas, realization = ['t','A','s']

theorem comparable_iff (q : Query) : comparable q = true ↔ Comparable q := by
  simp [comparable, Comparable, site_iff, and_assoc]

def finalVowel (t : Text) : Bool := t.getLast?.any B168.ac

def FinalVowel (t : Text) : Prop :=
  ∃ c, (∃ a, t = a ++ [c]) ∧ c ∈ "aAiIuUfFxXeEoO".toList

theorem finalVowel_iff (t : Text) : finalVowel t = true ↔ FinalVowel t := by
  unfold FinalVowel
  simp only [← List.getLast?_eq_some_iff]
  cases h : t.getLast? <;> simp [finalVowel, h, B168.ac]

def thalVowelRun (q : Query) : Bool :=
  run .prohibit (comparable q && finalVowel q.root.toList) q

def ThalVowel (q : Query) : Prop :=
  Comparable q ∧ FinalVowel q.root.toList ∧ Bare q

-- coverage: 7.2.61 | exactThalVowel | Withhold iṭ from thal for vowel-final roots having actual and invariably bare tās.
-- reading: 7.2.61 | exactThalVowel | Kāśikā requires an available parallel tās derivation. The later restriction of Bhāradvāja is evaluated separately. | Root sounds, thal site and complete pre-junction tās suffix alternatives | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactThalVowel : RuleExact "7.2.61" thalVowelRun ThalVowel := by
  refine ⟨?_, ⟨{ root := "yA", onset := 'T', tail := "a".toList, out := "Ta".toList, lakara := .lit, affix := .thal, tas := ["tAs".toList] }, rfl⟩,
    ⟨{ root := "DU", onset := 'T', tail := "a".toList, out := "Ta".toList, lakara := .lit, affix := .thal, tas := ["tAs".toList,"itAs".toList] }, rfl⟩⟩
  intro q
  simp [thalVowelRun, realizes, site_iff, Result, ThalVowel, comparable_iff, finalVowel_iff, and_assoc]

def thalARun (q : Query) : Bool :=
  run .prohibit (comparable q && q.root.toList.contains 'a') q

def ThalA (q : Query) : Prop :=
  Comparable q ∧ 'a' ∈ q.root.toList ∧ Bare q

-- coverage: 7.2.62 | exactThalA | Extend the thal prohibition to roots containing short a in upadeśa with actual and invariably bare tās.
-- reading: 7.2.62 | exactThalA | Kāśikā tests short a of the original lexical item, excluding long ā and an a produced only by subsequent grade. | Original root segments, thal site and all comparison suffixes for tās | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactThalA : RuleExact "7.2.62" thalARun ThalA := by
  refine ⟨?_, ⟨{ root := "pac", onset := 'T', tail := "a".toList, out := "Ta".toList, lakara := .lit, affix := .thal, tas := ["tAs".toList] }, rfl⟩,
    ⟨{ root := "Gas", onset := 'T', tail := "a".toList, out := "Ta".toList, lakara := .lit, affix := .thal }, rfl⟩⟩
  intro q
  simp [thalARun, realizes, site_iff, Result, ThalA, comparable_iff, and_assoc]


def thalSchoolsRun (q : Query) : Bool :=
  run (if q.root.toList.getLast? == some 'f' then .prohibit else .optionalIt)
    (comparable q && (finalVowel q.root.toList || q.root.toList.contains 'a')) q

def ThalSchools (q : Query) : Prop :=
  Comparable q ∧ (FinalVowel q.root.toList ∨ 'a' ∈ q.root.toList) ∧
    (Bare q ∨ (¬(∃ a, q.root.toList = a ++ ['f'])) ∧ Short q)

-- coverage: 7.2.63 | exactThalSchools | Across the two readings of 61–62 only a short ṛ final retains the unvarying thal prohibition.
-- reading: 7.2.63 | exactThalSchools | Kāśikā treats Bhāradvāja as restricting both preceding prohibitions to short ṛ. In their joint domain the other reading always withholds iṭ and his releases it elsewhere. | Complete tās alternatives, lexical segments and the perfect thal boundary before independent overrides | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.63.htm
theorem exactThalSchools : RuleExact "7.2.63" thalSchoolsRun ThalSchools := by
  refine ⟨?_, ⟨{ root := "pac", onset := 'T', tail := ['a'], out := "iTa".toList,
                  lakara := .lit, affix := .thal, tas := ["tAs".toList] }, rfl⟩,
    ⟨{ root := "smf", onset := 'T', tail := ['a'], out := "iTa".toList,
       lakara := .lit, affix := .thal, tas := ["tAs".toList] }, rfl⟩⟩
  intro q
  unfold thalSchoolsRun
  split <;> rename_i h <;>
    simp [realizes, Result, ThalSchools, comparable_iff, finalVowel_iff,
      ← List.getLast?_eq_some_iff] at h ⊢ <;> simp [h, and_assoc]


def thalOptionRun (q : Query) : Bool :=
  run .optionalIt (site q && q.lakara == .lit && q.affix == .thal && ["sfj","dfS"].contains q.root) q

def ThalOption (q : Query) : Prop :=
  Site q ∧ q.lakara = .lit ∧ q.affix = .thal ∧ (q.root = "sfj" ∨ q.root = "dfS") ∧ (Bare q ∨ Short q)

-- coverage: 7.2.65 | exactThalOption | Allow both realizations of perfect thal after sṛj and dṛś.
-- reading: 7.2.65 | exactThalOption | Kāśikā takes optional prohibition to leave both the augmented and bare suffix, before the ensuing cluster changes. | Lexical root and unaugmented perfect thal site | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactThalOption : RuleExact "7.2.65" thalOptionRun ThalOption := by
  refine ⟨?_, ⟨{ root := "dfS", onset := 'T', tail := "a".toList, out := "Ta".toList, lakara := .lit, affix := .thal }, rfl⟩,
    ⟨{ root := "dfS", onset := 'v', tail := "a".toList, out := "iva".toList, lakara := .lit }, rfl⟩⟩
  intro q
  simp [thalOptionRun, realizes, site_iff, Result, ThalOption, and_assoc]

def thalRequiredRun (q : Query) : Bool :=
  run .requireIt (site q && q.lakara == .lit && q.affix == .thal &&
    (q.root == "ad" || (q.root == "f" && q.gana == 1) || q.root == "vye")) q

def ThalRequired (q : Query) : Prop :=
  Site q ∧ q.lakara = .lit ∧ q.affix = .thal ∧
    (q.root = "ad" ∨ (q.root = "f" ∧ q.gana = 1) ∨ q.root = "vye") ∧ Short q

-- coverage: 7.2.66 | exactThalRequired | Require iṭ in perfect thal for atti, arti and vyayati.
-- reading: 7.2.66 | exactThalRequired | Kāśikā assigns obligatory insertion even where the comparison would otherwise prohibit iṭ or allow a choice. The key f with bhvādi identifies arti. | Lexical keys ad, ṛ and vyeñ and the perfect thal boundary | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactThalRequired : RuleExact "7.2.66" thalRequiredRun ThalRequired := by
  refine ⟨?_, ⟨{ root := "ad", onset := 'T', tail := "a".toList, out := "iTa".toList, lakara := .lit, affix := .thal }, rfl⟩,
    ⟨{ root := "f", gana := 1, onset := 'T', tail := "a".toList, out := "Ta".toList, lakara := .lit, affix := .thal }, rfl⟩⟩
  intro q
  simp [thalRequiredRun, realizes, site_iff, Result, ThalRequired, or_assoc, and_assoc]


/-! ## Vasu and the location of the vowel count

Here anga is the actual reduplicated base at decision time. It includes
any earlier contraction or loss of the reduplicant. The niyama of 67
has both positive and negative force, before independent options.
-/
def vasuSelect (q : Query) : Bool :=
  (q.anga.filter B168.ac).length == 1 ||
  q.anga.getLast? == some 'A' || q.root == "Gas"

def VasuSelect (q : Query) : Prop :=
  (∃ c, q.anga.filter B168.ac = [c]) ∨ (∃ a, q.anga = a ++ ['A']) ∨ q.root = "Gas"

theorem vasuSelect_iff (q : Query) : vasuSelect q = true ↔ VasuSelect q := by
  simp [vasuSelect, VasuSelect, List.length_eq_one_iff, List.getLast?_eq_some_iff, or_assoc]

def vasuRun (q : Query) : Bool :=
  run (if vasuSelect q then .requireIt else .prohibit) (site q && q.affix == .vasu) q

def Vasu (q : Query) : Prop :=
  Site q ∧ q.affix = .vasu ∧
    ((VasuSelect q ∧ Short q) ∨ (¬ VasuSelect q ∧ Bare q))

-- coverage: 7.2.67 | exactVasu | For vasu require iṭ exactly with a single vowel after reduplication, final ā or ghas, retaining bare vasu otherwise.
-- reading: 7.2.67 | exactVasu | Kāśikā interprets this as a niyama with its vowel count taken after reduplication and prior changes. The special option of 68 is separate. | Lexical root, reduplicated base and unaugmented vasu suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
theorem exactVasu : RuleExact "7.2.67" vasuRun Vasu := by
  refine ⟨?_, ⟨{ root := "pac", anga := "pec".toList, onset := 'v', tail := ['a','s'],
                  out := "ivas".toList, affix := .vasu }, rfl⟩,
    ⟨{ root := "Bid", anga := "biBid".toList, onset := 'v', tail := ['a','s'],
       out := "ivas".toList, affix := .vasu }, rfl⟩⟩
  intro q
  unfold vasuRun
  split <;> rename_i h <;> simp only [vasuSelect_iff] at h <;>
    simp [realizes, site_iff, Result, Vasu, h, and_assoc]

def vasuOptionRun (q : Query) : Bool :=
  run .optionalIt (site q && q.affix == .vasu &&
    (["gam","han","viS"].contains q.root || (q.root == "vid" && q.sense == .gain && q.gana == 6))) q

def VasuOption (q : Query) : Prop :=
  Site q ∧ q.affix = .vasu ∧ (q.root = "gam" ∨ q.root = "han" ∨ q.root = "viS" ∨
    (q.root = "vid" ∧ q.sense = .gain ∧ q.gana = 6)) ∧ (Bare q ∨ Short q)

-- coverage: 7.2.68 | exactVasuOption | Offer both vasu outcomes for gam, han, viś and tudādi vid in the sense of obtaining.
-- reading: 7.2.68 | exactVasuOption | Kāśikā limits vid by association with viś. The separate proposal to add dṛś is excluded. | Lexical root and its gaṇa and sense, unaugmented vasu site | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.68.htm
theorem exactVasuOption : RuleExact "7.2.68" vasuOptionRun VasuOption := by
  refine ⟨?_, ⟨{ root := "vid", onset := 'v', tail := "as".toList, out := "ivas".toList, affix := .vasu, gana := 6, sense := .gain }, rfl⟩,
    ⟨{ root := "vid", onset := 'v', tail := "as".toList, out := "ivas".toList, affix := .vasu, gana := 2 }, rfl⟩⟩
  intro q
  simp [vasuOptionRun, realizes, site_iff, Result, VasuOption, or_assoc, and_assoc]

/-! ## Sya and sic -/

def syaRun (q : Query) : Bool :=
  run .requireIt (site q && q.affix == .sya && (q.root.toList.getLast? == some 'f' || q.root == "han")) q

def Sya (q : Query) : Prop :=
  Site q ∧ q.affix = .sya ∧ ((∃ a, q.root.toList = a ++ ['f']) ∨ q.root = "han") ∧ Short q

-- coverage: 7.2.70 | exactSya | Require iṭ before sya after han and every short ṛ final.
-- reading: 7.2.70 | exactSya | Kāśikā retains short ṛ and gives this insertion priority over the general option for svarati. | Root citation and unaugmented sya boundary | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.70.htm
theorem exactSya : RuleExact "7.2.70" syaRun Sya := by
  refine ⟨?_, ⟨{ root := "svf", onset := 's', tail := "ya".toList, out := "isya".toList, affix := .sya }, rfl⟩,
    ⟨{ root := "svf", onset := 's', tail := "ya".toList, out := "sya".toList, affix := .sya }, rfl⟩⟩
  intro q
  simp [syaRun, realizes, site_iff, Result, Sya, List.getLast?_eq_some_iff, and_assoc]

def anjSicRun (q : Query) : Bool :=
  run .requireIt (site q && q.affix == .sic && q.root == "aYj") q

def AnjSic (q : Query) : Prop :=
  Site q ∧ q.affix = .sic ∧ q.root = "aYj" ∧ Short q

-- coverage: 7.2.71 | exactAnjSic | Require iṭ with sic after añj without a restriction to parasmaipada.
-- reading: 7.2.71 | exactAnjSic | Kāśikā gives compulsory insertion here despite the ūdit option elsewhere. | Lexical identity of añj and sic boundary before further sound changes | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.71.htm
theorem exactAnjSic : RuleExact "7.2.71" anjSicRun AnjSic := by
  refine ⟨?_, ⟨{ root := "aYj", onset := 's', out := "is".toList, affix := .sic, pada := .para, markers := ['U'] }, rfl⟩,
    ⟨{ root := "aYj", onset := 't', tail := "f".toList, out := "itf".toList, markers := ['U'] }, rfl⟩⟩
  intro q
  simp [anjSicRun, realizes, site_iff, Result, AnjSic, and_assoc]

def stuSicRun (q : Query) : Bool :=
  run .requireIt (site q && q.affix == .sic && q.pada == .para && q.markers.contains 'Y' &&
    (q.root == "stu" || q.root == "su" || (q.root == "DU" && [5,9].contains q.gana))) q

def StuSic (q : Query) : Prop :=
  Site q ∧ q.affix = .sic ∧ q.pada = .para ∧ 'Y' ∈ q.markers ∧
    (q.root = "stu" ∨ q.root = "su" ∨ (q.root = "DU" ∧ (q.gana = 5 ∨ q.gana = 9))) ∧ Short q

-- coverage: 7.2.72 | exactStuSic | Require iṭ before active sic for stu, su and dhūñ.
-- reading: 7.2.72 | exactStuSic | Kāśikā and Nyāsa identify ṣṭuñ, ṣuñ and the dhūñ subject to the option of 44. Only the parasmaipada case is included. | Root markers, gaṇa and unaugmented sic with its following pada | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.72.htm
theorem exactStuSic : RuleExact "7.2.72" stuSicRun StuSic := by
  refine ⟨?_, ⟨{ root := "stu", onset := 's', out := "is".toList, affix := .sic, pada := .para, markers := ['Y'] }, rfl⟩,
    ⟨{ root := "stu", onset := 's', out := "is".toList, affix := .sic, pada := .atma, markers := ['Y'] }, rfl⟩⟩
  intro q
  simp [stuSicRun, realizes, site_iff, Result, StuSic, or_assoc, and_assoc]


structure Double where
  suffix : Query
  leftOut : Text

/-- The k-marked augment is on the right edge of the aṅga.
The ṭ-marked augment is on the left edge of sic. -/
def sakRun (d : Double) : Bool :=
  let q := d.suffix
  let forms := if site q && q.affix == .sic && q.pada == .para &&
      (["yam","ram","nam"].contains q.root || q.anga.getLast? == some 'A') then
    (realize .requireIt q).map (fun t => (q.anga ++ ['s'], t))
    else []
  forms.contains (d.leftOut, q.out)

def Sak (d : Double) : Prop :=
  let q := d.suffix
  Site q ∧ q.affix = .sic ∧ q.pada = .para ∧
    (q.root = "yam" ∨ q.root = "ram" ∨ q.root = "nam" ∨ (∃ a, q.anga = a ++ ['A'])) ∧
    d.leftOut = q.anga ++ ['s'] ∧ Short q

-- coverage: 7.2.73 | exactSak | With active sic append s to the base and prefix i to the suffix together for yam, ram, nam and all ā-final bases.
-- reading: 7.2.73 | exactSak | Kāśikā and Nyāsa assign sak to the aṅga and iṭ to sic. Both are obligatory at this step even when later rules obscure one. | Lexical key, visible aṅga and unaugmented sic with following pada | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.73.htm
theorem exactSak : RuleExact "7.2.73" sakRun Sak := by
  refine ⟨?_, ⟨⟨{ root := "yam", anga := "yam".toList, onset := 's', affix := .sic, pada := .para, out := ['i','s'] }, "yams".toList⟩, rfl⟩,
    ⟨⟨{ root := "yA", anga := "yA".toList, onset := 's', affix := .sic, pada := .para, out := ['i','s'] }, "yA".toList⟩, rfl⟩⟩
  intro d
  simp [sakRun, Sak, apply_ite, realize, extensions, Short, body, site_iff,
    List.getLast?_eq_some_iff, and_assoc, or_assoc]

def sanRequiredRun (q : Query) : Bool :=
  run .requireIt (site q && q.affix == .san &&
    ((["smi","pU"].contains q.root && q.markers.contains 'N') || q.root == "f" ||
     (["aYj","aS"].contains q.root && q.markers.contains 'U'))) q

def SanRequired (q : Query) : Prop :=
  Site q ∧ q.affix = .san ∧
    (((q.root = "smi" ∨ q.root = "pU") ∧ 'N' ∈ q.markers) ∨ q.root = "f" ∨
      ((q.root = "aYj" ∨ q.root = "aS") ∧ 'U' ∈ q.markers)) ∧ Short q

-- coverage: 7.2.74 | exactSanRequired | Require iṭ with san for smiṅ, pūṅ, ṛ, añjū and aśū.
-- reading: 7.2.74 | exactSanRequired | Kāśikā and Nyāsa distinguish pūṅ from pūñ, include both roots ṛ but no general ṛ final, and take aś to be the ūdit entry. | Root citation and its markers, unaugmented san boundary | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.74.htm
theorem exactSanRequired : RuleExact "7.2.74" sanRequiredRun SanRequired := by
  refine ⟨?_, ⟨{ root := "pU", onset := 's', tail := "a".toList, out := "isa".toList, affix := .san, markers := ['N'] }, rfl⟩,
    ⟨{ root := "pU", onset := 's', tail := "a".toList, out := "isa".toList, affix := .san, markers := ['Y'] }, rfl⟩⟩
  intro q
  simp [sanRequiredRun, realizes, site_iff, Result, SanRequired, or_assoc, and_assoc]

def kiraRun (q : Query) : Bool :=
  run .requireIt (site q && q.affix == .san && q.gana == 6 &&
    ["kF","gF","df","Df","pracC"].contains q.root) q

def Kira (q : Query) : Prop :=
  Site q ∧ q.affix = .san ∧ q.gana = 6 ∧
    (q.root = "kF" ∨ q.root = "gF" ∨ q.root = "df" ∨ q.root = "Df" ∨ q.root = "pracC") ∧ Short q

-- coverage: 7.2.75 | exactKira | Require short iṭ of san after the five tudādi kirādi roots from kṝ through prach.
-- reading: 7.2.75 | exactKira | Kāśikā identifies kṝ, gṝ, dṛṅ, dhṛṅ and prach. It does not extend the option to lengthen this iṭ in the first pair. | Gaṇa, normalized lexical keys for kirati and girati with long ṝ and for prach as pracC, unaugmented san site | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.75.htm
theorem exactKira : RuleExact "7.2.75" kiraRun Kira := by
  refine ⟨?_, ⟨{ root := "kF", onset := 's', tail := "a".toList, out := "isa".toList, gana := 6, affix := .san }, rfl⟩,
    ⟨{ root := "kF", onset := 's', tail := "a".toList, out := "Isa".toList, gana := 6, affix := .san }, rfl⟩⟩
  intro q
  simp [kiraRun, realizes, site_iff, Result, Kira, and_assoc]


/-! ## Direct sārvadhātuka endings

The affix identity is the origin of the ending at this boundary. Thus
se includes imperative sva, and dhve includes imperative dhvam but not
imperfect dhvam. Only the imperative has the relevant prior dhve. The
tail in the query is the *current* tail of the ending, so e.g. dhvam
yields idhvam. A direct boundary after jan presupposes the appropriate
analysis, e.g. Vedic loss of śyan or jan with ślu in reciprocal use.
-/

def sarva (q : Query) : Bool :=
  q.prior == .absent && q.category == .sarva && B168.valSound q.onset

def Sarva (q : Query) : Prop :=
  q.prior = .absent ∧ q.category = .sarva ∧ Val q.onset

theorem sarva_iff (q : Query) : sarva q = true ↔ Sarva q := by
  simp [sarva, Sarva, Val, B168.valSound, and_assoc]

def rudadiRun (q : Query) : Bool :=
  run .requireIt (sarva q && q.gana == 2 && ["rud","svap","Svas","an","jakz"].contains q.root) q

def Rudadi (q : Query) : Prop :=
  Sarva q ∧ q.gana = 2 ∧
    (q.root = "rud" ∨ q.root = "svap" ∨ q.root = "Svas" ∨ q.root = "an" ∨ q.root = "jakz") ∧ Short q

-- coverage: 7.2.76 | exactRudadi | Insert iṭ before val-initial sārvadhātuka for the five adādi roots from rud through jakṣ.
-- reading: 7.2.76 | exactRudadi | Kāśikā carries the limit of five and the val condition into the new suffix class. | Lexical root, gaṇa and the unaugmented immediate suffix with visible onset | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.76.htm
theorem exactRudadi : RuleExact "7.2.76" rudadiRun Rudadi := by
  refine ⟨?_, ⟨{ root := "rud", onset := 't', tail := "i".toList, out := "iti".toList, gana := 2, category := .sarva }, rfl⟩,
    ⟨{ root := "rud", onset := 'a', tail := "nti".toList, out := "ianti".toList, gana := 2, category := .sarva }, rfl⟩⟩
  intro q
  simp [rudadiRun, realizes, site_iff, Result, Rudadi, sarva_iff, and_assoc]

def ishSeRun (q : Query) : Bool :=
  run .requireIt (sarva q && q.root == "IS" && q.affix == .se && q.pada == .atma) q

def IshSe (q : Query) : Prop :=
  Sarva q ∧ q.root = "IS" ∧ q.affix = .se ∧ q.pada = .atma ∧ Short q

-- coverage: 7.2.77 | exactIshSe | Insert iṭ after īś before se including its imperative realization sva.
-- reading: 7.2.77 | exactIshSe | Kāśikā and Nyāsa retain the identity of se under the partial imperative substitution. | Root, immediate sārvadhātuka, pada and ending origin distinct from the current segments | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.77.htm
theorem exactIshSe : RuleExact "7.2.77" ishSeRun IshSe := by
  refine ⟨?_, ⟨{ root := "IS", onset := 's', tail := "va".toList, out := "isva".toList, category := .sarva, affix := .se, pada := .atma }, rfl⟩,
    ⟨{ root := "IS", onset := 's', tail := "e".toList, out := "se".toList, category := .sarva, affix := .se, pada := .atma }, rfl⟩⟩
  intro q
  simp [ishSeRun, realizes, site_iff, Result, IshSe, sarva_iff, and_assoc]

def idJanRun (q : Query) : Bool :=
  run .requireIt (sarva q && q.pada == .atma &&
    ((["Iq","jan"].contains q.root && [Affix.se, .dhve].contains q.affix) ||
     (q.root == "IS" && q.affix == .dhve))) q

def IdJan (q : Query) : Prop :=
  Sarva q ∧ q.pada = .atma ∧
    (((q.root = "Iq" ∨ q.root = "jan") ∧ (q.affix = .se ∨ q.affix = .dhve)) ∨
      (q.root = "IS" ∧ q.affix = .dhve)) ∧ Short q

-- coverage: 7.2.78 | exactIdJan | Insert iṭ after īḍ and jan with se or dhve and additionally after īś with dhve, preserving imperative substitutions.
-- reading: 7.2.78 | exactIdJan | Kāśikā includes both jan entries and carries īś to dhve, distinguishing loṭ dhvam from laṅ dhvam by origin. The īś with se case belongs to 77. | Licensed direct contact after any intervening loss, root, suffix origin, pada and visible sārvadhātuka segments | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.78.htm
theorem exactIdJan : RuleExact "7.2.78" idJanRun IdJan := by
  refine ⟨?_, ⟨{ root := "IS", onset := 'D', tail := "vam".toList, out := "iDvam".toList, category := .sarva, affix := .dhve, pada := .atma }, rfl⟩,
    ⟨{ root := "IS", onset := 'D', tail := "vam".toList, out := "iDvam".toList, category := .sarva, affix := .other, pada := .atma }, rfl⟩⟩
  intro q
  simp [idJanRun, realizes, site_iff, Result, IdJan, sarva_iff, and_assoc]

/-! ## Nonfinal s

Represent a nonempty ending by its possibly empty interior and its last
segment, so the last position is genuinely arbitrary. The relation has
one constructor per legal left-to-right action. Only the earlier part
is traversed.
-/

inductive Strip : Text → Text → Prop
  | done : Strip [] []
  | skip {u v} : Strip u v → Strip ('s' :: u) v
  | keep {c u v} : c ≠ 's' → Strip u v → Strip (c :: u) (c :: v)

theorem Strip.sound {u v : Text} (h : Strip u v) : v = u.filter (· != 's') := by
  induction h with
  | done => rfl
  | skip _ ih => simp [ih]
  | keep h _ ih => simp [ih, h]

theorem strip_complete (u : Text) : Strip u (u.filter (· != 's')) := by
  induction u with
  | nil => exact .done
  | cons x u ih =>
    by_cases hx : x = 's'
    · subst x
      simpa using Strip.skip ih
    · simpa [hx] using Strip.keep hx ih

structure Deletion where
  category : Category
  lakara : Lakara
  interior : Text
  last : Char
  out : Text

def deleteRun (d : Deletion) : Bool :=
  d.category == .sarva && d.lakara == .ling &&
    d.out == B168.deleteS (d.interior ++ [d.last])

def Delete (d : Deletion) : Prop :=
  d.category = .sarva ∧ d.lakara = .ling ∧
    ∃ u, Strip d.interior u ∧ d.out = u ++ [d.last]

-- coverage: 7.2.79 | exactDelete | Delete all nonfinal dental s segments in sārvadhātuka liṅ, keeping all other segments including any final s.
-- reading: 7.2.79 | exactDelete | Kāśikā retains the sārvadhātuka restriction, applying the operation within liṅ itself including augment material and excluding benedictive liṅ. | Full nonempty ending after earlier augmentations, suffix class and lakāra | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.79.htm
theorem exactDelete : RuleExact "7.2.79" deleteRun Delete := by
  refine ⟨?_, ⟨⟨.sarva, .ling, ['y','A','s'], 's', ['y','A','s']⟩, rfl⟩,
    ⟨⟨.sarva, .ling, ['y','A','s'], 's', ['y','A']⟩, rfl⟩⟩
  intro d
  simp [deleteRun, Delete, B168.deleteS, and_assoc]
  intro _ _
  constructor
  · exact fun h => ⟨_, strip_complete _, h⟩
  · rintro ⟨u, hu, ho⟩
    rw [ho, hu.sound]

end Panini.Certified.AugmentChoices
