import Std

/-!
# Present agentive kṛt proposals in Aṣṭādhyāyī 3.2.132–151

* Text, segmentation and inheritance, pinned rows 901–920:
  https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
* Kāśikā ad 3.2.132–151:
  https://ashtadhyayi.com/kashika/11?scroll=kashika-32132
* Additional commentary references accompany the relevant clauses below.

The input is an analysed agent reading of a verbal base. The functions test
whether a suffix is proposed in this passage, before general blocking, accent,
it-deletion, stem changes or inflection. In particular tṛn is the general
proposal. Its presence alongside an exception does not imply optionality.
The separate shortlist below implements only one documented local precedence
decision. Later prohibitions such as 3.2.152–153 and the other śatṛ rules lie
outside the model. A negative result is local to these tests.

Root strings are normalised IAST lexical keys, not recurring substrings of
a surface word. Each key designates the relevant dhātupāṭha entry, conflating
only readings deliberately grouped here. Prefix sequences are unsandhied
and in reading order. Lists specify exact sequences. For rules without a
stated prefix this model mostly covers the unprefixed case only. The eight
divādi roots and the ṇi and feature tests are independent of prefix choice.
-/

namespace Panini.Batch.B046

inductive Affix where
  | satr | trn | isnuc | ksnu | knu | ghinun | vun | yuc
  deriving DecidableEq, Repr

/-- The preposed elements used below. The particle alam is not an upasarga. -/
inductive Particle where
  | alam | nir | aa | pra | ud | apa | sam | anu | pari | vi | ati | abhi
  deriving DecidableEq, Repr

inductive Formation where
  | simple | ni | yan | ya
  deriving DecidableEq, Repr

/-- A contextual reading of the verb, independent of whether it takes an object. -/
inductive Sense where
  | movement | sound | anger | ornament | other
  deriving DecidableEq, Repr

structure Base where
  root : String
  pre : List Particle := []
  form : Formation := .simple
  sense : Sense := .other
  transitive : Bool := false
  anudattaIt : Bool := false
  deriving Repr

structure Use where
  present : Bool := true
  vedic : Bool := false
  ritualPressing : Bool := false
  patron : Bool := false
  praise : Bool := false
  habit : Bool := false
  duty : Bool := false
  skill : Bool := false
  deriving Repr

def habit : Use := { habit := true }

def Use.characteristic (u : Use) : Bool := u.habit || u.duty || u.skill

def Base.matches (b : Base) (roots : List String) (p : List Particle := [])
    (f : Formation := .simple) : Bool :=
  b.form == f && b.pre == p && roots.contains b.root

/-!
The Kāśikā ad 3.2.132 takes saṃyoga as picking out the yajamāna,
excluding an officiant who is only doing the pressing. Here "su" is suñ.
For 3.2.133 use praśaṃsā as in the pinned text and the Kāśikā.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.132.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.133.htm
-/
def satrTest (u : Use) (b : Base) : Bool :=
  (b.matches ["su"] && u.ritualPressing && u.patron) ||
  (b.matches ["arh"] && u.praise)

/-!
3.2.136–140. The exact ud sequences follow the Tattvabodhinī on
3.2.136, in the pat reading. Chandas governs ṇi and bhū for iṣṇuc.
For ksnu, bhū carries forward but chandas drops out (Kāśikā 3.2.139).
The suffix name ksnu follows the pinned spelling. No choice between
phonological analyses of its initial marker is needed here.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.136.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.139.htm
-/
def isnucTest (u : Use) (b : Base) : Bool :=
  (u.vedic && (b.form == .ni || b.matches ["bhū"])) ||
  b.matches ["kṛ"] [.alam] || b.matches ["kṛ"] [.nir, .aa] ||
  b.matches ["jan"] [.pra] || b.matches ["pac", "pat", "mad"] [.ud] ||
  b.matches ["trap"] [.apa] || b.matches ["ruc", "vṛt", "vṛdh", "sah", "car"]

/-!
3.2.141–145. The ninth entry in this divādi excerpt, as 'throw', tests the
numerical limit. See Nyāsa ad 3.2.141. For 3.2.142 pṛc is distinguished by
class, dev is bhvādi, and the nasal of rañj is kept in the input key.
For 3.2.145 distinguish vas 'dwell' from vas 'clothe'.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.141.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.142.htm
https://ashtadhyayi.github.io/sutra-details/?sutra=3.2.143
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.145.htm
-/
def divadiExcerpt : List String :=
  ["śam", "tam", "dam", "śram", "bhram", "kṣam", "klam", "mad", "as.throw"]

def ghinunTest (b : Base) : Bool :=
  (b.form == .simple && (divadiExcerpt.take 8).contains b.root) ||
  b.matches ["pṛc.rudh", "sṛj", "jvar"] [.sam] ||
  b.matches ["rudh"] [.anu] ||
  b.matches ["yam", "yas", "krīḍ", "muṣ"] [.aa] ||
  b.matches ["sṛ", "dev", "kṣip", "raṭ", "vad", "dah", "muh"] [.pari] ||
  b.matches ["duṣ", "dviṣ", "druh", "duh", "yuj", "tyaj", "rañj", "bhaj"] ||
  b.matches ["vic"] [.vi] || b.matches ["car"] [.ati] ||
  b.matches ["car"] [.apa] || b.matches ["han"] [.abhi, .aa] ||
  b.matches ["kaṣ", "las", "katth", "srambh"] [.vi] ||
  b.matches ["laṣ"] [.apa] || b.matches ["laṣ"] [.vi] ||
  b.matches ["lap", "sṛ", "dru", "math", "vad", "vas.dwell"] [.pra]

/-!
3.2.146–147. Follow the Kāśikā's asūya reading, with ya formation,
and Nyāsa on the ṇi formations of naś and vad. For devi of 3.2.147
include the ṇi form of div as in the Bālamanoramā.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.146.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.147.htm
-/
def vunTest (b : Base) : Bool :=
  b.matches ["nind", "hiṃs", "kliś", "khād"] ||
  b.matches ["naś"] [.vi] .ni || b.matches ["kṣip", "raṭ"] [.pari] ||
  b.matches ["vad"] [.pari] .ni || b.matches ["bhāṣ"] [.vi, .aa] ||
  b.matches ["asū"] [] .ya ||
  (b.pre.any (· != .alam) &&
    ((b.form == .ni && b.root == "div") || (b.form == .simple && b.root == "kruś")))

/-!
3.2.148–151. The first character of a normalised key determines its onset.
Assume the analysed base retains its root's onset class, independent of its
upasargas. Only the first two tests require an intransitive use. For 3.2.150
the reduplicated forms are represented as yaṅ on kram and dram (Nyāsa).
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.148.htm
https://ashtadhyayi.com/sutraani/3.2.149
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.150.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.151.htm
-/
def consonantInitial (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: _ => "kgṅcjñṭḍṇtdnpbmyrlvśṣsh".toList.contains c

def motionSound (b : Base) : Bool :=
  b.sense == .movement || b.sense == .sound

def itAndOnset (b : Base) : Bool :=
  b.anudattaIt && consonantInitial b.root

def juGroup (b : Base) : Bool :=
  b.matches ["ju", "sṛ", "gṛdh", "jval", "śuc", "laṣ", "pat", "pad"] ||
  b.matches ["kram", "dram"] [] .yan

def angerOrOrnament (b : Base) : Bool := b.sense == .anger || b.sense == .ornament

def yucTest (b : Base) : Bool :=
  (!b.transitive && (motionSound b || itAndOnset b)) || juGroup b || angerOrOrnament b

def localTest (u : Use) (b : Base) : Affix → Bool
  | .satr => satrTest u b
  | .trn => true
  | .isnuc => isnucTest u b
  | .ksnu => b.matches ["glā", "ji", "sthā", "bhū"]
  | .knu => b.matches ["tras", "gṛdh", "dhṛṣ", "kṣip"]
  | .ghinun => ghinunTest b
  | .vun => vunTest b
  | .yuc => yucTest b

/-- Conjoin the inherited temporal and semantic scope with each local test. -/
def proposes (u : Use) (b : Base) (a : Affix) : Bool :=
  u.present && ((a == .satr || u.characteristic) && localTest u b a)

/-- The special priority of iṣṇuc over yuc in alaṃ-kṛ 'adorn' (Kāśikā
3.2.136). All other competition, including tṛn, stays unresolved. -/
def retain (u : Use) (b : Base) (a : Affix) : Bool :=
  proposes u b a &&
    !(a == .yuc && b.matches ["kṛ"] [.alam] && b.sense == .ornament)

def shortlist (u : Use) (b : Base) : List Affix :=
  [.satr, .trn, .isnuc, .ksnu, .knu, .ghinun, .vun, .yuc].filter (retain u b)

theorem membership (u : Use) (b : Base) (a : Affix) :
    a ∈ shortlist u b ↔ retain u b a = true := by
  have h : a ∈ ([.satr, .trn, .isnuc, .ksnu, .knu, .ghinun, .vun, .yuc] : List Affix) := by
    cases a <;> decide
  exact List.mem_filter.trans (and_iff_right h)

theorem presentOnly (u : Use) (b : Base) (a : Affix)
    (h : a ∈ shortlist u b) : u.present = true := by
  have hm := (membership u b a).mp h
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hm).1).1

-- coverage: 3.2.132 | ritualPrincipal | Bare suñ needs present ritual pressing and the principal's role for this śatṛ provision
theorem ritualPrincipal (u : Use) :
    proposes u { root := "su" } .satr = true ↔
      u.present = true ∧ u.ritualPressing = true ∧ u.patron = true := by
  change (u.present && ((true || u.characteristic) &&
    ((true && u.ritualPressing && u.patron) || (false && u.praise)))) = true ↔ _
  simp

-- coverage: 3.2.133 | praiseOnly | The bare arh provision for śatṛ requires praise, independently of the patron's role
theorem praiseOnly (u : Use) :
    proposes u { root := "arh" } .satr = true ↔ u.present = true ∧ u.praise = true := by
  change (u.present && ((true || u.characteristic) &&
    ((false && u.ritualPressing && u.patron) || (true && u.praise)))) = true ↔ _
  simp

-- coverage: 3.2.134 | scope | All modeled proposals from 3.2.135 to 3.2.151 share the three alternative agent readings
theorem scope (u : Use) (b : Base) (a : Affix) (ne : a ≠ .satr) :
    proposes u b a = true ↔
      u.present = true ∧ (u.habit = true ∨ u.duty = true ∨ u.skill = true) ∧
      localTest u b a = true := by
  simp [proposes, ne, Use.characteristic, or_assoc]

-- coverage: 3.2.135 | generalTrn | The general tṛn proposal is independent of root and prefix before competition
theorem generalTrn (u : Use) (b : Base) :
    proposes u b .trn = true ↔
      u.present = true ∧ (u.habit = true ∨ u.duty = true ∨ u.skill = true) := by
  rw [scope u b .trn (by decide)]
  simp [localTest]

-- coverage: 3.2.136 | adornmentPriority | The alaṃ-kṛ ornament reading keeps iṣṇuc over yuc even when the latter is proposed
theorem adornmentPriority (u : Use) (h : u.present = true) (hc : u.characteristic = true)
    (t : Bool) :
    let b : Base := { root := "kṛ", pre := [.alam], sense := .ornament, transitive := t }
    proposes u b .yuc = true ∧ .isnuc ∈ shortlist u b ∧ .yuc ∉ shortlist u b := by
  dsimp only
  rw [membership, membership]
  simp [retain, proposes, localTest, isnucTest, yucTest, angerOrOrnament,
    Base.matches, h, hc]

theorem exactUd :
    proposes habit { root := "pat", pre := [.ud] } .isnuc = true ∧
    proposes habit { root := "pat", pre := [.sam, .ud] } .isnuc = false ∧
    proposes habit { root := "pat" } .isnuc = false := by decide

-- coverage: 3.2.137 | vedicNi | An arbitrary ṇi-final base takes the iṣṇuc proposal precisely in the Vedic register under the common scope
theorem vedicNi (u : Use) (b : Base) :
    proposes u { b with form := .ni } .isnuc = true ↔
      u.present = true ∧ u.characteristic = true ∧ u.vedic = true := by
  simp [proposes, localTest, isnucTest, Base.matches]

-- coverage: 3.2.138 | vedicBhu | Bare bhū inherits the Vedic limit on iṣṇuc
theorem vedicBhu (u : Use) :
    proposes u { root := "bhū" } .isnuc = true ↔
      u.present = true ∧ u.characteristic = true ∧ u.vedic = true := by
  simp [proposes, localTest, isnucTest, Base.matches]

-- coverage: 3.2.139 | ksnuAcrossRegisters | Bare glā, ji, sthā and carried bhū allow ksnu in either register
theorem ksnuAcrossRegisters (reg : Bool) :
    ["glā", "ji", "sthā", "bhū"].all
      (fun r => proposes { habit with vedic := reg } { root := r } .ksnu) = true ∧
    proposes { habit with vedic := reg } { root := "bhū" } .isnuc = reg := by
  cases reg <;> decide

-- coverage: 3.2.140 | knuBoundary | Four bare roots pass knu, with separate co-proposals for bare gṛdh and pari-kṣip
theorem knuBoundary :
    ["tras", "gṛdh", "dhṛṣ", "kṣip"].all
      (fun r => proposes habit { root := r } .knu) = true ∧
    shortlist habit { root := "gṛdh" } = [.trn, .knu, .yuc] ∧
    shortlist habit { root := "kṣip", pre := [.pari] } = [.trn, .ghinun, .vun] := by
  decide

-- coverage: 3.2.141 | eightLimit | The divādi window reaches mad but excludes the next root as 'throw'
theorem eightLimit :
    divadiExcerpt.map (fun r => proposes habit { root := r } .ghinun) =
      [true, true, true, true, true, true, true, true, false] ∧
    shortlist habit { root := "as.throw" } = [.trn] ∧
    proposes habit { root := "mad", pre := [.pra] } .ghinun = true := by decide

-- coverage: 3.2.142 | compoundDistinctions | Prefix order, pṛc class and bhvādi dev versus ṇi div in the ghinun extension
theorem compoundDistinctions :
    proposes habit { root := "han", pre := [.abhi, .aa] } .ghinun = true ∧
    proposes habit { root := "han", pre := [.aa, .abhi] } .ghinun = false ∧
    proposes habit { root := "pṛc.rudh", pre := [.sam] } .ghinun = true ∧
    proposes habit { root := "pṛc.ad", pre := [.sam] } .ghinun = false ∧
    shortlist habit { root := "dev", pre := [.pari] } = [.trn, .ghinun] ∧
    shortlist habit { root := "div", pre := [.pari], form := .ni } = [.trn, .vun] := by
  decide

-- coverage: 3.2.143 | viGroup | The four named roots select ghinun under vi as against apa or no prefix
theorem viGroup :
    ["kaṣ", "las", "katth", "srambh"].all (fun r =>
      proposes habit { root := r, pre := [.vi] } .ghinun &&
      !proposes habit { root := r, pre := [.apa] } .ghinun &&
      !proposes habit { root := r } .ghinun) = true := by decide

-- coverage: 3.2.144 | lashExtension | Laṣ takes ghinun with apa and inherited vi but has the bare yuc proposal
theorem lashExtension :
    [[], [.apa], [.vi], [.pra]].map
      (fun p => shortlist habit { root := "laṣ", pre := p }) =
        [[.trn, .yuc], [.trn, .ghinun], [.trn, .ghinun], [.trn]] := by decide

-- coverage: 3.2.145 | praGroup | All six pra cases contrast with bare bases and vas 'clothe' is distinguished
theorem praGroup :
    ["lap", "sṛ", "dru", "math", "vad", "vas.dwell"].all (fun r =>
      proposes habit { root := r, pre := [.pra] } .ghinun &&
      !proposes habit { root := r } .ghinun) = true ∧
    proposes habit { root := "vas.clothe", pre := [.pra] } .ghinun = false := by decide

-- coverage: 3.2.146 | causativeDistinction | Bare and ṇi pari-vad have different suffix proposals, with vi-naś also sensitive to ṇi
theorem causativeDistinction :
    shortlist habit { root := "vad", pre := [.pari] } = [.trn, .ghinun] ∧
    shortlist habit { root := "vad", pre := [.pari], form := .ni } = [.trn, .vun] ∧
    proposes habit { root := "naś", pre := [.vi] } .vun = false ∧
    proposes habit { root := "naś", pre := [.vi], form := .ni } .vun = true := by decide

-- coverage: 3.2.147 | upasargaCondition | The vuñ extension for kruś and ṇi div requires an actual upasarga
theorem upasargaCondition (ps : List Particle) :
    proposes habit { root := "kruś", pre := ps } .vun = ps.any (· != .alam) ∧
    proposes habit { root := "div", pre := ps, form := .ni } .vun = ps.any (· != .alam) := by
  simp [proposes, habit, Use.characteristic, localTest, vunTest, Base.matches]

-- coverage: 3.2.148 | motionOrSound | Outside the explicit ju list, movement or sound takes yuc exactly for intransitive uses under the common scope
theorem motionOrSound (b : Base) (h : b.sense = .movement ∨ b.sense = .sound)
    (hj : juGroup b = false) :
    proposes habit b .yuc = true ↔ b.transitive = false := by
  rcases h with h | h <;>
    simp [proposes, habit, Use.characteristic, localTest, yucTest, motionSound,
          angerOrOrnament, hj, h]

-- coverage: 3.2.149 | accentAndOnset | Outside other yuc triggers, require intransitivity, anudātta it and a consonantal initial
theorem accentAndOnset (b : Base) (hs : b.sense = .other) (hj : juGroup b = false) :
    proposes habit b .yuc = true ↔ b.transitive = false ∧
      b.anudattaIt = true ∧ consonantInitial b.root = true := by
  simp [proposes, habit, Use.characteristic, localTest, yucTest, motionSound,
    angerOrOrnament, hj, hs, itAndOnset]

theorem onsetContrasts :
    proposes habit { root := "jugupsa", anudattaIt := true } .yuc = true ∧
    proposes habit { root := "edh", anudattaIt := true } .yuc = false ∧
    proposes habit { root := "vas.clothe", transitive := true, anudattaIt := true } .yuc
      = false := by decide

-- coverage: 3.2.150 | intensiveMovement | The explicit yaṅ movement entries pass yuc even with an object, unlike the same simple bases
theorem intensiveMovement :
    ["kram", "dram"].all (fun r =>
      let b : Base := { root := r, transitive := true, sense := .movement }
      proposes habit { b with form := .yan } .yuc && !proposes habit b .yuc) = true := by
  decide

-- coverage: 3.2.151 | meaningExtension | Anger and ornament meanings propose yuc independently of root identity and transitivity before local precedence
theorem meaningExtension (u : Use) (b : Base) (h : b.sense = .anger ∨ b.sense = .ornament) :
    proposes u b .yuc = true ↔ u.present = true ∧ u.characteristic = true := by
  rcases h with h | h <;>
    simp [proposes, localTest, yucTest, angerOrOrnament, h]

end Panini.Batch.B046
