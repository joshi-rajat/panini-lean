import Std

/-!
# Affix selection in Aṣṭādhyāyī 3.4.48–67

Source for the conditions, contrasts and example readings is the Kāśikā,
3.4.47–67, including its comments on the scope of ktvā at 47 and 59.
https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/चतुर्थः_पादः
See also the Nyāsa on 48, 49, 62, 66 and 67 at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.48.htm
and the corresponding numbered pages. Numbering follows the project's
ashtadhyayi-com/data text (1ad4bfdf66bf73763e4be689d37382e46288bfe4).

Inputs are disambiguated analyses in the relevant verbal construction.
The functions report the local contribution of these rules. In particular
a failure here leaves independent licenses for ktvā untouched. No attempt
is made to parse words, compute kṛt allomorphs, or resolve competing rules.
-/

namespace Panini.Batch.B060

inductive Affix where
  | namul | ktva | tumun
  deriving DecidableEq, Repr

/-! ## 3.4.48–58. Sources of ṇamul with a nominal upapada

Object identifiers pick out referents, including groups. Two absent objects
do not count as one object. Case is supplied before optional compounding.
An apādāna analysis is separate from morphological case. Each input picks
one contextual reading, while several grammatical licenses may coexist.
-/

inductive CaseForm where
  | acc | inst | abl | loc | other
  deriving DecidableEq, Repr

inductive Role where
  | agent | object | instrument | source | activity | other
  deriving DecidableEq, Repr

inductive Root where
  | pid | rudh | krsDraw | krsPlough | vis | pat | pad | skand
  | asThrow | trs | dis | grah | han | tad | kr | bhu | other
  deriving DecidableEq, Repr

inductive Preverb where
  | bare | upa | aa | ati | anuPra | ava | other
  deriving DecidableEq, Repr

inductive Noun where
  | eye | brow | head | chest | nameWord | days (extra : Nat) | distance | other
  deriving DecidableEq, Repr

inductive Scene where
  | ordinary | closeContact | linearMeasure | haste | painThroughout
  | allTargets | repeatedAction
  deriving DecidableEq, Repr

structure Nominal where
  form : CaseForm
  noun : Noun := .other
  role : Role := .other
  root : Root := .other
  preverb : Preverb := .bare
  scene : Scene := .ordinary
  harmsLiving : Bool := false
  patient : Option Nat := none
  nextPatient : Option Nat := none
  beforeGap : Option Nat := none
  afterGap : Option Nat := none
  deriving Repr

def shared : Option Nat → Option Nat → Bool
  | some x, some y => decide (x = y)
  | _, _ => false

theorem shared_iff (a b : Option Nat) :
    shared a b = true ↔ ∃ i, a = some i ∧ b = some i := by
  cases a <;> cases b <;> simp [shared, eq_comm]

/-- The Kāśikā examples distinguish eye and brow from head. Use its
adhruva reading, also at https://ashtadhyayi.com/sutraani/3/4/54 .
The chest is included with the head for the painful treatment of 55. -/
def nonVital (n : Noun) : Bool := decide (n = .eye ∨ n = .brow)

def bodyPart (n : Noun) : Bool :=
  nonVital n || decide (n = .head ∨ n = .chest)

/-- The represented temporal measures are one or more days. -/
def dayMeasure : Noun → Bool
  | .days _ => true
  | _ => false

theorem dayMeasure_iff (n : Noun) : dayMeasure n = true ↔ ∃ i, n = .days i := by
  cases n <;> simp [dayMeasure]

inductive Reason where
  | injury | upa | proximity | length | hurriedSource | hurriedObject
  | limb | distress | distribution | interval | name
  deriving DecidableEq, Repr

/-- 49–51 share the case pair. Only 49 carries upa, distributed across
all three roots. The kṛṣ labels distinguish bhvādi (krsDraw) from
tudādi (krsPlough) as in the Nyāsa on 49. The glosses are mnemonic.
For 57 the supplied events immediately bracketing the gap are identified
by action type with its relevant participants, e.g. watering the same herd.
The asyati branch is restricted to the example with ati. -/
def enabled (x : Nominal) : Reason → Bool
  | .injury => decide (x.form = .inst) && x.harmsLiving && shared x.patient x.nextPatient
  | .upa => decide (x.form = .inst ∨ x.form = .loc) &&
      decide (x.preverb = .upa) && decide (x.root ∈ [Root.pid, .rudh, .krsDraw])
  | .proximity => decide (x.form = .inst ∨ x.form = .loc) && decide (x.scene = .closeContact)
  | .length => decide (x.form = .inst ∨ x.form = .loc) && decide (x.scene = .linearMeasure)
  | .hurriedSource => decide (x.scene = .haste ∧ x.role = .source)
  | .hurriedObject => decide (x.scene = .haste ∧ x.form = .acc)
  | .limb => decide (x.form = .acc) && nonVital x.noun
  | .distress => decide (x.form = .acc) && bodyPart x.noun && decide (x.scene = .painThroughout)
  | .distribution => decide (x.form = .acc) &&
      decide (x.root ∈ [Root.vis, .pat, .pad, .skand]) &&
      decide (x.scene = .allTargets ∨ x.scene = .repeatedAction)
  | .interval => decide (x.form = .acc) && dayMeasure x.noun &&
      decide ((x.preverb = .ati ∧ x.root = .asThrow) ∨ x.root = .trs) &&
      shared x.beforeGap x.afterGap
  | .name => decide (x.form = .acc ∧ x.noun = .nameWord) &&
      decide ((x.preverb = .aa ∧ x.root = .dis) ∨ (x.preverb = .bare ∧ x.root = .grah))

def reasons (x : Nominal) : List Reason :=
  [Reason.injury, .upa, .proximity, .length, .hurriedSource, .hurriedObject,
    .limb, .distress, .distribution, .interval, .name].filter (enabled x)

/-- Many grounds can contribute just one affix. -/
def nominalChoices (x : Nominal) : List Affix :=
  if (reasons x).isEmpty then [] else [.namul]

theorem nominalChoices_iff (x : Nominal) :
    Affix.namul ∈ nominalChoices x ↔ ∃ r, r ∈ reasons x := by
  unfold nominalChoices
  cases reasons x <;> simp

-- coverage: 3.4.48 | injury_iff | Instrumental and injury to a living being with a shared object referent.
theorem injury_iff (x : Nominal) :
    .injury ∈ reasons x ↔ x.form = .inst ∧ x.harmsLiving = true ∧
      ∃ i, x.patient = some i ∧ x.nextPatient = some i := by
  simp [reasons, enabled, shared_iff, and_assoc]

-- coverage: 3.4.49 | upa_iff | Requires upa with each of pīḍ, rudh and bhvādi kṛṣ in the instrumental or locative.
theorem upa_iff (x : Nominal) :
    .upa ∈ reasons x ↔ (x.form = .inst ∨ x.form = .loc) ∧ x.preverb = .upa ∧
      (x.root = .pid ∨ x.root = .rudh ∨ x.root = .krsDraw) := by
  simp [reasons, enabled, and_assoc]

-- coverage: 3.4.50 | proximity_iff | Close contact with instrumental or locative independently of root and prefix.
theorem proximity_iff (x : Nominal) :
    .proximity ∈ reasons x ↔
      (x.form = .inst ∨ x.form = .loc) ∧ x.scene = .closeContact := by
  simp [reasons, enabled]

-- coverage: 3.4.51 | length_iff | Linear measure with the same two cases, with no upa constraint.
theorem length_iff (x : Nominal) :
    .length ∈ reasons x ↔
      (x.form = .inst ∨ x.form = .loc) ∧ x.scene = .linearMeasure := by
  simp [reasons, enabled]

-- coverage: 3.4.52 | haste_source | In a source analysis the haste reading licenses ṇamul independently of case.
theorem haste_source (x : Nominal) (h : x.role = .source) :
    .hurriedSource ∈ reasons x ↔ x.scene = .haste := by
  simp [reasons, enabled, h]

-- coverage: 3.4.53 | haste_union | The accusative adds a route under haste even without the source role.
theorem haste_union (x : Nominal) :
    (.hurriedSource ∈ reasons x ∨ .hurriedObject ∈ reasons x) ↔
      x.scene = .haste ∧ (x.role = .source ∨ x.form = .acc) := by
  simp [reasons, enabled, and_or_left]

-- coverage: 3.4.54 | limb_iff | Eye and brow in the accusative qualify without pain in the four-part sample.
theorem limb_iff (x : Nominal) :
    .limb ∈ reasons x ↔ x.form = .acc ∧ (x.noun = .eye ∨ x.noun = .brow) := by
  simp [reasons, enabled, nonVital]

-- coverage: 3.4.55 | vital_extension | Head and chest newly qualify via complete affliction in the accusative.
theorem vital_extension (x : Nominal) (h : x.noun = .head ∨ x.noun = .chest) :
    (.limb ∈ reasons x ∨ .distress ∈ reasons x) ↔
      x.form = .acc ∧ x.scene = .painThroughout := by
  rcases h with h | h <;> simp [reasons, enabled, bodyPart, nonVital, h]

/-- The Kāśikā on 56 specifies what is repeated in the noncompound
realization. A compound directly conveys the chosen reading. -/
inductive Repetition where
  | neither | noun | verb
  deriving DecidableEq, Repr

def repetition (x : Nominal) (compound : Bool) : Option Repetition :=
  if .distribution ∈ reasons x then
    some (if compound then .neither else if x.scene = .allTargets then .noun else .verb)
  else none

-- coverage: 3.4.56 | distribution_iff | Four roots with accusative in distributive and repeated readings, with repetition site.
theorem distribution_iff (x : Nominal) :
    .distribution ∈ reasons x ↔
      x.form = .acc ∧ (x.root = .vis ∨ x.root = .pat ∨ x.root = .pad ∨ x.root = .skand) ∧
      (x.scene = .allTargets ∨ x.scene = .repeatedAction) := by
  simp [reasons, enabled, and_assoc]

theorem verb_repetition_iff (x : Nominal) :
    repetition x false = some .verb ↔
      x.form = .acc ∧ (x.root = .vis ∨ x.root = .pat ∨ x.root = .pad ∨ x.root = .skand) ∧
      x.scene = .repeatedAction := by
  cases h : x.scene <;> simp [repetition, distribution_iff, h, and_assoc]
  cases hr : x.root <;> simp [hr]

theorem target_repetition (x : Nominal) (h : .distribution ∈ reasons x)
    (ht : x.scene = .allTargets) :
    repetition x false = some .noun ∧ repetition x true = some .neither := by
  simp [repetition, h, ht]

-- coverage: 3.4.57 | interval_iff | Accusative day durations with ati-as or tṛṣ between occurrences of a shared activity.
theorem interval_iff (x : Nominal) :
    .interval ∈ reasons x ↔ x.form = .acc ∧ (∃ n, x.noun = .days n) ∧
      ((x.preverb = .ati ∧ x.root = .asThrow) ∨ x.root = .trs) ∧
      ∃ i, x.beforeGap = some i ∧ x.afterGap = some i := by
  simp [reasons, enabled, dayMeasure_iff, shared_iff, and_assoc]

-- coverage: 3.4.58 | name_iff | The lexical word nāman in the accusative with ā-diś or unprefixed grah.
theorem name_iff (x : Nominal) :
    .name ∈ reasons x ↔ x.form = .acc ∧ x.noun = .nameWord ∧
      ((x.preverb = .aa ∧ x.root = .dis) ∨ (x.preverb = .bare ∧ x.root = .grah)) := by
  simp [reasons, enabled, and_assoc]

/-- The herdsman's cows versus a different patient, drawing versus
ploughing, an ordinary lifted head versus one afflicted throughout,
a two-day gap versus a distance. -/
example :
    let cows : Nominal := {
      form := .inst, root := .han, preverb := .upa,
      harmsLiving := true, patient := some 1, nextPatient := some 1 }
    let draw : Nominal := { form := .loc, root := .krsDraw, preverb := .upa }
    let head : Nominal := { form := .acc, noun := .head }
    let days : Nominal := {
      form := .acc, noun := .days 1, preverb := .ati,
      root := .asThrow, beforeGap := some 2, afterGap := some 2 }
    nominalChoices cows = [.namul] ∧ nominalChoices { cows with patient := some 3 } = [] ∧
    nominalChoices draw = [.namul] ∧ nominalChoices { draw with root := .krsPlough } = [] ∧
    nominalChoices head = [] ∧ nominalChoices { head with scene := .painThroughout } = [.namul] ∧
    nominalChoices days = [.namul] ∧ nominalChoices { days with noun := .distance } = [] := by
  decide

example :
    let fight : Nominal := { form := .inst, root := .grah, scene := .closeContact }
    let measure : Nominal := {
      form := .loc, root := .krsDraw,
      preverb := .other, scene := .linearMeasure }
    let stick : Nominal := { form := .acc, root := .grah, scene := .haste }
    reasons fight = [.proximity] ∧ reasons measure = [.length] ∧
    reasons stick = [.hurriedObject] ∧ reasons { stick with scene := .ordinary } = [] ∧
    reasons { stick with noun := .nameWord } = [.hurriedObject, .name] ∧
    nominalChoices { stick with noun := .nameWord } = [.namul] := by
  decide

/-! ## 3.4.59–64. Paired ktvā and ṇamul

The voice sample uses nīcais and uccais. For an announcement, the
expected volume is contextual, so either mismatch can license the pair.
For tas we distinguish an actual suffix from a homophonous ending.
The nā and nāñ analyses follow the Kāśikā on 5.2.27,
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.27.htm .
The dhā examples are dvidhā and dvaidham. The booleans in a transition
say whether the named property held before and after the event.
-/

inductive Volume where
  | low | high
  deriving DecidableEq, Repr

inductive Base where
  | mukha | prstha | sarva | vi | nan | dvi | other
  deriving DecidableEq, Repr

inductive Ending where
  | tas | apparentTas | naa | naan | dha | dhamun | other
  deriving DecidableEq, Repr

inductive Adverb where
  | voice (actual : Volume) | tiryak | derived (base : Base) (ending : Ending)
  | tusnim | anvak | other
  deriving DecidableEq, Repr

inductive Use where
  | announcement (expected : Volume)
  | completion
  | transition (prior result : Bool)
  | response (desired performed : Nat)
  | other
  deriving DecidableEq, Repr

def changeForm (b : Base) (e : Ending) : Bool :=
  decide ((b = .vi ∧ e = .naa) ∨ (b = .nan ∧ e = .naan) ∨
    (b = .dvi ∧ (e = .dha ∨ e = .dhamun)))

def bothRoots (r : Root) : Bool := decide (r = .kr ∨ r = .bhu)

def pairEnabled (r : Root) : Adverb → Use → Bool
  | .voice v, .announcement expected => decide (r = .kr ∧ v ≠ expected)
  | .tiryak, u => decide (r = .kr ∧ u = .completion)
  | .derived b e, u => bothRoots r &&
      (decide (e = .tas ∧ (b = .mukha ∨ b = .prstha)) ||
        (changeForm b e && decide (u = .transition false true)))
  | .tusnim, _ => decide (r = .bhu)
  | .anvak, .response wanted actual => decide (r = .bhu ∧ wanted = actual)
  | _, _ => false

def paired (r : Root) (a : Adverb) (u : Use) : List Affix :=
  if pairEnabled r a u then [.ktva, .namul] else []

theorem paired_membership (r : Root) (a : Adverb) (u : Use) :
    Affix.ktva ∈ paired r a u ↔ Affix.namul ∈ paired r a u := by
  unfold paired
  split <;> simp

-- coverage: 3.4.59 | announcement_iff | In announcements with kṛ and either volume adverb the two volumes must differ.
theorem announcement_iff (r : Root) (actual expected : Volume) :
    .namul ∈ paired r (.voice actual) (.announcement expected) ↔
      r = .kr ∧ ((actual = .low ∧ expected = .high) ∨
                  (actual = .high ∧ expected = .low)) := by
  cases actual <;> cases expected <;> simp [paired, pairEnabled]

-- coverage: 3.4.60 | transverse_iff | Tiryak licenses the pair with kṛ in the completion sense only.
theorem transverse_iff (r : Root) (u : Use) :
    .ktva ∈ paired r .tiryak u ↔ r = .kr ∧ u = .completion := by
  simp [paired, pairEnabled]

-- coverage: 3.4.61 | tas_iff | Genuine tas on mukha and pṛṣṭha takes both roots without ordered pairing.
theorem tas_iff (r : Root) (b : Base) (u : Use) :
    .namul ∈ paired r (.derived b .tas) u ↔
      (r = .kr ∨ r = .bhu) ∧ (b = .mukha ∨ b = .prstha) := by
  simp [paired, pairEnabled, bothRoots, changeForm]

-- coverage: 3.4.62 | change_iff | Four non-tas analyses in nā or dhā families require a previously absent property.
theorem change_iff (r : Root) (b : Base) (e : Ending) (u : Use) (h : e ≠ .tas) :
    .ktva ∈ paired r (.derived b e) u ↔
      (r = .kr ∨ r = .bhu) ∧
      ((b = .vi ∧ e = .naa) ∨ (b = .nan ∧ e = .naan) ∨
        (b = .dvi ∧ (e = .dha ∨ e = .dhamun))) ∧
      u = .transition false true := by
  simp [paired, pairEnabled, bothRoots, changeForm, h]

-- coverage: 3.4.63 | silence_iff | Tūṣṇīm drops kṛ from the inherited pair of roots and keeps bhū.
theorem silence_iff (r : Root) (u : Use) :
    .namul ∈ paired r .tusnim u ↔ r = .bhu := by
  simp [paired, pairEnabled]

-- coverage: 3.4.64 | agreement_iff | Anvak with bhū in responses matching a desired action identifier.
theorem agreement_iff (r : Root) (wanted actual : Nat) :
    .ktva ∈ paired r .anvak (.response wanted actual) ↔
      r = .bhu ∧ wanted = actual := by
  simp [paired, pairEnabled]

example :
    paired .kr (.voice .low) (.announcement .high) = [.ktva, .namul] ∧
    paired .kr .tiryak .other = [] ∧
    paired .kr (.derived .mukha .apparentTas) .other = [] ∧
    paired .bhu (.derived .sarva .tas) .other = [] ∧
    paired .kr (.derived .nan .naan) (.transition true true) = [] ∧
    paired .bhu (.derived .dvi .dhamun) (.transition false true) = [.ktva, .namul] ∧
    paired .kr .tusnim .other = [] ∧ paired .bhu .anvak (.response 0 1) = [] := by
  decide

/-! ## 3.4.65–66. The infinitive

The ten lexical governors are indexed by root, including prefixed
examples such as ārabhate and prakramate. The existential sample is
asti, bhavati and vidyate, with their existential use supplied. For
the alam group, the reading must express sufficient capacity. Ornament,
a mere quantity, and ability without a sufficiency judgment are separated
as in the Kāśikā and Nyāsa on 3.4.66.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.66.htm
-/

inductive Governor where
  | sak | dhrs | jna | gla | ghat | rabh | labh | kram | sah | arh
  | asRoot | bhu | vid | alam | paryapta | parayati | other
  deriving DecidableEq, Repr

inductive Reading where
  | existence | capacity | ornament | quantity | other
  deriving DecidableEq, Repr

def verbal (g : Governor) (s : Reading) : Bool :=
  decide (g ∈ [Governor.sak, .dhrs, .jna, .gla, .ghat, .rabh, .labh, .kram, .sah, .arh]) ||
  (decide (s = .existence) && decide (g ∈ [Governor.asRoot, .bhu, .vid]))

def sufficient (g : Governor) (s : Reading) (enough : Bool) : Bool :=
  decide (g ∈ [Governor.alam, .paryapta, .parayati]) && decide (s = .capacity) && enough

/-- The target verb is retained separately from the governor. -/
def infinitive (target : Root) (g : Governor) (s : Reading) (enough : Bool) :
    Option (Root × Affix) :=
  if verbal g s || sufficient g s enough then some (target, .tumun) else none

-- coverage: 3.4.65 | verbal_infinitive_iff | Ten governing roots and three existential uses license tumun on any represented target.
theorem verbal_infinitive_iff (t : Root) (g : Governor) (s : Reading) (enough : Bool)
    (h : g ≠ .alam ∧ g ≠ .paryapta ∧ g ≠ .parayati) :
    infinitive t g s enough = some (t, .tumun) ↔
      (g = .sak ∨ g = .dhrs ∨ g = .jna ∨ g = .gla ∨ g = .ghat ∨
       g = .rabh ∨ g = .labh ∨ g = .kram ∨ g = .sah ∨ g = .arh) ∨
      (s = .existence ∧ (g = .asRoot ∨ g = .bhu ∨ g = .vid)) := by
  cases g <;> simp [infinitive, verbal, sufficient] at h ⊢

-- coverage: 3.4.66 | capacity_infinitive_iff | Alam, paryāpta and pārayati require capacity and sufficiency together.
theorem capacity_infinitive_iff (t : Root) (g : Governor) (s : Reading) (enough : Bool)
    (h : g = .alam ∨ g = .paryapta ∨ g = .parayati) :
    infinitive t g s enough = some (t, .tumun) ↔ s = .capacity ∧ enough = true := by
  rcases h with h | h | h <;> simp [infinitive, verbal, sufficient, h]

example :
    infinitive .kr .vid .existence false = some (.kr, .tumun) ∧
    infinitive .kr .vid .other false = none ∧
    infinitive .kr .alam .ornament false = none ∧
    infinitive .kr .paryapta .quantity true = none ∧
    infinitive .kr .alam .capacity true = some (.kr, .tumun) := by
  decide

/-! ## 3.4.67. Agent as the unmarked kṛt reading

A derivational statement supplies zero or more explicit readings.
The empty list denotes no specification. The default fills that gap only.
This models the Kāśikā's completion of an underspecified statement,
without predicting the explicit readings of particular suffixes.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.67.htm
-/

inductive Kind where
  | krt | other
  deriving DecidableEq, Repr

def complete : Kind → List Role → List Role
  | .krt, [] => [.agent]
  | _, rs => rs

-- coverage: 3.4.67 | complete_iff | Supplies agent only for an otherwise unspecified kṛt statement and preserves explicit readings.
theorem complete_iff (k : Kind) (rs : List Role) (r : Role) :
    r ∈ complete k rs ↔ r ∈ rs ∨ (k = .krt ∧ rs = [] ∧ r = .agent) := by
  cases k <;> cases rs <;> simp [complete]

theorem complete_idempotent (k : Kind) (rs : List Role) :
    complete k (complete k rs) = complete k rs := by
  cases k <;> cases rs <;> rfl

example : complete .krt [] = [.agent] ∧ complete .krt [.instrument] = [.instrument] ∧
    complete .other [] = [] := by
  decide

end Panini.Batch.B060
