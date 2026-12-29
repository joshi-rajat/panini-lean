import Panini.RuleExact
import Panini.Table

/-!
# Edits at an aṅga boundary, 7.3.101–106 and 108–120

The queries are local. The left input is the last sound of the current
aṅga and the grammatical history consulted by these prescriptions.
The suffix analysis distinguishes its operative identity from its
pronounced sounds and retained markers. The sounds on the right use
the basic Śivasūtra inventory, ignoring vowel length, since only
consonant onset is tested. Thus the y of the replacement in vṛkṣāya
can count for 102. Sup includes its effective substitutes.
The distinctions between case slots are quotiented only where these
rules cannot tell them apart. In particular os covers both dual uses,
ṭā is the instrumental singular and ṅi the locative singular.
Upstream assignments such as nadī and sarvanāmasthāna are supplied
for the branch in question. The predicates do not decide whether a
query's combination of grammatical features is independently realizable.
The shortening rule 107 itself is outside these certificates. Its output
provenance is distinguished where necessary for 108.

Each certificate tests a proposal for one rule before general resolution
of conflicts. Thus a more specific provision can override an independently
licensed general edit. See also the intersection theorem for 102–103.
The output records the entire local instruction, including its target.
Consecutive operations such as the augmentation of a locative substitute
and the eventual vowel coalescence are separate steps.

Kāśikā, with Nyāsa on 7.3.109 for the Vedic option, on 7.3.115
for the non-pronominal reading and on 7.3.116–117 for the special
locative provisions. The alternative readings reported there that
dispense with 115 or combine 118–119 are not used here.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.109.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.117.htm
-/

namespace Panini.Certified.VowelStrength

inductive Last where
  | a | aa | i | ii | u | uu | vocalicR | vocalicL | other
  deriving DecidableEq

inductive Origin where
  | ap | restoredAp | shortened107 | other
  deriving DecidableEq

inductive Designation where
  | nadi | ghi | neither
  deriving DecidableEq

inductive Lexeme where
  | dvitIyaF | trtIyaF | niRoot | other
  deriving DecidableEq

inductive Gender where
  | masculine | feminine | neuter
  deriving DecidableEq

inductive Singular where
  | sambuddhi | ta | ngi | other
  deriving DecidableEq

inductive Dual where
  | os | other
  deriving DecidableEq

inductive Plural where
  | jas | other
  deriving DecidableEq

inductive Ending where
  | sg (id : Singular) | du (id : Dual) | pl (id : Plural)
  | sarvadhatuka | other
  deriving DecidableEq

/-- A graded liquid has the a of guṇa followed by its liquid.
The named augments are ṭ-marked and therefore added at the start. -/
inductive Replacement where
  | a | aa | e | o | ar | al
  deriving DecidableEq

inductive Augment where
  | atLong | yat | syat
  deriving DecidableEq

inductive Substitute where
  | amLong | au | naLong
  deriving DecidableEq

/-- Independent fields allow malformed, partial and excessive proposals
as negative queries. No field filled means no instruction from this rule. -/
structure Edit where
  stemLast : Option Replacement := none
  beforeSuffix : Option Augment := none
  suffix : Option Substitute := none
  deriving DecidableEq

def change (x : Replacement) : Edit := { stemLast := some x }
def prepose (x : Augment) : Edit := { beforeSuffix := some x }
def replace (x : Substitute) : Edit := { suffix := some x }
def pass : Edit := {}

structure Query where
  last : Last
  ending : Ending
  proposed : Edit
  right : List Sound := []
  markers : List Sound := []
  history : Origin := .other
  classOfStem : Designation := .neither
  lexeme : Lexeme := .other
  gender : Gender := .masculine
  sarvanaman : Bool := false
  sarvanamasthana : Bool := false
  vedic : Bool := false

private def initial (group : List Sound) (q : Query) : Bool :=
  q.right.head?.any group.contains

def Begins (p : Sound → Prop) (q : Query) : Prop :=
  ∃ x t, q.right = x :: t ∧ p x

private theorem initial_iff (group : List Sound) (p : Sound → Prop)
    (h : ∀ x, x ∈ group ↔ p x) (q : Query) :
    initial group q = true ↔ Begins p q := by
  unfold initial Begins
  cases q.right <;> simp [List.contains_iff_mem, h]

def Yan (x : Sound) : Prop :=
  x ∈ [Sound.y, .v, .r, .l, .«ñ», .m, .«ṅ», .«ṇ», .n, .jh, .bh]

def Jhal (x : Sound) : Prop :=
  x ∉ [Sound.a, .i, .u, .«ṛ», .«ḷ», .e, .o, .ai, .au,
       .y, .v, .r, .l, .«ñ», .m, .«ṅ», .«ṇ», .n]

private theorem yan_iff (q : Query) :
    initial (decode .y 8) q = true ↔ Begins Yan q := by
  apply initial_iff
  intro x
  unfold Yan
  cases x <;> decide

private theorem jhal_iff (q : Query) :
    initial (decode .jh 14) q = true ↔ Begins Jhal q := by
  apply initial_iff
  intro x
  unfold Jhal
  cases x <;> decide

private def sup : Ending → Bool
  | .sarvadhatuka | .other => false
  | _ => true

def Sup (s : Ending) : Prop :=
  (∃ k, s = .sg k) ∨ (∃ k, s = .du k) ∨ ∃ k, s = .pl k

private theorem sup_iff (s : Ending) : sup s = true ↔ Sup s := by
  cases s <;> simp [sup, Sup]

private def plural : Ending → Bool
  | .pl _ => true
  | _ => false

private theorem plural_iff (s : Ending) : plural s = true ↔ ∃ k, s = .pl k := by
  cases s <;> simp [plural]

private def longA (q : Query) : Bool :=
  q.last == .a && initial (decode .y 8) q && q.proposed == change .aa

def verbal (q : Query) : Bool := q.ending == .sarvadhatuka && longA q

def verbalSpec (q : Query) : Prop :=
  q.ending = .sarvadhatuka ∧ q.last = .a ∧ Begins Yan q ∧
    q.proposed = { stemLast := some .aa }

-- coverage: 7.3.101 | exactVerbal | Replace aṅga-final short a by ā before a yaÑ-initial sārvadhātuka.
-- reading: 7.3.101 | exactVerbal | First Kāśikā reading with sārvadhātuka carried forward, without a separate tiṅ restriction | Current final, suffix class and sounds, proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactVerbal : RuleExact "7.3.101" verbal verbalSpec := by
  constructor
  · intro q
    simp [verbal, longA, verbalSpec, change, yan_iff, and_assoc]
  · exact ⟨{last := .a, ending := .sarvadhatuka, right := [.m,.i], proposed := change .aa}, by decide⟩
  · exact ⟨{last := .a, ending := .sarvadhatuka, right := [.t,.i], proposed := change .aa}, by decide⟩

def nominal (q : Query) : Bool := sup q.ending && longA q

def nominalSpec (q : Query) : Prop :=
  Sup q.ending ∧ q.last = .a ∧ Begins Yan q ∧
    q.proposed = { stemLast := some .aa }

private def bhyam : Query :=
  {last := .a, ending := .du .other, right := [.bh,.y,.a,.m], proposed := change .aa}

-- coverage: 7.3.102 | exactNominal | Extend short a to ā before a yaÑ-initial sup, including effective substitutes.
-- reading: 7.3.102 | exactNominal | Kāśikā carries a, lengthening and yaÑ from 7.3.101, before the special plural provision | Current final, nominal ending analysis, effective sounds and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactNominal : RuleExact "7.3.102" nominal nominalSpec := by
  constructor
  · intro q
    simp [nominal, longA, nominalSpec, change, yan_iff, sup_iff, and_assoc]
  · exact ⟨bhyam, by decide⟩
  · exact ⟨{bhyam with last := .i}, by decide⟩

def pluralE (q : Query) : Bool :=
  plural q.ending && q.last == .a && initial (decode .jh 14) q &&
    q.proposed == change .e

def pluralSpec (q : Query) : Prop :=
  (∃ k, q.ending = .pl k) ∧ q.last = .a ∧ Begins Jhal q ∧
    q.proposed = { stemLast := some .e }

private def bhyas : Query :=
  {last := .a, ending := .pl .other, right := [.bh,.y,.a,.s], proposed := change .e}

-- coverage: 7.3.103 | exactPlural | Replace short final a by e precisely before a jhaL-initial plural sup.
-- reading: 7.3.103 | exactPlural | Kāśikā inherits sup and short a, replacing the yaÑ environment and lengthening of 7.3.102 | Current final, suffix class, number, effective sounds and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactPlural : RuleExact "7.3.103" pluralE pluralSpec := by
  constructor
  · intro q
    simp [pluralE, pluralSpec, change, jhal_iff, plural_iff, and_assoc]
  · exact ⟨bhyas, by decide⟩
  · exact ⟨{bhyam with proposed := change .e}, by decide⟩

/-- Exactly the two stops in row 8 can open a shared environment.
No assumption of a realizable Sanskrit suffix is needed for this bound. -/
theorem sharedInitial (q : Query) :
    (nominal {q with proposed := change .aa} = true ∧
      pluralE {q with proposed := change .e} = true) ↔
    q.last = .a ∧ (∃ k, q.ending = .pl k) ∧ Begins (fun x => x = .jh ∨ x = .bh) q := by
  rw [exactNominal.iff_spec, exactPlural.iff_spec]
  have common (x : Sound) : Yan x ∧ Jhal x ↔ x = .jh ∨ x = .bh := by
    unfold Yan Jhal
    cases x <;> decide
  simp only [nominalSpec, pluralSpec, Begins, change, and_true]
  constructor
  · rintro ⟨⟨_, ha, x, t, h, hx⟩, he, _, onset, u, hy, hj⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj (h.symm.trans hy)
    exact ⟨ha,he,x,t,h,(common _).mp ⟨hx,hj⟩⟩
  · rintro ⟨ha, he, x, t, h, hx⟩
    obtain ⟨hy,hj⟩ := (common x).mpr hx
    exact ⟨⟨.inr (.inr he),ha,x,t,h,hy⟩,he,ha,x,t,h,hj⟩

theorem bhyasOverlap :
    nominal {bhyas with proposed := change .aa} = true ∧
    pluralE bhyas = true ∧ pluralE {bhyam with proposed := change .e} = false ∧
    nominal {bhyas with right := [.s,.u], proposed := change .aa} = false ∧
    pluralE {bhyas with right := [.s,.u]} = true := by decide

def dualE (q : Query) : Bool :=
  q.last == .a && q.ending == .du .os && q.proposed == change .e

def dualSpec (q : Query) : Prop :=
  q.last = .a ∧ q.ending = .du .os ∧ q.proposed = {stemLast := some .e}

private def os : Query :=
  {last := .a, ending := .du .os, right := [.o,.s], proposed := change .e}

-- coverage: 7.3.104 | exactDual | Replace short final a by e before either genitive or locative dual os.
-- reading: 7.3.104 | exactDual | Kāśikā retains e from 7.3.103 without the jhaL or plural tests | Current final, effective os identity and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactDual : RuleExact "7.3.104" dualE dualSpec := by
  constructor
  · intro q
    simp [dualE, dualSpec, change, and_assoc]
  · exact ⟨os, by decide⟩
  · exact ⟨{bhyam with proposed := change .e}, by decide⟩

/-- The ā must actually be āP. A lengthened reflex of a shortened
āP does not regain this status (Kāśikā on 105 and 113). -/
private def live (q : Query) : Bool := q.history == .ap && q.last == .aa

def Ap (q : Query) : Prop := q.last = .aa ∧ q.history = .ap

private theorem live_iff (q : Query) : live q = true ↔ Ap q := by
  simp [live, Ap, and_comm]

private def feminineE (q : Query) : Bool := live q && q.proposed == change .e

def apE (q : Query) : Bool := [.sg .ta, .du .os].contains q.ending && feminineE q

def apSpec (q : Query) : Prop :=
  (q.ending = .sg .ta ∨ q.ending = .du .os) ∧
    Ap q ∧ q.proposed = {stemLast := some .e}

private def apOs : Query :=
  {os with last := .aa, history := .ap, gender := .feminine}

-- coverage: 7.3.105 | exactAp | Replace the ā of āP by e before instrumental singular ṭā or dual os.
-- reading: 7.3.105 | exactAp | Kāśikā reads āṅ as instrumental singular and carries os, excluding bare ā and secondary lengthening | Current final, affix provenance, effective ending and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactAp : RuleExact "7.3.105" apE apSpec := by
  constructor
  · intro q
    simp [apE, apSpec, feminineE, live_iff, change, List.contains_iff_mem]
  · exact ⟨apOs, by decide⟩
  · exact ⟨{apOs with history := .restoredAp}, by decide⟩

def addressE (q : Query) : Bool := q.ending == .sg .sambuddhi && feminineE q

def addressSpec (q : Query) : Prop :=
  q.ending = .sg .sambuddhi ∧ Ap q ∧ q.proposed = {stemLast := some .e}

private def address : Query :=
  {apOs with ending := .sg .sambuddhi, right := [.s]}

-- coverage: 7.3.106 | exactAddress | License e for final āP at the singular vocative.
-- reading: 7.3.106 | exactAddress | Kāśikā carries āP and e before the competing shortening provision of 7.3.107 | Effective sambuddhi status, current final, affix provenance and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactAddress : RuleExact "7.3.106" addressE addressSpec := by
  constructor
  · intro q
    simp [addressE, addressSpec, feminineE, live_iff, change]
  · exact ⟨address, by decide⟩
  · exact ⟨{address with history := .other}, by decide⟩

/-! ## The Vedic option in the following sup rules

Nyāsa at 7.3.109 takes the Vedic option from 7.3.107 onward,
illustrating its scope even with the instrumental of 120. Passing
records the non-application branch only in an applicable environment.
The test for the correct environment is outside this choice. -/

private def offer (q : Query) (choices : List Edit) : Bool :=
  (if q.vedic then pass :: choices else choices).contains q.proposed

def Optionally (q : Query) (edit : Edit) : Prop :=
  q.proposed = edit ∨ q.vedic = true ∧ q.proposed = pass

private theorem offer_iff (q : Query) (edit : Edit) :
    offer q [edit] = true ↔ Optionally q edit := by
  cases h : q.vedic <;> simp [offer, Optionally, h, List.contains_iff_mem, or_comm]

/-- Guṇa under the short-vowel qualification and 1.1.3.
Only short ik has a target. The liquid continuations are included. -/
private def grade : Last → Option Replacement
  | .i => some .e
  | .u => some .o
  | .vocalicR => some .ar
  | .vocalicL => some .al
  | _ => none

def Grade (x : Last) (r : Replacement) : Prop :=
  (x = .i ∧ r = .e) ∨ (x = .u ∧ r = .o) ∨
  (x = .vocalicR ∧ r = .ar) ∨ (x = .vocalicL ∧ r = .al)

private theorem grade_iff (x : Last) (r : Replacement) :
    grade x = some r ↔ Grade x r := by
  cases x <;> simp [Grade, grade, eq_comm]

private def strengthen (q : Query) : Bool :=
  (grade q.last).any fun r => offer q [change r]

def Graded (q : Query) : Prop :=
  ∃ r, Grade q.last r ∧ Optionally q {stemLast := some r}

private theorem strengthen_iff (q : Query) : strengthen q = true ↔ Graded q := by
  simp only [strengthen, Graded, ← grade_iff]
  cases grade q.last <;> simp [offer_iff, change]

def addressGrade (q : Query) : Bool :=
  q.ending == .sg .sambuddhi && q.history != .shortened107 && strengthen q

def addressGradeSpec (q : Query) : Prop :=
  q.ending = .sg .sambuddhi ∧ q.history ≠ .shortened107 ∧ Graded q

private def agni : Query :=
  {last := .i, ending := .sg .sambuddhi, classOfStem := .ghi, right := [.s], proposed := change .e}

-- coverage: 7.3.108 | exactAddressGrade | Apply guṇa to a short ik before sambuddhi, except the shortening introduced by 7.3.107.
-- reading: 7.3.108 | exactAddressGrade | Kāśikā protects the immediately preceding shortening and Nyāsa at 7.3.109 allows Vedic non-application | Final, shortening history, effective ending, register and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactAddressGrade : RuleExact "7.3.108" addressGrade addressGradeSpec := by
  constructor
  · intro q
    simp [addressGrade, addressGradeSpec, strengthen_iff, and_assoc]
  · exact ⟨agni, by decide⟩
  · exact ⟨{agni with history := .shortened107, classOfStem := .nadi}, by decide⟩

def jasGrade (q : Query) : Bool := q.ending == .pl .jas && strengthen q

def jasSpec (q : Query) : Prop := q.ending = .pl .jas ∧ Graded q

private def jas : Query := {agni with ending := .pl .jas, right := [.a,.s]}

-- coverage: 7.3.109 | exactJas | Give short final ik its guṇa before nominative plural jas.
-- reading: 7.3.109 | exactJas | Kāśikā carries short and guṇa, with the Vedic variant explained by Nyāsa | Current final, effective ending, register and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactJas : RuleExact "7.3.109" jasGrade jasSpec := by
  constructor
  · intro q
    simp [jasGrade, jasSpec, strengthen_iff]
  · exact ⟨{jas with proposed := pass, vedic := true}, by decide⟩
  · exact ⟨{jas with proposed := pass}, by decide⟩

def liquidGrade (q : Query) : Bool :=
  (q.ending == .sg .ngi || q.sarvanamasthana) && q.last == .vocalicR && strengthen q

def liquidSpec (q : Query) : Prop :=
  (q.ending = .sg .ngi ∨ q.sarvanamasthana = true) ∧
    q.last = .vocalicR ∧ Optionally q {stemLast := some .ar}

private def loc : Query :=
  {agni with ending := .sg .ngi, right := [.i], markers := [.«ṅ»], proposed := replace .au}

-- coverage: 7.3.110 | exactLiquid | Replace final ṛ by ar before locative singular ṅi or a sarvanāmasthāna.
-- reading: 7.3.110 | exactLiquid | Kāśikā with Nyāsa, ṛ is the short liquid here and the Vedic option applies | Current final, effective suffix and designation, register and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactLiquid : RuleExact "7.3.110" liquidGrade liquidSpec := by
  constructor
  · intro q
    cases h : q.last <;>
      simp [liquidGrade, liquidSpec, strengthen, h, grade, offer_iff, change, and_assoc]
  · exact ⟨{loc with last := .vocalicR, classOfStem := .neither, proposed := change .ar}, by decide⟩
  · exact ⟨{loc with last := .vocalicR, classOfStem := .neither, proposed := change .a}, by decide⟩

private def ngit (q : Query) : Bool := sup q.ending && q.markers.contains .«ṅ»

def NgitSup (q : Query) : Prop := Sup q.ending ∧ .«ṅ» ∈ q.markers

private theorem ngit_iff (q : Query) : ngit q = true ↔ NgitSup q := by
  simp [ngit, NgitSup, sup_iff, List.contains_iff_mem]

private def shortIU (x : Last) : Bool := [Last.i,.u].contains x

def ShortIU (x : Last) : Prop := x = .i ∨ x = .u

private theorem short_iff (x : Last) : shortIU x = true ↔ ShortIU x := by
  simp [shortIU, ShortIU, List.contains_iff_mem]

private def ghi (q : Query) : Bool := q.classOfStem == .ghi && shortIU q.last

def Ghi (q : Query) : Prop := q.classOfStem = .ghi ∧ ShortIU q.last

private theorem ghi_iff (q : Query) : ghi q = true ↔ Ghi q := by
  simp [ghi, Ghi, short_iff]

def ghiGrade (q : Query) : Bool := ngit q && ghi q && strengthen q

def ghiSpec (q : Query) : Prop :=
  NgitSup q ∧ q.classOfStem = .ghi ∧
    ((q.last = .i ∧ Optionally q (change .e)) ∨
     (q.last = .u ∧ Optionally q (change .o)))

private def dat : Query :=
  {agni with ending := .sg .other, right := [.e], markers := [.«ṅ»]}

-- coverage: 7.3.111 | exactGhiGrade | Give the short i or u of a ghi stem its guṇa before a ṅit sup.
-- reading: 7.3.111 | exactGhiGrade | Kāśikā explicitly retains sup, Vedic option per Nyāsa at 7.3.109, before special locative treatment | Ghi designation, final, suffix class and markers, register and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactGhiGrade : RuleExact "7.3.111" ghiGrade ghiSpec := by
  constructor
  · intro q
    cases h : q.last <;>
      simp [ghiGrade, ngit_iff, ghi_iff, Ghi, ShortIU, ghiSpec, h, strengthen, grade, offer_iff, and_assoc]
  · exact ⟨dat, by decide⟩
  · exact ⟨{dat with ending := .sarvadhatuka}, by decide⟩

/-- Nadī includes short i and u when 1.4.6 assigns that designation.
The designation itself is supplied on the selected branch. -/
private def nadi (q : Query) : Bool :=
  q.classOfStem == .nadi && [Last.i,.ii,.u,.uu].contains q.last

def Nadi (q : Query) : Prop :=
  q.classOfStem = .nadi ∧ (q.last = .i ∨ q.last = .ii ∨ q.last = .u ∨ q.last = .uu)

private theorem nadi_iff (q : Query) : nadi q = true ↔ Nadi q := by
  simp [nadi, Nadi, List.contains_iff_mem]

def augmentNadi (q : Query) : Bool := ngit q && nadi q && offer q [prepose .atLong]

def nadiSpec (q : Query) : Prop :=
  NgitSup q ∧ Nadi q ∧ Optionally q {beforeSuffix := some .atLong}

private def kumari : Query :=
  {dat with last := .ii, classOfStem := .nadi, gender := .feminine, proposed := prepose .atLong}

-- coverage: 7.3.112 | exactNadi | Add āṭ at the start of a ṅit sup after a nadī stem.
-- reading: 7.3.112 | exactNadi | Kāśikā with inherited ṅit sup, augment of the following suffix and Vedic option per Nyāsa | Nadī designation, final, suffix class and markers, register and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactNadi : RuleExact "7.3.112" augmentNadi nadiSpec := by
  constructor
  · intro q
    simp [augmentNadi, ngit_iff, nadi_iff, nadiSpec, offer_iff, prepose, and_assoc]
  · exact ⟨kumari, by decide⟩
  · exact ⟨{kumari with proposed := change .aa}, by decide⟩

private def afterAp (q : Query) : Bool := ngit q && live q

def augmentAp (q : Query) : Bool := afterAp q && offer q [prepose .yat]

def augmentApSpec (q : Query) : Prop :=
  NgitSup q ∧ Ap q ∧ Optionally q {beforeSuffix := some .yat}

private def mala : Query :=
  {dat with last := .aa, history := .ap, classOfStem := .neither,
            gender := .feminine, proposed := prepose .yat}

-- coverage: 7.3.113 | exactApAugment | Add yāṭ to the start of a ṅit sup after āP.
-- reading: 7.3.113 | exactApAugment | Kāśikā excludes ā restored by lengthening, Vedic option per Nyāsa, before the special pronoun provision | Final and provenance, suffix class and markers, register and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactApAugment : RuleExact "7.3.113" augmentAp augmentApSpec := by
  constructor
  · intro q
    simp [augmentAp, afterAp, ngit_iff, live_iff, augmentApSpec, offer_iff, prepose, and_assoc]
  · exact ⟨mala, by decide⟩
  · exact ⟨{mala with history := .restoredAp}, by decide⟩

def shortenAndAugment : Edit := {prepose .syat with stemLast := some .a}

def pronoun (q : Query) : Bool :=
  afterAp q && q.sarvanaman && offer q [shortenAndAugment]

def pronounSpec (q : Query) : Prop :=
  NgitSup q ∧ Ap q ∧ q.sarvanaman = true ∧
    Optionally q {stemLast := some .a, beforeSuffix := some .syat}

private def sarva : Query :=
  {mala with sarvanaman := true, proposed := shortenAndAugment}

-- coverage: 7.3.114 | exactPronoun | Shorten sarvanāman-final āP and prepose syāṭ to the ṅit sup as one instruction.
-- reading: 7.3.114 | exactPronoun | Kāśikā retains āP and links both edits, with Vedic non-application per Nyāsa | Sarvanāman designation, final and provenance, suffix class and markers, register and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactPronoun : RuleExact "7.3.114" pronoun pronounSpec := by
  constructor
  · intro q
    simp [pronoun, afterAp, ngit_iff, live_iff, pronounSpec, offer_iff,
      shortenAndAugment, prepose, and_assoc]
  · exact ⟨sarva, by decide⟩
  · exact ⟨{sarva with proposed := prepose .syat}, by decide⟩

def ordinals (q : Query) : Bool :=
  afterAp q && !q.sarvanaman && [Lexeme.dvitIyaF,.trtIyaF].contains q.lexeme &&
    offer q [shortenAndAugment, prepose .yat]

def ordinalsSpec (q : Query) : Prop :=
  NgitSup q ∧ Ap q ∧ q.sarvanaman = false ∧
    (q.lexeme = .dvitIyaF ∨ q.lexeme = .trtIyaF) ∧
    (Optionally q {stemLast := some .a, beforeSuffix := some .syat} ∨
      q.proposed = {beforeSuffix := some .yat})

private def second : Query := {mala with lexeme := .dvitIyaF}

-- coverage: 7.3.115 | exactOrdinals | On dvitīyā and tṛtīyā allow paired shortening and syāṭ or the regular yāṭ before a ṅit sup.
-- reading: 7.3.115 | exactOrdinals | Kāśikā and Nyāsa's non-pronominal reading, preserving both alternatives and Vedic non-application | Lexeme and designation, final and provenance, suffix class and markers, register and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactOrdinals : RuleExact "7.3.115" ordinals ordinalsSpec := by
  constructor
  · intro q
    cases h : q.vedic <;>
      simp [ordinals, afterAp, ngit_iff, live_iff, ordinalsSpec, offer, h, Optionally,
        List.contains_iff_mem, shortenAndAugment, prepose, and_assoc, or_assoc, or_comm, or_left_comm]
  · exact ⟨{second with proposed := shortenAndAugment}, by decide⟩
  · exact ⟨{second with proposed := change .a}, by decide⟩

theorem secondHasBoth : ordinals second = true ∧
    ordinals {second with proposed := shortenAndAugment} = true ∧
    ordinals {second with proposed := prepose .syat} = false := by decide

/-! ## Locative and instrumental replacements

The general prescription in 116 includes a short nadī. Nyāsa
explains the repetition in 117 as securing ām against the later au.
For 118 the certificate asks precisely when the *standalone* au
instruction survives on the Kāśikā's two-sūtra division. The ghi
instruction instead makes two linked changes, even for feminine ghi. -/

private def longAm (q : Query) : Bool :=
  q.ending == .sg .ngi && offer q [replace .amLong]

private theorem longAm_iff (q : Query) :
    longAm q = true ↔ q.ending = .sg .ngi ∧ Optionally q {suffix := some .amLong} := by
  simp [longAm, offer_iff, replace]

def locAm (q : Query) : Bool :=
  (nadi q || live q || (q.lexeme == .niRoot && q.last == .ii)) && longAm q

def locAmSpec (q : Query) : Prop :=
  (Nadi q ∨ Ap q ∨ (q.lexeme = .niRoot ∧ q.last = .ii)) ∧
    q.ending = .sg .ngi ∧ Optionally q {suffix := some .amLong}

private def senani : Query :=
  {loc with last := .ii, classOfStem := .neither, lexeme := .niRoot, proposed := replace .amLong}

-- coverage: 7.3.116 | exactLocAm | Substitute ām for locative singular ṅi after nadī, āP or nī.
-- reading: 7.3.116 | exactLocAm | Kāśikā and Nyāsa take ṅeḥ as the locative, including stems ending in the root nī, with Vedic option | Final, lexical member, provenance, nadī status, effective ending, register and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactLocAm : RuleExact "7.3.116" locAm locAmSpec := by
  constructor
  · intro q
    simp [locAm, locAmSpec, longAm_iff, live_iff, nadi_iff, or_assoc]
  · exact ⟨senani, by decide⟩
  · exact ⟨{senani with ending := .sg .other, right := [.e]}, by decide⟩

def shortAm (q : Query) : Bool := shortIU q.last && nadi q && longAm q

def shortAmSpec (q : Query) : Prop :=
  ShortIU q.last ∧ q.classOfStem = .nadi ∧ q.ending = .sg .ngi ∧
    Optionally q {suffix := some .amLong}

private def mati : Query :=
  {loc with gender := .feminine, classOfStem := .nadi, proposed := replace .amLong}

-- coverage: 7.3.117 | exactShortAm | Secure locative ṅi to ām specifically after short i or u with nadī designation.
-- reading: 7.3.117 | exactShortAm | Kāśikā retains nadī and Nyāsa explains the special prescription against 7.3.118, with Vedic option | Final, selected designation, effective ending, register and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactShortAm : RuleExact "7.3.117" shortAm shortAmSpec := by
  constructor
  · intro q
    cases h : q.last <;>
      simp [shortAm, shortAmSpec, short_iff, ShortIU, nadi_iff, Nadi, h, longAm_iff, and_assoc]
  · exact ⟨mati, by decide⟩
  · exact ⟨{mati with classOfStem := .ghi}, by decide⟩

def plainAu (q : Query) : Bool :=
  shortIU q.last && q.classOfStem == .neither &&
    q.ending == .sg .ngi && offer q [replace .au]

def plainAuSpec (q : Query) : Prop :=
  ShortIU q.last ∧ q.classOfStem ≠ .nadi ∧ q.classOfStem ≠ .ghi ∧
    q.ending = .sg .ngi ∧ Optionally q {suffix := some .au}

private def sakhi : Query := {loc with classOfStem := .neither}

-- coverage: 7.3.118 | exactPlainAu | Give locative ṅi standalone au after short i or u outside nadī and ghi.
-- reading: 7.3.118 | exactPlainAu | Kāśikā separate-sūtra reading in the residue of 7.3.117 and 7.3.119, with Vedic option | Final, selected designation, effective ending, register and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactPlainAu : RuleExact "7.3.118" plainAu plainAuSpec := by
  constructor
  · intro q
    cases h : q.classOfStem <;>
      simp [plainAu, plainAuSpec, short_iff, h, offer_iff, replace, and_assoc]
  · exact ⟨sakhi, by decide⟩
  · exact ⟨loc, by decide⟩

def pairedAu : Edit := {replace .au with stemLast := some .a}

def ghiAu (q : Query) : Bool :=
  ghi q && q.ending == .sg .ngi && offer q [pairedAu]

def ghiAuSpec (q : Query) : Prop :=
  Ghi q ∧ q.ending = .sg .ngi ∧
    Optionally q {stemLast := some .a, suffix := some .au}

-- coverage: 7.3.119 | exactGhiAu | Replace ghi-final i or u with short a and locative ṅi with au together.
-- reading: 7.3.119 | exactGhiAu | Kāśikā carries au into a linked instruction including feminine ghi, with Vedic option | Selected designation, current final, effective ending, register and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactGhiAu : RuleExact "7.3.119" ghiAu ghiAuSpec := by
  constructor
  · intro q
    simp [ghiAu, ghiAuSpec, ghi_iff, offer_iff, pairedAu, replace, and_assoc]
  · exact ⟨{loc with proposed := pairedAu}, by decide⟩
  · exact ⟨loc, by decide⟩

/-- On a classical short i/u locative the three special instructions
together determine the whole edit, including whether the stem changes. -/
theorem locativePartition (q : Query) (hs : ShortIU q.last)
    (hl : q.ending = .sg .ngi) (hv : q.vedic = false) :
    (shortAm q = true ∨ plainAu q = true ∨ ghiAu q = true) ↔
      q.proposed = (match q.classOfStem with
        | .nadi => replace .amLong
        | .ghi => pairedAu
        | .neither => replace .au) := by
  rw [exactShortAm.iff_spec, exactPlainAu.iff_spec, exactGhiAu.iff_spec]
  cases h : q.classOfStem <;>
    simp [shortAmSpec, plainAuSpec, ghiAuSpec, Optionally, Ghi, h, hs, hl, hv, pairedAu, replace]

def instrumental (q : Query) : Bool :=
  ghi q && q.ending == .sg .ta && q.gender != .feminine && offer q [replace .naLong]

def instrumentalSpec (q : Query) : Prop :=
  Ghi q ∧ q.ending = .sg .ta ∧ (q.gender = .masculine ∨ q.gender = .neuter) ∧
    Optionally q {suffix := some .naLong}

private def amu : Query :=
  {last := .u, ending := .sg .ta, classOfStem := .ghi, gender := .neuter,
   right := [.a], proposed := replace .naLong}

-- coverage: 7.3.120 | exactInstrumental | Substitute nā for instrumental singular ṭā after masculine or neuter ghi.
-- reading: 7.3.120 | exactInstrumental | Kāśikā explicitly includes the neuter and excludes feminine, Nyāsa at 7.3.109 illustrates the Vedic exception here | Ghi designation, current final, gender, effective ending, register and proposed edit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactInstrumental : RuleExact "7.3.120" instrumental instrumentalSpec := by
  constructor
  · intro q
    cases h : q.gender <;>
      simp [instrumental, instrumentalSpec, ghi_iff, offer_iff, replace, h, and_assoc]
  · exact ⟨amu, by decide⟩
  · exact ⟨{amu with gender := .feminine}, by decide⟩

end Panini.Certified.VowelStrength

