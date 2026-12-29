import Panini.RuleExact
import Panini.Batch.B099
import Panini.Batch.B108
import Panini.Certified.Possession

/-!
# Derivatives of time expressions and possessive derivatives

A query tests an individual prescription after choosing to derive a word
from a connected paraphrase. The operation is affix selection including
it markers and any express substitution, augmentation or elision.
Phonological and inflectional consequences are separate, except where
a fixed form is part of the prescription. Defaults are evaluated before
a later specialization. A new prescription with ca or vā includes the
retained alternatives. Independent additions by vārttika are outside
the sūtra query except where specified.

The primary texts are the Kāśikā for 5.1 and 5.2, respectively
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
-/

namespace Panini.Certified.MeasuresOfTime

open Batch

namespace Time

open B099 (Vibhakti Frame Span Study Task Choices Plan Visibility)

/-! ## Kāla

A time-denoting use is distinct from a homonym, e.g. the title of a
sacrifice. We test 5.1.78 as an inherited condition. The descriptive
frames of 5.1.79–80 express completion in the period, or occupation of
its whole extent. The latter can be respectful engagement of someone,
hire for pay, elapsed existence or future existence. For the first two
the commissioned work spans the period even if the act of contracting
is brief. Age is a reading of elapsed existence. Sentience is separate.

Head is the lexical unit before junction and compound-final alterations.
Thus rātri remains the unit in ṣaṣṭirātra. For vatsara we remember the
immediately preceding prefix when present. The other class includes
every other time unit. Origin records surrounding composition. The
Kāśikā on 5.1.20 licenses the extension of lexical grants to
numeral-first compounds without prior luk and illustrates this in 86.
A dvigu is supplied by independent grammatical analysis.
-/

inductive Head where
  | masa | sama | ratri | ahan | varsa
  | vatsara (previous : Option String)
  | other (s : String)
  deriving DecidableEq

inductive Origin where
  | direct
  | numeral (first : String)
  | dvigu (first : String)
  | priorLuk | otherCompound
  deriving DecidableEq

def Origin.lookup : Origin → Bool
  | .direct | .numeral _ | .dvigu _ => true
  | _ => false

def Named (o : Origin) :=
  o = .direct ∨ (∃ n, o = .numeral n) ∨ (∃ n, o = .dvigu n)

theorem named_iff (o : Origin) : o.lookup = true ↔ Named o := by
  cases o <;> simp [Origin.lookup,Named]

def Origin.number : Origin → Option String
  | .dvigu n => some n
  | _ => none

def Dvigu (o : Origin) := ∃ n, o = .dvigu n

theorem dvigu_iff (o : Origin) : o.number.isSome = true ↔ Dvigu o := by
  cases o <;> simp [Origin.number,Dvigu]

theorem number_iff (o : Origin) (n : String) : o.number = some n ↔ o = .dvigu n := by
  cases o <;> simp [Origin.number]

inductive Crop where
  | traditionalVariety | mudga | other
  deriving DecidableEq

inductive Sense where
  | core (f : Frame)
  | ripens (g : Crop)
  | task (t : Task)
  | brahmacarya (referent : Study) (target : Vibhakti) (fullSpan : Bool)
  | other
  deriving DecidableEq

structure Query where
  base : Head
  source : Vibhakti
  reading : Sense
  proposal : Plan
  temporal : Bool := true
  origin : Origin := .direct
  vedic : Bool := false

def core (q : Query) := q.temporal &&
  match q.reading with
  | .core f => q.source == f.governs
  | _ => false

def Complete (q : Query) :=
  q.source = .instr ∧ q.reading = .core .accomplished

def Duration (q : Query) :=
  q.source = .acc ∧
    (q.reading = .core (.during .commissioned) ∨
     q.reading = .core (.during .hired) ∨
     (∃ a s, q.reading = .core (.during (.elapsed a s))) ∨
     q.reading = .core (.during .future))

def Core (q : Query) := q.temporal = true ∧ (Complete q ∨ Duration q)

theorem core_iff (q : Query) : core q = true ↔ Core q := by
  cases h : q.reading with
  | core f =>
    cases f with
    | accomplished => simp [core,Core,Complete,Duration,h,Frame.governs]
    | during s => cases s <;> simp [core,Core,Complete,Duration,h,Frame.governs]
  | _ => simp [core,Core,Complete,Duration,h]

def grant (test : Query → Bool) (xs : Choices) (vis : Visibility) (q : Query) :=
  if core q && test q then (B099.realize vis xs).contains q.proposal else false

def offer (test : Query → Bool) (xs : Choices) := grant test xs .keep

theorem grant_iff (p : Query → Bool) (xs : Choices) (v : Visibility) (q : Query) :
    grant p xs v q = true ↔ Core q ∧ p q = true ∧ q.proposal ∈ B099.realize v xs := by
  simp [grant, core_iff, and_assoc]

theorem offer_iff (p : Query → Bool) (xs : Choices) (q : Query) :
    offer p xs q = true ↔ Core q ∧ p q = true ∧
      ∃ a ∈ xs.first :: xs.others, q.proposal = .overt a := by
  simp only [offer,grant_iff,B099.realize,List.mem_map,eq_comm (a := q.proposal)]

def completion (q : Query) := q.reading == .core .accomplished

theorem completion_iff (q : Query) :
    Core q ∧ completion q = true ↔ q.temporal = true ∧ Complete q := by
  by_cases h : q.reading = .core .accomplished <;>
    simp [Core,Complete,Duration,completion,h]

theorem duration_iff (q : Query) :
    Core q ∧ (!completion q) = true ↔ q.temporal = true ∧ Duration q := by
  by_cases h : q.reading = .core .accomplished <;>
    simp [Core,Complete,Duration,completion,h]

-- coverage: 5.1.79 | exactCompletion | Instrumental time support for completion in that period licenses the general ṭhañ
-- reading: 5.1.79 | exactCompletion | Kāśikā on nirvṛtta with the 5.1.78 condition and 5.1.18 default before specializations | Temporal use, case of support, interpretation of the period and proposed affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactCompletion : RuleExact "5.1.79" (offer completion B099.regular)
    (fun q => q.temporal = true ∧ Complete q ∧ q.proposal = .overt .thanj) := by
  refine ⟨?_,⟨⟨.masa,.instr,.core .accomplished,.overt .thanj,true,.direct,false⟩,rfl⟩,
    ⟨⟨.masa,.acc,.core .accomplished,.overt .thanj,true,.direct,false⟩,rfl⟩⟩
  intro q
  simp [offer_iff,B099.regular,← and_assoc,completion_iff]

-- coverage: 5.1.80 | exactDuration | Accusative time support covering a commission, hire, elapsed or future existence licenses default ṭhañ
-- reading: 5.1.80 | exactDuration | Kāśikā on full temporal extension, including the resulting activity for the first two readings, before specializations | Temporal use, case of support, interpretation of the period and proposed affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactDuration : RuleExact "5.1.80" (offer (fun q => !completion q) B099.regular)
    (fun q => q.temporal = true ∧ Duration q ∧ q.proposal = .overt .thanj) := by
  refine ⟨?_,⟨⟨.masa,.acc,.core (.during .hired),.overt .thanj,true,.direct,false⟩,rfl⟩,
    ⟨⟨.masa,.acc,.core (.during .hired),.overt .thanj,false,.direct,false⟩,rfl⟩⟩
  intro q
  simp [offer_iff,B099.regular,← and_assoc]
  intro _
  simpa using duration_iff q

/-- The age distinction classifies elapsed existence. The input
reading must identify the time term as a duration in that sense. -/
def elapsed (age : Bool) (q : Query) :=
  match q.reading with
  | .core (.during (.elapsed a _)) => a == age
  | _ => false

def Elapsed (age : Bool) (q : Query) :=
  q.temporal = true ∧ q.source = .acc ∧ ∃ s, q.reading = .core (.during (.elapsed age s))

theorem elapsed_iff (a : Bool) (q : Query) :
    Core q ∧ elapsed a q = true ↔ Elapsed a q := by
  rw [← core_iff]
  cases h : q.reading with
  | core f =>
    cases f with
    | accomplished => simp [core,elapsed,Elapsed,h]
    | during s => cases s <;> simp [core,elapsed,Elapsed,h,Frame.governs,and_assoc]
  | _ => simp [core,elapsed,Elapsed,h]

def months (age : Bool) (restriction : Origin → Bool) (q : Query) :=
  elapsed age q && q.base == .masa && restriction q.origin

theorem months_iff (a : Bool) (r : Origin → Bool) (xs : Choices) (q : Query) :
    offer (months a r) xs q = true ↔
    Elapsed a q ∧ q.base = .masa ∧ r q.origin = true ∧
      q.proposal ∈ B099.realize .keep xs := by
  rw [offer,grant_iff]
  simp only [months,Bool.and_eq_true,beq_iff_eq,← elapsed_iff]
  simp [and_assoc]

def six (o : Origin) := o.number == some "ṣaṣ"

theorem six_iff (o : Origin) : six o = true ↔ o = .dvigu "ṣaṣ" := by
  simp [six,number_iff]

-- coverage: 5.1.81 | exactMonth | Yat and khañ on māsa with elapsed duration expressing age
-- reading: 5.1.81 | exactMonth | Kāśikā restricts the four accusative readings to bhūta in age, before the dvigu exception | Temporal use, case of support, interpretation of the period and proposed affix, lexical unit and compound structure | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactMonth : RuleExact "5.1.81" (offer (months true Origin.lookup) ⟨.yat,[.khanj]⟩)
    (fun q => Elapsed true q ∧ q.base = .masa ∧ Named q.origin ∧
      (q.proposal = .overt .yat ∨ q.proposal = .overt .khanj)) := by
  refine ⟨?_,⟨⟨.masa,.acc,.core (B099.ageOf true),.overt .yat,true,.direct,false⟩,rfl⟩,
    ⟨⟨.masa,.acc,.core B099.illness,.overt .yat,true,.direct,false⟩,rfl⟩⟩
  intro q
  simp [months_iff,named_iff,B099.realize]

-- coverage: 5.1.82 | exactMonthCount | Yap for age in a māsa-final dvigu of any count
-- reading: 5.1.82 | exactMonthCount | Kāśikā on the inherited month and age conditions before the further options at six | Temporal use, case of support, interpretation of the period and proposed affix, lexical unit and compound structure | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactMonthCount : RuleExact "5.1.82"
    (offer (months true (fun o => o.number.isSome)) ⟨.yap,[]⟩)
    (fun q => Elapsed true q ∧ q.base = .masa ∧ Dvigu q.origin ∧ q.proposal = .overt .yap) := by
  refine ⟨?_,⟨⟨.masa,.acc,.core (B099.ageOf true),.overt .yap,true,.dvigu "dvi",false⟩,rfl⟩,
    ⟨⟨.masa,.acc,.core (B099.ageOf true),.overt .yap,true,.direct,false⟩,rfl⟩⟩
  intro q
  simp [months_iff,dvigu_iff,B099.realize]

/-- The lexical citation ṣaṣ is the first member of ṣaṇmāsa.
Use the number six to compute the actual menu after identifying that
lexeme. Choice of the age flag at the lookup is justified by months.
Two distinct affixes project to the same -ika ending. -/
def sixOptions (age : Bool) :=
  B099.choices .ordinary (.during (.elapsed age false)) (.dvigu 6 .masa)

-- coverage: 5.1.83 | exactSixAge | The six-month age expression permits yap, ṇyat and ṭhañ
-- reading: 5.1.83 | exactSixAge | Kāśikā on ca restoring the default and the carried yap alongside ṇyat | Temporal use, case of support, interpretation of the period and proposed affix, lexical unit and compound structure | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactSixAge : RuleExact "5.1.83" (offer (months true six) (sixOptions true))
    (fun q => Elapsed true q ∧ q.base = .masa ∧ q.origin = .dvigu "ṣaṣ" ∧
      (q.proposal = .overt .yap ∨ q.proposal = .overt .nyat ∨ q.proposal = .overt .thanj)) := by
  refine ⟨?_,⟨⟨.masa,.acc,.core (B099.ageOf true),.overt .thanj,true,.dvigu "ṣaṣ",false⟩,rfl⟩,
    ⟨⟨.masa,.acc,.core (B099.ageOf true),.overt .than,true,.dvigu "ṣaṣ",false⟩,rfl⟩⟩
  intro q
  simp [months_iff,six_iff,sixOptions,B099.choices,Frame.age,B099.realize]

-- coverage: 5.1.84 | exactSixDuration | Elapsed six months outside the age reading admits ṭhan or ṇyat
-- reading: 5.1.84 | exactSixDuration | Bālamanoramā on accusative bhūta, choosing the narrower scope over the five-meaning analysis, and Mahābhāṣya on ca | Temporal use, case of support, interpretation of the period and proposed affix, lexical unit and compound structure | https://sanskritvidya.com/panini/5/1/84
theorem exactSixDuration : RuleExact "5.1.84" (offer (months false six) (sixOptions false))
    (fun q => Elapsed false q ∧ q.base = .masa ∧ q.origin = .dvigu "ṣaṣ" ∧
      (q.proposal = .overt .than ∨ q.proposal = .overt .nyat)) := by
  refine ⟨?_,⟨⟨.masa,.acc,.core B099.illness,.overt .than,true,.dvigu "ṣaṣ",false⟩,rfl⟩,
    ⟨⟨.masa,.acc,.core B099.illness,.overt .thanj,true,.dvigu "ṣaṣ",false⟩,rfl⟩⟩
  intro q
  simp [months_iff,six_iff,sixOptions,B099.choices,Frame.age,B099.realize]

theorem commonSixOperation (q : Query) :
    q.proposal ∈ B099.realize .keep (sixOptions true) ∧
    q.proposal ∈ B099.realize .keep (sixOptions false) ↔ q.proposal = .overt .nyat := by
  simp [sixOptions,B099.choices,Frame.age,B099.realize]
  constructor
  · rintro ⟨h | h | h,g | g⟩ <;> simp_all
  · intro h
    simp [h]

/-! ## Longer spans and silent affixes

For 85 we follow the second interpretation supplied by the Kāśikā,
which includes the instrumental of completion. This gives the same
five senses explicitly listed in 86. For 89 the narrower interpretation
in the Nyāsa limits the compulsory loss to a sentient referent in
the elapsed reading. A hired worker or teacher is not enough by itself.
-/

def simpleYear (q : Query) := q.base == .sama && q.origin.lookup

-- coverage: 5.1.85 | exactYear | Kha after samā in the four accusative uses and the instrumental completion use
-- reading: 5.1.85 | exactYear | Kāśikā alternative carrying tena nirvṛttam as well, before the optionality on dvigus | Temporal use, case of support, interpretation of the period and proposed affix, lexical unit and compound structure | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactYear : RuleExact "5.1.85" (offer simpleYear ⟨.kha,[]⟩)
    (fun q => Core q ∧ q.base = .sama ∧ Named q.origin ∧ q.proposal = .overt .kha) := by
  refine ⟨?_,⟨⟨.sama,.instr,.core .accomplished,.overt .kha,true,.direct,false⟩,rfl⟩,
    ⟨⟨.sama,.acc,.core .accomplished,.overt .kha,true,.direct,false⟩,rfl⟩⟩
  intro q
  simp [offer_iff,simpleYear,named_iff,and_assoc]

def byUnit (hs : List Head) (q : Query) :=
  q.origin.number.isSome && hs.contains q.base

def EitherSuffix (p : Plan) := p = .overt .kha ∨ p = .overt .thanj

theorem either_iff (hs : List Head) (q : Query) :
    offer (byUnit hs) B099.optionalKha q = true ↔
      Core q ∧ Dvigu q.origin ∧ q.base ∈ hs ∧ EitherSuffix q.proposal := by
  simp [offer,grant_iff,byUnit,dvigu_iff,B099.optionalKha,B099.realize,EitherSuffix,and_assoc]

-- coverage: 5.1.86 | exactYearCount | A samā-final dvigu permits either kha or ṭhañ in all five constructions
-- reading: 5.1.86 | exactYearCount | Kāśikā restores the ordinary ṭhañ in the alternative to kha | Temporal use, case of support, interpretation of the period and proposed affix, lexical unit and compound structure | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactYearCount : RuleExact "5.1.86" (offer (byUnit [.sama]) B099.optionalKha)
    (fun q => Core q ∧ Dvigu q.origin ∧ q.base = .sama ∧ EitherSuffix q.proposal) := by
  refine ⟨?_,⟨⟨.sama,.acc,.core (.during .hired),.overt .thanj,true,.dvigu "dvi",false⟩,rfl⟩,
    ⟨⟨.sama,.acc,.core (.during .hired),.overt .thanj,true,.direct,false⟩,rfl⟩⟩
  intro q
  simp [either_iff]

-- coverage: 5.1.87 | exactThreeUnits | A dvigu ending in rātri, ahan or saṃvatsara takes kha or ṭhañ under the same five constructions
-- reading: 5.1.87 | exactThreeUnits | Kāśikā on ca adding the three named units, before the Vedic provisions | Temporal use, case of support, interpretation of the period and proposed affix, lexical unit and compound structure | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactThreeUnits : RuleExact "5.1.87"
    (offer (byUnit [.ratri,.ahan,.vatsara (some "sam")]) B099.optionalKha)
    (fun q => Core q ∧ Dvigu q.origin ∧
      (q.base = .ratri ∨ q.base = .ahan ∨ q.base = .vatsara (some "sam")) ∧
      EitherSuffix q.proposal) := by
  refine ⟨?_,⟨⟨.ahan,.instr,.core .accomplished,.overt .kha,true,.dvigu "tri",false⟩,rfl⟩,
    ⟨⟨.ahan,.instr,.core .accomplished,.overt .kha,true,.direct,false⟩,rfl⟩⟩
  intro q
  simp [either_iff]

def EitherLoss (p : Plan) := p = .luk .kha ∨ p = .luk .thanj

-- coverage: 5.1.88 | exactVarsa | A varṣa-final dvigu permits kha or ṭhañ and luk of either, before compulsory loss
-- reading: 5.1.88 | exactVarsa | Kāśikā on four formation histories giving three overtly distinguishable outcomes | Temporal use, case of support, interpretation of the period and proposed affix, lexical unit and compound structure, proposed luk or overt trace | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactVarsa : RuleExact "5.1.88"
    (grant (byUnit [.varsa]) B099.optionalKha .either)
    (fun q => Core q ∧ Dvigu q.origin ∧ q.base = .varsa ∧
      (EitherSuffix q.proposal ∨ EitherLoss q.proposal)) := by
  refine ⟨?_,⟨⟨.varsa,.acc,.core B099.illness,.luk .kha,true,.dvigu "dvi",false⟩,rfl⟩,
    ⟨⟨.varsa,.acc,.core B099.illness,.luk .than,true,.dvigu "dvi",false⟩,rfl⟩⟩
  intro q
  simp [grant_iff,byUnit,dvigu_iff,B099.optionalKha,B099.realize,EitherSuffix,EitherLoss,
    and_assoc,or_assoc]

def living (q : Query) := byUnit [.varsa] q &&
  match q.reading with
  | .core f => f.sentientBhuta
  | _ => false

def Sentient (q : Query) := q.temporal = true ∧ q.source = .acc ∧
  ∃ age, q.reading = .core (.during (.elapsed age true))

theorem living_iff (q : Query) :
    Core q ∧ living q = true ↔ Sentient q ∧ Dvigu q.origin ∧ q.base = .varsa := by
  rw [← core_iff]
  cases h : q.reading with
  | core f =>
    cases f with
    | accomplished => simp [living,Sentient,h,Frame.sentientBhuta]
    | during s =>
      cases s <;> simp [core,living,Sentient,h,Frame.sentientBhuta,Frame.governs,
        byUnit,dvigu_iff,and_assoc,and_comm,and_left_comm]
  | _ => simp [core,Sentient,h]

-- coverage: 5.1.89 | exactSentient | In the elapsed varṣa dvigu for a sentient referent delete the selected suffix with no overt option
-- reading: 5.1.89 | exactSentient | Nyāsa and Padamañjarī as discussed under 5.1.89, limiting nityam to bhūta irrespective of the further age distinction | Temporal use, case of support, interpretation of the period and proposed affix, lexical unit and compound structure, sentience and luk trace | https://sanskritvidya.com/panini/5/1/89
theorem exactSentient : RuleExact "5.1.89" (grant living B099.optionalKha .omit)
    (fun q => Sentient q ∧ Dvigu q.origin ∧ q.base = .varsa ∧ EitherLoss q.proposal) := by
  refine ⟨?_,⟨⟨.varsa,.acc,.core (B099.ageOf true),.luk .thanj,true,.dvigu "dvi",false⟩,rfl⟩,
    ⟨⟨.varsa,.acc,.core (B099.ageOf true),.overt .thanj,true,.dvigu "dvi",false⟩,rfl⟩⟩
  intro q
  rw [grant_iff,← and_assoc,living_iff]
  simp [B099.optionalKha,B099.realize,EitherLoss,and_assoc]

/-! ## Grain, Vedic year names and other relations -/

/-- The conventional variety is a lexical item supplied by the
agricultural context. Any other crop, even one maturing in the same
period, is excluded. There is no plural restriction on the derivative.
The plan keeps only the number and affixes kan, yielding ṣaṣṭika. -/
def cropRun (q : Query) :=
  let first := match q.origin with
    | .dvigu n | .numeral n => some n
    | _ => none
  if q.temporal && q.base == .ratri && first == some "ṣaṣṭi" &&
      q.reading == .ripens .traditionalVariety then
    (B099.derive (.time (.dvigu 60 .ratri)) q.source
      (.temporal (.ripens .namedVariety))).contains q.proposal
  else false

-- coverage: 5.1.90 | exactGrain | The designated grain ripening in sixty nights loses the night member and takes kan on the retained sixty
-- reading: 5.1.90 | exactGrain | Kāśikā and Nyāsa on ṣaṣṭika as a conventional grain name, with instrumental support and no restriction to plural | Temporal use, case of support, interpretation of the period and proposed affix, crop kind and analyzed sixty-night expression | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactGrain : RuleExact "5.1.90" cropRun
    (fun q => q.temporal = true ∧ q.base = .ratri ∧
      (q.origin = .dvigu "ṣaṣṭi" ∨ q.origin = .numeral "ṣaṣṭi") ∧ q.source = .instr ∧
      q.reading = .ripens .traditionalVariety ∧ q.proposal = .numeralOnly 60 .kan) := by
  refine ⟨?_,⟨⟨.ratri,.instr,.ripens .traditionalVariety,.numeralOnly 60 .kan,true,.numeral "ṣaṣṭi",false⟩,rfl⟩,
    ⟨⟨.ratri,.instr,.ripens .mudga,.numeralOnly 60 .kan,true,.numeral "ṣaṣṭi",false⟩,rfl⟩⟩
  intro q
  cases h : q.origin <;> simp [cropRun,h,B099.derive,B099.Temporal.governs,
    B099.timePlans,and_assoc,and_left_comm,and_comm]

def vedicYears (q : Query) :=
  q.vedic && match q.base with
    | .vatsara _ => true
    | _ => false

def vedicPair (q : Query) :=
  q.vedic && [Head.vatsara (some "sam"), .vatsara (some "pari")].contains q.base

-- coverage: 5.1.91 | exactVedicYear | Any vatsara-final time word takes cha in Vedic usage under the five applicable readings
-- reading: 5.1.91 | exactVedicYear | Kāśikā on vatsarānta, with arbitrary preceding material and the temporal heading retained | Temporal use, case of support, interpretation of the period and proposed affix, lexical ending and register | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactVedicYear : RuleExact "5.1.91" (offer vedicYears ⟨.cha,[]⟩)
    (fun q => Core q ∧ q.vedic = true ∧ (∃ w, q.base = .vatsara w) ∧
      q.proposal = .overt .cha) := by
  refine ⟨?_,⟨⟨.vatsara (some "id"),.instr,.core .accomplished,.overt .cha,true,.direct,true⟩,rfl⟩,
    ⟨⟨.vatsara (some "id"),.instr,.core .accomplished,.overt .cha,true,.direct,false⟩,rfl⟩⟩
  intro q
  cases h : q.base <;> simp [offer_iff,vedicYears,h,and_assoc]

-- coverage: 5.1.92 | exactVedicPair | Sam or pari before vatsara adds kha to cha under the Vedic temporal conditions
-- reading: 5.1.92 | exactVedicPair | Kāśikā on ca retaining cha with either of the two immediate prefixes | Temporal use, case of support, interpretation of the period and proposed affix, register and prefix analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactVedicPair : RuleExact "5.1.92" (offer vedicPair ⟨.kha,[.cha]⟩)
    (fun q => Core q ∧ q.vedic = true ∧
      (q.base = .vatsara (some "sam") ∨ q.base = .vatsara (some "pari")) ∧
      (q.proposal = .overt .kha ∨ q.proposal = .overt .cha)) := by
  refine ⟨?_,⟨⟨.vatsara (some "pari"),.acc,.core (.during .future),.overt .kha,true,.direct,true⟩,rfl⟩,
    ⟨⟨.vatsara (some "id"),.acc,.core (.during .future),.overt .kha,true,.direct,true⟩,rfl⟩⟩
  intro q
  simp [offer,grant_iff,vedicPair,B099.realize,and_assoc]

def taskRun (q : Query) :=
  let cases := [Task.conquerable,.obtainable,.toBeDone,.easy].map Sense.task
  q.temporal && q.source == .instr && cases.contains q.reading &&
    (B099.realize .keep B099.regular).contains q.proposal

-- coverage: 5.1.93 | exactTask | Ṭhañ from an instrumental time for something conquerable, obtainable, to be done or easily done in it
-- reading: 5.1.93 | exactTask | Kāśikā on four new predicates under kālāt and the common ṭhañ, with a fresh instrumental case requirement | Temporal use, case of support, interpretation of the period and proposed affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactTask : RuleExact "5.1.93" taskRun
    (fun q => q.temporal = true ∧ q.source = .instr ∧
      (q.reading = .task .conquerable ∨ q.reading = .task .obtainable ∨
       q.reading = .task .toBeDone ∨ q.reading = .task .easy) ∧ q.proposal = .overt .thanj) := by
  refine ⟨?_,⟨⟨.masa,.instr,.task .obtainable,.overt .thanj,true,.direct,false⟩,rfl⟩,
    ⟨⟨.masa,.acc,.task .easy,.overt .thanj,true,.direct,false⟩,rfl⟩⟩
  intro q
  simp [taskRun,B099.realize,B099.regular,and_assoc]

/-- A period wholly occupied by the student's observance is accusative.
In the alternative formulation the period is nominative and it is the
observance itself that is described. The target of asya is genitive
in both cases. -/
def vowRun (q : Query) :=
  if q.temporal then
    match q.reading with
    | .brahmacarya s .gen full =>
      let k := (B099.Temporal.brahmacarya s).governs
      q.source == k && (s == .vow || full) &&
        (B099.realize .keep B099.regular).contains q.proposal
    | _ => false
  else false

def Vow (q : Query) :=
  q.temporal = true ∧
    ((q.source = .acc ∧ q.reading = .brahmacarya .student .gen true) ∨
     (q.source = .nom ∧ ∃ b, q.reading = .brahmacarya .vow .gen b)) ∧
    q.proposal = .overt .thanj

-- coverage: 5.1.94 | exactVow | Ṭhañ from an accusative period of full observance for the student or a nominative period for the observance itself
-- reading: 5.1.94 | exactVow | Kāśikā explicitly approves both paraphrases, excluding separate vārttika formations | Temporal use, case of support, interpretation of the period and proposed affix, genitive target, referent and full-span analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
theorem exactVow : RuleExact "5.1.94" vowRun Vow := by
  refine ⟨?_,⟨⟨.masa,.nom,.brahmacarya .vow .gen false,.overt .thanj,true,.direct,false⟩,rfl⟩,
    ⟨⟨.masa,.nom,.brahmacarya .student .gen true,.overt .thanj,true,.direct,false⟩,rfl⟩⟩
  intro q
  cases h : q.reading with
  | brahmacarya s k b => cases k <;> cases s <;>
      simp [vowRun,Vow,h,B099.Temporal.governs,B099.realize,B099.regular,and_assoc]
  | _ => simp [vowRun,Vow,h]

end Time

/-! ## Possession and location, continued

The support test of 5.2.94 is shared by all the following rules. Distinguish
an aspect of the enclosing predication from a specific interpretation of
the stem. For example the *design* in the first prescription can itself
be excellent. Output is the affix, sometimes paired with the derived stem.
A restrictive ini prescription returns only ini at its own step. We do
not add a separate ṭhan just because it is available under a different rule.
-/

open Possession (Support Appropriate supported supported_iff Claim offer scope offer_iff
  owner place abundant gate gate_iff)
open B108 (Route Sense)

def made (w : String) (r : Route) := (r, B108.realize w r)

def shape (x : String × Sense) :=
  gate (x.1 == "rūpa") ((B108.special x.1 x.2).map (made x.1))

-- coverage: 5.2.120 | exactDesign | Rūpa denoting a stamped or praised form gives yap with rūpya
-- reading: 5.2.120 | exactDesign | Kāśikā with both restrictions on the input sense, excluding the separate generalization to hima and others | Possessive support, lexical identity and sense of rūpa including a design made by striking | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
-- connects: Panini.Certified.Possession | Panini.Batch.B108 | exactDesign | The nominative and target cases, positive existence and intended relation condition B108’s rūpya formation.
theorem exactDesign : RuleExact "5.2.120" (offer shape) (scope fun x y =>
    x.1 = "rūpa" ∧ (x.2 = .struck ∨ x.2 = .praised) ∧ y = (.yap,"rūpya")) := by
  refine ⟨?_,⟨⟨owner,("rūpa",.struck),(.yap,"rūpya")⟩,rfl⟩,
    ⟨⟨owner,("rūpa",.neutral),(.yap,"rūpya")⟩,rfl⟩⟩
  intro q
  simp only [offer_iff,scope,shape,gate_iff,beq_iff_eq]
  by_cases h : q.base.1 = "rūpa"
  · have e : made "rūpa" .yap = (.yap,"rūpya") := rfl
    by_cases u : q.base.2 = .struck ∨ q.base.2 = .praised <;>
      simp [h,B108.special,u,e]
  · simp [h]

theorem ends_iff (w s : String) : B108.ends w s = true ↔
    List.IsSuffix s.toList w.toList := by simp [B108.ends]

def ordinaryOptions (w : String) : List Route :=
  let rs := B108.ordinaryVini w
  gate (!rs.isEmpty) (rs ++ [.matup])

-- coverage: 5.2.121 | exactOrdinaryVini | Every as-final stem and māyā, medhā and sraj admit vini alongside matup
-- reading: 5.2.121 | exactOrdinaryVini | Kāśikā explicitly retains matup throughout this prescription, independent ini and ṭhan for māyā under 5.2.116 belong to that step | Possessive support and full pre-junction IAST stem | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactOrdinaryVini : RuleExact "5.2.121" (offer ordinaryOptions) (scope fun w y =>
    (List.IsSuffix "as".toList w.toList ∨ w = "māyā" ∨ w = "medhā" ∨ w = "sraj") ∧
    (y = .vini ∨ y = .matup)) := by
  refine ⟨?_,⟨⟨owner,"yaśas",.matup⟩,rfl⟩,⟨⟨owner,"yaśa",.vini⟩,rfl⟩⟩
  intro q
  simp only [offer_iff,scope,ordinaryOptions,B108.ordinaryVini]
  split <;> simp_all [ends_iff]

def wool (w : String) := gate (w == "ūrṇā") [made w .yus]

-- coverage: 5.2.123 | exactWool | Ūrṇā takes yus with the final long vowel retained in ūrṇāyu
-- reading: 5.2.123 | exactWool | Kāśikā main reading without the additional Vedic restriction ascribed to some teachers | Possessive support and canonical stem, with yus distinguished by its final marker | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactWool : RuleExact "5.2.123" (offer wool) (scope fun w y =>
    w = "ūrṇā" ∧ y = (.yus,"ūrṇāyu")) := by
  refine ⟨?_,⟨⟨owner,"ūrṇā",(.yus,"ūrṇāyu")⟩,rfl⟩,
    ⟨⟨owner,"ūrṇa",(.yus,"ūrṇāyu")⟩,rfl⟩⟩
  intro q
  have e : made "ūrṇā" .yus = (.yus,"ūrṇāyu") := rfl
  by_cases h : q.base = "ūrṇā" <;> simp [scope,wool,h,e]

structure Speech where
  word : String
  speaksMuch : Bool
  criticized : Bool

def voices (s : Speech) :=
  gate (s.word == "vāc") (B108.special s.word (.speech s.speaksMuch s.criticized))

def ordinarySpeech (s : Speech) := (voices s).filter (· == .gmini)
def excessiveSpeech (s : Speech) := ((voices s).filter (· != .gmini)).map (made s.word)

-- coverage: 5.2.124 | exactSpeaker | Vāc supplies gmini unless the referent is criticized for abundant speech
-- reading: 5.2.124 | exactSpeaker | Kāśikā with the explicit exception in 5.2.125 and its disparagement qualification, stopping before phonology | Possessive support, canonical stem and quantity and evaluation of the speaking | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactSpeaker : RuleExact "5.2.124" (offer ordinarySpeech) (scope fun s y =>
    s.word = "vāc" ∧ ¬(s.speaksMuch = true ∧ s.criticized = true) ∧ y = .gmini) := by
  refine ⟨?_,⟨⟨owner,⟨"vāc",true,false⟩,.gmini⟩,rfl⟩,
    ⟨⟨owner,⟨"vāc",true,true⟩,.gmini⟩,rfl⟩⟩
  intro q
  by_cases h : q.base.word = "vāc"
  · cases hm : q.base.speaksMuch <;> cases hd : q.base.criticized <;>
      simp [scope,ordinarySpeech,voices,gate,h,hm,hd,B108.special]
  · simp [scope,ordinarySpeech,voices,gate,h]

-- coverage: 5.2.125 | exactLoquacity | Vāc in disparaged loquacity replaces gmini by the choices ālac and āṭac giving vācāla and vācāṭa
-- reading: 5.2.125 | exactLoquacity | Kāśikā with kutsita expressly supplied, preserving gmini when the abundant speech is well received | Possessive support, canonical stem, speech quantity and speaker evaluation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactLoquacity : RuleExact "5.2.125" (offer excessiveSpeech) (scope fun s y =>
    s.word = "vāc" ∧ s.speaksMuch = true ∧ s.criticized = true ∧
    (y = (.alac,"vācāla") ∨ y = (.atac,"vācāṭa"))) := by
  refine ⟨?_,⟨⟨owner,⟨"vāc",true,true⟩,(.atac,"vācāṭa")⟩,rfl⟩,
    ⟨⟨owner,⟨"vāc",true,false⟩,(.alac,"vācāla")⟩,rfl⟩⟩
  intro q
  have ea : made "vāc" .alac = (.alac,"vācāla") := rfl
  have eb : made "vāc" .atac = (.atac,"vācāṭa") := rfl
  by_cases h : q.base.word = "vāc"
  · cases hm : q.base.speaksMuch <;> cases hd : q.base.criticized <;>
      simp [scope,excessiveSpeech,voices,gate,h,hm,hd,B108.special,ea,eb]
  · simp [scope,excessiveSpeech,voices,gate,h]

def lord (x : String × Sense) :=
  gate (x.1 == "sva") ((B108.special x.1 x.2).map (made x.1))

-- coverage: 5.2.126 | exactDominion | Sva denoting lordship gives lexical svāmin with āmin
-- reading: 5.2.126 | exactDominion | Kāśikā treating the word as a nipātana with the sense aiśvarya restricting sva | Possessive support and interpreted input stem, distinguishing ordinary property | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactDominion : RuleExact "5.2.126" (offer lord) (scope fun x y =>
    x.1 = "sva" ∧ x.2 = .authority ∧ y = (.amin,"svāmin")) := by
  refine ⟨?_,⟨⟨owner,("sva",.authority),(.amin,"svāmin")⟩,rfl⟩,
    ⟨⟨owner,("sva",.neutral),(.amin,"svāmin")⟩,rfl⟩⟩
  intro q
  have e : made "sva" .amin = (.amin,"svāmin") := rfl
  by_cases h : q.base.1 = "sva" <;> by_cases u : q.base.2 = .authority <;>
    simp [scope,lord,h,u,B108.special,e]


open B106 (Affix)
open B108 (Reading Locus Base)

structure Bearer where
  stem : Base
  kind : Reading
  locus : Locus

def livingIni (b : Bearer) : List Affix :=
  gate (B108.onLiving b.stem b.kind b.locus) [.ini]

def OnAnimal (b : Bearer) (y : Affix) :=
  b.locus = .onLiving ∧ List.IsSuffix ['a'] b.stem.stem.toList ∧
  ((∃ l r, b.stem = .dvandva l r) ∨ b.kind = .disease ∨ b.kind = .reproach) ∧
  y = .ini

theorem paired_iff (w : Base) : w.paired = true ↔ ∃ l r, w = .dvandva l r := by
  cases w <;> simp [Base.paired]

-- coverage: 5.2.128 | exactLiving | Only ini for a short-a dvandva, disease or censured object borne by a living creature, excluding bodily parts
-- reading: 5.2.128 | exactLiving | Kāśikā carries short a, excludes prāṇyaṅga and explicitly blocks ṭhan, evaluated before the kuk adjustment of 5.2.129 | Possessive support, stem with compound analysis and join-ready components, disease or censure reading and locus distinguishing bodily parts | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
-- connects: Panini.Certified.Possession | Panini.Batch.B108 | exactLiving | B108’s living-locus analysis is combined with the full support test and an explicit choice between competing affixes.
theorem exactLiving : RuleExact "5.2.128" (offer livingIni) (scope OnAnimal) := by
  refine ⟨?_,⟨⟨owner,⟨.dvandva "kaṭaka" "valaya",.ordinary,.onLiving⟩,.ini⟩,rfl⟩,
    ⟨⟨owner,⟨.dvandva "pāṇi" "pāda",.ordinary,.bodyPart⟩,.ini⟩,rfl⟩⟩
  intro q
  simp [scope,OnAnimal,livingIni,B108.living_condition,ends_iff,paired_iff,and_assoc]

structure Illness where
  stem : String
  kind : Reading
  locus : Locus

def augmented (x : Illness) :=
  ((B108.iniRoutes (.simple x.stem) x.kind x.locus).filter (· == .kukIni)).map (made x.stem)

def Symptoms (x : Illness) (y : Route × String) :=
  x.locus = .onLiving ∧ x.kind = .disease ∧
  ((x.stem = "vāta" ∧ y = (.kukIni,"vātakin")) ∨
   (x.stem = "atisāra" ∧ y = (.kukIni,"atisārakin")))

-- coverage: 5.2.129 | exactIllness | Disease vāta and atisāra require kuk on the base with ini, yielding vātakin and atisārakin
-- reading: 5.2.129 | exactIllness | Kāśikā as a simultaneous modification of the preceding disease derivation, excluding wind and the piśāca supplement | Possessive support, simplex identity, disease interpretation and locus | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
-- connects: Panini.Certified.Possession | Panini.Batch.B108 | exactIllness | Positive possession and the disease analysis jointly select an augmented stem from the existing ini selector.
theorem exactIllness : RuleExact "5.2.129" (offer augmented) (scope Symptoms) := by
  refine ⟨?_,⟨⟨owner,⟨"vāta",.disease,.onLiving⟩,(.kukIni,"vātakin")⟩,rfl⟩,
    ⟨⟨place,⟨"vāta",.ordinary,.elsewhere⟩,(.kukIni,"vātakin")⟩,rfl⟩⟩
  intro q
  have h : B108.ends "vāta" "a" = true := rfl
  have h' : B108.ends "atisāra" "a" = true := rfl
  have e : made "vāta" .kukIni = (.kukIni,"vātakin") := rfl
  have e' : made "atisāra" .kukIni = (.kukIni,"atisārakin") := rfl
  simp only [scope,offer_iff,augmented,Symptoms,B108.iniRoutes]
  split
  next a =>
    rw [B108.living_condition] at a
    by_cases d : q.base.kind = .disease
    · by_cases v : q.base.stem = "vāta"
      · simp [d,v,e,a.1]
      · by_cases t : q.base.stem = "atisāra" <;> simp [t,v,d,e',a.1]
    · simp [d]
  next a =>
    rw [B108.living_condition] at a
    have f : ¬ (q.base.locus = .onLiving ∧ q.base.kind = .disease ∧
        (q.base.stem = "vāta" ∨ q.base.stem = "atisāra")) := by
      rintro ⟨la,dr,x⟩
      apply a
      refine ⟨la,?_,.inr (.inl dr)⟩
      rcases x with v | v <;> simp [Base.stem,v,h,h']
    have g : ¬(q.base.locus = .onLiving ∧ q.base.kind = .disease ∧
      (q.base.stem = "vāta" ∧ q.proposed = (.kukIni,"vātakin") ∨
       q.base.stem = "atisāra" ∧ q.proposed = (.kukIni,"atisārakin"))) := by
      rintro ⟨l,d,ab⟩
      exact f ⟨l,d,ab.imp And.left And.left⟩
    split
    · simp [g]
    · split <;> simp [g]

/-- An ordinal has a pūraṇa suffix. Its use to count periods of time
is a separate fact from the age reading of the derivative. -/
structure Period where
  base : Base
  time : Bool
  useAs : Reading

def stages (p : Period) : List Affix :=
  match p.base with
  | .ordinal w => gate (B108.ends w "a" && p.time && p.useAs == .age) [.ini]
  | _ => []

-- coverage: 5.2.130 | exactAge | Only ini when a short-a pūraṇa ordinal counts a period used to express age
-- reading: 5.2.130 | exactAge | Nyāsa on the Kāśikā requires temporal interpretation and states the a ending of ordinal suffixes, explicitly excluding ṭhan | Possessive support, pūraṇa analysis, temporal use of the ordinal and intended reading of the whole | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.130.htm
theorem exactAge : RuleExact "5.2.130" (offer stages) (scope fun p y =>
    (∃ w, p.base = .ordinal w ∧ List.IsSuffix ['a'] w.toList) ∧
    p.time = true ∧ p.useAs = .age ∧ y = .ini) := by
  refine ⟨?_,⟨⟨owner,⟨.ordinal "pañcama",true,.age⟩,.ini⟩,rfl⟩,
    ⟨⟨owner,⟨.ordinal "pañcama",true,.age⟩,.«ṭhan»⟩,rfl⟩⟩
  intro q
  cases h : q.base.base <;> simp [scope,stages,h,ends_iff,and_assoc]


/-! The three lists transcribe the Gaṇapāṭha entries in the specified
Kāśikā edition. The extra condition on mālā is tested separately. Its
failure is silence of 5.2.131, compatible with other affixes elsewhere.
The output choice type keeps matup and ṭhan available as testable
counterproposals even under an exclusive ini rule. -/

def sukha (x : String × Bool) : List Affix :=
  let ordinary := ["sukha","duḥkha","tṛpra","kṛcchra","āmra","alīka","karuṇā",
    "kṛpaṇa","soḍha","pramīpa","śīla","hala","praṇaya"]
  gate (ordinary.contains x.1 || (x.2 && x.1 == "mālā")) [.ini]

def SukhaGroup (w : String) (disparaged : Bool) :=
  w = "sukha" ∨ w = "duḥkha" ∨ w = "tṛpra" ∨ w = "kṛcchra" ∨ w = "āmra" ∨
  w = "alīka" ∨ w = "karuṇā" ∨ w = "kṛpaṇa" ∨ w = "soḍha" ∨ w = "pramīpa" ∨
  w = "śīla" ∨ w = "hala" ∨ w = "praṇaya" ∨ (w = "mālā" ∧ disparaged = true)

-- coverage: 5.2.131 | exactSukha | Sukha and its full group require ini, including mālā only under disparagement
-- reading: 5.2.131 | exactSukha | Kāśikā list with its gaṇasūtra mālā kṣepe restricting this prescription and precluding matup there | Possessive support, canonical stem and whether the particular use expresses contempt | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactSukha : RuleExact "5.2.131" (offer sukha) (scope fun x y =>
    SukhaGroup x.1 x.2 ∧ y = .ini) := by
  refine ⟨?_,⟨⟨owner,("mālā",true),.ini⟩,rfl⟩,⟨⟨owner,("mālā",false),.ini⟩,rfl⟩⟩
  intro q
  simp [sukha,scope,SukhaGroup,or_assoc,and_comm]

/-- A segmented stem, with an optional preceding part and its final lexical
member. The boundary is morphological, independent of the joined spelling.
A bare member has an empty preceding part. -/
structure Divided where
  before : String
  last : String

def finalMember (x : Divided) : List Affix :=
  gate (B108.plainIni (.compound x.before x.last) .ordinary) [.ini]

-- coverage: 5.2.132 | exactFinalMember | Restrict to ini for a stem with dharma, śīla or varṇa as final member
-- reading: 5.2.132 | exactFinalMember | Kāśikā distributes anta across all three, reading it as final constituent after a preceding part as in all three examples, leaving bare varṇa to 5.2.134 | Possessive support and genuine lexical segmentation including the empty prefix of a simplex | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactFinalMember : RuleExact "5.2.132" (offer finalMember) (scope fun x y =>
    x.before ≠ "" ∧ (x.last = "dharma" ∨ x.last = "śīla" ∨ x.last = "varṇa") ∧ y = .ini) := by
  refine ⟨?_,⟨⟨owner,⟨"brāhmaṇa","śīla"⟩,.ini⟩,rfl⟩,
    ⟨⟨owner,⟨"","varṇa"⟩,.ini⟩,rfl⟩⟩
  intro q
  simp [scope,finalMember,B108.plainIni,and_assoc]

def trunk (x : String × Reading) : List Affix :=
  gate (x.1 == "hasta" && x.2 == .species) [.ini]

-- coverage: 5.2.133 | exactTrunk | Hasta takes exclusive ini when the whole derivative denotes a species
-- reading: 5.2.133 | exactTrunk | Kāśikā distinguishes the species reading of hastin from ordinary possession of a hand | Possessive support, lexical base and whether the derivative expresses jāti | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactTrunk : RuleExact "5.2.133" (offer trunk) (scope fun x y =>
    x.1 = "hasta" ∧ x.2 = .species ∧ y = .ini) := by
  refine ⟨?_,⟨⟨owner,("hasta",.species),.ini⟩,rfl⟩,
    ⟨⟨owner,("hasta",.ordinary),.ini⟩,rfl⟩⟩
  intro q
  simp [scope,trunk,and_assoc]

/-- Categories in the historical commentary on this lexical use. -/
inductive Class where
  | brahmana | ksatriya | vaisya | other
  deriving DecidableEq

structure Student where
  word : String
  social : Class
  initiatedForStudy : Bool
  observesDiscipline : Bool

def discipline (x : Student) : List Affix :=
  gate (x.word == "varṇa" && x.social != .other &&
    x.initiatedForStudy && x.observesDiscipline) [.ini]

-- coverage: 5.2.134 | exactDiscipline | Varṇa supplies ini for the derivative denoting a brahmacārin in the specified three classes
-- reading: 5.2.134 | exactDiscipline | Kāśikā and Nyāsa interpret the referent as a traivarṇika initiated for study and observing the stipulated discipline | Possessive support, stem identity, class in that historical analysis, study initiation and observance of the referent | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.134.htm
theorem exactDiscipline : RuleExact "5.2.134" (offer discipline) (scope fun x y =>
    x.word = "varṇa" ∧ (x.social = .brahmana ∨ x.social = .ksatriya ∨ x.social = .vaisya) ∧
    x.initiatedForStudy = true ∧ x.observesDiscipline = true ∧ y = .ini) := by
  refine ⟨?_,⟨⟨owner,⟨"varṇa",.vaisya,true,true⟩,.ini⟩,rfl⟩,
    ⟨⟨owner,⟨"varṇa",.vaisya,true,false⟩,.ini⟩,rfl⟩⟩
  intro q
  cases h : q.base.social <;> simp [scope,discipline,h,and_assoc]

def lotus (x : String × Reading) : List Affix :=
  let plants := ["puṣkara","padma","utpala","tamāla","kumuda","naḍa","kapittha",
    "bisa","mṛṇāla","kardama","śālūka","vigarha","karīṣa","śirīṣa","yavāsa",
    "pravāsa","hiraṇya"]
  gate (x.2 == .place) (gate (plants.contains x.1) [.ini])

def LotusGroup (w : String) :=
  w = "puṣkara" ∨ w = "padma" ∨ w = "utpala" ∨ w = "tamāla" ∨ w = "kumuda" ∨
  w = "naḍa" ∨ w = "kapittha" ∨ w = "bisa" ∨ w = "mṛṇāla" ∨ w = "kardama" ∨
  w = "śālūka" ∨ w = "vigarha" ∨ w = "karīṣa" ∨ w = "śirīṣa" ∨ w = "yavāsa" ∨
  w = "pravāsa" ∨ w = "hiraṇya"

-- coverage: 5.2.135 | exactLotus | Ini from the full puṣkara group when the whole derivative denotes a place
-- reading: 5.2.135 | exactLotus | Kāśikā list ending in hiraṇya with deśa on the derivative, excluding the separate additions for bala and others | Possessive support, lexical stem and the place interpretation of the derivative | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactLotus : RuleExact "5.2.135" (offer lotus) (scope fun x y =>
    LotusGroup x.1 ∧ x.2 = .place ∧ y = .ini) := by
  refine ⟨?_,⟨⟨place,("puṣkara",.place),.ini⟩,rfl⟩,
    ⟨⟨owner,("puṣkara",.ordinary),.ini⟩,rfl⟩⟩
  intro q
  simp [scope,lotus,LotusGroup,and_left_comm]

def strength (w : String) : List Affix :=
  gate (["bala","utsāha","udbhāva","udvāsa","udvāma","śikhā","pūga","mūla",
    "daṃśa","kula","āyāma","vyāyāma","upayāma","āroha","avaroha","pariṇāha",
    "yuddha"].contains w) [.matup,.ini]

def StrengthGroup (w : String) :=
  w = "bala" ∨ w = "utsāha" ∨ w = "udbhāva" ∨ w = "udvāsa" ∨ w = "udvāma" ∨
  w = "śikhā" ∨ w = "pūga" ∨ w = "mūla" ∨ w = "daṃśa" ∨ w = "kula" ∨
  w = "āyāma" ∨ w = "vyāyāma" ∨ w = "upayāma" ∨ w = "āroha" ∨ w = "avaroha" ∨
  w = "pariṇāha" ∨ w = "yuddha"

-- coverage: 5.2.136 | exactStrength | The full bala group admits matup and ini without ṭhan
-- reading: 5.2.136 | exactStrength | Kāśikā and Nyāsa interpret anyatarasyām as retaining ini specifically with matup, list through yuddha | Possessive support and canonical stem | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.136.htm
theorem exactStrength : RuleExact "5.2.136" (offer strength) (scope fun w y =>
    StrengthGroup w ∧ (y = .ini ∨ y = .matup)) := by
  refine ⟨?_,⟨⟨owner,"bala",.matup⟩,rfl⟩,⟨⟨owner,"bala",.«ṭhan»⟩,rfl⟩⟩
  intro q
  simp [scope,strength,StrengthGroup,or_comm]

def designation (x : String × Reading) : List Affix :=
  gate (x.2 == .name && (B108.ends x.1 "man" || B108.ends x.1 "ma")) [.ini]

-- coverage: 5.2.137 | exactDesignation | Stems ending in man or ma supply ini when the derivative is a name
-- reading: 5.2.137 | exactDesignation | Kāśikā reading the two endings as man and ma and saṃjñā as a property of the derivative, before further ṭi loss or feminine affixation | Possessive support, full canonical stem and naming function of the derivative | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactDesignation : RuleExact "5.2.137" (offer designation) (scope fun x y =>
    x.2 = .name ∧ (List.IsSuffix ['m','a','n'] x.1.toList ∨
    List.IsSuffix ['m','a'] x.1.toList) ∧ y = .ini) := by
  refine ⟨?_,⟨⟨owner,("dāman",.name),.ini⟩,rfl⟩,
    ⟨⟨owner,("soma",.ordinary),.ini⟩,rfl⟩⟩
  intro q
  simp [scope,designation,ends_iff,and_assoc]


/-! The final m of kam, śam, aham and śubham belongs to the input.
A nominal homonym and a pronoun, and a fixed indeclinable and an
inflected form, have distinct lexical analyses. -/
inductive Analysis where
  | water | happiness | ego | firstPerson | auspiciousIndeclinable | other
  deriving DecidableEq

def sevenWays (x : String × Analysis) : List Route :=
  match x.2 with
  | .water => gate (x.1 == "kam") B108.seven
  | .happiness => gate (x.1 == "śam") B108.seven
  | _ => []

-- coverage: 5.2.138 | exactSeven | Kam for water and śam for happiness each allow ba, bha, yus, ti, tu, ta and yas
-- reading: 5.2.138 | exactSeven | Kāśikā explicitly gives seven affixes for each m-final lexical item including the markers in yus and yas | Possessive support and pre-sandhi lexical identity and meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactSeven : RuleExact "5.2.138" (offer sevenWays) (scope fun x y =>
    ((x.1 = "kam" ∧ x.2 = .water) ∨ (x.1 = "śam" ∧ x.2 = .happiness)) ∧
    (y = .ba ∨ y = .bha ∨ y = .yus ∨ y = .ti ∨ y = .tu ∨ y = .ta ∨ y = .yas)) := by
  refine ⟨?_,⟨⟨owner,("kam",.water),.ti⟩,rfl⟩,⟨⟨owner,("śam",.water),.ti⟩,rfl⟩⟩
  intro q
  cases h : q.base.2 <;> simp [scope,sevenWays,h,B108.seven]

/-- Restrict B108's joint 138–139 procedure to the independent singleton
branch. Merely asking whether bha is present would conflate the two. -/
def onlyBha (w : String) := gate (B108.rareRoutes w == [.bha]) [made w .bha]

-- coverage: 5.2.139 | exactBha | Tundi, vali and vaṭi give bha with tundibha, valibha and vaṭibha
-- reading: 5.2.139 | exactBha | S. C. Vasu as indexed here following the pinned dental tundi and vali, distinct from the bali variant in the Puṣpā edition and other gaṇa grants | Possessive support and lexical identity of the three named bases | https://akshara.ru/sutraani/5/2/139
theorem exactBha : RuleExact "5.2.139" (offer onlyBha) (scope fun w y =>
    (w = "tundi" ∧ y = (.bha,"tundibha")) ∨ (w = "vali" ∧ y = (.bha,"valibha")) ∨
    (w = "vaṭi" ∧ y = (.bha,"vaṭibha"))) := by
  refine ⟨?_,⟨⟨owner,"vali",(.bha,"valibha")⟩,rfl⟩,
    ⟨⟨owner,"kam",(.bha,"kambha")⟩,rfl⟩⟩
  intro q
  have h : made "tundi" .bha = (.bha,"tundibha") := rfl
  have k : made "vali" .bha = (.bha,"valibha") := rfl
  have t : made "vaṭi" .bha = (.bha,"vaṭibha") := rfl
  by_cases a : q.base = "tundi"
  · simp [scope,onlyBha,B108.bha_alone,a,h]
  by_cases b : q.base = "vali"
  · simp [scope,onlyBha,B108.bha_alone,b,k]
  by_cases d : q.base = "vaṭi" <;> simp [scope,onlyBha,B108.bha_alone,a,b,d,t]

def markedYu (x : String × Analysis) :=
  gate (match x.2 with
    | .ego => x.1 == "aham"
    | .auspiciousIndeclinable => x.1 == "śubham"
    | _ => false) [made x.1 .yus]

-- coverage: 5.2.140 | exactEgo | Nominal aham denoting ego and indeclinable śubham for good fortune take yus, giving ahaṃyu and śubhaṃyu
-- reading: 5.2.140 | exactEgo | Kāśikā distinguishes aham from the pronoun and śubham from an inflected adjective, using marked yus | Possessive support and lexical analysis including indeclinability and lookup before nasal changes | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
-- connects: Panini.Certified.Possession | Panini.Batch.B108 | exactEgo | Possession and lexical analysis select one of two stems before the nasal change with yus.
theorem exactEgo : RuleExact "5.2.140" (offer markedYu) (scope fun x y =>
    (x.1 = "aham" ∧ x.2 = .ego ∧ y = (.yus,"ahaṃyu")) ∨
    (x.1 = "śubham" ∧ x.2 = .auspiciousIndeclinable ∧ y = (.yus,"śubhaṃyu"))) := by
  refine ⟨?_,⟨⟨owner,("aham",.ego),(.yus,"ahaṃyu")⟩,rfl⟩,
    ⟨⟨owner,("aham",.firstPerson),(.yus,"ahaṃyu")⟩,rfl⟩⟩
  intro q
  have h : made "aham" .yus = (.yus,"ahaṃyu") := rfl
  have k : made "śubham" .yus = (.yus,"śubhaṃyu") := rfl
  cases l : q.base.2 <;> simp [scope,markedYu,l]
  · by_cases e : q.base.1 = "aham" <;> simp [e,h]
  · by_cases e : q.base.1 = "śubham" <;> simp [e,k]

end Panini.Certified.MeasuresOfTime
