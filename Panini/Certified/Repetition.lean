import Panini.RuleExact
import Panini.Certified.SentenceAccent

/-!
# Repetition and the accent of successive padas

Kāśikā, Puṣpā text, and the Padamañjarī on VIII.1
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
* https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/अष्टमोऽध्यायः/प्रथमः_पादः

We distinguish three local questions. What material is repeated?
Which operations are transferred to the pair? What pitch or context
is prescribed at a particular word? The raw copies precede their
accent assignment, inflectional adjustments, sandhi and pluta.
Additional independent vārttika prescriptions are separate. A
negative answer concerns only the ground under examination.
-/

namespace Panini.Certified.Repetition

open Batch.B183 (Tone Contour Treatment nighata realize)

/-- At this stage the grammatical form retains its earlier material,
lexical identity, ending and pre-existing contour. The key identifies
the analyzed lexeme or verbal complex, not a spelling shared with
homonyms. A complete form may include several padas. -/
structure Form where
  key : String
  front : List String := []
  ending : List String := []
  tones : Contour := []
  deriving DecidableEq

inductive Origin where
  | whole | rootReduplication | independent
  deriving DecidableEq

structure Occurrence where
  expression : Form
  amredita : Bool := false
  deriving DecidableEq

structure LabelQuery where
  origin : Origin
  input : List Form
  result : List Occurrence

/-- Origin distinguishes a doubling under the current heading from a
perfect reduplication and from mere juxtaposition of independent words. -/
def mark (q : LabelQuery) :=
  match q.input with
  | [a,b] =>
    q.origin == Origin.whole && a == b && q.result == [Occurrence.mk a false,⟨b,true⟩]
  | _ => false

def MarkSpec (q : LabelQuery) :=
  q.origin = .whole ∧ ∃ f, q.input = [f,f] ∧
    q.result = [⟨f,false⟩,⟨f,true⟩]

private def cooks : Form :=
  {key := "pac", front := ["pra"], ending := ["a","ti"], tones := [.udatta,.anudatta,.udatta,.anudatta]}

-- coverage: 8.1.2 | exactMark | Assign āmreḍita to the second occurrence alone in a whole-expression doubling.
-- reading: 8.1.2 | exactMark | Nyāsa on tasya as excluding root reduplication under chapter six and distinguishing occurrences even of the same expression. | Provenance of the operation, complete forms before adjustment and proposed designations. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.2.htm
theorem exactMark : RuleExact "8.1.2" mark MarkSpec := by
  refine ⟨?_,⟨⟨.whole,[cooks,cooks],[⟨cooks,false⟩,⟨cooks,true⟩]⟩,by decide⟩,
    ⟨⟨.independent,[cooks,cooks],[⟨cooks,false⟩,⟨cooks,true⟩]⟩,by decide⟩⟩
  intro q
  unfold mark
  split
  next a b h =>
    by_cases e : a = b <;> simp [MarkSpec,h,e,and_assoc,Ne.symm]
  next h =>
    simp only [Bool.false_eq_true,false_iff,MarkSpec]
    rintro ⟨_,f,hf,_⟩
    exact h f f hf

def LowTrack (input output : Contour) :=
  output.length = input.length ∧ ∀ t ∈ output, t = .anudatta

theorem low_track (x y : Contour) : y = nighata x ↔ LowTrack x y := by
  simp [LowTrack,nighata,List.eq_replicate_iff]

structure AccentQuery where
  occurrence : Occurrence
  result : Contour

def secondTone (q : AccentQuery) :=
  q.occurrence.amredita && q.result == nighata q.occurrence.expression.tones

def SecondToneSpec (q : AccentQuery) :=
  q.occurrence.amredita = true ∧ LowTrack q.occurrence.expression.tones q.result

-- coverage: 8.1.3 | exactSecondTone | Lower every vowel of a designated āmreḍita.
-- reading: 8.1.3 | exactSecondTone | Padamañjarī excludes both high pitch and svarita on the repeated occurrence before more specific transfers such as 11. | Designated occurrence with its full pitch track and proposed new track. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/अष्टमोऽध्यायः/प्रथमः_पादः
theorem exactSecondTone : RuleExact "8.1.3" secondTone SecondToneSpec := by
  refine ⟨?_,⟨⟨⟨cooks,true⟩,nighata cooks.tones⟩,by decide⟩,
    ⟨⟨⟨cooks,false⟩,nighata cooks.tones⟩,by decide⟩⟩
  intro q
  simp [secondTone,SecondToneSpec,low_track]

/-! ## Sources of repetition

An atideśa adds instructions to the later processing of a pair. A
masculine treatment instruction invokes its own model's conditions
on the first member. Thus 9 does not import pronoun suppression,
compound-final additions or the accent rules of actual bahuvrīhis.
Rule 11, in contrast, transmits final high accent even over 3. -/

inductive Work where
  | firstSupLoss | bahuvrihiMasculine | karmadharayaMasculine
  | finalHigh | suppressPronoun | compoundFinal | bahuvrihiPitch
  deriving DecidableEq

def asBahuvrihi := [Work.firstSupLoss,.bahuvrihiMasculine]
def asKarmadharaya := [Work.firstSupLoss,.karmadharayaMasculine,.finalHigh]

/-- An outer affix applies once. Its own attachment conditions
(including sup loss before jātīyar) apply in the subsequent
derivation. The ordered fields are instructions, not a concatenated
surface spelling. -/
structure Result where
  copies : List Form
  work : List Work := []
  outer : List String := []
  deriving DecidableEq

def repeatForm (f : Form) (tasks : List Work := []) (after : List String := []) : Result :=
  ⟨List.replicate 2 f,tasks,after⟩

def single (f : Form) (after : List String := []) : Result := ⟨[f],[],after⟩

def Repeated (r : Result) (f : Form) (work : List Work := []) (after : List String := []) :=
  r.copies.length = 2 ∧ (∀ x ∈ r.copies, x = f) ∧ r.work = work ∧ r.outer = after

theorem repeat_iff (r : Result) (f : Form) (w : List Work) (a : List String) :
    r = repeatForm f w a ↔ Repeated r f w a := by
  cases r
  simp only [Repeated,repeatForm,Result.mk.injEq,List.eq_replicate_iff,and_assoc]

structure Address where
  chapter : Nat
  quarter : Nat
  number : Nat
  deriving DecidableEq

def segment (a : Address) (quarter first length : Nat) :=
  a.chapter == 8 && a.quarter == quarter && (List.range' first length).contains a.number

theorem segment_iff (a : Address) (p m n : Nat) :
    segment a p m n = true ↔ a.chapter = 8 ∧ a.quarter = p ∧
      m ≤ a.number ∧ a.number < m+n := by
  simp only [segment,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,List.mem_range'_1,and_assoc]

/-! ## The instruction inherited by 2–15

Kāśikā considers both substitution and two utterances. Adopt
dviḥprayoga, with any earlier internal alternation settled on the
one form before the utterances. The alternatives are realizations
of the same analysis, not synonyms. An instruction describes what
the duplication means, not whether the particular environment calls
for it. For instance 2 labels its result and 4 supplies occasions
for performing it. This keeps independent doubling in chapter six
and ordinary adjacent homonyms out of the heading. -/

structure Whole where
  next : Address
  first : Form
  variants : List Form
  output : Result

def candidates (q : Whole) :=
  (q.first :: q.variants).map (fun f => repeatForm f)

def whole (q : Whole) :=
  segment q.next 1 2 14 && (candidates q).contains q.output

def WholeSpec (q : Whole) :=
  (q.next.chapter = 8 ∧ q.next.quarter = 1 ∧
    2 ≤ q.next.number ∧ q.next.number < 16) ∧
  ∃ f ∈ q.first :: q.variants, Repeated q.output f

theorem candidates_iff (q : Whole) :
    q.output ∈ candidates q ↔ ∃ f ∈ q.first :: q.variants, Repeated q.output f := by
  unfold candidates
  rw [List.mem_map]
  simp only [← repeat_iff, eq_comm (a := repeatForm _ _ _)]

private def traitor : Form := {key := "druh", ending := ["gdhā"]}
private def otherTraitor : Form := {key := "druh", ending := ["ḍhā"]}

-- coverage: 8.1.1 | exactWhole | Transmit two occurrences of one complete realization before padasya, even when an expression spans multiple padas.
-- reading: 8.1.1 | exactWhole | Kāśikā on dviḥprayoga and prior resolution of internal optional changes. The heading defines the copies used or referred to by 8.1.2–15, before adjustment or sandhi. | Recipient address, full expression with resolved variants of a single lexical and semantic analysis and proposed raw result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactWhole : RuleExact "8.1.1" whole WholeSpec := by
  refine ⟨?_, ⟨⟨⟨8,1,4⟩,cooks,[],repeatForm cooks⟩, by decide⟩,
    ⟨⟨⟨8,1,4⟩,traitor,[otherTraitor],⟨[traitor,otherTraitor],[],[]⟩⟩, by decide⟩⟩
  intro q
  simp only [whole,WholeSpec,Bool.and_eq_true,segment_iff,List.contains_iff_mem,
    candidates_iff]

theorem wholeToMark (q : Whole) (h : whole q = true) :
    ∃ f ∈ q.first :: q.variants,
      mark ⟨.whole,q.output.copies,[⟨f,false⟩,⟨f,true⟩]⟩ = true := by
  obtain ⟨_,f,hf,e⟩ := (exactWhole.iff_spec q).mp h
  rw [← repeat_iff] at e
  refine ⟨f,hf,?_⟩
  rw [e]
  simp [mark,repeatForm,List.replicate]

theorem spellingControls :
    let test := fun r => whole ⟨⟨8,1,4⟩,traitor,[otherTraitor],r⟩
    test (repeatForm traitor) = true ∧ test (repeatForm otherTraitor) = true ∧
    test ⟨[otherTraitor,traitor],[],[]⟩ = false ∧
    whole ⟨⟨8,1,16⟩,cooks,[],repeatForm cooks⟩ = false ∧
    whole ⟨⟨8,1,4⟩,cooks,[],repeatForm {cooks with front := []}⟩ = false := by decide

inductive Category where | tin | indeclinableKrt | sup | other
  deriving DecidableEq

inductive Relation where | action | quality | other
  deriving DecidableEq

inductive Attitude where
  | envy | approval | anger | reproach | threat | distress | other
  deriving DecidableEq

inductive Nearness where | temporal | spatial | verticalOnly | other
  deriving DecidableEq

inductive Metre where | rc | sloka | other
  deriving DecidableEq

/-- The extension lists the distinct intended referents of the
subanta, covered lists the objects of the single intended predication.
For nitya, the unit of recurring activity is the action expressed by
the full verb, including the force of yaṅ if present. A comparison of
quality uses a common scale for the subject and the full exemplar.
Metre counts are the independently scanned line before duplication
and its prescribed length. At upa + upa the Vedic recitation may
scan a single vowel at the new boundary, as in upopa. -/
structure Context where
  form : Form
  category : Category := .other
  continuous : Bool := false
  primary : Bool := false
  extension : List Nat := []
  covered : List Nat := []
  relation : Relation := .other
  degree : List String := []
  exclusion : Bool := false
  inCompound : Bool := false
  metre : Metre := .other
  before : Nat := 0
  merged : Bool := true
  capacity : Nat := 0
  near : Nearness := .other
  preceding : List Form := []
  address : Bool := false
  speaker : Attitude := .other
  qualityWord : Bool := false
  resembles : Bool := false
  extent : Nat := 0
  full : Nat := 0
  withoutDistress : Bool := false

structure Proposal where
  site : Context
  out : Result

def offer (p : Context → Bool) (options : Context → List Result) (q : Proposal) :=
  (if p q.site then options q.site else []).contains q.out

theorem offer_iff (p : Context → Bool) (options : Context → List Result) (q : Proposal) :
    offer p options q = true ↔ p q.site = true ∧ q.out ∈ options q.site := by
  cases h : p q.site <;> simp [offer,h]

def onceDoubled (s : Context) := [repeatForm s.form]

theorem once_iff (p : Context → Bool) (q : Proposal) :
    offer p onceDoubled q = true ↔ p q.site = true ∧ Repeated q.out q.site.form := by
  simp [offer_iff,onceDoubled,repeat_iff]

def doubleAt (s : Context) : Proposal := ⟨s,repeatForm s.form⟩

def nitya (s : Context) :=
  [Category.tin,.indeclinableKrt].contains s.category && s.primary && s.continuous

def distribution (s : Context) :=
  s.category == .sup && [Relation.action,.quality].contains s.relation &&
    (s.extension.any fun i => s.extension.any (· != i)) &&
    s.extension.all s.covered.contains

def Nitya (s : Context) :=
  (s.category = .tin ∨ s.category = .indeclinableKrt) ∧
  s.primary = true ∧ s.continuous = true

def Distribution (s : Context) :=
  s.category = .sup ∧ (s.relation = .action ∨ s.relation = .quality) ∧
  (∃ i ∈ s.extension, ∃ j ∈ s.extension, j ≠ i) ∧
  ∀ i ∈ s.extension, i ∈ s.covered

/-- A further degree affix is exterior in pacati-pacati-tarām.
In distributive āḍhyataram-āḍhyataram the degree affix precedes
the nominal case ending inside each copy. At that site the ending
list is the inflection. Without degree we simply copy the whole. -/
def repeatedActs (q : Proposal) :=
  let s := q.site
  let inner := {s.form with ending := s.degree ++ s.form.ending}
  (nitya s && q.out == repeatForm s.form [] s.degree) ||
    (distribution s && q.out == repeatForm inner)

def RepeatedActsSpec (q : Proposal) :=
  (Nitya q.site ∧ Repeated q.out q.site.form [] q.site.degree) ∨
  (Distribution q.site ∧ Repeated q.out
    {q.site.form with ending := q.site.degree ++ q.site.form.ending})

private def villages : Context :=
  {form := {key := "grāma", ending := ["su"]}, category := .sup,
   relation := .quality, extension := [2,3,4], covered := [2,3,4]}

-- coverage: 8.1.4 | exactRepeatedActs | Double recurrent primary actions and nominal expressions distributed over distinct referents, placing degree inside or outside as appropriate.
-- reading: 8.1.4 | exactRepeatedActs | Kāśikā restricts nitya to tiṅ and indeclinable kṛt, and vīpsā to sup in a single exhaustive action or quality predication. | Whole expression, its class, intended recurrence, referent universe and intended coverage, optional further degree affix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactRepeatedActs : RuleExact "8.1.4" repeatedActs RepeatedActsSpec := by
  refine ⟨?_, ⟨doubleAt villages, by decide⟩,
    ⟨doubleAt {villages with covered := [2,4]}, by decide⟩⟩
  intro q
  simp [repeatedActs,RepeatedActsSpec,nitya,Nitya,distribution,Distribution,
    List.any_eq_true,List.all_eq_true,repeat_iff,and_assoc]

theorem outerDegree :
    let s : Context := {form := cooks, category := .tin, primary := true, continuous := true, degree := ["tarām"]}
    repeatedActs ⟨s,repeatForm cooks [] ["tarām"]⟩ = true ∧
    repeatedActs (doubleAt s) = false ∧
    repeatedActs (doubleAt {s with degree := []}) = true := by decide

theorem innerDegree :
    let f : Form := {key := "āḍhya",ending := ["am"]}
    let s := {villages with form := f,relation := .action,degree := ["tarap"]}
    repeatedActs ⟨s,repeatForm {f with ending := ["tarap","am"]}⟩ = true ∧
    repeatedActs ⟨s,repeatForm f [] ["tarap"]⟩ = false := by decide

def exclusion (q : Proposal) := offer
  (fun s => s.form.key == "pari" && s.exclusion && !s.inCompound)
  (fun s => [single s.form, repeatForm s.form]) q

def ExclusionSpec (q : Proposal) :=
  q.site.form.key = "pari" ∧ q.site.exclusion = true ∧ q.site.inCompound = false ∧
  (q.out = single q.site.form ∨ Repeated q.out q.site.form)

-- coverage: 8.1.5 | exactExclusion | Permit one or two occurrences of free pari expressing exclusion.
-- reading: 8.1.5 | exactExclusion | Kāśikā incorporates the asamāse vā qualification. Compounded pari does not receive the doubling choice. | Lexical entry, exclusion sense, compound status and proposed expression. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactExclusion : RuleExact "8.1.5" exclusion ExclusionSpec := by
  refine ⟨?_, ⟨doubleAt {form := {key := "pari"}, exclusion := true}, by decide⟩,
    ⟨doubleAt {form := {key := "pari"}, exclusion := true, inCompound := true}, by decide⟩⟩
  intro q
  simp [exclusion,ExclusionSpec,offer_iff,repeat_iff,and_assoc]

def gain (s : Context) := if s.form.key == "upa" && !s.merged then 2 else 1

def metreTest (s : Context) :=
  s.metre == .rc && ["pra","sam","upa","ud"].contains s.form.key &&
    s.before + gain s == s.capacity

def FillSpec (q : Proposal) :=
  q.site.metre = .rc ∧
  (q.site.form.key = "pra" ∨ q.site.form.key = "sam" ∨
   q.site.form.key = "upa" ∨ q.site.form.key = "ud") ∧
  q.site.before < q.site.capacity ∧
  q.site.capacity - q.site.before =
    (if q.site.form.key = "upa" ∧ q.site.merged = false then 2 else 1) ∧
  Repeated q.out q.site.form

theorem metre_iff (s : Context) : s.before + gain s = s.capacity ↔
    s.before < s.capacity ∧ s.capacity - s.before =
      (if s.form.key = "upa" ∧ s.merged = false then 2 else 1) := by
  simp [gain]
  split <;> omega

-- coverage: 8.1.6 | exactFill | Double pra, sam, upa or ud exactly when this completes the ṛc quarter.
-- reading: 8.1.6 | exactFill | Kāśikā with Nyāsa restricting pāda here to Vedic ṛc. Scansion includes any coalescence at the internal upa junction. | Particle, metre, current and prescribed syllable counts and vocalic junction of the recitation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.6.htm
theorem exactFill : RuleExact "8.1.6" (offer metreTest onceDoubled) FillSpec := by
  refine ⟨?_, ⟨doubleAt {form := {key := "upa"}, metre := .rc, before := 7, capacity := 8}, by decide⟩,
    ⟨doubleAt {form := {key := "upa"}, metre := .sloka, before := 7, capacity := 8}, by decide⟩⟩
  intro q
  simp [once_iff,metreTest,FillSpec,metre_iff,and_assoc]

def closeBy (s : Context) :=
  ["upari","adhi","adhas"].contains s.form.key && [Nearness.temporal,.spatial].contains s.near

def ProximitySpec (q : Proposal) :=
  (q.site.form.key = "upari" ∨ q.site.form.key = "adhi" ∨ q.site.form.key = "adhas") ∧
  (q.site.near = .temporal ∨ q.site.near = .spatial) ∧ Repeated q.out q.site.form

-- coverage: 8.1.7 | exactProximity | Double upari, adhi or adhas for temporal or spatial proximity.
-- reading: 8.1.7 | exactProximity | Kāśikā distinguishes intended proximity from bare vertical ordering even when two objects are physically near. | Lexical item and intended relation in the utterance. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactProximity : RuleExact "8.1.7" (offer closeBy onceDoubled) ProximitySpec := by
  refine ⟨?_, ⟨doubleAt {form := {key := "upari"}, near := .temporal}, by decide⟩,
    ⟨doubleAt {form := {key := "upari"}, near := .verticalOnly}, by decide⟩⟩
  intro q
  simp [once_iff,closeBy,ProximitySpec,and_assoc]

def affect (s : Context) :=
  s.preceding.isEmpty && s.address &&
    [Attitude.envy,.approval,.anger,.reproach,.threat].contains s.speaker

def InitialAddressSpec (q : Proposal) :=
  q.site.preceding = [] ∧ q.site.address = true ∧
  (q.site.speaker = .envy ∨ q.site.speaker = .approval ∨ q.site.speaker = .anger ∨
   q.site.speaker = .reproach ∨ q.site.speaker = .threat) ∧ Repeated q.out q.site.form

-- coverage: 8.1.8 | exactInitialAddress | Double a sentence-initial vocative for envy, approval, anger, reproach or threat.
-- reading: 8.1.8 | exactInitialAddress | Kāśikā treats these as attitudes of the speaker. The distinct placement of protraction is a later operation. | Earlier words of this sentence, analyzed vocative, speaker attitude and proposed copies. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactInitialAddress : RuleExact "8.1.8" (offer affect onceDoubled) InitialAddressSpec := by
  refine ⟨?_, ⟨doubleAt {form := {key := "caura"}, address := true, speaker := .threat}, by decide⟩,
    ⟨doubleAt {form := {key := "caura"}, address := true, speaker := .threat, preceding := [cooks]}, by decide⟩⟩
  intro q
  simp [once_iff,affect,InitialAddressSpec,and_assoc]

/-- The input to a transfer is a previously licensed repetition. -/
structure Transfer where
  atRule : Address
  origin : Origin
  first : Form
  second : Form
  assigned : List Work

def twins (q : Transfer) :=
  q.origin == .whole && q.first == q.second

def Twins (q : Transfer) :=
  q.origin = .whole ∧ ∃ f, q.first = f ∧ q.second = f

theorem twins_iff (q : Transfer) : twins q = true ↔ Twins q := by
  simp [twins,Twins,eq_comm (a := q.first) (b := q.second)]

def eka (q : Transfer) :=
  twins q && q.first.key == "eka" && q.assigned == asBahuvrihi

def EkaSpec (q : Transfer) :=
  Twins q ∧ q.first.key = "eka" ∧
  q.assigned = [.firstSupLoss,.bahuvrihiMasculine]

private def one : Form := {key := "eka", ending := ["ā","ṭā"]}

-- coverage: 8.1.9 | exactEka | Assign first-member sup loss and bahuvrīhi-model masculine treatment to doubled eka.
-- reading: 8.1.9 | exactEka | Kāśikā restricts the transfer to these operations. The ban on pronominality, special accent and compound-final affixes of a real bahuvrīhi do not transfer. | Origin and both unadjusted copies, lexical stem and proposed processing instructions. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactEka : RuleExact "8.1.9" eka EkaSpec := by
  refine ⟨?_, ⟨⟨⟨8,1,4⟩,.whole,one,one,asBahuvrihi⟩, by decide⟩,
    ⟨⟨⟨8,1,4⟩,.whole,one,one,asBahuvrihi ++ [.suppressPronoun]⟩, by decide⟩⟩
  intro q
  simp [eka,EkaSpec,twins_iff,asBahuvrihi,and_assoc]

def distress (q : Proposal) := offer (fun s => s.speaker == .distress)
  (fun s => [repeatForm s.form asBahuvrihi]) q

def DistressSpec (q : Proposal) :=
  q.site.speaker = .distress ∧ Repeated q.out q.site.form
    [.firstSupLoss,.bahuvrihiMasculine]

private def departed : Context :=
  {form := {key := "gata", ending := ["ā","su"]}, speaker := .distress}

-- coverage: 8.1.10 | exactDistress | Double the expression of the speaker’s distress with both transferred bahuvrīhi operations.
-- reading: 8.1.10 | exactDistress | Padamañjarī assigns the distress to the speaker. The expression itself need not mean pain. | Full expression, attitude conveyed by the speaker and proposed copies with instructions. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/अष्टमोऽध्यायः/प्रथमः_पादः
theorem exactDistress : RuleExact "8.1.10" distress DistressSpec := by
  refine ⟨?_, ⟨⟨departed,repeatForm departed.form asBahuvrihi⟩, by decide⟩,
    ⟨doubleAt departed, by decide⟩⟩
  intro q
  simp [distress,DistressSpec,offer_iff,repeat_iff,asBahuvrihi]

def later (q : Transfer) :=
  twins q && q.atRule.chapter == 8 && q.atRule.quarter == 1 &&
    decide (11 < q.atRule.number) && decide (q.atRule.number < 16) &&
    q.assigned == asKarmadharaya

def LaterSpec (q : Transfer) :=
  Twins q ∧ q.atRule.chapter = 8 ∧ q.atRule.quarter = 1 ∧
  (q.atRule.number = 12 ∨ q.atRule.number = 13 ∨ q.atRule.number = 14 ∨ q.atRule.number = 15) ∧
  q.assigned = [.firstSupLoss,.karmadharayaMasculine,.finalHigh]

private def sharp : Form := {key := "paṭu", ending := ["su"]}

-- coverage: 8.1.11 | exactLater | Assign sup loss, karmadhāraya masculine treatment and final high pitch to subsequent repetitions through 15.
-- reading: 8.1.11 | exactLater | Kāśikā transfers operations, including the distinct masculine rule for k-upadhā stems and the final accent overriding 3. | Source rule, origin of duplication, unadjusted expressions and proposed instructions. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactLater : RuleExact "8.1.11" later LaterSpec := by
  refine ⟨?_, ⟨⟨⟨8,1,12⟩,.whole,sharp,sharp,asKarmadharaya⟩, by decide⟩,
    ⟨⟨⟨8,1,10⟩,.whole,sharp,sharp,asKarmadharaya⟩, by decide⟩⟩
  intro q
  have h : 11 < q.atRule.number ∧ q.atRule.number < 16 ↔
      q.atRule.number = 12 ∨ q.atRule.number = 13 ∨ q.atRule.number = 14 ∨ q.atRule.number = 15 := by omega
  simp [later,LaterSpec,twins_iff,asKarmadharaya,← h,and_assoc]

def likeness (q : Proposal) := offer
  (fun s => s.qualityWord && s.resembles && decide (s.extent < s.full))
  (fun s => [repeatForm s.form asKarmadharaya, single s.form ["jātīyar"]]) q

def LikenessSpec (q : Proposal) :=
  q.site.qualityWord = true ∧ q.site.resembles = true ∧ q.site.extent < q.site.full ∧
  (Repeated q.out q.site.form [.firstSupLoss,.karmadharayaMasculine,.finalHigh] ∨
   q.out = single q.site.form ["jātīyar"])

private def partialQuality : Context :=
  {form := sharp, qualityWord := true, resembles := true, extent := 2, full := 3}

-- coverage: 8.1.12 | exactLikeness | Offer repetition with karmadhāraya treatment for resemblance to the full quality, retaining the jātīyar alternative.
-- reading: 8.1.12 | exactLikeness | Kāśikā carries optionality back from 13. An inherently qualitative expression is required, excluding an occasional metaphor. | Lexical quality-denotation, comparison, relative degrees on the same scale and proposed route. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactLikeness : RuleExact "8.1.12" likeness LikenessSpec := by
  refine ⟨?_, ⟨⟨partialQuality,repeatForm sharp asKarmadharaya⟩, by decide⟩,
    ⟨⟨{partialQuality with extent := 3},repeatForm sharp asKarmadharaya⟩, by decide⟩⟩
  intro q
  simp [likeness,LikenessSpec,offer_iff,repeat_iff,asKarmadharaya,and_assoc]

def ease (q : Proposal) := offer
  (fun s => ["priya","sukha"].contains s.form.key && s.withoutDistress)
  (fun s => [single s.form,repeatForm s.form asKarmadharaya]) q

def EaseSpec (q : Proposal) :=
  (q.site.form.key = "priya" ∨ q.site.form.key = "sukha") ∧ q.site.withoutDistress = true ∧
  (q.out = single q.site.form ∨ Repeated q.out q.site.form
    [.firstSupLoss,.karmadharayaMasculine,.finalHigh])

private def easy : Form := {key := "sukha", ending := ["ṭā"]}

-- coverage: 8.1.13 | exactEase | Permit a single or doubled priya or sukha when absence of hardship is expressed.
-- reading: 8.1.13 | exactEase | Kāśikā requires an intended effortless reading, unlike an ordinary dear child or comfortable chariot. Only repetition inherits 11. | Analyzed stem, intended absence of difficulty and proposed formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactEase : RuleExact "8.1.13" ease EaseSpec := by
  refine ⟨?_, ⟨⟨{form := easy, withoutDistress := true},single easy⟩, by decide⟩,
    ⟨⟨{form := easy},repeatForm easy asKarmadharaya⟩, by decide⟩⟩
  intro q
  simp [ease,EaseSpec,offer_iff,repeat_iff,asKarmadharaya,and_assoc]

theorem alternatives :
    likeness ⟨partialQuality,single sharp ["jātīyar"]⟩ = true ∧
    likeness ⟨{partialQuality with qualityWord := false},repeatForm sharp asKarmadharaya⟩ = false ∧
    ease ⟨{form := easy, withoutDistress := true},repeatForm easy asKarmadharaya⟩ = true ∧
    ease ⟨{form := easy, withoutDistress := true},repeatForm easy asBahuvrihi⟩ = false := by decide

inductive Own where | nature | belonging | other
  deriving DecidableEq

inductive Gender where | masculine | feminine | neuter
  deriving DecidableEq

structure Fixed where
  word : String
  useAs : Own
  form : String
  gender : Gender
  tasks : List Work

def respective (q : Fixed) :=
  q.word == "yathā" && q.useAs != .other &&
    q.form == q.word ++ q.word.dropRight 1 ++ "am" &&
    q.gender == .neuter && q.tasks == asKarmadharaya

def RespectiveSpec (q : Fixed) :=
  q.word = "yathā" ∧ (q.useAs = .nature ∨ q.useAs = .belonging) ∧
  q.form = "yathāyatham" ∧ q.gender = .neuter ∧
  q.tasks = [.firstSupLoss,.karmadharayaMasculine,.finalHigh]

-- coverage: 8.1.14 | exactRespective | Produce the fixed neuter yathāyatham with the transferred instructions for both senses of yathāsva.
-- reading: 8.1.14 | exactRespective | Kāśikā prescribes yathā doubled in the neuter for each thing's own nature or what belongs to each. | Lexical item, intended reading and proposed fixed expression, gender and operations. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactRespective : RuleExact "8.1.14" respective RespectiveSpec := by
  refine ⟨?_, ⟨⟨"yathā",.nature,"yathāyatham",.neuter,asKarmadharaya⟩, by decide⟩,
    ⟨⟨"yathā",.belonging,"yathāyathām",.neuter,asKarmadharaya⟩, by decide⟩⟩
  intro q
  have e : "yathā" ++ "yathā".dropRight 1 ++ "am" = "yathāyatham" := by decide
  by_cases h : q.word = "yathā" <;> cases t : q.useAs <;>
    simp [respective,RespectiveSpec,h,t,e,asKarmadharaya,and_assoc]

/-! ## Dvandvam

The continuous text of 15 prescribes the expression under five
heads. Kāśikā distinguishes a directly denoted confidence from
four occasions for a pairing. Nyāsa insists that the boundary be
expressed in words. For vyutkramaṇa the division must be into
pairs or two parties. In the last use the two are made known by
their customary association.

We certify the prescription with those locatives, before the
separate yogavibhāga proposed for uses outside them. In particular
a negative in the battle context does not deny the independently
attested dvandvaṃ yuddham. The technical compound name in 2.2.29
is also separate and can be masculine. See Kāśikā and Padamañjarī
at the links above and Nyāsa under the same number. -/

inductive PairSense where | secret | pairing | other
  deriving DecidableEq

inductive Occasion where
  | statedLimit | impliedLimit | division | sacrificialVessels | knownByAssociation | other
  deriving DecidableEq

structure PairResult where
  first : String
  second : String
  citation : String
  gender : Gender
  number : SentenceAccent.Number
  tasks : List Work
  deriving DecidableEq

structure Dvi where
  word : String
  meaning : PairSense
  setting : Occasion
  out : PairResult

/-- The two members before nasal assimilation and their combined
neuter citation. The am and a replace the respective final i's.
The spelling function is just for this fixed formation. -/
def joinPair (s : String) : PairResult :=
  let first := s.dropRight 1 ++ "am"
  let second := s.dropRight 1 ++ "a"
  ⟨first,second,first.dropRight 1 ++ "n" ++ second ++ "m",
   .neuter,.singular,asKarmadharaya⟩

def idiom (q : Dvi) :=
  q.word == "dvi" &&
    (q.meaning == .secret || (q.meaning == .pairing &&
      [Occasion.statedLimit,.division,.sacrificialVessels,.knownByAssociation].contains q.setting)) &&
    q.out == joinPair q.word

def IdiomSpec (q : Dvi) :=
  q.word = "dvi" ∧ (q.meaning = .secret ∨
    (q.meaning = .pairing ∧ (q.setting = .statedLimit ∨ q.setting = .division ∨
      q.setting = .sacrificialVessels ∨ q.setting = .knownByAssociation))) ∧
  q.out.first = "dvam" ∧ q.out.second = "dva" ∧ q.out.citation = "dvandvam" ∧
  q.out.gender = .neuter ∧ q.out.number = .singular ∧
  q.out.tasks = [.firstSupLoss,.karmadharayaMasculine,.finalHigh]

private def dvandvam : PairResult :=
  ⟨"dvam","dva","dvandvam",.neuter,.singular,asKarmadharaya⟩

-- coverage: 8.1.15 | exactIdiom | Double dvi with am and a substitutions and karmadhāraya treatment, yielding neuter singular dvandvam in the five prescribed uses.
-- reading: 8.1.15 | exactIdiom | Kāśikā and Nyāsa on the direct prescription in the unsplit text. Require an overtly stated limit in the second use. Additional yogavibhāga for other uses is a distinct analysis. | Numeral identity, semantic reading, circumstances of pairing, proposed members, gender, number, treatment and citation. | https://sanskritvidya.com/panini/8/1/15
theorem exactIdiom : RuleExact "8.1.15" idiom IdiomSpec := by
  refine ⟨?_, ⟨⟨"dvi",.pairing,.statedLimit,dvandvam⟩, by decide⟩,
    ⟨⟨"dvi",.pairing,.impliedLimit,dvandvam⟩, by decide⟩⟩
  intro q
  have e : joinPair "dvi" = dvandvam := by decide
  rcases q with ⟨w,m,s,⟨a,b,c,g,n,t⟩⟩
  by_cases h : w = "dvi" <;>
    simp [idiom,IdiomSpec,h,e,dvandvam,asKarmadharaya,and_assoc]

theorem pairControls :
    idiom ⟨"dvi",.secret,.other,dvandvam⟩ = true ∧
    idiom ⟨"dvi",.pairing,.other,dvandvam⟩ = false ∧
    idiom ⟨"dvi",.pairing,.division,dvandvam⟩ = true ∧
    idiom ⟨"dvi",.pairing,.sacrificialVessels,dvandvam⟩ = true ∧
    idiom ⟨"dvi",.pairing,.knownByAssociation,dvandvam⟩ = true ∧
    idiom ⟨"dvi",.secret,.other,{dvandvam with number := .dual}⟩ = false := by decide

/-! ## The three headings

These are instructions on the rule environment. Their scopes overlap.
For instance 69 no longer requires a preceding pada, but a lowering
under it still checks the metrical beginning. A later rule may have
different work to do, such as prohibiting lowering rather than
executing it. We therefore append the inherited requirements before
interpreting the individual rule. Genitive 'padasya' can qualify
the substitute's target or a constituent of a pada, as determined
by that rule. Numbering follows the pinned 74 and 108 sūtras of
the first two quarters. -/

inductive Requirement where
  | genitivePada | precedingPada | lowPitch | entire | nonInitial (metre : Metre)
  | other (key : String)
  deriving DecidableEq

structure Scope where
  next : Address
  prior : List Requirement
  proposed : List Requirement

def transmit (select : Address → Bool) (additions : List Requirement) (q : Scope) :=
  select q.next && q.proposed == q.prior ++ additions

theorem transmit_iff (p : Address → Bool) (xs : List Requirement) (q : Scope) :
    transmit p xs q = true ↔ p q.next = true ∧
      q.proposed.reverse = xs.reverse ++ q.prior.reverse := by
  simp only [transmit,Bool.and_eq_true,beq_iff_eq,← List.reverse_append,List.reverse_inj]

def genitiveDomain (a : Address) :=
  segment a 1 17 58 || segment a 2 1 108 || segment a 3 1 54

def GenitiveSpec (q : Scope) :=
  q.next.chapter = 8 ∧
    ((q.next.quarter = 1 ∧ 16 < q.next.number ∧ q.next.number ≤ 74) ∨
     (q.next.quarter = 2 ∧ 1 ≤ q.next.number ∧ q.next.number ≤ 108) ∨
     (q.next.quarter = 3 ∧ 1 ≤ q.next.number ∧ q.next.number < 55)) ∧
    q.proposed.reverse = .genitivePada :: q.prior.reverse

-- coverage: 8.1.16 | exactGenitive | Transmit the genitive pada condition through 8.3.54.
-- reading: 8.1.16 | exactGenitive | Kāśikā ends the heading before apadāntasya. The particular genitive relation is settled by each recipient. | Chapter, quarter, rule number and the previous and proposed requirement lists. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactGenitive : RuleExact "8.1.16" (transmit genitiveDomain [.genitivePada]) GenitiveSpec := by
  refine ⟨?_, ⟨⟨⟨8,3,54⟩,[],[.genitivePada]⟩, by decide⟩,
    ⟨⟨⟨8,3,55⟩,[],[.genitivePada]⟩, by decide⟩⟩
  intro q
  simp only [transmit_iff,genitiveDomain,Bool.or_eq_true,segment_iff,GenitiveSpec]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨by omega,by omega,e⟩
  · rintro ⟨c,h,e⟩
    exact ⟨by omega,e⟩

def PredecessorSpec (q : Scope) :=
  q.next.chapter = 8 ∧ q.next.quarter = 1 ∧ 17 < q.next.number ∧ q.next.number < 69 ∧
  q.proposed.reverse = .precedingPada :: q.prior.reverse

-- coverage: 8.1.17 | exactPredecessor | Transmit the preceding-pada requirement up to but excluding 8.1.69.
-- reading: 8.1.17 | exactPredecessor | Kāśikā and Nyāsa explicitly exclude 69 so that its finite target can begin a sentence. | Rule address and ordered requirement lists. The effective preceding word is supplied at application. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.17.htm
theorem exactPredecessor : RuleExact "8.1.17" (transmit (fun a => segment a 1 18 51) [.precedingPada]) PredecessorSpec := by
  refine ⟨?_, ⟨⟨⟨8,1,68⟩,[.genitivePada],[.genitivePada,.precedingPada]⟩, by decide⟩,
    ⟨⟨⟨8,1,69⟩,[],[.precedingPada]⟩, by decide⟩⟩
  intro q
  simp [transmit_iff,segment_iff,PredecessorSpec,and_assoc]
  intros
  omega

def accentConditions : List Requirement :=
  [.lowPitch,.entire,.nonInitial .rc,.nonInitial .sloka]

def WholeLowSpec (q : Scope) :=
  q.next.chapter = 8 ∧ q.next.quarter = 1 ∧ 18 < q.next.number ∧ q.next.number < 75 ∧
  q.proposed.reverse = .nonInitial .sloka :: .nonInitial .rc :: .entire ::
    .lowPitch :: q.prior.reverse

-- coverage: 8.1.18 | exactWholeLow | Pass whole-expression low pitch and both pāda-initial exclusions to the remaining rules of 8.1.
-- reading: 8.1.18 | exactWholeLow | Kāśikā covers both ṛc and śloka quarters. Entire applies to material mentioned or substituted, including whole-subanta substitutions. | Rule address, inherited context and proposed list of accent requirements. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactWholeLow : RuleExact "8.1.18" (transmit (fun a => segment a 1 19 56) accentConditions) WholeLowSpec := by
  refine ⟨?_, ⟨⟨⟨8,1,74⟩,[],accentConditions⟩, by decide⟩,
    ⟨⟨⟨8,1,28⟩,[],[.lowPitch,.entire,.nonInitial .rc]⟩, by decide⟩⟩
  intro q
  simp [transmit_iff,segment_iff,WholeLowSpec,accentConditions,and_assoc]
  intros
  omega

/-! ## Restrictions on a tiṅ lowering

The existing SentenceAccent analysis supplies the full effective
padas of this sentence, nearest first in each direction. A syntactic
link is distinct from adjacency. Earlier and later verbs refer to
the connected series, even when a member has its own clause. We test
a particular ground for retaining accent against the default 8.1.28.
This default itself requires a non-tiṅ predecessor and an interior
metrical position. The independent accent is retained on a successful
prohibition. Two branches can coincide on an already low contour. -/

namespace Finite

open SentenceAccent (Word Frame Query Candidate candidate Effect Choice Keeps Low
  gotra Gotra linked Linked caGroup)

def applyTone (q : Query) (b : Bool) (mode : Treatment) :=
  candidate q.f && b && (realize mode q.input).contains q.result

theorem eligible (f : Frame) : candidate f = true ↔ Candidate f := by
  unfold candidate Candidate
  cases f.left <;> simp [and_assoc,and_left_comm,and_comm]

theorem applyTone_iff (q : Query) (b : Bool) (t : Treatment) :
    applyTone q b t = true ↔ Candidate q.f ∧ b = true ∧ Effect q t := by
  cases t <;> simp [applyTone,eligible,Effect,Choice,Keeps,Low,realize,nighata,
      List.eq_replicate_iff,and_assoc]

private def verb (s : String) : Word := {key := s, kind := .tin}
private def noun (s : String) : Word := {key := s, kind := .sup}
private def particle (s : String) : Word := {key := s, kind := .nipata, link := .direct}
private def ordinary : Frame := {head := verb "pacati", left := [noun "devadatta"]}
private def keep (f : Frame) : Query := ⟨f,[.udatta,.anudatta],[.udatta,.anudatta]⟩
private def lowered (f : Frame) : Query := ⟨f,[.udatta,.anudatta],[.anudatta,.anudatta]⟩

/-! ## Hi and mutually dependent finite predicates

Nyāsa explains even the single protection as arising where multiple
verbs are in construction with hi. In particular this is not an
option for a lone verb. Take the vikalpa reading of the number
protected in that construction. The wording counts one or more
and gives no positional test such as the prathama of 59. Kāśikā
illustrates two protected members and, twice, just the first.
Padamañjarī further assigns the distribution in particular passages
by Vedic usage. We test a proposed joint accent against the local
license, not free interchangeability of recitations of a given text.

The series is one parsed correlation, with the same particle marked
by index in each member's surrounding context (nearest-first left
words, followed by nearest-first right words). Its sides are the
semantic reason and consequence marked by this causal hi. We test
that the marker occurs, is directly related, and that both sides
are present. No limit of two predicates is imposed. Every member is
submitted for an actual 28 lowering decision. Earlier or later verbs
outside this correlation need no decision under this rule. -/

inductive Side where | reason | consequence | independent
  deriving DecidableEq

structure Correlate where
  q : Query
  side : Side
  index : Nat

structure Correlation where
  connective : Word
  terms : List Correlate

def compatible (w : Word) (t : Correlate) :=
  applyTone t.q (t.q.f.vedic && t.side != .independent &&
    (SentenceAccent.surrounding t.q.f)[t.index]? == some w) .either

def Compatible (w : Word) (t : Correlate) :=
  Candidate t.q.f ∧ t.q.f.vedic = true ∧
    (t.side = .reason ∨ t.side = .consequence) ∧
    (t.q.f.left ++ t.q.f.right)[t.index]? = some w ∧ (Keeps t.q ∨ Low t.q)

theorem compatible_iff (w : Word) (t : Correlate) :
    compatible w t = true ↔ Compatible w t := by
  cases e : t.side <;>
    simp [compatible,Compatible,applyTone_iff,e,SentenceAccent.surrounding,
      Effect,Choice,and_assoc]

def correlated (c : Correlation) :=
  c.connective.kind == .nipata && c.connective.key == "hi" && c.connective.link == .direct &&
  c.terms.any (fun t => t.side == .reason) &&
  c.terms.any (fun t => t.side == .consequence) &&
  c.terms.all (compatible c.connective) &&
  c.terms.any (fun t => t.q.result == t.q.input)

def CorrelatedSpec (c : Correlation) :=
  c.connective.kind = .nipata ∧ c.connective.key = "hi" ∧ c.connective.link = .direct ∧
  (∃ t ∈ c.terms, t.side = .reason) ∧ (∃ t ∈ c.terms, t.side = .consequence) ∧
  (∀ t ∈ c.terms, Compatible c.connective t) ∧ ∃ t ∈ c.terms, Keeps t.q

private def reasonFrame : Frame :=
  {head := verb "vadati",left := [noun "matta",particle "hi",noun "anṛta"],
   right := [noun "pāpman",noun "enam",verb "vipunāti"],vedic := true}

private def consequenceFrame : Frame :=
  {head := verb "vipunāti",left := [noun "enam",noun "pāpman",verb "vadati",
    noun "matta",particle "hi",noun "anṛta"],vedic := true}

private def cause : Correlate :=
  ⟨⟨reasonFrame,[.udatta,.anudatta,.anudatta],[.udatta,.anudatta,.anudatta]⟩,.reason,1⟩

private def effect : Correlate :=
  ⟨⟨consequenceFrame,[.anudatta,.udatta,.anudatta,.anudatta],
      [.anudatta,.udatta,.anudatta,.anudatta]⟩,.consequence,4⟩

private def flatten (t : Correlate) : Correlate :=
  {t with q := {t.q with result := nighata t.q.input}}

-- coverage: 8.1.35 | exactCorrelated | In a Vedic hi correlation of multiple finite verbs, protect one or more from lowering and check the contours jointly.
-- reading: 8.1.35 | exactCorrelated | Nyāsa on vikalpa of the number protected and cause and consequence. The joint local license precedes the assignment to particular texts by usage in Padamañjarī. | One syntactic correlation with common particle and positions, semantic roles, register, default lowering contexts, input and proposed pitches. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.35.htm
theorem exactCorrelated : RuleExact "8.1.35" correlated CorrelatedSpec := by
  refine ⟨?_, ⟨⟨particle "hi",[cause,effect]⟩, by decide⟩,
    ⟨⟨particle "hi",[flatten cause,flatten effect]⟩, by decide⟩⟩
  intro q
  simp [correlated,CorrelatedSpec,List.any_eq_true,List.all_eq_true,
    compatible_iff,Keeps,and_assoc]

theorem noSolitary (w : Word) (t : Correlate) :
    correlated ⟨w,[t]⟩ = false := by
  cases e : t.side <;> simp [correlated,e]

theorem jointProtection (c : Correlation) (h : correlated c = true) :
    (∃ t ∈ c.terms, ∃ u ∈ c.terms, t ≠ u) ∧
    (∃ v ∈ c.terms, v.q.result = v.q.input) := by
  obtain ⟨_,_,_,⟨t,ht,et⟩,⟨u,hu,eu⟩,_,k⟩ := (exactCorrelated.iff_spec c).mp h
  refine ⟨⟨t,ht,u,hu,?_⟩,k⟩
  intro e
  rw [e,eu] at et
  contradiction

theorem correlationControls :
    correlated ⟨particle "hi",[cause,flatten effect]⟩ = true ∧
    correlated ⟨particle "hi",[cause,{effect with side := .independent}]⟩ = false ∧
    correlated ⟨particle "hi",[cause,{effect with index := 3}]⟩ = false ∧
    correlated ⟨particle "hi",
      [{cause with q := {cause.q with f := {reasonFrame with vedic := false}}},effect]⟩ = false ∧
    correlated ⟨particle "hi",[cause,{effect with q := {effect.q with result := []}}]⟩ = false :=
  by decide

/-! ## Ehi manye and the Vedic postposition restriction -/

/-- The two words form the directly related expression. Their
lakāras and lexical keys belong to the upstream parse. The ridicule
reading concerns the whole utterance. The change of grammatical
person is a separate operation, so we test both forms of man. -/
structure Joke where
  q : Query
  first : Word
  second : Word
  atIndex : Nat
  ridicule : Bool

def sentence (f : Frame) := f.left.reverse ++ f.head :: f.right

def tease (j : Joke) :=
  applyTone j.q
    ((sentence j.q.f)[j.atIndex]? == some j.first &&
      (sentence j.q.f)[j.atIndex+1]? == some j.second &&
      j.q.f.head.lakara == .lrt && j.first.kind == .tin && j.first.key == "ehi" &&
      j.second.kind == .tin && ["manye","manyase"].contains j.second.key &&
      j.first.link == .direct && j.second.link == .direct)
    (if j.ridicule then .retain else .lower)

def TeaseSpec (j : Joke) :=
  Candidate j.q.f ∧ (sentence j.q.f)[j.atIndex]? = some j.first ∧
  (sentence j.q.f)[j.atIndex+1]? = some j.second ∧
  j.q.f.head.lakara = .lrt ∧ j.first.kind = .tin ∧
  j.first.key = "ehi" ∧ j.second.kind = .tin ∧
  (j.second.key = "manye" ∨ j.second.key = "manyase") ∧
  j.first.link = .direct ∧ j.second.link = .direct ∧
  ((j.ridicule = true ∧ Keeps j.q) ∨ (j.ridicule = false ∧ Low j.q))

private def invitation : Word := {verb "ehi" with link := .direct, lakara := .lot}
private def believe (s : String) : Word := {verb s with link := .direct}
private def future (s : String) : Frame :=
  {head := {verb (if s == "manye" then "bhokṣyase" else "bhokṣye") with lakara := .lrt},
   left := [noun "odana",believe s,invitation]}

-- coverage: 8.1.46 | exactTease | Keep lṛṭ accent under the ehi manye construction in jest and restore lowering for the serious reading.
-- reading: 8.1.46 | exactTease | Kāśikā restricts the motion-command protection of 51. The person of manye is incidental and manyase supplies the contrast. | Tiṅ context, the connected two-word expression, lexical and inflectional analysis, intended ridicule and contours. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactTease : RuleExact "8.1.46" tease TeaseSpec := by
  refine ⟨?_,⟨⟨keep (future "manye"),invitation,believe "manye",0,true⟩,by decide⟩,
    ⟨⟨keep (future "manyase"),invitation,believe "manyase",0,false⟩,by decide⟩⟩
  intro j
  cases h : j.ridicule <;> simp [tease,TeaseSpec,h,applyTone_iff,Effect,and_assoc]

theorem teaseControls :
    tease ⟨lowered (future "manyase"),invitation,believe "manyase",0,false⟩ = true ∧
    tease ⟨keep (future "manyase"),invitation,believe "manye",0,true⟩ = false ∧
    tease ⟨keep ordinary,invitation,believe "manye",0,true⟩ = false := by decide

/-- For 56 we evaluate the contribution of a specific postposed link.
The selected index allows a gap. The Nyāsa contrasts para with a
locative that would have forced adjacency. The effect of a different
link, whether earlier in the sentence or governed by a later rule,
is independent. -/
structure Post where
  q : Query
  index : Nat

def three (w : Word) :=
  w.kind == .nipata && ["yat","hi","tu"].contains w.key

def Three (w : Word) :=
  w.kind = .nipata ∧ (w.key = "yat" ∨ w.key = "hi" ∨ w.key = "tu")

def postposed (x : Post) :=
  match x.q.f.right[x.index]? with
  | none => false
  | some w => applyTone x.q (x.q.f.vedic && w.link == SentenceAccent.Link.direct)
      (if three w then .retain else .lower)

def PostposedSpec (x : Post) :=
  Candidate x.q.f ∧ x.q.f.vedic = true ∧ ∃ w,
    x.q.f.right[x.index]? = some w ∧ w.link = .direct ∧
      ((Three w ∧ Keeps x.q) ∨ (¬ Three w ∧ Low x.q))

private def afterWord (w : Word) : Frame := {ordinary with right := [w], vedic := true}

-- coverage: 8.1.56 | exactPostposed | In Vedic usage only a following linked yat, hi or tu protects against lowering on the postposed ground.
-- reading: 8.1.56 | exactPostposed | Nyāsa on para including separation and Kāśikā on niyama, excluding a following ehi even under the earlier motion-command provision. | Effective padas, register, right-hand index and direct syntactic link, lexical identities and full contours. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.56.htm
theorem exactPostposed : RuleExact "8.1.56" postposed PostposedSpec := by
  refine ⟨?_,⟨⟨keep (afterWord (particle "hi")),0⟩,by decide⟩,
    ⟨⟨keep (afterWord invitation),0⟩,by decide⟩⟩
  intro x
  cases h : x.q.f.right[x.index]? with
  | none => simp [postposed,PostposedSpec,h]
  | some w =>
    have eq : three w = true ↔ Three w := by simp [three,Three]
    by_cases hs : Three w <;>
      simp [postposed,PostposedSpec,h,applyTone_iff,eq,hs,Effect,and_assoc]

theorem postposedControls :
    postposed ⟨keep {ordinary with vedic := true, right := [noun "agni",particle "tu"]},1⟩ = true ∧
    postposed ⟨lowered {afterWord invitation with head := {verb "rohāva" with lakara := .lot}},0⟩ = true ∧
    postposed ⟨keep {afterWord (particle "hi") with opening := .sloka},0⟩ = false := by decide

/-! The next two locatives concern the immediate right context.
Agateḥ here tests the effective word immediately before tiṅ. It
means a non-upasarga, so a cvi gati such as śuklī does not exclude
retention. A suffix is adjacent within the formation, whereas
a gotrādi or particle is a following word. -/

def unprefixed (f : Frame) := f.left.head?.any (fun w => w.kind != .upasarga)

def Unprefixed (f : Frame) :=
  ∃ w rest, f.left = w :: rest ∧ w.kind ≠ .upasarga

theorem unprefixed_iff (f : Frame) : unprefixed f = true ↔ Unprefixed f := by
  cases h : f.left <;> simp [Unprefixed,unprefixed,h]

inductive Junction where
  | nextWord
  | taddhita (key : String) (pitch : Contour)
  | second (origin : Origin)

structure Joined where
  q : Query
  joint : Junction

def immediate (w : Word) :=
  (w.kind == .nipata && ["cana","cit","iva"].contains w.key) || gotra w

def Immediate (w : Word) :=
  (w.kind = .nipata ∧ (w.key = "cana" ∨ w.key = "cit" ∨ w.key = "iva")) ∨ Gotra w

theorem immediate_iff (w : Word) : immediate w = true ↔ Immediate w := by
  simp [immediate,Immediate,gotra,Gotra,and_comm]

/-- A tiṅ key identifies the analyzed verbal form. Also compare
its inflectional features and preverbs. The occurrence-specific
syntactic links need not be identical. -/
def sameVerb (w v : Word) :=
  v.kind == .tin && w.key == v.key && w.lakara == v.lakara &&
    w.person == v.person && w.number == v.number && w.preverbs == v.preverbs

def SameVerb (w v : Word) :=
  v.kind = .tin ∧ w.key = v.key ∧ w.lakara = v.lakara ∧ w.person = v.person ∧
    w.number = v.number ∧ w.preverbs = v.preverbs

def touches (x : Joined) :=
  match x.joint with
  | .nextWord => x.q.f.right.head?.any immediate
  | .taddhita _ vowels => vowels.all (· == Tone.anudatta)
  | .second source =>
    source == Origin.whole && x.q.f.right.head?.any (sameVerb x.q.f.head)

def Touches (x : Joined) := match x.joint with
  | .nextWord => ∃ w ws, x.q.f.right = w :: ws ∧ Immediate w
  | .taddhita _ vowels => ∀ t ∈ vowels, t = Tone.anudatta
  | .second source => source = Origin.whole ∧
      ∃ w ws, x.q.f.right = w :: ws ∧ SameVerb x.q.f.head w

theorem touches_iff (x : Joined) : touches x = true ↔ Touches x := by
  cases h : x.joint with
  | nextWord => cases e : x.q.f.right <;> simp [Touches,touches,h,e,immediate_iff]
  | second _ => cases e : x.q.f.right <;> simp [Touches,touches,h,e,sameVerb,SameVerb,and_assoc]
  | _ => simp [Touches,touches,h,List.all_eq_true,and_assoc]

def continuation (x : Joined) :=
  applyTone x.q (unprefixed x.q.f && touches x) .retain

def ContinuationSpec (x : Joined) :=
  Candidate x.q.f ∧ Unprefixed x.q.f ∧ Touches x ∧ Keeps x.q

-- coverage: 8.1.57 | exactContinuation | Keep the tiṅ pitch after a non-upasarga for the three particles, gotrādi, a low taddhita or āmreḍita.
-- reading: 8.1.57 | exactContinuation | Nyāsa and Kāśikā. The 27 gaṇa includes both semantic qualifications. Only low taddhitas allow this pitch to survive suffix accent. | Tiṅ context, immediate continuation, lexical keys, gaṇa use, suffix tones or whole-repeat identity, and proposed pitches. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.57.htm
theorem exactContinuation : RuleExact "8.1.57" continuation ContinuationSpec := by
  refine ⟨?_, ⟨⟨keep ordinary,.taddhita "kalpap" [.anudatta,.anudatta]⟩, by decide⟩,
    ⟨⟨keep ordinary,.taddhita "deśya" [.anudatta,.udatta]⟩, by decide⟩⟩
  intro q
  simp [continuation,ContinuationSpec,applyTone_iff,unprefixed_iff,touches_iff,Effect,and_assoc]

def following (q : Query) :=
  applyTone q (unprefixed q.f && q.f.right.head?.any SentenceAccent.sideParticle) .retain

def FollowingSpec (q : Query) :=
  Candidate q.f ∧ Unprefixed q.f ∧
    (∃ w rest, q.f.right = w :: rest ∧ SentenceAccent.SideParticle w) ∧ Keeps q

-- coverage: 8.1.58 | exactFollowing | Keep the tiṅ contour immediately before ca, vā, ha, aha or eva after a non-upasarga.
-- reading: 8.1.58 | exactFollowing | Kāśikā takes cādi from 24 and carries agateḥ from 57, without the first-verb restriction. | Effective neighboring padas, lexical analysis of the particle, default context and contours. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactFollowing : RuleExact "8.1.58" following FollowingSpec := by
  refine ⟨?_, ⟨keep (afterWord (particle "ca")), by decide⟩,
    ⟨keep {ordinary with right := [noun "odana",particle "ca"]}, by decide⟩⟩
  intro q
  cases h : q.f.right <;>
    simp [following,FollowingSpec,applyTone_iff,Effect,unprefixed_iff,h,
      SentenceAccent.sideParticle,SentenceAccent.SideParticle,caGroup,and_assoc]

theorem acrossGati :
    let cv : Word := {key := "śuklī", gati := true}
    let up : Word := {key := "pra", gati := true, kind := .upasarga}
    let f := {afterWord (particle "cana") with head := verb "karoti"}
    continuation ⟨keep {f with left := [cv]},.nextWord⟩ = true ∧
    continuation ⟨keep {f with left := [up]},.nextWord⟩ = false ∧
    continuation ⟨keep (afterWord (noun "gotra")),.nextWord⟩ = false ∧
    continuation ⟨keep (afterWord {noun "gotra" with sense := .frequency}),.nextWord⟩ = true ∧
    continuation ⟨keep {ordinary with right := [verb "pacati"]},.second .whole⟩ = true ∧
    continuation ⟨keep {ordinary with right := [verb "pacati"]},.second .independent⟩ = false ∧
    continuation ⟨keep {ordinary with right := [verb "khādati"]},.second .whole⟩ = false := by decide

/-! ## The first finite ending in a linked series

The context contains overt padas on either side, with unpronounced
words recorded separately. The special ca of conditional meaning has
the distinct lexical key caṇ, as under 30. A series is ordered by
utterance, not by person. The direct relation can span intervening
words. -/

def firstIn (q : Query) (b : Bool) (t : Treatment) :=
  applyTone q (q.f.earlierVerbs.isEmpty && b) t

def First (q : Query) := Candidate q.f ∧ q.f.earlierVerbs = []

theorem first_iff (q : Query) (b : Bool) (t : Treatment) :
    firstIn q b t = true ↔ First q ∧ b = true ∧ Effect q t := by
  simp [firstIn,First,applyTone_iff,and_assoc]

def particleIn (f : Frame) (keys : List String) :=
  linked (fun w => w.kind == .nipata && keys.contains w.key) f

def ParticleIn (f : Frame) (p : String → Prop) :=
  Linked f (fun w => w.kind = .nipata ∧ p w.key)

theorem particleIn_iff (f : Frame) (keys : List String) :
    particleIn f keys = true ↔ ParticleIn f (· ∈ keys) := by
  simp only [particleIn,ParticleIn,linked,Linked,SentenceAccent.surrounding,
    SentenceAccent.Nearby,List.any_eq_true,List.mem_append,Bool.and_eq_true,
    beq_iff_eq,List.contains_iff_mem]

private def connected (w : Word) : Frame :=
  {ordinary with left := [noun "devadatta",w], laterVerbs := [2]}

def coordinate (q : Query) :=
  firstIn q (!q.f.laterVerbs.isEmpty && particleIn q.f ["ca","vā"]) .retain

def CoordinateSpec (q : Query) :=
  First q ∧ q.f.laterVerbs ≠ [] ∧ ParticleIn q.f (fun s => s = "ca" ∨ s = "vā") ∧ Keeps q

-- coverage: 8.1.59 | exactCoordinate | Keep the first tiṅ accent under conjunction with ca or alternation with vā, on either side.
-- reading: 8.1.59 | exactCoordinate | Nyāsa on the plurality of connected verbs and yoga in either direction. The non-upasarga restriction of 58 lapses here. | Default context, connected verb series in utterance order, lexical particles with direct links, original and proposed pitches. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.59.htm
theorem exactCoordinate : RuleExact "8.1.59" coordinate CoordinateSpec := by
  refine ⟨?_, ⟨keep (connected (particle "ca")), by decide⟩,
    ⟨keep {connected (particle "ca") with earlierVerbs := [1]}, by decide⟩⟩
  intro q
  simp [coordinate,CoordinateSpec,first_iff,particleIn_iff,Effect,and_assoc]

def significant (f : Frame) (key : String) (uses : List SentenceAccent.Sense) :=
  linked (fun w => w.kind == .nipata && w.key == key && uses.contains w.sense) f

def Significant (f : Frame) (key : String) (p : SentenceAccent.Sense → Prop) :=
  Linked f (fun w => w.kind = .nipata ∧ w.key = key ∧ p w.sense)

theorem significant_iff (f : Frame) (s : String) (ks : List SentenceAccent.Sense) :
    significant f s ks = true ↔ Significant f s (· ∈ ks) := by
  simp only [significant,Significant,linked,Linked,SentenceAccent.surrounding,
    SentenceAccent.Nearby,List.any_eq_true,List.mem_append,Bool.and_eq_true,
    beq_iff_eq,List.contains_iff_mem,and_assoc]

def rebuke (q : Query) :=
  firstIn q (significant q.f "ha" [.transgression]) .retain

def RebukeSpec (q : Query) :=
  First q ∧ Significant q.f "ha" (· = .transgression) ∧ Keeps q

-- coverage: 8.1.60 | exactRebuke | Keep the first verb accent with ha in a rebuke for breaching custom.
-- reading: 8.1.60 | exactRebuke | Kāśikā understands kṣiyā as a violation of conduct, distinct from generic censure. Protraction is later. | Effective words, position in the series, linked particle and interpretation, contours. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactRebuke : RuleExact "8.1.60" rebuke RebukeSpec := by
  refine ⟨?_, ⟨keep (connected {particle "ha" with sense := .transgression}), by decide⟩,
    ⟨keep (connected {particle "ha" with sense := .censure}), by decide⟩⟩
  intro q
  simp [rebuke,RebukeSpec,first_iff,significant_iff,Effect]

def allocation (q : Query) :=
  firstIn q (significant q.f "aha" [.allocation,.transgression]) .retain

def AllocationSpec (q : Query) :=
  First q ∧ Significant q.f "aha" (fun s => s = .allocation ∨ s = .transgression) ∧ Keeps q

-- coverage: 8.1.61 | exactAllocation | Keep the first verb accent with aha in distinct commissions or a rebuke for a breach of conduct.
-- reading: 8.1.61 | exactAllocation | Kāśikā carries kṣiyā by ca and takes viniyoga as assigning actions with different purposes. | Effective words, related aha, the commissioning or breach interpretation, series and contours. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactAllocation : RuleExact "8.1.61" allocation AllocationSpec := by
  refine ⟨?_, ⟨keep (connected {particle "aha" with sense := .allocation}), by decide⟩,
    ⟨keep (connected {particle "ha" with sense := .allocation}), by decide⟩⟩
  intro q
  simp [allocation,AllocationSpec,first_iff,significant_iff,Effect]

/-- Omitted means understood in the current utterance but not spoken.
For 62, emphasis is specifically the restrictive use of eva. We
compare discourse identities of the agents of the two commissions,
which need not be overtly expressed in the endings. -/
structure Ellipsis where
  q : Query
  firstAgent : Nat
  otherAgent : Nat

def silent (f : Frame) (keys : List String) := f.omitted.any fun w =>
  w.kind == .nipata && !w.audible && w.link == .direct && keys.contains w.key

def Silent (f : Frame) (p : String → Prop) :=
  ∃ w ∈ f.omitted, w.kind = .nipata ∧ w.audible = false ∧ w.link = .direct ∧ p w.key

theorem silent_iff (f : Frame) (ks : List String) :
    silent f ks = true ↔ Silent f (· ∈ ks) := by
  simp [silent,Silent,List.any_eq_true,and_assoc]

def restrictive (e : Ellipsis) :=
  significant e.q.f "eva" [.emphasis] &&
    silent e.q.f [if e.firstAgent == e.otherAgent then "ca" else "aha"]

def Restrictive (e : Ellipsis) :=
  Significant e.q.f "eva" (· = .emphasis) ∧
  ((e.firstAgent = e.otherAgent ∧ Silent e.q.f (· = "ca")) ∨
   (e.firstAgent ≠ e.otherAgent ∧ Silent e.q.f (· = "aha")))

theorem restrictive_iff (e : Ellipsis) : restrictive e = true ↔ Restrictive e := by
  by_cases h : e.firstAgent = e.otherAgent <;>
    simp [restrictive,Restrictive,h,significant_iff,silent_iff]

private def omittedWord (key : String) : Word := {particle key with audible := false}

private def only (key : String) : Frame :=
  {connected {particle "eva" with sense := .emphasis} with omitted := [omittedWord key]}

def onlyEva (e : Ellipsis) := firstIn e.q (restrictive e) .retain

def OnlyEvaSpec (e : Ellipsis) := First e.q ∧ Restrictive e ∧ Keeps e.q

-- coverage: 8.1.62 | exactOnlyEva | Require retention on the first verb with restrictive eva and omitted ca for one agent or aha for different agents.
-- reading: 8.1.62 | exactOnlyEva | Kāśikā distinguishes coordination from exclusive allocation by agent identity. Padamañjarī on 63 makes this branch obligatory. | Effective padas and their meanings, understood particles, discourse referents of the agents, series and pitch tracks. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/अष्टमोऽध्यायः/प्रथमः_पादः
theorem exactOnlyEva : RuleExact "8.1.62" onlyEva OnlyEvaSpec := by
  refine ⟨?_, ⟨⟨keep (only "ca"),1,1⟩, by decide⟩,
    ⟨⟨keep (only "ca"),1,2⟩, by decide⟩⟩
  intro q
  simp [onlyEva,OnlyEvaSpec,first_iff,restrictive_iff,Effect]

def absentParticle (e : Ellipsis) :=
  firstIn e.q (silent e.q.f caGroup && !restrictive e) .either

def AbsentParticleSpec (e : Ellipsis) :=
  First e.q ∧ Silent e.q.f (fun s =>
    s = "ca" ∨ s = "vā" ∨ s = "ha" ∨ s = "aha" ∨ s = "eva") ∧
  ¬ Restrictive e ∧ Choice e.q

private def unsaid (s : String) : Frame :=
  {ordinary with omitted := [omittedWord s], laterVerbs := [2]}

-- coverage: 8.1.63 | exactAbsentParticle | Offer retention and lowering on the first verb with omitted cādi outside the obligatory branch of 62.
-- reading: 8.1.63 | exactAbsentParticle | Kāśikā takes cādi as the five particles of 24. Padamañjarī explicitly preserves obligatory retention under 62. | Understood particle and links, restrictive eva and agents when applicable, effective context and contours. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/अष्टमोऽध्यायः/प्रथमः_पादः
theorem exactAbsentParticle : RuleExact "8.1.63" absentParticle AbsentParticleSpec := by
  refine ⟨?_, ⟨⟨lowered (unsaid "vā"),1,2⟩, by decide⟩,
    ⟨⟨lowered (only "aha"),1,2⟩, by decide⟩⟩
  intro q
  simp [absentParticle,AbsentParticleSpec,first_iff,silent_iff,caGroup,
    Bool.eq_false_iff,restrictive_iff,Effect,and_assoc]

def vedicPair (q : Query) :=
  firstIn q (q.f.vedic && particleIn q.f ["vai","vāva"]) .either

def VedicPairSpec (q : Query) :=
  First q ∧ q.f.vedic = true ∧ ParticleIn q.f (fun s => s = "vai" ∨ s = "vāva") ∧ Choice q

-- coverage: 8.1.64 | exactVedicPair | Allow both accents for the first Vedic verb related to vai or vāva.
-- reading: 8.1.64 | exactVedicPair | Kāśikā carries the first finite ending and optional retention, introducing the Vedic restriction. | Register, preceding context, connected series, particle links and pitch tracks. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactVedicPair : RuleExact "8.1.64" vedicPair VedicPairSpec := by
  refine ⟨?_, ⟨lowered {connected (particle "vai") with vedic := true}, by decide⟩,
    ⟨lowered (connected (particle "vai")), by decide⟩⟩
  intro q
  simp [vedicPair,VedicPairSpec,first_iff,particleIn_iff,Effect,and_assoc]

def contrastMarker (w : Word) :=
  w.kind == .sup && (w.key == "anya" || (w.key == "eka" && w.sense == .contrast))

def contrast (q : Query) := firstIn q (q.f.vedic && linked contrastMarker q.f) .either

def ContrastSpec (q : Query) :=
  First q ∧ q.f.vedic = true ∧
  Linked q.f (fun w => w.kind = .sup ∧
    (w.key = "anya" ∨ (w.key = "eka" ∧ w.sense = .contrast))) ∧ Choice q

private def oneUse (s : SentenceAccent.Sense) : Frame :=
  {connected {noun "eka" with link := .direct, sense := s} with vedic := true}

-- coverage: 8.1.65 | exactContrast | Offer both readings of the first Vedic verb with anya or eka in the sense of another.
-- reading: 8.1.65 | exactContrast | Padamañjarī restricts polysemous eka to the meaning of anya. Mere numerical unity is excluded. | Lexical stem of the inflected word, contextual use of eka, direct links, Vedic usage, series and contour. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/अष्टमोऽध्यायः/प्रथमः_पादः
theorem exactContrast : RuleExact "8.1.65" contrast ContrastSpec := by
  refine ⟨?_, ⟨keep (oneUse .contrast), by decide⟩,
    ⟨keep (oneUse .other), by decide⟩⟩
  intro q
  simp only [contrast,ContrastSpec,first_iff,Effect,linked,Linked,
    SentenceAccent.surrounding,SentenceAccent.Nearby,contrastMarker,List.any_eq_true,
    List.mem_append,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,and_assoc]

def relative (q : Query) :=
  applyTone q (q.f.left.any (·.yadMember)) .retain

def RelativeSpec (q : Query) :=
  Candidate q.f ∧ (∃ w ∈ q.f.left, w.yadMember = true) ∧ Keeps q

private def preceded (y : Bool) : Frame :=
  {ordinary with left := [noun "vāyu",{noun "yadryañc" with yadMember := y}], earlierVerbs := [1]}

-- coverage: 8.1.66 | exactRelative | Keep a following finite accent after any pada containing lexical yad, even across intervening words.
-- reading: 8.1.66 | exactRelative | Kāśikā drops first position and Vedic usage. The unrestricted yad formation includes compounds and derivatives. The yāthākāmya vārttika is separate. | Effective preceding words of this sentence, occurrence of the lexical constituent yad in each, tiṅ context and pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactRelative : RuleExact "8.1.66" relative RelativeSpec := by
  refine ⟨?_, ⟨keep (preceded true), by decide⟩,
    ⟨keep (preceded false), by decide⟩⟩
  intro q
  simp [relative,RelativeSpec,applyTone_iff,Effect,List.any_eq_true]

theorem optionalContrasts :
    onlyEva ⟨keep (only "aha"),1,2⟩ = true ∧
    absentParticle ⟨keep (unsaid "ca"),1,1⟩ = true ∧
    absentParticle ⟨lowered (unsaid "ca"),1,1⟩ = true ∧
    vedicPair (keep {connected (particle "vāva") with vedic := true}) = true ∧
    contrast (lowered (oneUse .contrast)) = true ∧
    relative (lowered (preceded true)) = false := by decide

/-! ## Renewed lowering

A praising word is adjacent to the whole expression it qualifies.
At 67 that is a nominal member of the same compound. At 68 the
target includes any immediately attached upasargas. An intervening
cvi such as śuklī is a separate word outside this group. At 69 the
trigger follows the finite form, whether or not a pada precedes. -/

def praise (w : Word) :=
  w.link == .direct && w.sense == .praise &&
    ["kāṣṭha","dāruṇa","amātāputra","ayuta","adbhuta","anukta","bhṛśa","ghora",
     "parama","su","ati"].contains w.key

def Praise (w : Word) :=
  w.link = .direct ∧ w.sense = .praise ∧
  (w.key = "kāṣṭha" ∨ w.key = "dāruṇa" ∨ w.key = "amātāputra" ∨ w.key = "ayuta" ∨
   w.key = "adbhuta" ∨ w.key = "anukta" ∨ w.key = "bhṛśa" ∨ w.key = "ghora" ∨
   w.key = "parama" ∨ w.key = "su" ∨ w.key = "ati")

def Praised (f : Frame) := ∃ w ws, f.left = w :: ws ∧ Praise w

theorem praised_iff (f : Frame) : f.left.head?.any praise = true ↔ Praised f := by
  cases h : f.left <;> simp [Praised,h,praise,Praise,and_assoc]

structure Compound where
  q : Query
  sameCompound : Bool

def praisedMember (c : Compound) :=
  SentenceAccent.run (fun f => c.sameCompound && f.head.kind == .sup &&
    f.opening == .internal && f.left.head?.any praise) .lower c.q

def PraisedMemberSpec (c : Compound) :=
  c.sameCompound = true ∧ c.q.f.head.kind = .sup ∧ c.q.f.opening = .internal ∧
  Praised c.q.f ∧ Low c.q

private def intensifier : Word :=
  {noun "kāṣṭha" with link := .direct, sense := .praise}

private def teacher : Frame := {head := noun "adhyāpaka", left := [intensifier]}

theorem lower_iff (p : Frame → Bool) (q : Query) :
    SentenceAccent.run p .lower q = true ↔ p q.f = true ∧ Low q := by
  cases h : p q.f <;> simp [SentenceAccent.run,h,realize,Low,List.eq_replicate_iff,nighata]

-- coverage: 8.1.67 | exactPraisedMember | Lower the whole praised nominal following one of the eleven kāṣṭhādi members in a compound.
-- reading: 8.1.67 | exactPraisedMember | Kāśikā interprets the m loss as the ordinary absence of inflection in this compound, excluding a separate adverb in the sentence. | Compound analysis, lexical identity of preceding member, its direct praise relation, head category, metrical position and pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactPraisedMember : RuleExact "8.1.67" praisedMember PraisedMemberSpec := by
  refine ⟨?_, ⟨⟨lowered teacher,true⟩, by decide⟩,
    ⟨⟨lowered teacher,false⟩, by decide⟩⟩
  intro q
  simp [praisedMember,PraisedMemberSpec,lower_iff,praised_iff,and_assoc]

/-- For the group rules only, left and right lie outside the entire
target. Each prefix contributes one contour in spoken order. The
named effects on the group precede independent rules for individual
gatis. The metrical boundary is the start of this target. -/
structure Group where
  f : Frame
  upasargas : List Contour
  finite : Contour
  proposed : List Contour

def entering (g : Group) := g.upasargas ++ [g.finite]

def Deaccented : List Contour → List Contour → Prop
  | [],[] => True
  | i :: is, o :: os => LowTrack i o ∧ Deaccented is os
  | _,_ => False

theorem map_iff (is os : List Contour) :
    os = is.map nighata ↔ Deaccented is os := by
  induction is generalizing os with
  | nil => cases os <;> simp [Deaccented]
  | cons i is ih => cases os <;> simp [Deaccented,low_track,ih]

def wholeGroup (g : Group) (b allow : Bool) :=
  g.f.head.kind == .tin && g.f.opening == .internal && b &&
    (g.proposed == (entering g).map nighata || (allow && g.proposed == entering g))

def FiniteGroup (g : Group) := g.f.head.kind = .tin ∧ g.f.opening = .internal

theorem group_iff (g : Group) (b a : Bool) :
    wholeGroup g b a = true ↔ FiniteGroup g ∧ b = true ∧
      (Deaccented (entering g) g.proposed ∨ (a = true ∧ g.proposed = entering g)) := by
  simp [wholeGroup,FiniteGroup,map_iff,and_assoc]

def praisedVerb (g : Group) :=
  wholeGroup g (g.f.left.head?.any praise) false

def PraisedVerbSpec (g : Group) :=
  FiniteGroup g ∧ Praised g.f ∧ Deaccented (entering g) g.proposed

private def admired : Group :=
  ⟨{ordinary with left := [intensifier,{noun "yad" with yadMember := true}]},
    [[.udatta]],[.udatta,.anudatta],[[.anudatta],[.anudatta,.anudatta]]⟩

-- coverage: 8.1.68 | exactPraisedVerb | Lower all vowels in the finite verb and its upasargas immediately after a praising kāṣṭhādi.
-- reading: 8.1.68 | exactPraisedVerb | Kāśikā and Nyāsa include zero or more upasargas, with renewed lowering even under yad. Other gatis do not join this target. | Parsed verbal group with one contour per constituent, external words, direct praise relation, metrical start and output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.68.htm
theorem exactPraisedVerb : RuleExact "8.1.68" praisedVerb PraisedVerbSpec := by
  refine ⟨?_, ⟨admired, by decide⟩,
    ⟨{admired with proposed := [[.udatta],[.anudatta,.anudatta]]}, by decide⟩⟩
  intro q
  simp [praisedVerb,PraisedVerbSpec,group_iff,praised_iff]

theorem cviGap :
    let cv : Word := {key := "śuklī", gati := true}
    let f := {admired.f with left := cv :: admired.f.left}
    praisedVerb ⟨f,[],[.udatta],[[.anudatta]]⟩ = false ∧
    praisedVerb ⟨admired.f,[],[.udatta],[[.anudatta]]⟩ = true := by decide

inductive Focus where | act | agent | other
  deriving DecidableEq

structure Criticism where
  group : Group
  focus : Focus
  pluralMeaning : Bool

def critic (w : Word) :=
  w.kind == .sup && w.link == .direct && w.sense == .censure && !gotra w

def Critic (w : Word) :=
  w.kind = .sup ∧ w.link = .direct ∧ w.sense = .censure ∧ ¬ Gotra w

theorem critic_iff (w : Word) : critic w = true ↔ Critic w := by
  by_cases h : w.sense = .censure <;>
    simp [critic,Critic,gotra,Gotra,h,and_assoc]

def censure (c : Criticism) :=
  wholeGroup c.group
    (c.focus == .act && c.group.f.right.head?.any critic) c.pluralMeaning

def CensureSpec (c : Criticism) :=
  FiniteGroup c.group ∧ c.focus = .act ∧
    (∃ w ws, c.group.f.right = w :: ws ∧ Critic w) ∧
    (Deaccented (entering c.group) c.group.proposed ∨
     (c.pluralMeaning = true ∧ c.group.proposed = entering c.group))

private def blamed (s : String) : Group :=
  ⟨{head := verb "pacati", right := [{noun s with link := .direct, sense := .censure}]},
    [],[.udatta,.anudatta],[[.anudatta,.anudatta]]⟩

-- coverage: 8.1.69 | exactCensure | Lower the verb and its upasargas before a non-gotrādi subanta censuring the action, optionally in plural meaning.
-- reading: 8.1.69 | exactCensure | Kāśikā with the action qualification and Padamañjarī on plural optionality. This operation concerns the verbal group alone, independent of pitch assignment to pūti. | Group, pāda position, following nominal, link and target of censure, gotrādi membership, plurality of meaning and pitches. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/अष्टमोऽध्यायः/प्रथमः_पादः
theorem exactCensure : RuleExact "8.1.69" censure CensureSpec := by
  refine ⟨?_, ⟨⟨blamed "pūti",.act,false⟩, by decide⟩,
    ⟨⟨blamed "gotra",.act,false⟩, by decide⟩⟩
  intro q
  cases h : q.group.f.right <;>
    simp [censure,CensureSpec,h,group_iff,critic_iff,and_assoc]

theorem censureControls :
    let g := blamed "mithyā"
    let p := {g with f := {g.f with head := {verb "pacanti" with number := .plural}}}
    censure ⟨g,.agent,false⟩ = false ∧ censure ⟨g,.act,false⟩ = true ∧
    censure ⟨{g with proposed := entering g},.act,false⟩ = false ∧
    censure ⟨{p with proposed := entering p},.act,true⟩ = true ∧
    censure ⟨p,.act,true⟩ = true := by decide

/-! ## The two adjacent environments for gati

The effective right context starts with the next pada. A direct
link here signifies attachment to the same verbal action. For
successive gatis this means the outer gati modifies the action
already qualified by the inner one, as in abhi + ud + harati
(Padamañjarī ad 70). Neither rule requires a word to the left. -/

def gatiFrame (test : Word → Bool) (f : Frame) :=
  f.opening == .internal && f.head.gati &&
    f.right.head?.any (fun w => w.link == .direct && test w)

def NextTo (q : Query) (P : Word → Prop) :=
  q.f.opening = .internal ∧ q.f.head.gati = true ∧
    (∃ w ws, q.f.right = w :: ws ∧ w.link = .direct ∧ P w) ∧ Low q

theorem gati_iff (test : Word → Bool) (P : Word → Prop)
    (h : ∀ w, test w = true ↔ P w) (q : Query) :
    SentenceAccent.run (gatiFrame test) .lower q = true ↔ NextTo q P := by
  cases e : q.f.right <;> simp [lower_iff,gatiFrame,NextTo,e,h,and_assoc]

private def gatiWord (name : String) : Word :=
  {key := name,kind := .upasarga,link := .direct,gati := true}

private def adjacent : Frame :=
  {head := gatiWord "abhi",right := [gatiWord "ud",verb "harati"]}

def successive := SentenceAccent.run (gatiFrame Word.gati) .lower

def SuccessiveSpec (q : Query) := NextTo q (fun w => w.gati = true)

-- coverage: 8.1.70 | exactSuccessive | Lower the entire first gati immediately before another gati of the same verbal complex.
-- reading: 8.1.70 | exactSuccessive | Padamañjarī on the two relational uses of gati. The first may still be a gati in separation, but does not receive this lowering across a gap. | Same-sentence padas, attachment to a common verbal action, gati designations, metrical opening and target contours. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/अष्टमोऽध्यायः/प्रथमः_पादः
theorem exactSuccessive : RuleExact "8.1.70" successive SuccessiveSpec := by
  refine ⟨?_, ⟨lowered adjacent, by decide⟩,
    ⟨lowered {adjacent with right := [noun "mandra",gatiWord "ud",verb "harati"]}, by decide⟩⟩
  intro q
  exact gati_iff _ _ (fun _ => Iff.rfl) q

/-- These two portions together give the current pitch of the
following pada after any nighāta of the verb. In particular the
inflectional portion can contain the only high pitch. -/
structure Following where
  q : Query
  base : Contour
  affixes : Contour

def beforeHigh (x : Following) :=
  SentenceAccent.run (gatiFrame (fun w => w.kind == .tin &&
    (x.base ++ x.affixes).contains Tone.udatta)) .lower x.q

def BeforeHighSpec (x : Following) :=
  NextTo x.q (fun w => w.kind = .tin ∧
    (Tone.udatta ∈ x.base ∨ Tone.udatta ∈ x.affixes))

private def beforeKaroti : Query :=
  ⟨{head := gatiWord "pra",left := [noun "yad"],
    right := [{verb "karoti" with link := .direct}]},[.udatta],[.anudatta]⟩

-- coverage: 8.1.71 | exactBeforeHigh | Lower a gati before an immediately following tiṅ ending word with high pitch anywhere in that word.
-- reading: 8.1.71 | exactBeforeHigh | Kāśikā on the explicit mention of tiṅ to include a high in the affix. This is the prescription on the finite word, separate from the debated extension to ām derivatives. | Linked padas, their grammatical classes, metrical opening, complete pitch of the next word in two parts and proposed gati accent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactBeforeHigh : RuleExact "8.1.71" beforeHigh BeforeHighSpec := by
  refine ⟨?_, ⟨⟨beforeKaroti,[.anudatta],[.udatta,.anudatta]⟩, by decide⟩,
    ⟨⟨beforeKaroti,[.anudatta],[.svarita,.anudatta]⟩, by decide⟩⟩
  intro q
  exact gati_iff _ _ (fun w => by simp) q.q

theorem noHighAfterLowering (q : Query) (x y : Contour) :
    beforeHigh ⟨q,nighata x,nighata y⟩ = false := by
  apply Bool.eq_false_iff.mpr
  simp [Ne,exactBeforeHigh.iff_spec,BeforeHighSpec,NextTo,nighata,List.mem_replicate]

/-! ## 72–74. Effective left context

Focus on one occurrence in the left context of an operation.
The actual utterance still contains that occurrence. The question
is what earlier words the operation on the *later* target sees.
The metrical test here belongs to the earlier vocative, following
Padamañjarī ad 72. It notes a difficulty applying this at a pāda
opening to passages such as indra piba. We follow the stated scope
of 18 here, without predicting all recitation variants.

The denotation is the addressee or group indicated in this context.
The descriptions list the semantic restrictions of each expression
in this reading, including implied ones. The same referent can be
addressed by synonyms. In that case the second expression adds no
restriction. The comparison is relative, so the middle member of
a chain may be specific relative to its predecessor and general
relative to its successor. -/

structure Description where
  word : Word
  denotation : Nat
  restrictions : List String

structure View where
  prior : Description
  opening : SentenceAccent.Opening
  target : Description
  nearer : List Word
  farther : List Word
  proposed : List Word

def earlier (v : View) := v.prior.word.vocative && v.opening == .internal

def Earlier (v : View) :=
  v.prior.word.vocative = true ∧ v.opening = .internal

def visible (v : View) := v.nearer ++ v.prior.word :: v.farther
def omitted (v : View) := v.nearer ++ v.farther

def Shown (v : View) :=
  v.proposed.reverse = v.farther.reverse ++ v.prior.word :: v.nearer.reverse

def Hidden (v : View) :=
  v.proposed.reverse = v.farther.reverse ++ v.nearer.reverse

theorem shown_iff (v : View) : v.proposed = visible v ↔ Shown v := by
  unfold Shown visible
  rw [← List.reverse_inj]
  simp [List.reverse_append]

theorem hidden_iff (v : View) : v.proposed = omitted v ↔ Hidden v := by
  unfold Hidden omitted
  rw [← List.reverse_inj, List.reverse_append]

private def formOfAddress (k : String) (n : SentenceAccent.Number)
    (i : Nat) (attrs : List String) : Description :=
  ⟨{noun k with number := n, vocative := true},i,attrs⟩

private def rivers : View :=
  ⟨formOfAddress "gaṅgā" .singular 1 ["river"],.internal,
   formOfAddress "yamunā" .singular 2 ["river"],[],[noun "me",noun "imam"],
   [noun "me",noun "imam"]⟩

def ignorePrior (v : View) := earlier v && v.proposed == omitted v

def IgnorePriorSpec (v : View) := Earlier v ∧ Hidden v

-- coverage: 8.1.72 | exactIgnorePrior | Make an earlier vocative transparent to operations on later words, exposing any words behind it.
-- reading: 8.1.72 | exactIgnorePrior | Padamañjarī on both types of trigger and apādādau. This is the default effective context before 73–74, leaving the utterance and the earlier word's own operations intact. | Focused left occurrence, designation, position relative to a metrical pāda, surrounding words of this sentence and proposed left view. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/अष्टमोऽध्यायः/प्रथमः_पादः
theorem exactIgnorePrior : RuleExact "8.1.72" ignorePrior IgnorePriorSpec := by
  refine ⟨?_, ⟨rivers, by decide⟩,
    ⟨{rivers with proposed := visible rivers}, by decide⟩⟩
  intro q
  simp [ignorePrior,IgnorePriorSpec,Earlier,earlier,hidden_iff]

def restricts (a b : List String) :=
  a.all (fun x => b.contains x) && b.any (fun y => !a.contains y)

def Narrower (a b : List String) :=
  (∀ x ∈ a, x ∈ b) ∧ ∃ y ∈ b, y ∉ a

theorem restricts_iff (a b : List String) :
    restricts a b = true ↔ Narrower a b := by
  simp [restricts,Narrower,List.all_eq_true,List.any_eq_true]

def distinguishes (v : View) :=
  earlier v && v.nearer.isEmpty && v.target.word.vocative &&
    v.prior.denotation == v.target.denotation &&
    restricts v.prior.restrictions v.target.restrictions

def Distinguishes (v : View) :=
  Earlier v ∧ v.nearer = [] ∧ v.target.word.vocative = true ∧
    v.prior.denotation = v.target.denotation ∧
    Narrower v.prior.restrictions v.target.restrictions

theorem distinguishes_iff (v : View) : distinguishes v = true ↔ Distinguishes v := by
  simp [distinguishes,Distinguishes,Earlier,earlier,restricts_iff,and_assoc]

private def fires : View :=
  let a := formOfAddress "agni" .singular 1 ["fire"]
  ⟨a,.internal,formOfAddress "gṛhapati" .singular 1 ["fire","household"],[],[],[a.word]⟩

def generalCall (v : View) := distinguishes v && v.proposed == visible v

def GeneralCallSpec (v : View) := Distinguishes v ∧ Shown v

-- coverage: 8.1.73 | exactGeneralCall | Restore the preceding general vocative before a co-referential more specific vocative.
-- reading: 8.1.73 | exactGeneralCall | Nyāsa on contextual restriction, including a general term in a chain, excluding synonyms. This is the prohibition before plural optionality. | Adjacent addresses, metrical position of the first, referent identities and contextual descriptive content, full proposed view. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.73.htm
theorem exactGeneralCall : RuleExact "8.1.73" generalCall GeneralCallSpec := by
  refine ⟨?_, ⟨fires, by decide⟩,
    ⟨{fires with target := {fires.target with restrictions := ["fire"]}}, by decide⟩⟩
  intro q
  simp [generalCall,GeneralCallSpec,distinguishes_iff,shown_iff]

private def grammarians : View :=
  let a := formOfAddress "brāhmaṇa" .plural 1 ["brahmin"]
  ⟨a,.internal,formOfAddress "vaiyākaraṇa" .plural 1 ["brahmin","grammarian"],[],[],[]⟩

def pluralCall (v : View) :=
  distinguishes v && v.prior.word.number == .plural &&
    [visible v,omitted v].contains v.proposed

def PluralCallSpec (v : View) :=
  Distinguishes v ∧ v.prior.word.number = .plural ∧ (Shown v ∨ Hidden v)

-- coverage: 8.1.74 | exactPluralCall | Allow both visibility and transparency of a plural general vocative before the more specific address.
-- reading: 8.1.74 | exactPluralCall | Nyāsa with the transmitted bahuvacanam requirement on the earlier vocative. The relation to the second is inherited from 73. | Same address analysis and proposed context as in 73, grammatical number of the first expression. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.74.htm
theorem exactPluralCall : RuleExact "8.1.74" pluralCall PluralCallSpec := by
  refine ⟨?_, ⟨grammarians, by decide⟩,
    ⟨{fires with proposed := []}, by decide⟩⟩
  intro q
  simp [pluralCall,PluralCallSpec,distinguishes_iff,shown_iff,hidden_iff,and_assoc]

/-- Resolution at a given occurrence, after both exceptions. -/
def viewOf (v : View) :=
  if distinguishes v then
    if v.prior.word.number == .plural then pluralCall v else generalCall v
  else if earlier v then ignorePrior v else v.proposed == visible v

def effectiveFrame (v : View) : Frame :=
  {head := v.target.word,left := v.proposed}

theorem addressControls :
    let seen := {grammarians with proposed := visible grammarians}
    viewOf grammarians = true ∧ viewOf seen = true ∧
    SentenceAccent.address (effectiveFrame grammarians) = false ∧
    SentenceAccent.address (effectiveFrame seen) = true ∧
    viewOf fires = true ∧ viewOf {fires with proposed := []} = false ∧
    viewOf rivers = true ∧ SentenceAccent.address (effectiveFrame rivers) = true ∧
    viewOf {rivers with opening := .rc} = false := by decide

end Finite

end Panini.Certified.Repetition
