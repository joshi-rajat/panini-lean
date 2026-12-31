import Panini.Whole.FinalKap
import Panini.Certified.CompoundClass
import Panini.Certified.AttributeUsage
import Panini.Certified.AccentRemainders
import Panini.Certified.FirstAccent
import Panini.Grammar.Phonemes

/-!
# From two inflected supports to the primary accent of a compound

Enumerate joined readings of the same two occurrences. The four constructions
here are residual bahuvrīhi, instrumental cause of a quality, co-referential
modification, and dative with sukha. The second and fourth use only the
specified subcases of 2.1.30 and 2.1.36. The first uses the formation stage of
FinalKap, before samāsānta. The attributive reading requires usage evidence.
Only contributors with at most one primary mark are admitted. The two stems
are in their direct concatenation forms after ordinary ending loss. We test
the original case, derive the IAST lexical keys and count the SLP1 vowel
slots from the *same* two inputs. There is no independent compound label,
prior accent rule, output length or proposed pitch supplied by a caller.

The general final high of 6.1.223 gives way to preserving the marked first
member under 6.2.1, the instrumental branch of 6.2.2, 6.2.3 except eta,
6.2.15 in a benefit reading, or 6.2.16 with exceptional delight. The first
member may be wholly low. In that case even a bahuvrīhi gets final high.
The supplied assessment of exceptional pleasure is relative to a contextual
standard. Only its order matters. Future joy refers to the denoted activity.
This models the dative sukha reading as one possible analysis of a recipient,
without assuming that every instance of 6.2.16 has that case.

Sources and examples follow the Kāśikā and Nyāsa, including the explicit
exception and low-member discussion under 6.2.1, the colour counterexample,
and the contrast between later benefit and heightened delight.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.29.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.56.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm

Scope assumes the supplied word senses, classes, pitch lexicon, comparison
classes and semantic records. It stops at the primary vowel tier before
sandhi, inflection, dependent svarita and sentence lowering. It excludes
free phrases, aluk, stem changes, additional compound endings, the other
grounds of 6.2.2, 6.2.4–14 and later specific accent rules. A default here
is relative to this competition. Rejecting a reading makes no claim about
other possible constructions.
-/

namespace Panini.Whole.FirstTone

open Certified Batch Grammar.Phonemes
open FirstAccent (Contour high falling)
open B134 (Pitch)

structure Member where
  id : Nat
  stem : B163.Stem
  sup : B018.Sup
  tones : Contour
  unitId : Nat := 1
  ref : Nat := 1
  ground : Nat := 1
  sense : String := ""
  possible : List Nat := []
  colour : Bool := false
  quality : Bool := false

def Member.key (w : Member) := Integration.Nasal.spell w.stem
def Member.count (w : Member) := B132.nuclei (slp w.stem)
def Member.word (w : Member) : B018.Word := ⟨w.id,w.key,.sup w.sup⟩
def Member.term (w : Member) : CompoundScope.Term :=
  ⟨w.word,w.unitId,w.ref,w.ground,false⟩
def Member.reading (w : Member) : AttributeUsage.Reading :=
  ⟨w.term,w.sense,w.possible⟩
def Member.token (w : Member) : FinalKap.Token :=
  let c : B023.Vibhakti := match (B018.caseAt w.sup).val with
    | 0 => .nom | 1 => .acc | 2 => .ins | 3 => .dat
    | 4 => .abl | 5 => .gen | _ => .loc
  (⟨w.id,slp w.stem,some c⟩,w.ref)

structure Input where
  a : Member
  b : Member
  target : Nat := 0
  links : List (Nat × Nat × B023.Vibhakti) := []
  prior : Coordination.Record := []
  dependencies : B018.Dependencies := []
  causes : B018.Dependencies := []
  citations : List AttributeUsage.Citation := []
  laterJoy : List Nat := []
  ordinary : Nat := 0
  pleasure : Nat := 0

inductive Reading where
  | external | instrumental | modifier | dative
  deriving DecidableEq

def possession (i : Input) : FinalKap.Input :=
  { left := i.a.token, right := i.b.token, target := i.target,
    links := i.links, prior := i.prior }

def causal (i : Input) : CompoundClass.Analysis :=
  { x := i.a.word, y := i.b.word, links := i.dependencies,
    right := if i.b.quality then [.quality] else [], causes := i.causes }

def paired (i : Input) : CompoundScope.Pair := ⟨i.a.term,i.b.term⟩

def description (i : Input) : AttributeUsage.Input :=
  ⟨i.a.reading,i.b.reading,i.citations⟩

def join (i : Input) : Reading → Bool
  | .external => FinalKap.valid (possession i)
  | .instrumental =>
    i.b.key != "artha" && CompoundClass.run .freeTat CompoundClass.caused
      ⟨causal i,.joined .tatpurusa i.a.word i.b.word⟩
  | .modifier =>
    B018.caseAt i.a.sup == 0 && B018.caseAt i.b.sup == 0 &&
      AttributeUsage.offers ⟨description i,.joined .tatpurusa [i.a.word,i.b.word]⟩
  | .dative =>
    i.b.key == "sukha" && CompoundScope.purposeRun
      ⟨paired i,.other,.neuter,.compound .tatpurusa (paired i).members,none⟩

/-- Independent witnesses for the four formations. In the instrumental
case a dependency may point either way but causation may not. -/
def Formation (i : Input) : Reading → Prop
  | .external => FinalKap.Valid (possession i)
  | .instrumental =>
    i.b.key ≠ "artha" ∧ CompoundClass.supported (causal i) ∧
    CompoundClass.triplet i.a.word 2 ∧ i.b.quality = true ∧ (i.a.id,i.b.id) ∈ i.causes
  | .modifier =>
    B018.caseAt i.a.sup = 0 ∧ B018.caseAt i.b.sup = 0 ∧
    AttributeUsage.Linked i.a.reading i.b.reading ∧
    AttributeUsage.Warrant i.a.reading.key i.b.reading.key i.citations true
  | .dative =>
    i.b.key = "sukha" ∧ CompoundScope.HasCase i.a.term 3 ∧ CompoundScope.Related (paired i)

-- connects: Panini.Certified.CompoundClass | Panini.Certified.CompoundScope | join_iff | Causation and intended recipient fit different triplets of the same first support.
-- connects: Panini.Whole.FinalKap | Panini.Certified.AttributeUsage | join_iff | Separate external-reference and common-reference evidence for a fixed pair of occurrences.
theorem join_iff (i : Input) (r : Reading) : join i r = true ↔ Formation i r := by
  cases r with
  | external => exact FinalKap.valid_iff _
  | instrumental =>
    rw [join,Bool.and_eq_true,bne_iff_ne,CompoundClass.exactQuality.iff_spec]
    by_cases h : i.b.key = "artha"
    · simp [Formation,h]
    cases hq : i.b.quality <;>
      simp [Formation,CompoundClass.spec,CompoundClass.causedSpec,
        CompoundClass.outcome,causal,Member.word,h,hq]
  | modifier =>
    simp [join,AttributeUsage.exactAttribute.iff_spec,AttributeUsage.Prescription,
      Formation,description,Member.reading,Member.term,and_assoc]
  | dative =>
    rw [join,Bool.and_eq_true,beq_iff_eq,CompoundScope.exactDative.iff_spec]
    by_cases h : i.b.key = "sukha" <;>
      simp [Formation,CompoundScope.dativeSpec,CompoundScope.Joins,
        paired,CompoundScope.Pair.members,Member.term,Member.word,h]

def aligned (w : Member) :=
  decide (0 < w.count) && w.tones.length == w.count &&
    decide ((w.tones.filter Option.isSome).length ≤ 1)

def Aligned (w : Member) :=
  0 < w.count ∧ w.tones.length = w.count ∧ (w.tones.filter Option.isSome).length ≤ 1

theorem aligned_iff (w : Member) : aligned w = true ↔ Aligned w := by
  simp [aligned,Aligned,and_assoc]

def Ready (i : Input) := Aligned i.a ∧ Aligned i.b

def total (i : Input) := B132.nuclei (slp (i.a.stem ++ i.b.stem))

theorem total_count (i : Input) : total i = i.a.count + i.b.count := by
  simp [total,Member.count,B132.nuclei,slp,List.filter_append]

def encode : Option Pitch → B132.Tone
  | none => .low | some .udatta => .udatta | some .svarita => .svarita

def general (i : Input) (z : Contour) : AccentRemainders.Samasa :=
  ⟨⟨{base := slp (i.a.stem ++ i.b.stem)},z.map encode⟩,
   .elsewhere,slp i.b.stem,i.b.tones.map encode⟩

def normal (i : Input) : Contour := List.replicate (total i - 1) none ++ [high]
def saved (i : Input) : Contour := i.a.tones ++ List.replicate i.b.count none

theorem last_iff (i : Input) (h : Ready i) (z : Contour) :
    FirstAccent.AtEnd i.a.tones i.b.count z ↔ z = normal i := by
  simp [FirstAccent.AtEnd,FirstAccent.low_iff,normal,total_count,h.1.2.1]

theorem saved_iff (i : Input) (z : Contour) :
    FirstAccent.Preserved i.a.tones i.b.count z ↔ z = saved i := by
  simp [FirstAccent.Preserved,FirstAccent.low_iff,saved]

private theorem encode_injective (x y : Contour) :
    x.map encode = y.map encode ↔ x = y := by
  let inv : B132.Tone → Option Pitch := fun
    | .low => none | .udatta => high | .svarita => falling
  have cancel (z : Contour) : (z.map encode).map inv = z := by
    have e : inv ∘ encode = id := by
      funext a
      rcases a with _|(_|_) <;> rfl
    simp [List.map_map,e]
  exact ⟨fun eq => by simpa only [cancel] using congrArg (List.map inv) eq,
    fun eq => congrArg _ eq⟩

-- connects: Panini.Certified.AccentRemainders | Panini.Certified.FirstAccent | general_iff | The last vowel of both concatenated stems is exactly the competing high in the preservation model.
theorem general_iff (i : Input) (h : Ready i) (z : Contour) :
    AccentRemainders.compound (general i z) = true ↔
      FirstAccent.AtEnd i.a.tones i.b.count z := by
  have pos : 0 < total i := by rw [total_count]; exact Nat.add_pos_right _ h.2.1
  have tail : total i - (total i - 1) - 1 = 0 := by omega
  have mapNormal : (normal i).map encode = B132.acute (total i - 1) 0 := by
    simp [normal,B132.acute,B132.lows,encode,high]
  rw [AccentRemainders.exactCompound.iff_spec,last_iff i h,← encode_injective,mapNormal]
  simp only [AccentRemainders.Compound,general,AccentBases.BeforeSuffix,
    AccentBases.Peak,AccentBases.size]
  change ((_ ∨ _) ∧ total i ≠ 0 ∧ total i - 1 < total i + 0 ∧
    z.map encode = B132.acute (total i - 1) (total i + 0 - (total i - 1) - 1)) ↔ _
  rw [Nat.add_zero,tail]
  exact (and_iff_right (.inr trivial)).trans
    ((and_iff_right (by omega)).trans (and_iff_right (by omega)))

/-- The tags are internal records of successful formation. In particular
the instrumental tag is justified by the original suP triplet in join_iff.
The caller never chooses an accent rule. -/
def frame (i : Input) (r : Reading) : FirstAccent.Compound :=
  let base : FirstAccent.Compound := { first := i.a.key, second := i.b.key }
  match r with
  | .external => {base with kind := .bahuvrihi}
  | .instrumental => {base with sourceCase := .instrumental}
  | .modifier =>
    { base with
      kind := .apposition
      roles := if i.a.colour then [.colour] else []
      heads := if i.b.colour then [.colour] else []
      senses := if i.laterJoy.contains i.a.ref then [.benefit] else [] }
  | .dative =>
    { base with
      sourceCase := .dative
      senses := if i.ordinary < i.pleasure then [.specialDelight] else [] }

def keep (i : Input) (r : Reading) (z : Contour) :=
  let q : FirstAccent.Query := ⟨frame i r,i.a.tones,i.b.count,z⟩
  match r with
  | .external => FirstAccent.run FirstAccent.possessive .retain q
  | .instrumental => FirstAccent.run FirstAccent.firstClasses .retain q
  | .modifier =>
    FirstAccent.run FirstAccent.colours .retain q || FirstAccent.run FirstAccent.benefit .retain q
  | .dative => FirstAccent.run FirstAccent.delight .retain q

def Ground (i : Input) : Reading → Prop
  | .external | .instrumental => True
  | .modifier =>
    (i.a.colour = true ∧ i.b.colour = true ∧ i.b.key ≠ "eta") ∨
    ((i.b.key = "sukha" ∨ i.b.key = "priya") ∧ i.a.ref ∈ i.laterJoy)
  | .dative => (i.b.key = "sukha" ∨ i.b.key = "priya") ∧ i.ordinary < i.pleasure

def ExceptionApplies (i : Input) (r : Reading) :=
  Ground i r ∧ ∃ p : Pitch, some p ∈ i.a.tones

theorem keep_iff (i : Input) (r : Reading) (z : Contour) :
    keep i r z = true ↔
      ExceptionApplies i r ∧ FirstAccent.Preserved i.a.tones i.b.count z := by
  cases r with
  | external =>
    simp [keep,FirstAccent.exactPossessive.iff_spec,FirstAccent.Possessive,frame,
      FirstAccent.Event,FirstAccent.Realizes,ExceptionApplies,Ground]
  | instrumental =>
    simp [keep,FirstAccent.exactFirstClasses.iff_spec,FirstAccent.FirstClasses,
      FirstAccent.Tat,frame,FirstAccent.Event,FirstAccent.Realizes,ExceptionApplies,Ground]
  | modifier =>
    have cond {α : Type} [DecidableEq α] (a : α) (p : Prop) [Decidable p] :
        a ∈ (if p then [a] else []) ↔ p := by by_cases hp : p <;> simp [hp]
    simp [keep,FirstAccent.exactColours.iff_spec,FirstAccent.exactBenefit.iff_spec,
      FirstAccent.Colours,FirstAccent.Benefit,FirstAccent.Tat,frame,cond,
      FirstAccent.Event,FirstAccent.Realizes,ExceptionApplies,Ground,or_and_right,and_assoc]
  | dative =>
    by_cases h : i.ordinary < i.pleasure <;>
      simp [keep,FirstAccent.exactDelight.iff_spec,FirstAccent.Delight,
        FirstAccent.Tat,frame,FirstAccent.Event,FirstAccent.Realizes,
        ExceptionApplies,Ground,h,and_assoc]

inductive Site where
  | first | last
  deriving DecidableEq

abbrev Trace := Reading × Site

def Result (i : Input) (r : Reading) (site : Site) (z : Contour) : Prop :=
  match site with
  | .first => ExceptionApplies i r ∧ FirstAccent.Preserved i.a.tones i.b.count z
  | .last => ¬ ExceptionApplies i r ∧ FirstAccent.AtEnd i.a.tones i.b.count z

def Allows (i : Input) (t : Trace) (z : Contour) :=
  Ready i ∧ Formation i t.1 ∧ Result i t.1 t.2 z

def Domain (i : Input) := Ready i ∧ ∃ r, Formation i r

def winner (i : Input) (r : Reading) : Site × Contour :=
  if keep i r (saved i) then (.first,saved i) else (.last,normal i)

-- connects: Panini.Certified.FirstAccent | Panini.Certified.AccentRemainders | exact_run | A qualified marked first member excludes the otherwise licensed final peak.
theorem winner_iff (i : Input) (h : Ready i) (r : Reading) (s : Site) (z : Contour) :
    winner i r = (s,z) ↔ Result i r s z := by
  have probe : keep i r (saved i) = true ↔ ExceptionApplies i r := by
    rw [keep_iff,saved_iff,and_iff_left rfl]
  by_cases e : ExceptionApplies i r <;> cases s <;>
    simp [winner,probe,e,Result,saved_iff,last_iff i h,eq_comm]

def readings : List Reading := [.external,.instrumental,.modifier,.dative]

def run (i : Input) : List (Trace × Contour) :=
  if aligned i.a && aligned i.b && AccentRemainders.compound (general i (normal i)) then
    (readings.filter (join i)).map fun r =>
      let w := winner i r
      ((r,w.1),w.2)
  else []

private theorem gate (i : Input) :
    (aligned i.a && aligned i.b && AccentRemainders.compound (general i (normal i))) = true
      ↔ Ready i := by
  rw [Bool.and_eq_true,Bool.and_eq_true,aligned_iff,aligned_iff]
  exact ⟨And.left,fun h => ⟨h,(general_iff i h _).mpr ((last_iff i h _).mpr rfl)⟩⟩

-- connects: Panini.Whole.FinalKap | Panini.Certified.FirstAccent | exact_run | Both the joined external reading and its actual pitch must survive on the given pair.
-- connects: Panini.Certified.CompoundClass | Panini.Certified.FirstAccent | exact_run | A causal instrumental contributes its first pitch only after the quality construction succeeds.
-- connects: Panini.Certified.AttributeUsage | Panini.Certified.FirstAccent | exact_run | Mutually restrictive attested modifiers license colour and benefit readings with an ordinary fallback.
-- connects: Panini.Certified.CompoundScope | Panini.Certified.FirstAccent | exact_run | The sukha dative formation is checked before testing exceptional pleasure.
theorem exact_run (i : Input) (t : Trace) (z : Contour) :
    (t,z) ∈ run i ↔ Allows i t z := by
  obtain ⟨r,s⟩ := t
  have all (a : Reading) : a ∈ readings := by cases a <;> decide
  by_cases h : Ready i
  · rw [run,if_pos ((gate i).mpr h)]
    simp only [List.mem_map,List.mem_filter,all,true_and,
      join_iff,Prod.mk.injEq,Allows,h]
    constructor
    · rintro ⟨a,ha,⟨rfl,hs⟩,hz⟩
      exact ⟨ha,(winner_iff i h a s z).mp (Prod.ext hs hz)⟩
    · rintro ⟨hr,hz⟩
      have eq := (winner_iff i h r s z).mpr hz
      exact ⟨r,hr,⟨rfl,congrArg Prod.fst eq⟩,congrArg Prod.snd eq⟩
  · rw [run,if_neg (mt (gate i).mp h)]
    simp [Allows,h]

/-- Every licensed reading has a continuation, even in the absence
of a single marked vowel on the first stem. -/
theorem continues (i : Input) (r : Reading) (h : Ready i) (hr : Formation i r) :
    ((r,(winner i r).1),(winner i r).2) ∈ run i :=
  (exact_run ..).mpr ⟨h,hr,(winner_iff i h r _ _).mp rfl⟩

theorem progress (i : Input) : Domain i ↔ ∃ t z, Allows i t z := by
  constructor
  · rintro ⟨h,r,hr⟩
    exact ⟨_,_,(exact_run ..).mp (continues i r h hr)⟩
  · rintro ⟨t,_,h,hr,_⟩
    exact ⟨h,t.1,hr⟩

def pass : Pass Input Trace Contour := ⟨Domain,Allows,run,exact_run,progress⟩

theorem one_per_reading {i : Input} {r : Reading} {s t : Site} {x y : Contour}
    (a : ((r,s),x) ∈ run i) (b : ((r,t),y) ∈ run i) : s = t ∧ x = y := by
  obtain ⟨h,_,hx⟩ := (exact_run ..).mp a
  obtain ⟨_,_,hy⟩ := (exact_run ..).mp b
  exact Prod.mk.inj (((winner_iff i h r s x).mpr hx).symm.trans
    ((winner_iff i h r t y).mpr hy))

theorem displacement {i : Input} {r : Reading} {z : Contour}
    (a : ((r,.first),z) ∈ run i) :
    AccentRemainders.compound (general i z) ≠ true := by
  obtain ⟨h,_,hx⟩ := (exact_run ..).mp a
  exact fun he => FirstAccent.distinct_sites _ _ _ h.2.1 hx.2 ((general_iff i h z).mp he)

theorem vowel_count {i : Input} {t : Trace} {z : Contour}
    (a : (t,z) ∈ run i) : z.length = total i := by
  obtain ⟨r,s⟩ := t
  obtain ⟨h,_,hx⟩ := (exact_run ..).mp a
  cases s with
  | first =>
    rw [(saved_iff i z).mp hx.2]
    simp [saved,total_count,h.1.2.1]
  | last =>
    rw [(last_iff i h z).mp hx.2]
    have hp : 0 < total i := by rw [total_count]; have := h.2.1; omega
    simp [normal]; omega

/-- One final-accent check, at most four formation tests and at most
five preservation probes. All other traversals are on finite input
lists or the resulting vowel lists. No candidate is fed back. -/
theorem bounded (i : Input) : (run i).length ≤ 4 := by
  unfold run
  split
  · rw [List.length_map]
    exact List.length_filter_le _ readings
  · simp

section Examples
open Sound
local instance : Coe Sound B163.Phone := ⟨B163.Phone.listed⟩

private def owner : Input :=
  { a := {id := 1,stem := [m,a,n,u,«ṣ»,y,a],sup := 0,tones := [none,none,falling]}
    b := {id := 2,stem := [n,.aa,th,a],sup := 0,tones := [high,none]}
    target := 2, links := [(1,2,.gen)] }

private def equalShare : Input :=
  {owner with
   a := {owner.a with stem := [s,a,m,a],tones := [none,none]}
   b := {owner.b with stem := [bh,.aa,g,a]}}

/-- Manuṣya-nātha retains independent svarita, sama-bhāga has only a
final high. A nominal link in place of a relation to an outside possessor
does not license the same construction. -/
theorem possession_controls :
    run owner = [((.external,.first),[none,none,falling,none,none])] ∧
    run equalShare = [((.external,.last),[none,none,none,high])] ∧
    run {owner with links := [(1,2,.nom)]} = [] ∧
    run {owner with a := {owner.a with tones := [none,falling]}} = [] := by decide

private def cut : Input :=
  { a := {id := 1,stem := [«ś»,a,«ṅ»,k,u,l,.aa],sup := 6,tones := [none,none,high]}
    b := {id := 2,stem := [kh,a,«ṇ»,«ḍ»,a],sup := 0,tones := [high,none],quality := true}
    dependencies := [(2,1)], causes := [(1,2)] }

theorem instrumental_controls :
    run cut = [((.instrumental,.first),[none,none,high,none,none])] ∧
    run {cut with causes := [(2,1)]} = [] ∧
    run {cut with a := {cut.a with sup := 9}} = [] := by decide

private def attested (x y : Member) : Input :=
  {a := x,b := y,citations := [[[x.reading.key,y.reading.key]]]}

private def dark : Member :=
  {id := 1,stem := [k,«ṛ»,«ṣ»,«ṇ»,a],sup := 0,tones := [none,high],
   colour := true,sense := "dark",possible := [1,2]}

private def mottled : Member :=
  {id := 2,stem := [s,.aa,r,a,«ṅ»,g,a],sup := 0,tones := [high,none,none],
   colour := true,sense := "mottled",possible := [1,3],ground := 2}

private def eta : Member :=
  {mottled with stem := [e,t,a],tones := [high,none],sense := "eta colour"}

/-- The eta contrast is before vowel coalescence. The last test removes
the compound citation while keeping the same colour annotations. -/
theorem colour_controls :
    run (attested dark mottled) = [((.modifier,.first),[none,high,none,none,none])] ∧
    run (attested dark eta) = [((.modifier,.last),[none,none,none,high])] ∧
    run {attested dark mottled with citations := []} = [] := by decide

private def going : Member :=
  {id := 1,stem := [g,a,m,a,n,a],sup := 0,tones := [high,none,none],
   sense := "going",possible := [1,2]}

private def sukha : Member :=
  {id := 2,stem := [s,u,kh,a],sup := 0,tones := [high,none],
   sense := "conducive to happiness",possible := [1,3],ground := 2}

private def riceDish : Input :=
  { a := {id := 1,stem := [b,r,.aa,h,m,a,«ṇ»,a],sup := 9,tones := [none,none,high]}
    b := {sukha with sense := "pleasing"}
    ordinary := 1, pleasure := 2 }

/-- Gamana-sukha and the recipient reading of brāhmaṇa-sukha.
Remove benefit evidence or reduce delight to the ordinary level to
isolate the general accent on the very same two vowel inventories. -/
theorem pleasure_controls :
    run {attested going sukha with laterJoy := [1]} =
      [((.modifier,.first),[high,none,none,none,none])] ∧
    run (attested going sukha) = [((.modifier,.last),[none,none,none,none,high])] ∧
    run riceDish = [((.dative,.first),[none,none,high,none,none])] ∧
    run {riceDish with pleasure := 1} = [((.dative,.last),[none,none,none,none,high])] := by
  decide

end Examples
end Panini.Whole.FirstTone
