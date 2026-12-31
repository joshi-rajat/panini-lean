import Panini.Whole.Attachment
import Panini.Whole.Retention
import Panini.Whole.RuGrammar
import Panini.Certified.AttestedLimits
import Panini.Certified.Relations
import Panini.Certified.RemainingVoices
import Panini.Certified.ItMarkers
import Panini.Derivation.Markers

/-!
# When manas keeps its instrumental and when it exposes final s

Kāśikā 6.3.3–4 gives the four instrumental compounds with kṛta and
contrasts manasādattā, manasāguptā as names with descriptive manodattā,
manoguptā. The Nyāsa on 6.3.3 explicitly uses 2.1.32. Here each
dependent is construed as a means. The input supplies the speaker's
efficacy ranking in one simple event, any earlier expressions of roles,
the lexical pairing, the head's derivational suffix and the intended
use of the whole. No conflicting designation or special case grant.
Only the singular instrumental branch and only a requested compound
are studied. The separate phrase option for descriptions is outside
the output. The head is analysed as a single nominative singular
nominal. We assume its stem spelling, including feminine formation.
Non-kta suffix proposals are tested and rejected under the narrower
Bālamanoramā reading of kartṛkaraṇe.

Output is the unaccented compound stem with its internal junction
resolved. Thus the first four are compared before the outer -m of
the cited neuters. A lost sup leaves the first member a pada for
final s. The ordinary named-ru visibility and u priority of Ru.chosen
are used. No new outer inflection, supplements, agent readings, or
general analysis of as-stems. The ājñāyin of 6.3.5 is a different
upapada construction (Nyāsa), excluded along with 6.3.6–7 and 12.
KeptCase treats bandha and a locative, while this study follows the
instrumental through marker loss or ru and guṇa at the same junction.

Kāśikā and Nyāsa, aluk and the lexical contrasts
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.5.htm

Kāśikā on the means and third case, Bālamanoramā on kartṛkaraṇe
(2.1.32 in project numbering), and the general internal luk
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.31.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm

Kāśikā on marker removal, ru, haś and guṇa
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm
-/
namespace Panini.Whole.BodyCase

open Batch Certified
open B063 (Case)
open AttestedLimits (Use)

inductive Cause where
  | ojas | sahas | ambhas | tamas
  deriving DecidableEq

inductive Act where
  | giving | guarding
  deriving DecidableEq

inductive Members where
  | made (byWhat : Cause)
  | mental (act : Act) (sense : Use)
  deriving DecidableEq

def Members.body : Members → String
  | .made .ojas => "oj"
  | .made .sahas => "sah"
  | .made .ambhas => "ambh"
  | .made .tamas => "tam"
  | .mental _ _ => "man"

def Members.left (m : Members) := m.body ++ "as"

def Members.phones : Members → List B126.Phone
  | .made _ => [.p .k,.p .«ṛ»,.p .t,.p .a]
  | .mental .giving _ => [.p .d,.p .a,.p .t,.p .t,.aa]
  | .mental .guarding _ => [.p .g,.p .u,.p .p,.p .t,.aa]

def Members.right : Members → String
  | .made _ => "kṛta"
  | .mental .giving _ => "dattā"
  | .mental .guarding _ => "guptā"

theorem sounds (m : Members) : Ru.spell m.phones = m.right := by
  cases m with
  | made => rfl
  | mental a _ => cases a <;> rfl

def Members.sense : Members → Use
  | .made _ => .description
  | .mental _ u => u

structure Input where
  pair : Members
  scene : B015.Scene
  rank : Relations.Scale
  nominal : Nat
  event : Nat
  leftUnit : Nat
  rightUnit : Nat
  count : Nat
  marks : List CaseAssignment.Expression := []
  suffix : AttestedLimits.Suffix

def argument (x : Input) : CaseAssignment.Argument :=
  ⟨⟨x.event,x.nominal,.instrument⟩,x.marks⟩

def citation (c : Case) := Nominal.notationOf (Nominal.recorded c .sg)

def offer (x : Input) (c : Case) :=
  Relations.instrument (⟨x.scene,x.nominal,[.karana]⟩,x.rank) &&
  Nominal.acceptsNumber c x.count .sg &&
  CaseAssignment.assign [.agent,.instrument] .instr
    ⟨argument x,.sg,c,citation c⟩

def Means (x : Input) :=
  x.nominal ∈ x.scene.participants ∧ 0 < x.rank x.nominal ∧
  (∀ y ∈ x.scene.participants, x.rank y ≤ x.rank x.nominal) ∧
  x.count = 1 ∧ CaseAssignment.Unexpressed (argument x)

-- connects: Panini.Certified.Relations | Panini.Certified.CaseAssignment | offer_iff | Only the positive maximal means whose own role remains open receives the third case at this singular slot.
theorem offer_iff (x : Input) (c : Case) :
    offer x c = true ↔ Means x ∧ c = .instr := by
  have read : c = .instr → (.instr,.sg) ∈ B063.readSup (citation c) := by
    rintro rfl
    exact (B063.readSupIff ..).mpr (Nominal.recitations .instr .sg).2.1.symm
  simp only [offer,Bool.and_eq_true,Relations.exactInstrument.iff_spec,
    Relations.instrumentSpec,Relations.Maximal,Nominal.number_iff,Nominal.Numbered,
    CaseAssignment.exactMeans.iff_spec,CaseAssignment.meansSpec,CaseAssignment.Reads]
  by_cases e : c = .instr
  · subst c
    simp [Means,argument,Nat.pos_iff_ne_zero,read rfl,and_assoc]
  · simp [e]

def terms (x : Input) (c : Case) : CompoundScope.Pair :=
  ⟨⟨⟨x.nominal,x.pair.left,.sup (Nominal.cellIndex c .sg)⟩,x.leftUnit,x.nominal,0,false⟩,
   ⟨⟨x.event,x.pair.right,.sup (Nominal.cellIndex .nom .sg)⟩,x.rightUnit,x.event,1,false⟩⟩

def forms (x : Input) (c : Case) :=
  let p := terms x c
  AttestedLimits.instrument
    ⟨⟨p,x.pair.sense,.compound .tatpurusa p.members⟩,.base x.suffix,[(argument x).target]⟩

def Linked (x : Input) :=
  x.suffix = .kta ∧ x.nominal ≠ x.event ∧ x.leftUnit = x.rightUnit

private theorem bare (s : AttestedLimits.Suffix) :
    AttestedLimits.Participial (.base s) ↔ s = .kta := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .bare

theorem forms_iff (x : Input) :
    forms x .instr = true ↔ Linked x := by
  have h : CompoundScope.HasCase (terms x .instr).x 2 := ⟨_,rfl,by decide,by decide⟩
  have l : CompoundScope.Subanta (terms x .instr).x := ⟨_,rfl⟩
  have r : CompoundScope.Subanta (terms x .instr).y := ⟨_,rfl⟩
  simp only [forms,AttestedLimits.exactInstrument.iff_spec,AttestedLimits.instrumentSpec,
    AttestedLimits.Construction,CompoundScope.Related,CompoundScope.Pair.members,bare,h,l,r]
  simp [terms,argument,Linked,eq_comm (a := x.leftUnit)]

def Domain (x : Input) := Means x ∧ Linked x

def rows : List Case := [.nom,.acc,.instr,.dat,.abl,.gen,.loc]
def candidates (x : Input) := rows.filter fun c => offer x c && forms x c

-- connects: Panini.Whole.Attachment | Panini.Certified.AttestedLimits | candidate_iff | Feed the assigned index and the same dependency into the kta compound, checking both token identities and the semantic unit.
theorem candidate_iff (x : Input) (c : Case) :
    (offer x c && forms x c) = true ↔ Domain x ∧ c = .instr := by
  rw [Bool.and_eq_true,offer_iff]
  by_cases h : c = .instr <;> simp [h,forms_iff,Domain]

theorem selected {x : Input} (h : Domain x) : candidates x = [.instr] := by
  have e : candidates x = rows.filter (· == Case.instr) := by
    apply List.filter_congr
    intro c _
    rw [Bool.eq_iff_iff,candidate_iff,beq_iff_eq]
    exact and_iff_right h
  rw [e]
  rfl

theorem excluded {x : Input} (h : ¬Domain x) : candidates x = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro c _
  simp only [← Bool.not_eq_true,candidate_iff,h,false_and,not_false_eq_true]

/-! Resolve the internal sup before looking at the next sound. -/

def usage : Use → B144.Usage
  | .description => .ordinary
  | .conventionalName => .name

def query (m : Members) (c : Case) : CaseRetention.Query :=
  ⟨{left := {key := m.left},right := {key := m.right},usage := usage m.sense},
   c,.sg,some (citation c)⟩

def spare (m : Members) (c : Case) :=
  let q := query m c
  (Retention.heading 3 && CaseRetention.atMember .instr CaseRetention.four .preserve q) ||
  (Retention.heading 4 && CaseRetention.atMember .instr CaseRetention.mind .preserve q)

def Protected : Members → Prop
  | .made _ => True
  | .mental _ u => u = .conventionalName

theorem spare_iff (m : Members) : spare m .instr = true ↔ Protected m := by
  have a : CaseRetention.At (query m .instr) .instr := ⟨rfl,_,rfl⟩
  have k : CaseRetention.Retained (query m .instr) :=
    ⟨_,rfl,(B063.readSupIff ..).mpr (Nominal.recitations .instr .sg).2.1.symm⟩
  simp only [spare,Bool.or_eq_true,Bool.and_eq_true,Retention.scope,
    CaseRetention.exactInstrument.iff_spec,CaseRetention.exactMind.iff_spec,
    CaseRetention.Instrument,CaseRetention.Mind,a,k,CaseRetention.Named]
  cases m with
  | made e => cases e <;> simp only [Protected] <;> decide
  | mental act u => cases act <;> cases u <;> simp only [Protected] <;> decide

def luk (c : RootChanges.GrCase) :=
  RootChanges.internalLuk ⟨.sup c .sg,.pratipadika,.luk⟩

theorem available (c : RootChanges.GrCase) : luk c = true :=
  (RootChanges.exactInternal.iff_spec _).mpr ⟨.inr rfl,⟨_,_,rfl⟩,rfl⟩

def lost (m : Members) (c : Case) := luk .third && !spare m c

-- connects: Panini.Certified.RootChanges | Panini.Certified.CaseRetention | priority | Both slots are subject to general luk. Only descriptive manas actually loses its left ending.
theorem priority (m : Members) :
    lost m .instr = true ↔ ∃ a, m = .mental a .description := by
  simp only [lost,available,Bool.true_and,Bool.not_eq_true',← Bool.not_eq_true,spare_iff]
  cases m with
  | made => simp [Protected]
  | mental _ u => cases u <;> simp [Protected]

/-! Ṭā is the *retained* affix. Only its marker is silent. -/

def taught : List B008.Phone := [.c (.stop .retroflex .voiceless), B008.oral .aa]
def history := Derivation.Markers.parse (.affix false true) taught
def audible := Derivation.Markers.audible history
def opening : RemainingVoices.MarkQuery :=
  ⟨.affix .other,true,[.«ṭ»,.a],0,.«ṭ»⟩
def removal : ItMarkers.Deletion :=
  ⟨[.it (.c (.stop .retroflex .voiceless)) [],.sound (B008.oral .aa)],audible⟩

def exponent (z : String) : Option String :=
  if z == Derivation.Markers.spell taught && RemainingVoices.markRun opening &&
      ItMarkers.erase removal then some (Derivation.Markers.spell audible)
  else none

theorem residue :
    exponent (citation .instr) = some "ā" ∧
    Derivation.Markers.source history = taught ∧
    Derivation.Markers.deleted history = [.c (.stop .retroflex .voiceless)] := by
  have m : RemainingVoices.markSpec opening := (RemainingVoices.exactCutu.iff_spec _).mp rfl
  have d : ItMarkers.deletionSpec removal := (ItMarkers.exactDeletion.iff_spec _).mp rfl
  refine ⟨?_,(Derivation.Markers.accounting ..).1,rfl⟩
  simp only [exponent,Bool.and_eq_true,RemainingVoices.exactCutu.iff_spec,
    ItMarkers.exactDeletion.iff_spec,m,d,and_true]
  rfl

structure Trace where
  index : Fin 21
  incoming : String
  left : Option String
  deriving DecidableEq, Repr

def site (m : Members) : Ru.Site := {body := m.body,right := m.phones}

def finish (m : Members) (c : Case) : List (Trace × String) :=
  let i := Nominal.cellIndex c .sg
  let z := citation c
  if luk .first then
    if lost m c then
      ((Ru.grammar Ru.chosen).outputs (site m)).map fun w => (⟨i,z,none⟩,w)
    else if spare m c then
      (exponent z).toList.map fun v => (⟨i,z,some z⟩,m.left ++ v ++ Ru.spell m.phones)
    else []
  else []

def run (x : Input) := (candidates x).flatMap (finish x.pair)

theorem exposed (m : Members) (h : ¬Protected m) :
    (Ru.grammar Ru.chosen).outputs (site m) = ["mano" ++ m.right] := by
  have a : Ru.zone (site m).onset = .hash := by
    cases m with
    | made => exact False.elim (h trivial)
    | mental a _ => cases a <;> rfl
  have b : m.body = "man" := by
    cases m with
    | made => exact False.elim (h trivial)
    | mental => rfl
  rw [Ru.actual,Ru.schedule,a]
  change [m.body ++ ("o" ++ Ru.spell m.phones)] = _
  rw [b,sounds,← String.append_assoc]
  rfl

def kept : Trace := ⟨6,"ṭā",some "ṭā"⟩
def deleted : Trace := ⟨6,"ṭā",none⟩

-- connects: Panini.Certified.CaseRetention | Panini.Whole.RuFinish | junction | The surviving instrumental supplies ā. Only its absence exposes final as to ru, haś and guṇa before the actual second member.
theorem junction (m : Members) :
    (Protected m → finish m .instr = [(kept,m.left ++ "ā" ++ m.right)]) ∧
    (¬Protected m → finish m .instr = [(deleted,"mano" ++ m.right)]) := by
  constructor
  · intro h
    have s := (spare_iff m).mpr h
    simp only [finish,available,if_true,lost,s,Bool.not_true,Bool.and_false,
      Bool.false_eq_true,if_false,residue.1,Option.toList_some,List.map_cons,
      List.map_nil,sounds]
    rfl
  · intro h
    have s := Bool.eq_false_iff.mpr (mt (spare_iff m).mp h)
    simp only [finish,available,if_true,lost,s,Bool.not_false,Bool.and_true,
      exposed m h,List.map_cons,List.map_nil]
    rfl

def Reading (x : Input) (t : Trace) (w : String) :=
  Domain x ∧
  ((Protected x.pair ∧ t = kept ∧ w = x.pair.left ++ "ā" ++ x.pair.right) ∨
   (¬Protected x.pair ∧ t = deleted ∧ w = "mano" ++ x.pair.right))

theorem admitted {x : Input} (d : Domain x) : run x = finish x.pair .instr := by
  simp [run,selected d]

theorem rejected {x : Input} (d : ¬Domain x) : run x = [] := by
  simp [run,excluded d]

-- connects: Panini.Certified.AttestedLimits | Panini.Whole.RuGrammar | run_iff | Recover the means, compound licensing and surviving case history behind each finished spelling, in both directions.
theorem run_iff (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Reading x t w := by
  by_cases d : Domain x
  · rw [admitted d]
    by_cases p : Protected x.pair
    · rw [(junction x.pair).1 p]
      simp [Reading,d,p]
    · rw [(junction x.pair).2 p]
      simp [Reading,d,p]
  · simp [rejected d,Reading,d]

theorem progress (x : Input) : Domain x ↔ ∃ t w, run x = [(t,w)] := by
  constructor
  · intro d
    rw [admitted d]
    by_cases p : Protected x.pair
    · exact ⟨_,_,(junction x.pair).1 p⟩
    · exact ⟨_,_,(junction x.pair).2 p⟩
  · rintro ⟨t,w,e⟩
    exact ((run_iff x t w).mp (by simp [e])).1

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Reading
  run := run
  checked := run_iff
  progress x := by
    constructor
    · intro d
      obtain ⟨t,w,h⟩ := (progress x).mp d
      exact ⟨t,w,(run_iff ..).mp (by simp [h])⟩
    · rintro ⟨_,_,d,_⟩
      exact d

/-- Seven row tests over finite event and expression lists, at most one
compound, then a single marker or ru resolution. No site is rescheduled. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  by_cases d : Domain x
  · obtain ⟨_,_,e⟩ := (progress x).mp d
    simp [e]
  · simp [rejected d]

private theorem apart (m : Members) :
    "mano" ++ m.right ≠ m.left ++ "ā" ++ m.right := by
  cases m with
  | made c => cases c <;> decide
  | mental a u => cases a <;> cases u <;> decide

/-- Even when the trace is hidden, a realized mano- recovers the
descriptive reading, together with all the upstream requirements. -/
theorem recover (x : Input) :
    "mano" ++ x.pair.right ∈ grammar.outputs x ↔
      Domain x ∧ ∃ a, x.pair = .mental a .description := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨_,d,⟨_,_,e⟩|⟨p,_,_⟩⟩
    · exact False.elim (apart x.pair e)
    · exact ⟨d,(priority x.pair).mp (by
        simp only [lost,available,Bool.true_and,Bool.not_eq_true',← Bool.not_eq_true,
          spare_iff]
        exact p)⟩
  · rintro ⟨d,a,e⟩
    exact ⟨deleted,d,.inr ⟨by simp [e,Protected],rfl,rfl⟩⟩

theorem naming (x : Input) (d : Domain x) (a : Act) :
    grammar.outputs {x with pair := .mental a .conventionalName} =
      ["manasā" ++ (Members.mental a .conventionalName).right] ∧
    grammar.outputs {x with pair := .mental a .description} =
      ["mano" ++ (Members.mental a .description).right] := by
  have n : Domain {x with pair := .mental a .conventionalName} := d
  have b : Domain {x with pair := .mental a .description} := d
  simp only [Pass.outputs,grammar,admitted n,admitted b,
    (junction (.mental a .conventionalName)).1 rfl,
    (junction (.mental a .description)).2 (by simp [Protected])]
  exact ⟨rfl,rfl⟩

def sample (m : Members) : Input :=
  {pair := m,scene := {participants := [1,2],controls := [(1,2)]},
   rank := fun i => if i = 2 then 3 else 1,nominal := 2,event := 10,
   leftUnit := 4,rightUnit := 4,count := 1,suffix := .kta}

theorem contrasts :
    grammar.outputs (sample (.mental .giving .conventionalName)) = ["manasādattā"] ∧
    grammar.outputs (sample (.mental .giving .description)) = ["manodattā"] ∧
    grammar.outputs (sample (.mental .guarding .conventionalName)) = ["manasāguptā"] ∧
    grammar.outputs (sample (.mental .guarding .description)) = ["manoguptā"] := by
  decide +kernel

theorem four :
    grammar.outputs (sample (.made .ojas)) = ["ojasākṛta"] ∧
    grammar.outputs (sample (.made .sahas)) = ["sahasākṛta"] ∧
    grammar.outputs (sample (.made .ambhas)) = ["ambhasākṛta"] ∧
    grammar.outputs (sample (.made .tamas)) = ["tamasākṛta"] := by
  decide +kernel

theorem controls :
    let x := sample (.mental .giving .conventionalName)
    grammar.outputs {x with rank := fun i => if i = 1 then 4 else 3} = [] ∧
    grammar.outputs {x with marks := [⟨⟨10,2,.instrument⟩,some .krt⟩]} = [] ∧
    grammar.outputs {x with marks := [⟨⟨10,1,.instrument⟩,some .krt⟩]} = ["manasādattā"] ∧
    grammar.outputs {x with count := 2} = [] ∧
    grammar.outputs {x with rightUnit := 5} = [] ∧
    grammar.outputs {x with event := 2} = [] ∧
    grammar.outputs {x with suffix := .ktavatu} = [] := by
  decide +kernel

end Panini.Whole.BodyCase
