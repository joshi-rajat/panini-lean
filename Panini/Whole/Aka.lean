import Panini.Whole.GovernedJoin

/-!
# Objects of derivatives in aka

The head and its meaning are lexical inputs. For an agent noun, the
action's agent is already expressed by kṛt. For an action noun the
agent may still have a live claim. Distinguish both from a separately
expressed object and from the future prohibition on aka.

The fragment uses ordinary distinct referents and two occurrence
positions. The lexical stem of the governing word is supplied.
-/

namespace Panini.Whole.Aka
open Batch Certified Coordination CompoundLimits
open CaseAssignment (Slot Expression Unexpressed)
open GenitiveJoin (phrase joined)
open B063 (Count)

inductive Reading where
  | action | agent
  deriving DecidableEq

structure Input where
  event : Nat
  actor : Nat
  patient : Nat
  referent : Nat
  stem : String
  root : String
  noun : Nouns.Entry
  count : Nat
  reading : Reading
  use : Use := .other
  marks : List Expression := []
  domain : Genitives.Domain := .other

def actor (i : Input) : Slot := ⟨i.event,i.actor,.agent⟩
def patient (i : Input) : Slot := ⟨i.event,i.patient,.object⟩

def expressed (i : Input) : List Expression :=
  if i.reading = .agent then ⟨actor i,some .krt⟩ :: i.marks else i.marks

def group (i : Input) : Dependent.Group :=
  {head := {affix := .other,reversed := ['a','k','a'],root := i.root}
   slots := [actor i,patient i],marks := expressed i,extra := .aka,source := i.domain}

def label (i : Input) : GovernedJoin.Label :=
  {predicate := i.event,head := i.stem,referent := i.referent,occurrence := 1,
   use := i.use,meaning := if i.reading = .agent then .agent else .action}

def input (i : Input) : GovernedJoin.Input :=
  ⟨group i,patient i,label i,0,i.noun,i.count⟩

def facts (i : Input) := (input i).facts
def view (i : Input) := (input i).interpretation
def run (i : Input) := GovernedJoin.rows (input i)

def Live (i : Input) := Unexpressed ⟨patient i,i.marks⟩
def Rival (i : Input) := i.reading = .action ∧ Unexpressed ⟨actor i,i.marks⟩

def Available (i : Input) (n : Count) :=
  i.noun.Available ∧ Nominal.Numbered i.count n ∧ Live i ∧ i.domain ≠ .future

theorem source (i : Input) : CompoundLimits.Source (view i) :=
  (GovernedJoin.source ..).mpr Nat.zero_ne_one

theorem fits (i : Input) : GovernedJoin.Fits (input i) := by
  simp [GovernedJoin.Fits,GovernedJoin.Input.facts,GovernedJoin.Matches,Dependent.focus,
    input,group,label,patient]

theorem object (i : Input) : Unexpressed (facts i).g.argument ↔ Live i := by
  cases h : i.reading <;> simp [Unexpressed,Live,facts,GovernedJoin.Input.facts,
    input,group,Dependent.focus,expressed,h,actor,patient]

theorem agent (i : Input) : Unexpressed ⟨actor i,expressed i⟩ ↔ Rival i := by
  cases h : i.reading <;> simp [Unexpressed,expressed,h,Rival]

theorem opposition (i : Input) : CaseOptions.Opposed (facts i).g ↔ Rival i := by
  rw [← agent]
  simp [CaseOptions.Opposed,facts,GovernedJoin.Input.facts,Dependent.focus,
    input,group,actor,patient]

theorem eligibility (i : Input) : Dependent.Genitive (facts i) ↔ Live i ∧ i.domain ≠ .future := by
  have e : Dependent.Eligible (facts i) ↔ Live i :=
    (and_iff_left (Or.inr rfl)).trans (object i)
  have p : Dependent.Priority (facts i) := fun _ => rfl
  have b : ¬CaseOptions.Prohibited (facts i).g.head := by
    simp [CaseOptions.Prohibited,facts,GovernedJoin.Input.facts,Dependent.focus,input,group]
  have k : ¬Dependent.Special (facts i) := by exact fun h => nomatch h
  have r : ¬Dependent.Restored (facts i) := fun h => nomatch h.1
  have d : Dependent.Blocked (facts i) ↔ i.domain = .future := by
    simp [Dependent.Blocked,Dependent.coarse,facts,GovernedJoin.Input.facts,Dependent.focus,
      input,group]
  simp [Dependent.Genitive,e,r,Dependent.Survives,p,b,k,d]

theorem declined (i : Input) (n : Count) :
    GovernedJoin.Declined (input i) n ↔ Available i n :=
  and_congr Iff.rfl (and_congr Iff.rfl (eligibility i))

theorem relation (i : Input) :
    ((view i).relation = .objectWithBothRoles ↔ Rival i) ∧
    ((view i).relation = .object ↔ ¬Rival i) := by
  change (GovernedJoin.role (facts i) = _ ↔ _) ∧ (GovernedJoin.role (facts i) = _ ↔ _)
  have r : (facts i).g.argument.target.role = .object := rfl
  have d : GovernedJoin.restored (facts i) = false := rfl
  simp [GovernedJoin.role,r,d,GovernedJoin.opposed_iff,opposition]


def Mandated (i : Input) :=
  (i.reading = .action ∧ i.use = .game) ∨ (i.reading = .agent ∧ i.use = .livelihood)

def Ordinary (i : Input) :=
  i.reading = .action ∨ Listed i.stem .other

def Clear (i : Input) := i.referent ≠ i.patient ∧ ¬Rival i

theorem shape (i : Input) : (view i).formation =
    .aka (if i.reading = .agent then .agent else .action) := rfl

theorem no_agent (i : Input) : (view i).relation ≠ .agent ∧
    ¬∃ c, (view i).relation = .group c := by
  by_cases k : Rival i
  · simp [(relation i).1.mpr k]
  · simp [(relation i).2.mpr k]

theorem clear_iff (i : Input) : ¬GenitiveJoin.Barred (view i) ↔ Clear i := by
  have h : Restricted (view i) ↔ i.referent = i.patient := by
    simp [Restricted,shape]
    simp [view,GovernedJoin.Input.interpretation,input,GovernedJoin.query,
      GovernedJoin.Input.facts,Dependent.focus,group,label,patient]
  simp [GenitiveJoin.Barred,h,GenitiveJoin.Place,GenitiveJoin.Present,shape,
    (no_agent i).1,(no_agent i).2,(relation i).1,Clear]

theorem force_iff (i : Input) (h : Clear i) :
    GenitiveJoin.Forced (view i) ↔ Mandated i := by
  have u : (view i).use = i.use := rfl
  cases e : i.reading <;>
    simp [GenitiveJoin.Forced,(relation i).2.mpr h.2,shape,e,u,Mandated]

theorem ordinary_iff (i : Input) : ¬GenitiveJoin.Withheld (view i) ↔ Ordinary i := by
  have s : (view i).sense = .other := rfl
  have k : (view i).pair.y.key = i.stem := rfl
  cases e : i.reading <;> simp [GenitiveJoin.Withheld,shape,e,s,k,Ordinary]

theorem proposal (i : Input) (n : Count) :
    run i n ≠ [] ↔ Available i n := by
  rw [run,GovernedJoin.progress,and_iff_right (fits _),declined]

-- connects: Panini.Whole.GovernedJoin | Panini.Certified.CompoundLimits | compound_iff | Earlier expression, 2.3.70, the live agent and lexical and use exceptions jointly determine whether an aka object may compound.
theorem compound_iff (i : Input) (n : Count) :
    .join .tatpurusa [0,1] ∈ run i n ↔
    Available i n ∧ Clear i ∧ (Mandated i ∨ Ordinary i) := by
  rw [run,GovernedJoin.rows_iff,and_iff_right (fits _),declined]
  change _ ∧ GenitiveJoin.Allows (view i) (joined (view i)) ↔ _
  rw [← GenitiveJoin.plans_iff,GenitiveJoin.join_iff,and_iff_right (source i),
    clear_iff,ordinary_iff]
  exact and_congr_right fun _ => and_congr_right fun h => or_congr (force_iff i h) Iff.rfl

theorem free_iff (i : Input) (n : Count) :
    .separate [0,1] ∈ run i n ↔
    Available i n ∧ ¬(Clear i ∧ Mandated i) := by
  rw [run,GovernedJoin.rows_iff,and_iff_right (fits _),declined]
  change _ ∧ GenitiveJoin.Allows (view i) (phrase (view i)) ↔ _
  rw [← GenitiveJoin.plans_iff,GenitiveJoin.free_iff,and_iff_right (source i)]
  by_cases h : Clear i
  · simp [(clear_iff i).mpr h,h,force_iff i h]
  · have b := Classical.byContradiction (mt (clear_iff i).mp h)
    simp [b,h]


theorem only (i : Input) (n : Count) (p : Plan) (h : p ∈ run i n) :
    p = .separate [0,1] ∨ p = .join .tatpurusa [0,1] := by
  have u := ((GovernedJoin.rows_iff _ _ _).mp h).2.2.2
  exact u.imp And.left And.left

theorem unique (i : Input) (n : Count) : (run i n).Nodup := by
  unfold run GovernedJoin.rows
  split
  · exact GenitiveJoin.unique _
  · exact List.nodup_nil

def worship : Input :=
  {event := 7,actor := 1,patient := 2,referent := 1,root := "pūj",stem := "pūjaka",
   noun := .ordinary "rāma" .masc,count := 1,reading := .agent}

def writing : Input :=
  {worship with root := "likh",stem := "lekhaka",noun := .ordinary "danta" .masc}

def game : Input :=
  {worship with
   root := "bhañj",stem := "bhañjikā",noun := .ordinary "uddālakapuṣpa" .neuter,
   use := .game,reading := .action,referent := 3}

def markAgent (i : Input) (event : Nat) : Expression :=
  ⟨⟨event,i.actor,.agent⟩,some .ting⟩

set_option maxHeartbeats 800000 in
theorem controls :
    run worship .sg = [.separate [0,1],.join .tatpurusa [0,1]] ∧
    run writing .sg = [.separate [0,1]] ∧
    run {writing with use := .livelihood} .sg = [.join .tatpurusa [0,1]] ∧
    run {writing with domain := .future,use := .livelihood} .sg = [] ∧
    run game .sg = [.separate [0,1]] ∧
    run {game with marks := [markAgent game 7]} .sg = [.join .tatpurusa [0,1]] ∧
    run {game with marks := [markAgent game 8]} .sg = [.separate [0,1]] ∧
    run {worship with marks := [⟨patient worship,some .krt⟩]} .sg = [] ∧
    run worship .du = [] ∧
    GovernedJoin.rows {(input worship) with id := 1} .sg = [] ∧
    GovernedJoin.rows {(input worship) with label := {label worship with predicate := 8}} .sg = [] ∧
    GovernedJoin.rows {(input worship) with label := {label worship with origin := .presentMati}} .sg = [] := by
  decide +kernel

end Panini.Whole.Aka
