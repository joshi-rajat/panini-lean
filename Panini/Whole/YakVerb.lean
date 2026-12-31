import Panini.Certified.Absolutives
import Panini.Certified.AugmentBans
import Panini.Certified.RootFormation
import Panini.Certified.StemChanges
import Panini.Derivation.SecondaryRoots
import Panini.Whole.DesireName

/-!
# Choosing āya before the feminine action suffix

The Kāśikā under 3.1.31 gives guptiḥ and gopāyā. The Nyāsa explains why
the option is taken while an ārdhadhātuka is intended. If one fixed ktin
first or erased an already attached āya, one would admit unwanted forms.
We test the class shared by the prospective suffixes, branch, and only
then ask which suffix can follow the resulting dhātu. The unprefixed
protecting gupū differs from the gup of censure in AffixScope. The
control is kaṇḍūñ in bodily rubbing. The Nyāsa on 3.1.27 distinguishes
its nominal homonym from a verb that invariably takes yak.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.27.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.31.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.114.htm

The Kāśikā on 3.3.102 explicitly gives kaṇḍūyā and treats a as the
exception to ktin. We take ordinary unnamed action nouns only. The
root spellings are from SecondaryRoots, where the finite constructions
are separate. The visible ti excludes iṭ here. For a, remove the final
short a of the derived verb and use the regular ṭāp construction.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.102.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.48.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm

The obliques below are predictions using the public continuation of
DesireName. The singular dative or locative is supplied. Short feminine
i has both ghi and nadī realizations in those cells. We exclude accent,
external sandhi, prefixed uses, naming, lexical supplements, other roots,
further suffixes and other inflections.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.117.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.119.htm
-/

namespace Panini.Whole.YakVerb

open Certified Batch

inductive Root where
  | gupu | kandu
  deriving DecidableEq

inductive Act where
  | protecting | rubbing | censuring
  deriving DecidableEq

structure Request where
  root : Root
  activity : Act
  slot : ObliqueGrade.Suffix
  unit : RootFormation.UnitKind := .root
  gender : ActionRelations.Gender := .fem
  meaning : ActionRelations.Sense := .action

def Eligible (x : Request) := x.gender = .fem ∧ x.meaning = .action

instance (x : Request) : Decidable (Eligible x) := by unfold Eligible; infer_instance

def Domain (x : Request) :=
  Eligible x ∧ x.unit = .root ∧
    ((x.root = .gupu ∧ x.activity = .protecting) ∨
     (x.root = .kandu ∧ x.activity = .rubbing))

inductive Krt where
  | ktin | a
  deriving DecidableEq

open Derivation.AbstractNouns in
def marks : Krt → List Char
  | .ktin => (markers .ktin).filterMap letter
  | .a => []

def secondary (k : Krt) :=
  Absolutives.assigns
    {basis := .dhatoh, personal := none, markers := marks k,
     out := [.ardhadhatuka]} .ardhadhatuka

theorem class_of (k : Krt) : secondary k = true := by
  unfold secondary
  apply (Absolutives.exactRemainder.iff_spec _).mpr
  exact ⟨rfl,rfl,by cases k <;> decide,rfl⟩

/-- The intention supplies a class, leaving the choice of kṛt open. -/
def intended := [Krt.ktin,.a].all secondary

theorem intended_class : intended = true := by simp [intended,class_of]

inductive History where
  | aya | bare | yak
  deriving DecidableEq

def citation : Root → String
  | .gupu => "gupū"
  | .kandu => "kaṇḍūñ"

def selection (x : Request) : RootFormation.Selection :=
  ⟨if x.root = .gupu then .gupu else .other,
   if x.activity = .protecting then .guard else .other,intended⟩

open RootFormation in
def permits (x : Request) : History → Bool
  | .aya => x.unit == .root && run alternativesBefore ⟨selection x,.affixed .aya⟩
  | .bare => x.unit == .root && run alternativesBefore ⟨selection x,.bare⟩
  | .yak => x.activity == .rubbing &&
      run grantYak ⟨(citation x.root,x.unit),.add (citation x.root) .yak⟩

def Licensed (x : Request) (h : History) :=
  x.unit = .root ∧ match h with
  | .aya | .bare => x.root = .gupu ∧ x.activity = .protecting
  | .yak => x.root = .kandu ∧ x.activity = .rubbing

instance (x : Request) (h : History) : Decidable (Licensed x h) := by
  cases h <;> unfold Licensed <;> infer_instance

-- connects: Panini.Certified.Absolutives | Panini.Certified.RootFormation | permits_iff | The common prospective class opens the bare gupū route while the verbal kaṇḍūñ grant still requires yak.
open RootFormation in
theorem permits_iff (x : Request) (h : History) :
    permits x h = true ↔ Licensed x h := by
  cases h with
  | yak =>
    rw [permits,Bool.and_eq_true,exactYak.iff_spec]
    cases r : x.root <;> simp [yakSpec,Licensed,citation,r,and_comm]
  | aya | bare =>
    rw [permits,Bool.and_eq_true,exactOmission.iff_spec]
    cases r : x.root <;> cases a : x.activity <;>
      simp [selection,omissionSpec,Aya,Iyan,Nin,intended_class,Licensed,r,a]

/-- Three representations of the same attachment for status, sound
and history. Absence contributes no affix to any of these records. -/
def attached : History → Option (RootFormation.Affix × B033.Extension × String)
  | .bare => none
  | .aya => some (.aya,.Aya,"āya")
  | .yak => some (.yak,.yak,"yak")

def source : History → Root
  | .bare | .aya => .gupu
  | .yak => .kandu

theorem same_root {x : Request} {h : History} (ok : Licensed x h) : x.root = source h := by
  cases h <;> exact ok.2.1

def complex (h : History) : RootFormation.Complex :=
  ⟨citation (source h),(attached h).toList.map fun a => .localAffix a.1⟩

open RootFormation in
def verbal (h : History) :=
  (attached h).isNone || run giveStatus ⟨complex h,.dhatu (complex h)⟩

theorem verbal_ok (h : History) : verbal h = true := by
  rw [verbal,Bool.or_eq_true,RootFormation.exactRoot.iff_spec]
  cases h with
  | bare => exact .inl rfl
  | aya => exact .inr ⟨⟨[],.aya,rfl⟩,rfl⟩
  | yak => exact .inr ⟨⟨[],.yak,rfl⟩,rfl⟩

def phones : Root → List Char
  | .gupu => "gup".toList
  | .kandu => "kaRqU".toList

def host (h : History) :=
  let w := phones (source h)
  match attached h with
  | none => w
  | some a => Derivation.SecondaryRoots.verbalBase w a.2.1

open Derivation.SecondaryRoots in
theorem host_eq (h : History) : host h = (match h with
    | .aya => "gopAya" | .bare => "gup" | .yak => "kaRqUya").toList := by
  cases h with
  | bare => rfl
  | aya => exact Option.some.inj (raw_eq .gup).2.1
  | yak =>
    change B175.regular "kaRqU".toList .simple (extensionGrade .yak) ++ ['y','a'] = _
    rw [(verbal_yak .agent).2.2.1]
    rfl

def entry (x : Request) (h : History) : ActionRelations.Input :=
  let text := Derivation.SecondaryRoots.iast (host h)
  {key := if (attached h).isNone then (complex h).base else text, sounds := text,
   gender := x.gender, sense := x.meaning, history := (attached h).toList.map (·.2.2)}

open ActionRelations in
def proposal (x : Request) (h : History) (k : Suffix) : Query :=
  let e := entry x h
  ⟨e,e.left,e.sounds,add k⟩

open ActionRelations in
def general (x : Request) (h : History) :=
  applyOne generalKtinTest .ktin .ordinary (proposal x h .ktin)

open ActionRelations in
def special (x : Request) (h : History) :=
  applyOne suffixFinalTest .shortA .ordinary (proposal x h .shortA)

open ActionRelations in
theorem grants (x : Request) (h : History) :
    (general x h = true ↔ Eligible x) ∧
    (special x h = true ↔ Eligible x ∧ h ≠ .bare) := by
  have derived : Derived (entry x h) ↔ h ≠ .bare := by
    rw [← derived_iff]
    cases h <;> simp [entry,attached]
  have fem : Feminine (entry x h) ↔ Eligible x := by
    simp [Feminine,Ordinary,entry,Eligible]
  rw [general,special,exactGeneralKtin.iff_spec,exactSuffixFinal.iff_spec]
  change (Feminine (entry x h) ∧ Gives (proposal x h .ktin) .ktin ↔ _) ∧
    (Feminine (entry x h) ∧ Derived (entry x h) ∧ Gives (proposal x h .shortA) .shortA ↔ _)
  rw [derived,fem]
  simp [Gives,Result,proposal,add]

def choose (x : Request) (h : History) : Option Krt :=
  if verbal h then
    if special x h then some .a else if general x h then some .ktin else none
  else none

def winner : History → Krt
  | .bare => .ktin
  | .aya | .yak => .a

theorem choose_eq (x : Request) (h : History) :
    choose x h = if Eligible x then some (winner h) else none := by
  obtain ⟨g,s⟩ := grants x h
  simp only [choose,verbal_ok,if_true,g,s]
  cases h <;> by_cases e : Eligible x <;> simp [e,winner]

theorem priority (x : Request) (h : History) (ok : Eligible x) :
    general x h = true ∧ (choose x h = some .ktin ↔ h = .bare) := by
  refine ⟨(grants x h).1.mpr ok,?_⟩
  rw [choose_eq,if_pos ok]
  cases h <;> simp [winner]

/-! The next boundary uses the winning suffix. Spellings at the
6.4 and 7.3 sites use SLP1. The 7.2.9 inquiry and outputs use IAST. -/

def cut (w : List Char) : StemChanges.Final :=
  {left := w.dropLast, last := w.getLast?.getD '?', out := w.dropLast,
   following := {tag := .other, sounds := ['a'], secondary := secondary .a}}

def ti := (Derivation.AbstractNouns.body .ktin).getD []

def noInsert (w : List Char) :=
  let base := Derivation.SecondaryRoots.iast w
  AugmentBans.run AugmentBans.series
    (AugmentBans.trial
      {root := .lex "gupū", host := base, affix := .krt "ktin",
       suffix := String.mk ti, kit := (marks .ktin).contains 'k'})

def beforeTi (w : List Char) :=
  B175.regular w .simple
    {kind := if secondary .ktin then .ardha else .other,
     first := ti.head?.getD '?', rest := ti.drop 1,
     mark := if (marks .ktin).contains 'k' then .kit else .free}

open Derivation.SecondaryRoots in
def build (w : List Char) : Krt → Option DesireName.Stem
  | .ktin =>
    if noInsert w && ti.getLast? == some 'i' then
      some (.short (iast (beforeTi w ++ ti.dropLast)))
    else none
  | .a =>
    if StemChanges.lastRun StemChanges.shortA [.omit] (cut w) then
      DesireName.extend (iast w.dropLast)
    else none

open Derivation.AbstractNouns in
theorem residue : ti = ['t','i'] ∧ (marks .ktin).contains 'k' = true := by
  constructor
  · have h : body .ktin = some ['t','i'] := (suffix_record .ktin).1
    simp [ti,h]
  · rw [List.contains_iff_mem]
    exact List.mem_filterMap.mpr ⟨ka,(suffix_record .ktin).2.1.mpr (.inr (.inr rfl)),rfl⟩

theorem bare_result : build "gup".toList .ktin = some (.short "gupt") := by
  have ban : noInsert "gup".toList = true := by
    unfold noInsert
    apply (AugmentBans.exactSeries.iff_spec _).mpr
    exact ⟨⟨"ktin",.inl rfl⟩,.inl rfl,rfl,rfl,rfl⟩
  rw [build,ban,beforeTi,class_of,residue.2,residue.1] <;> rfl

-- connects: Panini.Certified.StemChanges | Panini.Whole.DesireName | extended_result | Short a is removed from the derived verb before kṛt a supplies the base of the ṭāp formation.
theorem extended_result (w : List Char) :
    build (w ++ ['a']) .a = some (.ap (Derivation.SecondaryRoots.iast w)) := by
  have cutOK : StemChanges.lastRun StemChanges.shortA [.omit] (cut (w ++ ['a'])) = true := by
    apply (StemChanges.exactShortA.iff_spec _).mpr
    exact ⟨class_of .a,by simp [cut],rfl⟩
  rw [build,if_pos cutOK,DesireName.extend_eq]
  simp

def stem : History → DesireName.Stem
  | .aya => .ap "gopāy"
  | .bare => .short "gupt"
  | .yak => .ap "kaṇḍūy"

theorem built (h : History) : build (host h) (winner h) = some (stem h) := by
  rw [host_eq]
  cases h with
  | aya => exact extended_result "gopAy".toList
  | bare => exact bare_result
  | yak => exact extended_result "kaRqUy".toList

abbrev Trace := History × Krt

def prepare (x : Request) (h : History) : Option (Trace × DesireName.Port) := do
  guard (permits x h)
  let k ← choose x h
  let b ← build (host h) k
  return ((h,k),⟨b,x.slot⟩)

def witness (x : Request) (h : History) : Trace × DesireName.Port :=
  ((h,winner h),⟨stem h,x.slot⟩)

-- connects: Panini.Certified.RootFormation | Panini.Certified.ActionRelations | prepare_eq | The decision to attach determines the actual history for the short a exception, so omission leaves ktin available on the independently verbal root.
theorem prepare_eq (x : Request) (h : History) :
    prepare x h = if Licensed x h ∧ Eligible x then some (witness x h) else none := by
  by_cases ok : Licensed x h <;> by_cases e : Eligible x <;>
    simp [prepare,guard,permits_iff,ok,choose_eq,e,built,witness]

def initial (x : Request) := [History.aya,.bare,.yak].filterMap (prepare x)

def Initial (x : Request) (t : Trace) (p : DesireName.Port) :=
  Licensed x t.1 ∧ Eligible x ∧ t.2 = winner t.1 ∧
    p = ⟨stem t.1,x.slot⟩

theorem initial_iff (x : Request) (t : Trace) (p : DesireName.Port) :
    (t,p) ∈ initial x ↔ Initial x t p := by
  rw [initial,List.mem_filterMap]
  constructor
  · rintro ⟨h,_,eq⟩
    rw [prepare_eq] at eq
    split at eq
    · next yes =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact ⟨yes.1,yes.2,rfl,rfl⟩
    · contradiction
  · rcases t with ⟨h,k⟩
    change Licensed x h ∧ Eligible x ∧ k = winner h ∧ p = _ → _
    rintro ⟨l,e,rfl,rfl⟩
    exact ⟨h,by cases h <;> simp,by rw [prepare_eq,if_pos ⟨l,e⟩]; rfl⟩

def first : Pass Request Trace DesireName.Port where
  accepts := Domain
  allows := Initial
  run := initial
  checked := initial_iff
  progress x := by
    constructor
    · rintro ⟨e,u,a|a⟩
      · exact ⟨(.aya,.a),_,⟨u,a⟩,e,rfl,rfl⟩
      · exact ⟨(.yak,.a),_,⟨u,a⟩,e,rfl,rfl⟩
    · rintro ⟨⟨h,k⟩,p,l,e,_,_⟩
      refine ⟨e,l.1,?_⟩
      cases h with
      | aya | bare => exact .inl l.2
      | yak => exact .inr l.2

theorem safe : first.Feeds DesireName.last := by
  intro x t p ok
  change Initial x t p at ok
  rw [ok.2.2.2]
  change DesireName.Valid _
  cases t.1 with
  | aya | yak => trivial
  | bare =>
    cases x.slot <;> unfold stem DesireName.Valid DesireName.short ObliqueGrade.Ordinary <;>
      decide

def grammar := first.chain DesireName.last safe

/-- Every licensed history has a concrete continuation. -/
theorem progress (x : Request) (h : History) (l : Licensed x h) (e : Eligible x) :
    ∃ w, (((h,winner h),⟨stem h,x.slot⟩,()),w) ∈ grammar.run x := by
  have path : ((h,winner h),⟨stem h,x.slot⟩) ∈ initial x :=
    (initial_iff _ _ _).mpr ⟨l,e,rfl,rfl⟩
  obtain ⟨u,w,m⟩ := first.continues DesireName.last safe path
  cases u
  exact ⟨w,m⟩

theorem productive (x : Request) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

def apEnd (x : Request) := DesireName.apEnd x.slot
def iEnd (x : Request) (d : ObliqueGrade.Reading) := ObliqueGrade.cadence .i x.slot d

theorem deliveries (x : Request) (h : History) :
    DesireName.last.outputs ⟨stem h,x.slot⟩ =
      match h with
      | .aya => ["gopāy" ++ apEnd x]
      | .bare => ["gupt" ++ iEnd x .ghi,"gupt" ++ iEnd x .nadi]
      | .yak => ["kaṇḍūy" ++ apEnd x] := by
  have eq (p : DesireName.Port) : DesireName.last.outputs p = DesireName.deliver p := by
    simp [Pass.outputs,DesireName.last,Function.comp_def]
  rw [eq]
  cases h with
  | aya | yak => simp [stem,DesireName.deliver,DesireName.ap_word,apEnd]
  | bare =>
    have ord : ObliqueGrade.Ordinary (DesireName.short "gupt" x.slot) := by
      cases x.slot <;> unfold DesireName.short ObliqueGrade.Ordinary <;> decide
    rw [stem,DesireName.deliver,ObliqueGrade.forms _ x.slot ord rfl rfl]
    rfl

theorem listed (x : Request) (ok : Domain x) :
    grammar.outputs x = match x.root with
      | .gupu => ["gopāy" ++ apEnd x,"gupt" ++ iEnd x .ghi,"gupt" ++ iEnd x .nadi]
      | .kandu => ["kaṇḍūy" ++ apEnd x] := by
  rw [grammar,Pass.outputs_chain]
  have early : first.outputs x = match x.root with
      | .gupu => [DesireName.Port.mk (stem .aya) x.slot,⟨stem .bare,x.slot⟩]
      | .kandu => [DesireName.Port.mk (stem .yak) x.slot] := by
    rcases ok with ⟨e,u,⟨r,a⟩|⟨r,a⟩⟩ <;>
      simp [first,Pass.outputs,initial,prepare_eq,Licensed,e,u,r,a,witness]
  rw [early]
  cases x.root <;> simp [deliveries]

theorem rejected (x : Request) (no : ¬ Domain x) : grammar.outputs x = [] := by
  have empty : grammar.run x = [] := Classical.byContradiction fun h => no ((productive x).mp h)
  rw [Pass.outputs,empty]
  rfl

/-- A word-level criterion without intermediate choices or program tests. -/
def Surface (x : Request) (w : String) :=
  Eligible x ∧ x.unit = .root ∧
    ((x.root = .gupu ∧ x.activity = .protecting ∧
      (w = "gopāy" ++ apEnd x ∨ w = "gupt" ++ iEnd x .ghi ∨ w = "gupt" ++ iEnd x .nadi)) ∨
     (x.root = .kandu ∧ x.activity = .rubbing ∧ w = "kaṇḍūy" ++ apEnd x))

-- connects: Panini.Certified.ActionRelations | Panini.Whole.DesireName | sound_complete | The actual feminine kṛt winner feeds the oblique pass, where ktin branches twice and the short a formation has only the ṭāp continuation.
theorem sound_complete (x : Request) (w : String) :
    w ∈ grammar.outputs x ↔ Surface x w := by
  by_cases ok : Domain x
  · rw [listed x ok]
    rcases ok with ⟨e,u,⟨r,a⟩|⟨r,a⟩⟩ <;> simp [Surface,e,u,r,a]
  · rw [rejected x ok]
    refine iff_of_false List.not_mem_nil ?_
    rintro ⟨e,u,⟨r,a,_⟩|⟨r,a,_⟩⟩
    · exact ok ⟨e,u,.inl ⟨r,a⟩⟩
    · exact ok ⟨e,u,.inr ⟨r,a⟩⟩

/-- Three finite trials, a single priority decision per trial and the
acyclic oblique pass. Only the bare history can branch a second time. -/
theorem bound (x : Request) : (grammar.run x).length ≤ 3 := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs]
  by_cases ok : Domain x
  · rw [listed x ok]
    cases x.root <;> simp
  · rw [rejected x ok]
    decide

private def protect (s : ObliqueGrade.Suffix) : Request :=
  {root := .gupu,activity := .protecting,slot := s}

private def rub (s : ObliqueGrade.Suffix) : Request :=
  {root := .kandu,activity := .rubbing,slot := s}

theorem examples :
    grammar.outputs (protect .nge) = ["gopāyāyai","guptaye","guptyai"] ∧
    grammar.outputs (protect .ngi) = ["gopāyāyām","guptau","guptyām"] ∧
    grammar.outputs (rub .nge) = ["kaṇḍūyāyai"] ∧
    grammar.outputs (rub .ngi) = ["kaṇḍūyāyām"] := by
  exact ⟨listed _ ⟨⟨rfl,rfl⟩,rfl,.inl ⟨rfl,rfl⟩⟩,
    listed _ ⟨⟨rfl,rfl⟩,rfl,.inl ⟨rfl,rfl⟩⟩,
    listed _ ⟨⟨rfl,rfl⟩,rfl,.inr ⟨rfl,rfl⟩⟩,
    listed _ ⟨⟨rfl,rfl⟩,rfl,.inr ⟨rfl,rfl⟩⟩⟩

theorem controls :
    grammar.outputs {rub .nge with unit := .subanta} = [] ∧
    grammar.outputs {protect .ngi with activity := .censuring} = [] ∧
    grammar.outputs {protect .nge with meaning := .agent} = [] ∧
    prepare (rub .nge) .bare = none ∧
    "gopāyai" ∉ grammar.outputs (protect .nge) ∧
    "gopātaye" ∉ grammar.outputs (protect .nge) ∧
    "kaṇḍūtaye" ∉ grammar.outputs (rub .nge) := by
  refine ⟨rejected _ ?_,rejected _ ?_,rejected _ ?_,?_,?_,?_,?_⟩
  · simp [Domain]
  · simp [Domain,protect]
  · simp [Domain,Eligible]
  · simp [prepare_eq,Licensed,rub]
  · rw [examples.1]; decide
  · rw [examples.1]; decide
  · rw [examples.2.2.1]; decide

end Panini.Whole.YakVerb
