import Panini.Whole.Pass
import Panini.Certified.RootFormation
import Panini.Certified.AugmentChoices
import Panini.Certified.Retention
import Panini.Certified.GradeLocus
import Panini.Certified.VerbAlternation

/-!
# How iṭ changes the grade of a desiderative root

The synthetic option of 3.1.7 on eight simple entries. The keys rud, vid
and muṣ mean shedding tears, knowing and stealing. Both kṛt homonyms
behave alike here. For this san taught under dhātoḥ take ārdhadhātuka
and retain n only as an indicator. We examine the interval from the
right occurrence of the root through sa, before tripādī. The copy to
its left, accent, any preverb, voice and further inflection are outside
the interval. Thus e.g. tṛd still has d before s and iṭ still precedes
dental s. The implementation spells one SLP1 character per segment.

For the five roots of 7.2.57, iṭ separates the root from s. This removes
the cause for kit in 1.2.10 and exposes the light penultimate to guṇa.
For the three selected entries of 1.2.8, the lexical grant is obligatory
even with iṭ. We follow the Kāśikā there in giving it priority over the
general option for i/u penultimates. No general resolver for that option,
separate iṭ bans, or roots needing saṃprasāraṇa is claimed here.

Kāśikā on eligibility and on the two augment patterns, including
cikṛtsati / cikartiṣati and ninṛtsati / ninartiṣati
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.57.htm

Kāśikā and Nyāsa on the root identities, effect of actual onset, and
the light penultimate tested within the aṅga even before s
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
-/

namespace Panini.Whole.KitSan

open Batch Certified
open RootFormation (Step)
open VerbAlternation (Text)

inductive Root where
  | krt | crt | chrd | trd | nrt | rud | vidKnow | mus
  deriving DecidableEq

structure Entry where
  citation : String
  id : Retention.Entry
  first : Sound
  vowel : Sound
  last : Sound

def Root.entry : Root → Entry
  | .krt => ⟨"kṛt", .other, .k, .«ṛ», .t⟩
  | .crt => ⟨"cṛt", .other, .c, .«ṛ», .t⟩
  | .chrd => ⟨"chṛd", .other, .ch, .«ṛ», .d⟩
  | .trd => ⟨"tṛd", .other, .t, .«ṛ», .d⟩
  | .nrt => ⟨"nṛt", .other, .n, .«ṛ», .t⟩
  | .rud => ⟨"rud", .rud, .r, .u, .d⟩
  | .vidKnow => ⟨"vid", .vidKnow, .v, .i, .d⟩
  | .mus => ⟨"muṣ", .mus, .m, .u, .«ṣ»⟩

def Root.source (r : Root) : Retention.Root :=
  {entry := r.entry.id, first := r.entry.first, rest := [r.entry.vowel,r.entry.last]}

def Root.raw (r : Root) : Text := r.source.tokens.map B175.code

def Root.replace (r : Root) (v : Text) : Text :=
  [B175.code r.entry.first] ++ v ++ [B175.code r.entry.last]

structure Input where
  root : Root
  subject : Nat
  actor : Nat
  unit : RootFormation.UnitKind := .root
  role : RootFormation.Relation := .object
  sense : RootFormation.PredicateKind := .want
  history : RootFormation.History := .other

def context (x : Input) : RootFormation.Context :=
  {word := x.root.entry.citation, unit := x.unit, predicate := x.sense, relation := x.role,
   agent := x.subject, innerAgent := x.actor, history := x.history}

def proposed (x : Input) := Step.add x.root.entry.citation .san

def Domain (x : Input) : Prop :=
  x.history = .other ∧ x.unit = .root ∧ x.sense = .want ∧
  x.subject = x.actor ∧ x.role = .object

def admitSan (x : Input) :=
  x.history == .other && RootFormation.run RootFormation.desire ⟨context x,proposed x⟩

theorem admitSan_iff (x : Input) : admitSan x ↔ Domain x := by
  simp +contextual [admitSan,RootFormation.exactDesire.iff_spec,RootFormation.verbalWish,
    RootFormation.OptionOf,context,proposed,Domain]

inductive Ending where
  | bare | augmented
  deriving DecidableEq

def Ending.text : Ending → Text
  | .bare => ['s','a']
  | .augmented => ['i','s','a']

structure Edge where
  root : Root
  suffix : Ending
  deriving DecidableEq

def query (e : Edge) : AugmentChoices.Query :=
  {root := String.mk e.root.raw, affix := .san, onset := 's', tail := ['a'],
   out := e.suffix.text}

def license (e : Edge) :=
  AugmentChoices.fiveSRun (query e) || AugmentChoices.defaultRun (query e)

def Licensed (e : Edge) : Prop :=
  AugmentChoices.FiveS (query e) ∨ AugmentChoices.DefaultIt (query e)

theorem license_iff (e : Edge) : license e ↔ Licensed e := by
  rw [license,Bool.or_eq_true,AugmentChoices.exactFiveS.iff_spec,
    AugmentChoices.exactDefault.iff_spec,Licensed]

/-- Filter realizations, so agreement between two permissions for iṭ
does not print the same suffix twice. -/
def offer (x : Input) : List (Step × Edge) :=
  if admitSan x then
    [(proposed x,⟨x.root,.bare⟩),(proposed x,⟨x.root,.augmented⟩)].filter
      (fun p => license p.2)
  else []

def Offered (x : Input) (t : Step) (e : Edge) : Prop :=
  Domain x ∧ t = proposed x ∧ e.root = x.root ∧ Licensed e

-- connects: Panini.Certified.RootFormation | Panini.Certified.AugmentChoices | offer_iff | Desire with one agent supplies synthetic san at the lexical root whose spelling controls the two possible suffix realizations.
theorem offer_iff (x : Input) (t : Step) (e : Edge) :
    (t,e) ∈ offer x ↔ Offered x t e := by
  have alternatives :
      (t,e) ∈ [(proposed x,⟨x.root,.bare⟩),(proposed x,⟨x.root,.augmented⟩)] ↔
        t = proposed x ∧ e.root = x.root := by
    rcases e with ⟨r,s⟩
    cases s <;> simp
  simp only [offer,List.mem_ite_nil_right,List.mem_filter,alternatives,admitSan_iff,
    license_iff,Offered,and_assoc]

def first : Pass Input Step Edge where
  accepts := Domain
  allows := Offered
  run := offer
  checked := offer_iff
  progress x := by
    constructor
    · intro h
      refine ⟨proposed x,⟨x.root,.augmented⟩,h,rfl,rfl,?_⟩
      apply (license_iff _).mp
      cases x.root <;> rfl
    · rintro ⟨_,_,h,_⟩
      exact h

/-! Each surviving suffix supplies its own onset and only its own marker. -/

def request (e : Edge) : Retention.Request :=
  {left := [some e.root.source], suffix := .san, result := .asK, markers := [.n],
   front := match e.suffix with
     | .bare => .ordinary .s
     | .augmented => .itAugment}

def kit (e : Edge) :=
  Retention.fixedKit Retention.rudRoots [.san,.ktva] (request e) ||
  Retention.sanMark Retention.closedIk (request e)

def Marked (e : Edge) : Prop :=
  Retention.rudSpec (request e) ∨ Retention.sanSpec Retention.Closed (request e)

theorem kit_iff (e : Edge) : kit e ↔ Marked e := by
  rw [kit,Bool.or_eq_true,Retention.exactRud.iff_spec,
    Retention.exactSanClosed.iff_spec,Marked]

/-- This characterization is relative to the eight lexical entries.
In particular the test on ṛ below is not a proposed general kit rule. -/
-- connects: Panini.Certified.AugmentChoices | Panini.Certified.Retention | licensed_kit | The bare option always confers kit while iṭ preserves kit only on the three lexically protected entries.
theorem licensed_kit (e : Edge) :
    (Licensed e ∧ Marked e) ↔
      (e.suffix = .bare ∧ e.root.entry.vowel = .«ṛ») ∨
      (e.suffix = .augmented ∧ e.root.entry.vowel ≠ .«ṛ») := by
  rw [← license_iff,← kit_iff]
  rcases e with ⟨r,s⟩
  cases r <;> cases s <;> decide

/-- The index of the penultimate within the root is 1. The suffix is
the unique trigger in this interval and its event carries that identity. -/
def veto (e : Edge) (k : Bool) : GradeLocus.Query :=
  let pos : GradeLocus.Position := ⟨1,e.root.entry.vowel,.regular⟩
  let d : GradeLocus.Derivation := {
    target := ⟨⟨.grade .guna,false,[pos]⟩,pos,.guna⟩
    trigger := 0
    ardha := true
    events := if k then [.marker 0 .k .conferred] else []
    onset := some (if e.suffix == .bare then .s else .i) }
  ⟨d,.block⟩

def site (e : Edge) (k : Bool) (w : Text) : VerbAlternation.Site :=
  {left := [B175.code e.root.entry.first], trial := B175.code e.root.entry.vowel,
   right := [B175.code e.root.entry.last], out := w, abhyasta := true,
   a := {cls := .ardha, text := e.suffix.text, marks := if k then [.k] else []}}

def strong (r : Root) := r.replace (B175.guna (B175.code r.entry.vowel))

theorem veto_iff (e : Edge) (k : Bool) :
    GradeLocus.markerSpec (veto e k) ↔ k = true := by
  rw [← GradeLocus.exactMarker.iff_spec]
  rcases e with ⟨r,s⟩
  cases r <;> cases k <;> exact Iff.rfl

/-- A proposed spelling is checked over the entire root, including
the r that follows a in guṇa of ṛ. No other edited string can pass. -/
theorem internal_iff (e : Edge) (k : Bool) (w : Text) :
    VerbAlternation.Internal (site e k w) ↔ k = false ∧ w = strong e.root := by
  have free : VerbAlternation.free (site e k w).a = true ↔ k = false := by
    cases k <;> simp [site,VerbAlternation.free,VerbAlternation.verbal]
  have light : VerbAlternation.light (site e k w) = true := by
    rcases e with ⟨r,s⟩
    cases r <;> rfl
  have ik : VerbAlternation.ik.contains (site e k w).trial = true := by
    rcases e with ⟨r,s⟩
    cases r <;> rfl
  rw [← VerbAlternation.exactInternal.iff_spec,VerbAlternation.internalRun,
    VerbAlternation.applyGrade,light,ik,Bool.true_or,Bool.and_true,Bool.true_and,
    Bool.and_eq_true,free,beq_iff_eq]
  rfl

def finish (e : Edge) : List (Bool × Text) :=
  let k := kit e
  if GradeLocus.issue GradeLocus.afterMarker (veto e k) then
    [(k,e.root.raw ++ e.suffix.text)]
  else if VerbAlternation.internalRun (site e k (strong e.root)) then
    [(k,strong e.root ++ e.suffix.text)]
  else []

def Finished (e : Edge) (k : Bool) (out : Text) : Prop :=
  (k = true ↔ Marked e) ∧
  ((GradeLocus.markerSpec (veto e k) ∧ out = e.root.raw ++ e.suffix.text) ∨
   ∃ stem, VerbAlternation.Internal (site e k stem) ∧ out = stem ++ e.suffix.text)

def result (e : Edge) : Text :=
  (if kit e then e.root.raw else strong e.root) ++ e.suffix.text

-- connects: Panini.Certified.GradeLocus | Panini.Certified.VerbAlternation | finish_single | For the same conferred marker either the causal veto keeps the root or internal guṇa changes its penultimate. No branch stalls.
theorem finish_single (e : Edge) : finish e = [(kit e,result e)] := by
  simp only [finish,result,GradeLocus.exactMarker.iff_spec,veto_iff,
    VerbAlternation.exactInternal.iff_spec,internal_iff]
  cases kit e <;> simp

-- connects: Panini.Certified.Retention | Panini.Certified.VerbAlternation | finish_iff | Derive the effective k status and use it to constrain the entire edited root before the very same suffix.
theorem finish_iff (e : Edge) (k : Bool) (out : Text) :
    (k,out) ∈ finish e ↔ Finished e k out := by
  rw [finish_single]
  simp only [Finished,← kit_iff,veto_iff,internal_iff,result]
  cases kit e <;> cases k <;> simp

def lastPass : Pass Edge Bool Text where
  accepts _ := True
  allows := Finished
  run := finish
  checked := finish_iff
  progress e := by
    exact ⟨fun _ => ⟨kit e,result e,(finish_iff _ _ _).mp (by rw [finish_single]; simp)⟩,
      fun _ => trivial⟩

def pipeline := first.chain lastPass (fun _ _ _ _ => True.intro)

abbrev Trace := Step × Edge × Bool

def run (x : Input) := pipeline.outputs x

/-- Exactness with the lexical step, realized suffix and kit decision
visible. Both sides refer to the same occurrence at the same root. -/
theorem trace_iff (x : Input) (t : Trace) (w : Text) :
    (t,w) ∈ pipeline.run x ↔ Offered x t.1 t.2.1 ∧ Finished t.2.1 t.2.2 w :=
  pipeline.checked x t w

/-- A second, extensional specification. This uses the lexical segments
and the semantic analysis alone, with no queries, markers or trials. -/
def Reading (x : Input) (w : Text) : Prop :=
  Domain x ∧
    ((x.root.entry.vowel = .«ṛ» ∧
      (w = x.root.raw ++ ['s','a'] ∨
       w = x.root.replace ['a','r'] ++ ['i','s','a'])) ∨
     (x.root.entry.vowel ≠ .«ṛ» ∧ w = x.root.raw ++ ['i','s','a']))

theorem reject (x : Input) : run x = [] ↔ ¬ Domain x := by
  change (pipeline.run x).map Prod.snd = [] ↔ ¬ pipeline.accepts x
  rw [pipeline.productive,List.map_eq_nil_iff]
  simp

theorem generated {x : Input} (h : Domain x) :
    run x = if x.root.entry.vowel = .«ṛ» then
       [x.root.raw ++ ['s','a'],x.root.replace ['a','r'] ++ ['i','s','a']]
      else [x.root.raw ++ ['i','s','a']] := by
  rw [run,pipeline,Pass.outputs_chain]
  change ((offer x).map Prod.snd).flatMap lastPass.outputs = _
  rw [offer,if_pos ((admitSan_iff x).mpr h)]
  have one (e : Edge) : lastPass.outputs e = [result e] := by
    change (finish e).map Prod.snd = _
    rw [finish_single]
    rfl
  have bare : license ⟨x.root,.bare⟩ ↔ x.root.entry.vowel = .«ṛ» := by
    cases x.root <;> decide
  have aug : license ⟨x.root,.augmented⟩ := by cases x.root <;> rfl
  have fixed : kit ⟨x.root,.augmented⟩ ↔ x.root.entry.vowel ≠ .«ṛ» := by
    simpa [← license_iff,← kit_iff,aug] using licensed_kit ⟨x.root,.augmented⟩
  have plain : kit ⟨x.root,.bare⟩ := by cases x.root <;> rfl
  by_cases hr : x.root.entry.vowel = .«ṛ»
  · simp [List.filter_cons,bare,aug,one,result,plain,fixed,hr,strong,B175.code,B175.guna,
      Ending.text]
  · simp [List.filter_cons,bare,aug,one,result,fixed,hr,Ending.text]

-- connects: Panini.Certified.RootFormation | Panini.Certified.Retention | run_iff | The semantic wish, lexical identity and actual onset determine which weak roots and graded roots survive in the observable interval.
theorem run_iff (x : Input) (w : Text) : w ∈ run x ↔ Reading x w := by
  by_cases h : Domain x
  · rw [generated h,Reading,and_iff_right h]
    split <;> simp_all
  · simp [Reading,(reject x).mpr h,h]

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ run x := by
  constructor
  · intro h
    rw [generated h]
    split <;> simp
  · rintro ⟨w,hw⟩
    exact ((run_iff x w).mp hw).1

/-- Two finite acyclic passes, at most two suffixes and exactly one
complete grade continuation apiece. Distinct suffixes yield distinct forms. -/
theorem bound (x : Input) : (pipeline.run x).length ≤ 2 ∧ (run x).Nodup := by
  have len : (pipeline.run x).length = (run x).length := by simp [run,Pass.outputs]
  rw [len]
  by_cases h : Domain x
  · rw [generated h]
    cases x.root <;> decide
  · rw [(reject x).mpr h]
    decide

private def wish (r : Root) : Input := {root := r,subject := 2,actor := 2}

theorem samples :
    run (wish .nrt) = ["nftsa".toList,"nartisa".toList] ∧
    run (wish .chrd) = ["Cfdsa".toList,"Cardisa".toList] ∧
    run (wish .rud) = ["rudisa".toList] ∧
    run (wish .vidKnow) = ["vidisa".toList] ∧
    run (wish .mus) = ["muzisa".toList] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    "nartsa".toList ∉ run (wish .nrt) ∧ "nftisa".toList ∉ run (wish .nrt) ∧
    "rodisa".toList ∉ run (wish .rud) ∧ "rudsa".toList ∉ run (wish .rud) ∧
    "vedisa".toList ∉ run (wish .vidKnow) ∧
    run {wish .nrt with actor := 3} = [] ∧
    run {wish .nrt with role := .instrument} = [] ∧
    run {wish .nrt with history := .desiderative} = [] := by
  decide

end Panini.Whole.KitSan
