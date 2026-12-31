import Panini.Whole.Pass
import Panini.Derivation.Markers
import Panini.Certified.PronounScope
import Panini.Certified.Tense
import Panini.Certified.ItMarkers
import Panini.Certified.FinalConsonants
import Panini.Certified.ConsonantChoice

/-!
# From a taught niṣṭhā suffix to nn or tt after d

We take three unprefixed dictionary entries in their ordinary past uses,
chid (cut), nud (impel), mad (rejoice). The live roots end in d. Input
includes a proposed affix identity and its *original* phones, with accents
normalized to unspecified, including on the nasal u of ktavatu. We check
both. The output is the SLP1 stem before case inflection. In particular
C denotes ch. Root preparation, role licensing, and decisions on iṭ are
upstream. A nonempty gap excludes this direct-contact route. No general
judgment on the well-formedness of other readings or later inflection.

Kāśikā and Nyāsa on the prospective pair, their markers and past use
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.102.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.9.htm

The two nasal substitutions of 42 travel together. For nud, 56 makes the
otherwise required change optional. For mad, 57 expressly bars it. Only
retention leaves the original d before a khar in the joined word.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.56.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.57.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm
-/

namespace Panini.Whole.LostStop
open Batch Certified Derivation
open B008 (Phone oral)
open B188 (Nistha)
abbrev Text := List Char

inductive Root where
  | chid | nud | mad
  deriving DecidableEq

def Root.lead : Root → Text
  | .chid => ['C','i']
  | .nud => ['n','u']
  | .mad => ['m','a']

def Root.key (r : Root) := String.mk (r.lead ++ ['d'])

def k : Phone := .c (.stop .velar .voiceless)
def t : Phone := .c (.stop .dental .voiceless)
def u : Phone := .v .u .unspecified true

def taught : Nistha → List Phone
  | .kta => [k,t,oral .a]
  | .ktavatu => [k,t,oral .a,.c .v,oral .a,t,u]

structure Input where
  root : Root
  affix : Labels.Affix
  citation : List Phone
  time : Tense.Calendar
  gap : Text := []

/-! Recognition uses the entire event log. For example a bare ta can
have the right audible body without the required initial marker. -/

def expected : Nistha → Markers.Log
  | .kta => [.lasaku (.stop .velar .voiceless),.plain t,.plain (oral .a)]
  | .ktavatu =>
    [.lasaku (.stop .velar .voiceless),.plain t,.plain (oral .a),.plain (.c .v),
     .plain (oral .a),.plain t,.nasal .u .unspecified]

def scan (s : List Phone) := Markers.parse (.affix false false) s

theorem scan_iff (s : List Phone) (e : Nistha) :
    scan s = expected e ↔ s = taught e := by
  constructor
  · intro h
    have rest : Markers.source (scan s) = s :=
      (Markers.accounting (.affix false false) s).1
    rw [← rest,h]
    cases e <;> rfl
  · rintro rfl
    cases e <;> rfl

def blocks : Nistha → List ItMarkers.Block
  | .kta => [.it k [],.sound t,.sound (oral .a)]
  | .ktavatu => [.it k [],.sound t,.sound (oral .a),.sound (.c .v),
    .sound (oral .a),.sound t,.it u []]

def markAt (s : List Phone) (i : Nat) (p : Phone) : ItMarkers.Site :=
  {domain := .affix false false, text := s, pos := i, span := [p]}

def Cuts (s : List Phone) (e : Nistha) :=
  ItMarkers.startSpec ItMarkers.lashakuSpec (markAt s 0 k) ∧
  (e = .ktavatu → ItMarkers.nasalSpec (markAt s 6 u)) ∧
  ItMarkers.deletionSpec ⟨blocks e,Markers.audible (scan s)⟩

-- connects: Panini.Derivation.Markers | Panini.Certified.ItMarkers | cuts | The complete recognized log certifies the original positions and the exact ordered residue, including the newly exposed final t.
theorem cuts (s : List Phone) (e : Nistha) (h : scan s = expected e) : Cuts s e := by
  rw [(scan_iff s e).mp h]
  refine ⟨(ItMarkers.exactLashaku.iff_spec _).mp ?_,?_,
    (ItMarkers.exactDeletion.iff_spec _).mp ?_⟩
  · cases e <;> rfl
  · rintro rfl
    exact (ItMarkers.exactNasal.iff_spec _).mp rfl
  · cases e <;> rfl

/-- Only niṣṭhā identities pass the independent designation test. -/
def kind : Labels.Affix → Nistha
  | .ktavatu => .ktavatu
  | _ => .kta

def sign : Nistha → Tense.Sign
  | .kta => .kta
  | .ktavatu => .ktavatu

def admit (x : Input) :=
  PronounScope.tagged .nistha x.affix &&
  Tense.nistha {time := x.time,result := .give (sign (kind x.affix))} &&
  decide (scan x.citation = expected (kind x.affix))

def Sourced (x : Input) :=
  Tense.Past x.time ∧
    ((x.affix = .kta ∧ x.citation = taught .kta) ∨
     (x.affix = .ktavatu ∧ x.citation = taught .ktavatu))

-- connects: Panini.Certified.PronounScope | Panini.Certified.Tense | admission | A past reading of the very affix identified by the teaching phones is required.
theorem admission (x : Input) : admit x = true ↔ Sourced x := by
  simp only [admit,Bool.and_eq_true,PronounScope.exactNistha.iff_spec,
    Tense.exactNistha.iff_spec,decide_eq_true_eq,scan_iff]
  cases e : x.affix <;>
    simp [Sourced,e,PronounScope.nisthaPair,Tense.NisthaLaw,kind,sign]

def overt (x : Input) : Text :=
  (Markers.spell (Markers.audible (scan x.citation))).toList

def tail : Nistha → Text
  | .kta => ['a']
  | .ktavatu => ['a','v','a','t']

theorem exposure (x : Input) (h : admit x = true) :
    Cuts x.citation (kind x.affix) ∧ overt x = 't' :: tail (kind x.affix) := by
  have p := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2
  refine ⟨cuts _ _ p,?_⟩
  rw [overt,p]
  cases kind x.affix <;> rfl

/-! Recover the boundary from the **surviving** suffix. Retention
preserves every one of those sounds, substitution preserves its tail.
The special choice and the veto inspect the same site as the default. -/

def ending : Text → B187.Ending
  | ['t','a'] => .kta
  | ['t','a','v','a','t'] => .ktavatu
  | _ => .other

def site (x : Input) (s : Text) : FinalConsonants.Frame :=
  {key := x.root.key,lead := x.root.lead,last := 'd',
   ending := ending s,intervening := x.gap}

def retained (r : Root) (s : Text) := r.lead ++ 'd' :: s
def changed (r : Root) (s : Text) := r.lead ++ 'n' :: 'n' :: s.tail

open FinalConsonants in
def general (x : Input) (s : Text) :=
  test (operations .contact) ⟨site x s,changed x.root s⟩

open FinalConsonants in
def optionT (x : Input) (s : Text) :=
  test (operations .optional) ⟨site x s,retained x.root s⟩

open FinalConsonants in
def forcedT (x : Input) (s : Text) :=
  test (operations .block) ⟨site x s,retained x.root s⟩

open FinalConsonants in
theorem general_iff (x : Input) (e : Nistha) :
    general x ('t' :: tail e) = true ↔ x.gap = [] := by
  rw [general,exactContact.iff_spec]
  cases e <;> simp [prescription,authorized,contactForm,site,tail,ending,changed]

open FinalConsonants in
theorem option_iff (x : Input) (e : Nistha) :
    optionT x ('t' :: tail e) = true ↔ x.gap = [] ∧ x.root = .nud := by
  have a : (x.root.key = "nud" ∨ x.root.key = "vid.vicAra" ∨ x.root.key = "und" ∨
      x.root.key = "trA" ∨ x.root.key = "GrA" ∨ x.root.key = "hrI") ↔ x.root = .nud := by
    cases x.root <;> decide
  rw [optionT,exactOptional.iff_spec]
  cases e <;> simp [prescription,authorized,contactForm,site,tail,ending,retained,a]

open FinalConsonants in
theorem forced_iff (x : Input) (e : Nistha) :
    forcedT x ('t' :: tail e) = true ↔ x.gap = [] ∧ x.root = .mad := by
  have a : (x.root.key = "DyA" ∨ x.root.key = "KyA" ∨ x.root.key = "pF" ∨
      x.root.key = "mUrC" ∨ x.root.key = "mad") ↔ x.root = .mad := by
    cases x.root <;> decide
  rw [forcedT,exactProhibition.iff_spec]
  cases e <;> simp [prescription,authorized,contactForm,site,tail,ending,retained,a]

def join (x : Input) (s : Text) : List Text :=
  if forcedT x s then [retained x.root s]
  else if general x s then
    if optionT x s then [changed x.root s,retained x.root s] else [changed x.root s]
  else []

/-! The downstream step reads the last root sound and the entire
right context from the *joined* proposal. Its alphabet here is d, n,
t, a, v. A nasal proposal no longer presents d or a following khar. -/

def sound : Char → Sound
  | 'd' => .d | 'n' => .n | 't' => .t | 'v' => .v | _ => .a

def finish (r : Root) (w : Text) : Text :=
  let p := r.lead.length
  match w.drop p with
  | [] => w
  | c :: right =>
    if ConsonantChoice.hardContact
        {x := sound c,right := right.map sound,padaEnd := false,out := .t} then
      w.take p ++ 't' :: right
    else w

open ConsonantChoice in
theorem finish_nn (r : Root) (a : Text) :
    finish r (r.lead ++ 'n' :: 'n' :: a) = r.lead ++ 'n' :: 'n' :: a := by
  simp [finish,exactHard.iff_spec,HardContactSpec,sound,Car]

open ConsonantChoice in
theorem finish_dt (r : Root) (a : Text) :
    finish r (r.lead ++ 'd' :: 't' :: a) = r.lead ++ 't' :: 't' :: a := by
  simp [finish,exactHard.iff_spec,HardContactSpec,sound,Car]

structure Trace where
  suffix : Text
  joint : Text
  deriving DecidableEq

def extend (r : Root) (s w : Text) : Trace × Text := (⟨s,w⟩,finish r w)

def run (x : Input) : List (Trace × Text) :=
  if admit x then
    let s := overt x
    (join x s).map (extend x.root s)
  else []

def nn (r : Root) (a : Text) : Trace × Text :=
  (⟨'t' :: a,r.lead ++ 'n' :: 'n' :: a⟩,r.lead ++ 'n' :: 'n' :: a)

def dt (r : Root) (a : Text) : Trace × Text :=
  (⟨'t' :: a,r.lead ++ 'd' :: 't' :: a⟩,r.lead ++ 't' :: 't' :: a)

def paths (r : Root) (a : Text) :=
  match r with
  | .chid => [nn r a]
  | .nud => [nn r a,dt r a]
  | .mad => [dt r a]

-- connects: Panini.Certified.FinalConsonants | Panini.Certified.ConsonantChoice | branches | The niṣṭhā exception and prohibition determine exactly which current contacts can devoice.
theorem branches (x : Input) (e : Nistha) :
    (join x ('t' :: tail e)).map (extend x.root ('t' :: tail e)) =
      if x.gap = [] then paths x.root (tail e) else [] := by
  simp only [join,forced_iff,general_iff,option_iff]
  by_cases g : x.gap = [] <;> cases h : x.root <;>
    simp [g,h,paths,nn,dt,extend,retained,changed,finish_nn,finish_dt]

def Domain (x : Input) := Sourced x ∧ x.gap = []

/-! Independent lexical evidence: specify the pair of consonants
at each stage, and the literal affix tail warranted by the original
phones. No decision functions or search results occur in the relation. -/

def Outcome (r : Root) (a : Text) (z : Trace) (w : Text) :=
  ((r = .chid ∨ r = .nud) ∧ z = ⟨'t' :: a,r.lead ++ 'n' :: 'n' :: a⟩ ∧
    w = r.lead ++ 'n' :: 'n' :: a) ∨
  ((r = .nud ∨ r = .mad) ∧ z = ⟨'t' :: a,r.lead ++ 'd' :: 't' :: a⟩ ∧
    w = r.lead ++ 't' :: 't' :: a)

def Derives (x : Input) (z : Trace) (w : Text) :=
  Tense.Past x.time ∧ x.gap = [] ∧
    ((x.affix = .kta ∧ x.citation = [k,t,oral .a] ∧ Outcome x.root ['a'] z w) ∨
     (x.affix = .ktavatu ∧ x.citation = [k,t,oral .a,.c .v,oral .a,t,u] ∧
        Outcome x.root ['a','v','a','t'] z w))

theorem outcome_iff (r : Root) (a : Text) (z : Trace) (w : Text) :
    (z,w) ∈ paths r a ↔ Outcome r a z w := by
  cases r <;> simp [paths,nn,dt,Outcome]

theorem derives_iff (x : Input) (z : Trace) (w : Text) :
    Derives x z w ↔ Domain x ∧ Outcome x.root (tail (kind x.affix)) z w := by
  cases h : x.affix <;>
    simp [Derives,Domain,Sourced,h,kind,tail,taught,and_assoc,and_left_comm,and_comm]

-- connects: Panini.Derivation.Markers | Panini.Certified.FinalConsonants | exact_run | Retain the actual final t of ktavatu after marker deletion while changing or preserving its initial t in direct contact with root d.
theorem exact_run (x : Input) (z : Trace) (w : Text) :
    (z,w) ∈ run x ↔ Derives x z w := by
  rw [derives_iff,run]
  by_cases h : admit x = true
  · rw [if_pos h,(exposure x h).2]
    simp only [branches,List.mem_ite_nil_right,outcome_iff,Domain,(admission x).mp h,true_and]
  · simp [h,Domain,← admission]

def witness (x : Input) :=
  let a := tail (kind x.affix)
  if x.root = .mad then dt x.root a else nn x.root a

theorem works (x : Input) (h : Domain x) : witness x ∈ run x := by
  change ((witness x).1,(witness x).2) ∈ run x
  rw [exact_run,derives_iff]
  refine ⟨h,?_⟩
  cases e : x.root <;> simp [witness,e,Outcome,nn,dt]

theorem progress (x : Input) : Domain x ↔ ∃ z w, Derives x z w := by
  constructor
  · exact fun h => ⟨_,_,(exact_run x (witness x).1 (witness x).2).mp (works x h)⟩
  · rintro ⟨z,w,h⟩
    exact ((derives_iff x z w).mp h).1

def grammar : Pass Input Trace Text := ⟨Domain,Derives,run,exact_run,progress⟩

/-- Structural scans of finite citations and times, three boundary
tests at most, and a single further contact per proposal. No retries. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  rw [run]
  split
  · simp only [List.length_map,join]
    repeat' split
    all_goals simp
  · simp

theorem alternatives (x : Input) : (run x).length = 2 ↔ Domain x ∧ x.root = .nud := by
  rw [run]
  by_cases h : admit x = true
  · rw [if_pos h,(exposure x h).2]
    simp only [branches,Domain,(admission x).mp h,true_and]
    by_cases g : x.gap = [] <;> cases e : x.root <;> simp [g,e,paths]
  · simp [h,Domain,← admission]

def past : Tense.Calendar := ⟨8,5,3,⟨4,some 1⟩,[]⟩
def short (r : Root) : Input := ⟨r,.kta,taught .kta,past,[]⟩
def long (r : Root) : Input := ⟨r,.ktavatu,taught .ktavatu,past,[]⟩

theorem examples :
    grammar.outputs (short .chid) = ["Cinna".toList] ∧
    grammar.outputs (short .nud) = ["nunna".toList,"nutta".toList] ∧
    grammar.outputs (short .mad) = ["matta".toList] ∧
    grammar.outputs (long .chid) = ["Cinnavat".toList] ∧
    grammar.outputs (long .nud) = ["nunnavat".toList,"nuttavat".toList] ∧
    grammar.outputs (long .mad) = ["mattavat".toList] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem distinct_contacts :
    run (long .nud) =
      [(⟨"tavat".toList,"nunnavat".toList⟩,"nunnavat".toList),
       (⟨"tavat".toList,"nudtavat".toList⟩,"nuttavat".toList)] ∧
    general (short .mad) "ta".toList = true ∧
    forcedT (short .mad) "ta".toList = true :=
  ⟨rfl,rfl,rfl⟩

theorem controls :
    run {short .nud with gap := ['i']} = [] ∧
    run {short .mad with affix := .other} = [] ∧
    run {short .chid with citation := [t,oral .a]} = [] ∧
    run {long .nud with citation := [k,t,oral .a,.c .v,oral .a,t,oral .u]} = [] ∧
    run {long .nud with time := {past with more := [⟨7,some 1⟩]}} = [] ∧
    "manna".toList ∉ grammar.outputs (short .mad) ∧
    "Cittavat".toList ∉ grammar.outputs (long .chid) ∧
    "nudtavat".toList ∉ grammar.outputs (long .nud) := by
  rw [examples.2.2.1,examples.2.2.2.1,examples.2.2.2.2.1]
  exact ⟨rfl,rfl,rfl,rfl,rfl,by decide,by decide,by decide⟩

end Panini.Whole.LostStop
