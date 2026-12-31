import Panini.Whole.DentalJoin
import Panini.Whole.Arguments
import Panini.Whole.Visibility
import Panini.Certified.Sibilants
import Panini.Grammar.Visarga

/-!
# Six before a dental sibilant or stop

DentalJoin already derives luk and retains the lost ending as evidence
for pada in the direct plural of ṣaṣ. Its external contact is n. Here
a single ordinary argument with indexed expression records supplies the
row. Only the first two rows expose the relevant final. Compare the s
of santaḥ with the t of te. JoinNasal has a different left sound, n,
and does not address the change of ḍ or its visibility to 8.3.29.

The following word is supplied, segmented into its actual first sound
and an opaque remainder. Its inflection, lexical status and agreement
are outside this junction study. Use the masculine independent numeral,
a single role with no special construction, saṃhitā and no optional
doubling, Vedic variants, supplementary aspiration or pitch. Print
without a separator. The two s outcomes and the t control are cited.
The role records exemplify analyses, and other tails are predictions.

* Kāśikā 7.1.22, jas and śas lost with a principal numeral, including
  ṣaṭ tiṣṭhanti. https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.22.htm
* Laghu and Bālamanoramā 8.3.29, ṣaṭtsantaḥ and ṣaṭ santaḥ. The latter
  explains the invisibility of car to dhuṭ, then dh to t before s, then
  ḍ to ṭ. Nyāsa explains the attachment on the right.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.29.htm
* Kāśikā and Laghu under na padāntāṭ ṭor anām, including ṣaṭ te.
  The Kāśikā heading and project number this 8.4.42.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.42.htm
-/

namespace Panini.Whole.SibilantStop
open Batch Certified CaseAssignment
open B063 (Case)
open Grammar.Visarga (iast)
open Sibilants (lit)

inductive Initial where
  | s | t
  deriving DecidableEq

def Initial.sound : Initial → Sound
  | .s => .s
  | .t => .t

structure Input where
  argument : Argument
  first : Initial
  tail : String
  count : Nat := 6
  joined : Bool := true
  subordinate : Bool := false

def Domain (x : Input) :=
  x.count = 6 ∧ x.joined = true ∧ x.subordinate = false ∧
  (Unexpressed x.argument → x.argument.target.role = .object)

def Row (x : Input) (c : Case) :=
  (Unexpressed x.argument ∧ c = .acc) ∨ (¬ Unexpressed x.argument ∧ c = .nom)

def candidate (x : Input) : Case := if pending x.argument then .acc else .nom

theorem row_iff (x : Input) (c : Case) : candidate x = c ↔ Row x c := by
  by_cases h : Unexpressed x.argument <;>
    simp [candidate,exactScope.iff_spec,Row,h,eq_comm]

def numeral (x : Input) : DentalJoin.Request :=
  {cas := candidate x, count := x.count, joined := x.joined, subordinate := x.subordinate}

def licensed (x : Input) :=
  let c := candidate x
  x.count == 6 && x.joined && Nominal.acceptsNumber c x.count .pl &&
    Arguments.ordinary (Cases.canonical x.argument .pl c) &&
    DentalJoin.lost (numeral x) ⟨"ṣaṣ",.masc⟩

-- connects: Panini.Whole.Arguments | Panini.Whole.DentalJoin | licensed_iff | The sole unexpressed role must be object for the proposed ending to pass the case test and undergo numeral luk.
theorem licensed_iff (x : Input) : licensed x = true ↔ Domain x := by
  have obj : Case.acc = Arguments.row x.argument.target.role ↔
      x.argument.target.role = .object := by
    cases x.argument.target.role <;> simp [Arguments.row]
  have proj (c : Case) : (Cases.canonical x.argument .pl c).input = x.argument := rfl
  by_cases k : x.count = 6
  · by_cases h : Unexpressed x.argument <;>
      simp [licensed,Domain,k,Nominal.number_iff,Nominal.Numbered,Arguments.ordinary_exact,
        Arguments.Prescribed,proj,Cases.reads_iff,DentalJoin.lost_iff,numeral,DentalJoin.Direct,
        candidate,exactScope.iff_spec,h,obj,and_comm,and_left_comm,and_assoc]
  · simp [licensed,Domain,k]

/-- Later car is a prospective edit. The earlier observer cannot read it. -/
def observer : Visibility.Client := {observer := ⟨3824,by decide⟩}
def producer : ConsonantChoice.PlaceInText := ⟨3969,by decide⟩

theorem addresses :
    Catalog.atOrdinal observer.observer.val = ⟨8,3,29⟩ ∧
    Catalog.atOrdinal producer.val = ⟨8,4,55⟩ := by decide +kernel

def hard (atEnd : Bool) (z next : Sound) : Sound :=
  let out := (ConsonantChoice.car z).getD z
  if ConsonantChoice.hardContact {x := z, right := [next], padaEnd := atEnd, out}
    then out else z

def proposal (z next : Sound) : Visibility.Edit :=
  ⟨producer,[z],[hard true z next],[]⟩

def visible (z next : Sound) :=
  (Visibility.read (proposal z next) observer).2.head?.getD z

theorem visible_eq (z next : Sound) : visible z next = z := by
  have h : Visibility.Hidden (proposal z next) observer := by
    simp [Visibility.Hidden,proposal,producer,observer,ConsonantChoice.nLopa,
      ConsonantChoice.mu,ConsonantChoice.tripadi]
  rw [visible,Visibility.before _ _ h]
  rfl

def edge (c : Case) (next : Sound) :=
  if ConsonantChoice.finalVoiced {x := DentalJoin.finalSound, right := [next], padaEnd := DentalJoin.afterLoss c, out := .«ḍ»}
  then Sound.«ḍ» else DentalJoin.finalSound

-- connects: Panini.Whole.DentalJoin | Panini.Certified.ConsonantChoice | edge_eq | Retained suP evidence licenses voicing over the exposed ṣ without restoring its lost ending.
theorem edge_eq (c : Case) (next : Sound) : edge c next = .«ḍ» := by
  have f : DentalJoin.finalSound = .«ṣ» := rfl
  simp [edge,ConsonantChoice.exactFinalVoiced.iff_spec,ConsonantChoice.FinalVoicedSpec,
    (DentalJoin.preserved c).1,f,ConsonantChoice.Voice]

structure Site where
  left : Sound
  first : Initial
  tail : String
  deriving DecidableEq

def site (x : Input) : Site :=
  ⟨visible (edge (candidate x) x.first.sound) x.first.sound,x.first,x.tail⟩

def Formed (x : Input) (c : Case) (j : Site) :=
  Domain x ∧ Row x c ∧ j = ⟨.«ḍ»,x.first,x.tail⟩

def formation : Pass Input Case Site where
  accepts := Domain
  allows := Formed
  run x := if licensed x then [(candidate x,site x)] else []
  checked := by
    intro x c j
    by_cases h : Domain x <;>
      simp [licensed_iff,h,Formed,← row_iff,site,edge_eq,visible_eq] <;> exact fun _ => eq_comm
  progress := by
    intro x
    exact ⟨fun h => ⟨candidate x,_,h,(row_iff ..).mp rfl,rfl⟩,
      fun ⟨_,_,h,_,_⟩ => h⟩

/-- Dhuṭ starts the following word. A different split of the same
letters will fail, before any test on retroflexion. -/
def query (j : Site) (insert : Bool) : Sibilants.Contact :=
  let next := lit j.first.sound
  {x := lit j.left,y := next,out := ⟨[lit j.left],if insert then [lit .dh,next] else [next]⟩}

def offer (j : Site) (insert : Bool) :=
  Sibilants.dhut .«ḍ» (query j insert) ||
    (j.first == .t && !insert)

theorem offer_iff (j : Site) (b : Bool) (h : j.left = .«ḍ») :
    offer j b = true ↔ b = false ∨ j.first = .s := by
  cases e : j.first <;> cases b <;>
    simp [offer,Sibilants.exactD.iff_spec,Sibilants.DSpec,Sibilants.InitialS,
      Sibilants.OnRight,Sibilants.Same,Sibilants.Output,query,h,e,Initial.sound,lit]

def retro (z next : Sound) (joint : Consonants.Join) (out : Sound) : Consonants.Contact :=
  ⟨next,z,true,joint,false,out⟩

def place (z next : Sound) (joint : Consonants.Join) :=
  let dest := (Consonants.change .retroflex next).getD next
  if Consonants.runRetro (retro z next joint dest) then some dest
  else if Consonants.keepContact Consonants.blocks42 (retro z next joint next) then some next
  else none

def head (f : Initial) (insert : Bool) := if insert then Sound.dh else f.sound

theorem preserved (f : Initial) (b : Bool) :
    place .«ḍ» (head f b) (.pada .other) = some (head f b) := by
  cases f <;> cases b <;>
    simp [place,Consonants.exactRetroflex.iff_spec,Consonants.exactFinalTu.iff_spec,
      Consonants.retroSpec,Consonants.retained,Consonants.veto42,retro,head,Initial.sound]

theorem hard_dh : hard false .dh .s = .t := by
  have a : ConsonantChoice.car .dh = some .t := by rfl
  simp [hard,a,ConsonantChoice.exactHard.iff_spec,ConsonantChoice.HardContactSpec,
    ConsonantChoice.Car]

theorem hard_edge (f : Initial) : hard true .«ḍ» f.sound = .«ṭ» := by
  have a : ConsonantChoice.car .«ḍ» = some .«ṭ» := by rfl
  cases f <;>
    simp [hard,a,ConsonantChoice.exactHard.iff_spec,ConsonantChoice.HardContactSpec,
      ConsonantChoice.Car,Initial.sound]

/-- Change the internal dh before reevaluating the environment of ḍ.
The stop on the left receives the newly exposed sound on the right. -/
def finish (j : Site) (b : Bool) : Option String :=
  (place j.left (head j.first b) (.pada .other)).map fun dental =>
    let onset := if b then hard false dental j.first.sound else dental
    let final := hard true j.left onset
    "ṣa" ++ iast final ++ iast onset ++ (if b then iast j.first.sound else "") ++ j.tail

def Spelling (f : Initial) (tail : String) (b : Bool) (w : String) :=
  (b = true ∧ f = .s ∧ w = "ṣaṭts" ++ tail) ∨
  (b = false ∧ ((f = .s ∧ w = "ṣaṭs" ++ tail) ∨ (f = .t ∧ w = "ṣaṭt" ++ tail)))

def emit (j : Site) (b : Bool) : Option (Bool × String) :=
  if offer j b then (finish j b).map (fun w => (b,w)) else none

-- connects: Panini.Certified.Sibilants | Panini.Certified.Consonants | routes | The choice of right-hand dhuṭ changes the target protected by the pada boundary, with both protected onsets feeding car.
theorem routes (f : Initial) (tail : String) :
    [true,false].filterMap (emit ⟨.«ḍ»,f,tail⟩) =
      match f with
      | .s => [(true,"ṣaṭts" ++ tail),(false,"ṣaṭs" ++ tail)]
      | .t => [(false,"ṣaṭt" ++ tail)] := by
  have hs : hard true .«ḍ» .s = .«ṭ» := hard_edge .s
  have ht : hard true .«ḍ» .t = .«ṭ» := hard_edge .t
  have ok (g : Initial) (b : Bool) := offer_iff ⟨.«ḍ»,g,tail⟩ b rfl
  cases f <;>
    simp only [List.filterMap_cons,List.filterMap_nil,emit,ok,finish,preserved] <;>
    simp only [head,Initial.sound,hard_dh,hs,ht,if_true,Bool.false_eq_true,if_false] <;> rfl

def speech : Pass Site Bool String where
  accepts j := j.left = .«ḍ»
  allows j b w := j.left = .«ḍ» ∧ Spelling j.first j.tail b w
  run j := if j.left = .«ḍ» then [true,false].filterMap (emit j) else []
  checked := by
    rintro ⟨z,f,t⟩ b w
    by_cases h : z = .«ḍ»
    · subst z
      cases f <;> cases b <;> simp [routes,Spelling]
    · simp [h]
  progress := by
    rintro ⟨z,f,t⟩
    constructor
    · intro h
      cases f
      · exact ⟨false,_,h,.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩⟩
      · exact ⟨false,_,h,.inr ⟨rfl,.inr ⟨rfl,rfl⟩⟩⟩
    · exact fun ⟨_,_,h,_⟩ => h

theorem feeds : formation.Feeds speech := by
  rintro _ _ _ ⟨_,_,rfl⟩
  rfl

def grammar := formation.chain speech feeds

theorem continues {x : Input} {c : Case} {j : Site} (h : (c,j) ∈ formation.run x) :
    ∃ b w, ((c,j,b),w) ∈ grammar.run x := Pass.continues _ _ feeds h

theorem trace_iff (x : Input) (c : Case) (j : Site) (b : Bool) (w : String) :
    ((c,j,b),w) ∈ grammar.run x ↔ Formed x c j ∧
      j.left = .«ḍ» ∧ Spelling j.first j.tail b w := grammar.checked x (c,j,b) w

def Derives (x : Input) (w : String) :=
  Domain x ∧ ((x.first = .s ∧ (w = "ṣaṭts" ++ x.tail ∨ w = "ṣaṭs" ++ x.tail)) ∨
    (x.first = .t ∧ w = "ṣaṭt" ++ x.tail))

-- connects: Panini.Whole.Arguments | Panini.Certified.Sibilants | sound_complete | Expression of a role determines whether the numeral can expose the stop that optionally licenses an additional dental.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Derives x w := by
  rw [grammar,Pass.outputs_chain]
  by_cases h : Domain x <;> cases f : x.first <;>
    simp [formation,speech,Pass.outputs,licensed_iff,h,site,visible_eq,edge_eq,
      routes,Derives,f]

theorem progress (x : Input) : Domain x ↔ grammar.outputs x ≠ [] := by
  change grammar.accepts x ↔ _
  rw [grammar.productive,Pass.outputs]
  simp

/-- There is one finite scan of the expression records. The second
pass examines exactly two choices and never restarts after a change. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs,grammar,Pass.outputs_chain]
  cases e : licensed x <;> cases f : x.first <;>
    simp [Pass.outputs,formation,e,speech,site,visible_eq,edge_eq,routes,f]

def cited : Input :=
  {argument := ⟨⟨1,2,.agent⟩,[⟨⟨1,2,.agent⟩,some .ting⟩]⟩,first := .s,tail := "antaḥ"}

theorem attestations :
    grammar.outputs cited = ["ṣaṭtsantaḥ","ṣaṭsantaḥ"] ∧
    grammar.outputs {cited with first := .t,tail := "e"} = ["ṣaṭte"] ∧
    grammar.outputs {cited with first := .t,tail := "iṣṭhanti"} = ["ṣaṭtiṣṭhanti"] :=
  ⟨rfl,rfl,rfl⟩

/-- A second analysis with an unexpressed object (prediction). -/
def objects : Input :=
  {cited with argument := ⟨⟨1,2,.object⟩,[]⟩,tail := "ādhūn"}

theorem prediction : candidate objects = .acc ∧
    grammar.outputs objects = ["ṣaṭtsādhūn","ṣaṭsādhūn"] := ⟨rfl,rfl⟩

theorem priority :
    hard true .«ḍ» .dh = .«ḍ» ∧ hard true .«ḍ» (hard false .dh .s) = .«ṭ» ∧
    place .«ḍ» .dh .internal = some .«ḍh» ∧
    place .«ḍ» .dh (.pada .other) = some .dh ∧
    Sibilants.dhut .«ḍ» (query ⟨hard true .«ḍ» .s,.s,"antaḥ"⟩ true) = false ∧
    Sibilants.dhut .«ḍ» (query (site cited) true) = true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {cited with count := 5} = [] ∧
    grammar.outputs {cited with subordinate := true} = [] ∧
    grammar.outputs {cited with joined := false} = [] ∧
    grammar.outputs {cited with argument := ⟨⟨1,2,.agent⟩,[⟨⟨1,3,.agent⟩,some .ting⟩]⟩} = [] ∧
    Sibilants.dhut .«ḍ» {(query (site cited) true) with
      out := ⟨[lit .«ḍ»,lit .dh],[lit .s]⟩} = false ∧
    ¬ Derives cited "ṣaḍtsantaḥ" ∧ ¬ Derives cited "ṣaṭṭsantaḥ" := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [← sound_complete,← sound_complete,attestations.1]
  decide

end Panini.Whole.SibilantStop
