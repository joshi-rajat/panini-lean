import Panini.Whole.PrefixStack
import Panini.Whole.SpecialVoice
import Panini.Whole.PresentGrade
import Panini.Whole.RootRetro
import Panini.Certified.Relations
import Panini.Certified.Consonants

/-!
# Who flows? The fish, or the fish and the water together?

Kāśikā, Puṣpā edition, on 8.3.72 contrasts anusyandate matsya udake
with anuṣyandete matsyodake and anusyandete. It also gives abhiṣyandate
tailam and the dental alternative abhisyandate.
The commentary explicitly permits a mixed subject. Thus a location must
be excluded from the count *and* from the aprāṇi test, whereas an animate
coagent cannot veto a grant from an inanimate one.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/

Ordinary agent laṭ, third person, bhvādi syandū in motion, one immediately
preceding anu or abhi. Reuse the teaching form from SpecialVoice, not its
future reading. There is no ktvā or skand here. We assume a speaker's
event analysis, ordinary distributive counting of distinct principals,
and only agent and spatial support readings. Dependencies are oriented
from controller to subordinate, locations from bearer to support. Each ID
has a lexical reading. The only living kind in this fragment is fish.
A proposed link to the verb can be displaced by the more specific
landmark use. In this case the external particle and its nominal dependent
stay outside the output word. These landmark combinations and the plural
are predictions. No Vedic separation, augmented or copied stem, collective
singular, alternative voice, accent, optional doubling or external sandhi.

Kāśikā 1.4.45, 54, 59–60, 90–91 for supports, principals and particles,
including the landmark use of anu and abhi. Follow PrefixStack on priority.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
See also Dhātupāṭha at syandū, 1.3.12, 3.1.68 and 8.3.24, 8.4.58.
https://sanskritdocuments.org/doc_z_misc_major_works/dhatupatha.html
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
-/

namespace Panini.Whole.SibilantMotion

open Batch Certified Grammar Derivation
open B018 (Vacana)

inductive Kind where | fish | water | oil
  deriving DecidableEq

inductive Pre where | anu | abhi
  deriving DecidableEq

def Pre.key : Pre → String
  | .anu => "anu" | .abhi => "abhi"

def Pre.id : Pre → Retroflexion.Preverb
  | .anu => .anu | .abhi => .abhi

structure Input where
  pre : Pre
  event : Nat
  links : List Nat
  landmark : Bool := false
  members : List Nat
  kind : Nat → Kind
  depends : List (Nat × Nat) := []
  places : List (Nat × Nat) := []

def scene (x : Input) : B015.Scene :=
  {participants := x.members,controls := x.depends,locations := x.places}

def acts (x : Input) (i : Nat) := Relations.agentRun ⟨scene x,i,[.kartr]⟩
def rests (x : Input) (i : Nat) := Relations.locus ⟨scene x,i,[.adhikarana]⟩
def movers (x : Input) := x.members.filter (acts x)

def Principal (x : Input) (i : Nat) :=
  i ∈ x.members ∧ ∀ j, (j,i) ∉ x.depends

def Covered (x : Input) :=
  ∀ i ∈ x.members, Principal x i ∨ ∃ j, Principal x j ∧ (j,i) ∈ x.places

/-- Independent count from the graph after removing all incoming edges' targets. -/
def roster (x : Input) :=
  x.members.filter fun i => !(x.depends.map Prod.snd).contains i

def HasFluid (x : Input) :=
  ∃ i, Principal x i ∧ x.kind i ≠ .fish

theorem acts_iff (x : Input) (i : Nat) : acts x i = true ↔ Principal x i := by
  simp [acts,Relations.exactAgent.iff_spec,Relations.agentSpec,Relations.Principal,
    scene,Principal]

theorem rests_iff (x : Input) (i : Nat) (h : i ∈ x.members) :
    rests x i = true ↔ ∃ j, Principal x j ∧ (j,i) ∈ x.places := by
  simp [rests,Relations.exactSupport.iff_spec,Relations.locusSpec,Relations.Support,
    Relations.Receives,Relations.Principal,scene,Principal,h]

theorem counted (x : Input) : movers x = roster x := by
  apply List.filter_congr
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simp [acts_iff,Principal,hi,← Bool.not_eq_true,List.mem_map,Prod.exists]

def life (k : Kind) : Retroflexion.Life :=
  if k = .fish then .animate else .inanimate

theorem fluid_iff (x : Input) :
    Retroflexion.Life.inanimate ∈ (movers x).map (fun i => life (x.kind i)) ↔
      HasFluid x := by
  have e (k : Kind) : life k = .inanimate ↔ k ≠ .fish := by cases k <;> decide
  simp only [List.mem_map,movers,List.mem_filter,acts_iff,e,HasFluid]
  exact ⟨fun ⟨i,⟨_,p⟩,w⟩ => ⟨i,p,w⟩,fun ⟨i,p,w⟩ => ⟨i,⟨p.1,p⟩,w⟩⟩

def action (x : Input) : Certified.Particles.Action :=
  ⟨x.event,.other (SpecialVoice.base .syand),true⟩

def token (x : Input) : Stack.Token :=
  {word := x.pre.key,related := x.links,
   sense := if x.landmark then .reference .landmark else .other}

def relational (x : Input) := Stack.designates (action x) true (token x)
def attached (x : Input) := Stack.allow (action x) true (token x) true

theorem relation_iff (x : Input) : relational x = true ↔ x.landmark = true := by
  rw [relational,Stack.is_kp]
  cases b : x.landmark
  · simp [Stack.KP,Stack.context,token,b,B017.candidates]
  · refine iff_of_true ?_ rfl
    refine ⟨rfl,?_⟩
    cases p : x.pre
    · exact ⟨.anu,by simp [token,p,Pre.key,Stack.key],
        by simp [Stack.context,token,b,B017.candidates,B017.referenceParticles]⟩
    · exact ⟨.abhi,by simp [token,p,Pre.key,Stack.key],
        by simp [Stack.context,token,b,B017.candidates,B017.referenceParticles]⟩

theorem attached_iff (x : Input) :
    attached x = true ↔ x.event ∈ x.links ∧ x.landmark = false := by
  have basic : Stack.Basis (action x) (token x) ↔ x.event ∈ x.links := by
    have yes : x.pre.key ∈ B015.pradi := by cases x.pre <;> decide
    simp [Stack.Basis,Stack.Member,token,action,yes]
  have never : ¬ Stack.Choice (action x) true (token x) := by
    intro h
    have e : x.pre.key = "adhi" := h.2.1
    cases p : x.pre <;> rw [p] at e <;> contradiction
  have kp := relation_iff x
  rw [relational,Stack.is_kp] at kp
  simp [attached,Stack.allow_iff,Stack.Legal,basic,never,kp]

def gate (x : Input) :=
  (attached x || relational x) && decide x.members.Nodup &&
    x.members.all fun i => acts x i || rests x i

def Analysis (x : Input) :=
  (x.landmark = true ∨ x.event ∈ x.links) ∧ x.members.Nodup ∧ Covered x

theorem gate_iff (x : Input) : gate x = true ↔ Analysis x := by
  have all : (x.members.all fun i => acts x i || rests x i) = true ↔ Covered x := by
    rw [List.all_eq_true]
    unfold Covered
    exact forall_congr' fun i => forall_congr' fun h => by
      rw [Bool.or_eq_true,acts_iff,rests_iff x i h]
  simp only [gate,Bool.and_eq_true,Bool.or_eq_true,attached_iff,relation_iff,
    decide_eq_true_eq,all,Analysis]
  cases x.landmark <;> simp [and_assoc]

theorem effective (x : Input) (h : Analysis x) : attached x = !x.landmark := by
  apply Bool.eq_iff_iff.mpr
  rw [attached_iff,Bool.not_eq_true']
  exact ⟨And.right,fun e => ⟨h.1.resolve_left (by simp [e]),e⟩⟩

/-! The same deleted ū supplies the voice ground and leaves syand. -/

def slot (n : Vacana) : Personal.Agreement := ⟨.prathama,n⟩

def voice (n : Vacana) : ItMarkers.RootSelection :=
  let s := Personal.grantSlot (slot n)
  ⟨(SpecialVoice.log .syand).map Markers.Event.piece,⟨.finite s,.tang (B009.ending s)⟩⟩

def material (n : Vacana) := Personal.realize .lat (slot n) .atmane

def sign (n : Vacana) : PastStems.Query :=
  PastStems.trial
    {root := .lex (SpecialVoice.base .syand),current := none,
     next := .other (material n).ending,sarva := true} .sap

def prepared (n : Vacana) :=
  ItMarkers.inherent (voice n) && PastStems.run PastStems.sap (sign n) &&
    PresentGrade.body (PresentGrade.parseSign (sign n).out.slot) == "a"

-- connects: Panini.Whole.SpecialVoice | Panini.Certified.ItMarkers | ready | Use the syandū marker log for the selected third-person slot rather than a future voice option.
theorem ready (n : Vacana) : prepared n = true := by
  rw [prepared,Bool.and_eq_true,Bool.and_eq_true,ItMarkers.exactInherent.iff_spec,
    PastStems.exactSap.iff_spec,beq_iff_eq]
  refine ⟨⟨?_,⟨(PastStems.stem_iff _).mp rfl,(PastStems.shape_iff _ _ _ _ _).mp rfl⟩⟩,
    PresentGrade.retained.2.1⟩
  exact ⟨.inr ⟨.uu,true,by cases n <;> decide⟩,
    .inr ⟨_,congrArg ItMarkers.Target.finite ((B009.ending_iff _ _).mp rfl).symm,rfl⟩⟩

def atFlow := RootRetro.adjust (SpecialVoice.base .syand).toList

theorem before_flow : atFlow = "syaMd".toList := by
  rw [atFlow,SpecialVoice.residue]
  symm
  apply (RootRetro.adjusted_iff ..).mp
  exact .inl ⟨(Sibilants.exactInternal.iff_spec _).mp rfl,rfl⟩

def query (x : Input) : Retroflexion.Prefixed :=
  {prep := x.pre.id,root := .syand,stem := x.event,governor := x.event,
   isUpasarga := attached x,subjects := (movers x).map (fun i => life (x.kind i)),
   site := {focus := if atFlow.head? = some 's' then Retroflexion.lit .s else .other,
            out := [Retroflexion.lit .«ṣ»]}}

def sharp (x : Input) := Retroflexion.flow (query x)

-- connects: Panini.Certified.Relations | Panini.Certified.Retroflexion | sharp_iff | Only independent bearers populate the subject list. An inanimate place by itself never licenses ṣ.
-- connects: Panini.Whole.PrefixStack | Panini.Certified.Retroflexion | sharp_iff | The effective verbal designation after the landmark decision is the actual upasarga flag at syand.
theorem sharp_iff (x : Input) (h : Analysis x) :
    sharp x = true ↔ x.landmark = false ∧ HasFluid x := by
  rw [sharp,Retroflexion.exactFlow.iff_spec]
  have s : atFlow.head? = some 's' := by rw [before_flow]; rfl
  cases p : x.pre <;>
    simp [Retroflexion.FlowSpec,Retroflexion.Input,Retroflexion.Linked,
      Retroflexion.Both,Retroflexion.Result,query,p,Pre.id,effective x h,s,fluid_iff]

def selected (b : Bool) := if b then 'ṣ' :: atFlow.drop 1 else atFlow

def contact (cs : List Char) : Consonants.NasalSite :=
  ⟨if cs[3]? = some 'M' then .anusvara else .bare .n,
   (cs[4]?.bind Phonemes.readSound?).getD .h,true,false,.bare .n⟩

def restore (cs : List Char) :=
  if Consonants.nasalRun (contact cs) then cs.set 3 'n' else cs

-- connects: Panini.Whole.RootRetro | Panini.Certified.Consonants | restored | The internal anusvāra survives both initial treatments to regain its place before d.
theorem restored (b : Bool) :
    restore (selected b) = (if b then "ṣyand" else "syand").toList := by
  have yes : Consonants.nasalRun (contact (selected b)) = true := by
    rw [Consonants.exactAnusvara.iff_spec]
    refine ⟨rfl,?_,.bare .n,?_,.inl rfl⟩
    · cases b <;> rfl
    · cases b <;> change Consonants.NasalPartner .d (.bare .n) <;>
        exact .inr (.inr (.inr (.inl ⟨by decide,rfl⟩)))
  rw [restore,if_pos yes,selected,before_flow]
  cases b <;> rfl

def render (x : Input) (n : Vacana) (b : Bool) :=
  (if attached x then x.pre.key else "") ++ String.mk (restore (selected b)) ++
    VerbalStem.boundary (material n)

def form (x : Input) (n : Vacana) (b : Bool) :=
  (if x.landmark then "" else x.pre.key) ++ (if b then "ṣyand" else "syand") ++
    VerbalStem.expected .lat (slot n) .atmane

theorem printed (x : Input) (h : Analysis x) (n : Vacana) (b : Bool) :
    render x n b = form x n b := by
  rw [render,effective x h,restored,material,(VerbalStem.boundary_grid ..).2.2,form]
  cases x.landmark <;> cases b <;> rfl

abbrev Trace := Vacana × Bool

def run (x : Input) : List (Trace × String) :=
  if gate x then
    (Personal.number (movers x).length).toList.flatMap fun n =>
      if prepared n then
        ((n,false),render x n false) ::
          if sharp x then [((n,true),render x n true)] else []
      else []
  else []

def Reading (x : Input) (t : Trace) (w : String) :=
  Analysis x ∧ Personal.CountFits (roster x).length t.1 ∧
    (t.2 = false ∨ (x.landmark = false ∧ HasFluid x)) ∧ w = form x t.1 t.2

-- connects: Panini.Grammar.Personal | Panini.Certified.Retroflexion | sound_complete | The counted group selects the thematic ending and the very same group licenses the alternative initial.
theorem sound_complete (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Reading x t w := by
  rcases t with ⟨n,b⟩
  by_cases h : Analysis x
  · simp only [run,if_pos ((gate_iff x).mpr h),List.mem_flatMap,Option.mem_toList,
      SpecialVoice.number_iff,counted,ready,if_true,List.mem_cons,List.mem_ite_nil_right,
      List.mem_singleton,Prod.mk.injEq,printed x h,sharp_iff x h,Reading,h,true_and]
    cases b <;> simp [and_assoc,and_left_comm,and_comm,SpecialVoice.number_iff]
  · simp [run,gate_iff,h,Reading]

def Domain (x : Input) := Analysis x ∧ (roster x).length ≠ 0

theorem progress (x : Input) :
    Domain x ↔ ∃ t w, Reading x t w := by
  constructor
  · rintro ⟨ok,pos⟩
    obtain ⟨n,e⟩ : ∃ n, Personal.number (roster x).length = some n := by
      cases q : Personal.number (roster x).length with
      | some n => exact ⟨_,rfl⟩
      | none =>
        have f : Personal.controller ⟨0,(roster x).length⟩ none = none := by
          simp [Personal.controller,q]
        exact False.elim (pos ((Personal.controller_missing ..).mp f))
    exact ⟨(n,false),_,ok,(SpecialVoice.number_iff ..).mp e,.inl rfl,rfl⟩
  · rintro ⟨⟨n,b⟩,_,ok,c,_⟩
    refine ⟨ok,?_⟩
    cases n <;> simp only [Personal.CountFits] at c <;> omega

def grammar : Pass Input Trace String := ⟨Domain,Reading,run,sound_complete,progress⟩

theorem outputs_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Analysis x ∧
      ∃ n, Personal.CountFits (roster x).length n ∧
        (w = form x n false ∨
          (x.landmark = false ∧ HasFluid x ∧ w = form x n true)) := by
  rw [Pass.realizes]
  change (∃ t, Reading x t w) ↔ _
  constructor
  · rintro ⟨⟨n,b⟩,h,c,p,rfl⟩
    refine ⟨h,n,c,?_⟩
    cases b
    · exact .inl rfl
    · exact .inr ⟨(p.resolve_left (by simp)).1,(p.resolve_left (by simp)).2,rfl⟩
  · rintro ⟨h,n,c,e|⟨a,f,e⟩⟩
    · exact ⟨(n,false),h,c,.inl rfl,e⟩
    · exact ⟨(n,true),h,c,.inr ⟨a,f⟩,e⟩

theorem productive (x : Input) : grammar.outputs x ≠ [] ↔ Domain x := by
  simpa [Pass.outputs] using (grammar.productive x).symm

/-- Finite graph scans, one number slot, at most one optional edit. -/
theorem bound (x : Input) : (grammar.outputs x).length ≤ 2 := by
  change ((run x).map Prod.snd).length ≤ 2
  rw [List.length_map,run]
  cases gate x <;> cases Personal.number (movers x).length <;>
    cases sharp x <;> simp [ready]

private def together : Input :=
  {pre := .anu,event := 10,links := [2,10],members := [4,7],
   kind := fun i => if i = 4 then .fish else .water}

private def inWater : Input :=
  {together with depends := [(4,7)],places := [(4,7)]}

private def oil : Input :=
  {together with pre := .abhi,members := [8],kind := fun _ => .oil}

theorem attested :
    grammar.outputs inWater = ["anusyandate"] ∧
    grammar.outputs together = ["anusyandete","anuṣyandete"] ∧
    grammar.outputs oil = ["abhisyandate","abhiṣyandate"] := by decide

theorem priority :
    Stack.marked (action together) (token {together with landmark := true}) = true ∧
    grammar.outputs {together with landmark := true} = ["syandete"] ∧
    grammar.outputs {oil with landmark := true} = ["syandate"] := by decide

theorem controls :
    "anuṣyandate" ∉ grammar.outputs inWater ∧
    "anusyandate" ∉ grammar.outputs together ∧
    grammar.outputs {together with kind := fun _ => .fish} = ["anusyandete"] ∧
    grammar.outputs {together with links := [2]} = [] ∧
    grammar.outputs {inWater with places := []} = [] ∧
    grammar.outputs {together with members := [4,4]} = [] ∧
    grammar.outputs {together with members := []} = [] := by decide

end Panini.Whole.SibilantMotion
