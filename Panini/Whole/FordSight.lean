import Panini.Whole.FordScene
import Panini.Whole.GomatiWord

/-!
# A possessor sees a crossing

Derive all three citation words from one event and the evidence for
its participants. Follow only the feminine singular matup analysis
of Gomati for the subject. The rival instrument or place names of
FordScene are *objects* of seeing, regardless of which role the noun
encodes in its own etymology. The naming reading of 3.3.120 is the
only switch. Keep both proposed referent counts as inputs so a wrong
number, an invalid bearer or an unsuitable tense can be rejected.
In the cattle example each qualifying record stands for a currently
abundant holding (Nyāsa on 5.2.94). It does not count individual cows.
-/

namespace Panini.Whole.FordSight
open Batch Certified Grammar
open ToolRivals (Input)

structure Event where
  event : Nat
  time : Tense.Calendar
  evidence : Gomati.Claim
  agent : Personal.Party
  patient : Personal.Party

def verb (e : Event) : PresentGrade.Request :=
  {reading := .see, time := e.time, party := e.agent}

def owner (e : Event) : CaseAssignment.Argument :=
  ⟨⟨e.event,e.evidence.bearer,.agent⟩,[⟨⟨e.event,(verb e).party.id,.agent⟩,some .ting⟩]⟩

def target (e : Event) : CaseAssignment.Argument :=
  ⟨⟨e.event,e.patient.id,.object⟩,[⟨⟨e.event,(verb e).party.id,.agent⟩,some .ting⟩]⟩

def fits (a : CaseAssignment.Argument) (k : Nat) (c : B063.Case) :=
  Arguments.ordinary (Cases.canonical a .sg c) && Nominal.acceptsNumber c k .sg

theorem roles (e : Event) :
    (fits (owner e) e.agent.count .nom ↔ e.evidence.bearer = e.agent.id ∧ e.agent.count = 1) ∧
    (fits (target e) e.patient.count .acc ↔ e.patient.count = 1) := by
  simp only [fits,Bool.and_eq_true,Arguments.ordinary_exact,Arguments.Prescribed,
    Cases.reads_iff,Nominal.number_iff]
  simp [Cases.canonical,Arguments.row,Nominal.Numbered,owner,target,verb,
    CaseAssignment.Unexpressed,eq_comm]

theorem finite (e : Event) (h : e.agent.count = 1) (v : String) :
    v ∈ PresentGrade.run (verb e) ↔ Tense.Present e.time ∧ v = "paśyati" := by
  rw [PresentGrade.surface_iff]
  constructor
  · rintro ⟨t,⟨p,n⟩,a,rfl⟩
    obtain ⟨rfl,b⟩ := (Personal.controller_iff ..).mp ((PresentGrade.chosen_iff ..).mp a)
    change Personal.CountFits e.agent.count n at b
    rw [h] at b
    cases n
    · exact ⟨t.1,rfl⟩
    · simp [Personal.CountFits] at b
    · simp [Personal.CountFits] at b
  · rintro ⟨p,rfl⟩
    exact ⟨⟨p,rfl,rfl⟩,⟨.prathama,.eka⟩,(PresentGrade.chosen_iff ..).mpr
      ((Personal.controller_iff ..).mpr ⟨rfl,h⟩),rfl⟩

def Good (e : Event) :=
  e.agent.id ≠ e.patient.id ∧ e.evidence.bearer = e.agent.id ∧ e.agent.count = 1 ∧
    e.patient.count = 1 ∧ Gomati.Holds e.evidence ∧ Tense.Present e.time

def spell (e : Event) (p : String) : Sight.Sentence :=
  (e.evidence.item.expected,p ++ "am","paśyati")

def clause (e : Event) (s : String) : List Sight.Sentence :=
  if e.agent.id != e.patient.id && fits (owner e) e.agent.count .nom &&
      fits (target e) e.patient.count .acc then
    (Gomati.words e.evidence).flatMap fun u =>
      (NamePool.forms s .masc .acc e.patient.count).flatMap fun w =>
        (PresentGrade.run (verb e)).map fun v => (u,w,v)
  else []

theorem accusative (s w : String) :
    w ∈ NamePool.forms s .masc .acc 1 ↔ ∃ p, Nominal.BaseOf s p ∧ w = p ++ "am" := by
  have one : Integration.NumberCase.number? 1 = some .sg := rfl
  have acc (p : String) : Grammar.Paradigm.forms p .masc .acc .sg = [p ++ "am"] := by
    unfold Grammar.Paradigm.forms
    cases (Integration.Retroflex.nasalAfter p == 'R') <;> rfl
  rw [NamePool.forms,Nominal.agreement]
  cases b : Integration.Retroflex.base? s <;>
    simp [Grammar.Paradigm.derive?,one,b,← Nominal.parse_iff,acc]

-- connects: Panini.Whole.GomatiWord | Panini.Whole.PresentGrade | clause_iff | The observed bearer must be the singular agent expressed by the present verb.
theorem clause_iff (e : Event) (s : String) (w : Sight.Sentence) :
    w ∈ clause e s ↔ Good e ∧ ∃ p, Nominal.BaseOf s p ∧ w = spell e p := by
  simp only [clause,List.mem_ite_nil_right,Bool.and_eq_true,bne_iff_ne,(roles e).1,
    (roles e).2,List.mem_flatMap,List.mem_map,Gomati.exact]
  constructor
  · rintro ⟨⟨⟨d,b,k⟩,j⟩,_,⟨r,rfl⟩,o,n,v,t,rfl⟩
    obtain ⟨a,rfl⟩ := (finite e k v).mp t
    rw [j,accusative] at n
    obtain ⟨p,y,rfl⟩ := n
    exact ⟨⟨d,b,k,j,r,a⟩,p,y,rfl⟩
  · rintro ⟨⟨d,b,k,j,r,a⟩,p,y,rfl⟩
    refine ⟨⟨⟨d,b,k⟩,j⟩,_,⟨r,rfl⟩,p ++ "am",?_,_,(finite e k _).mpr ⟨a,rfl⟩,rfl⟩
    rw [j,accusative]
    exact ⟨p,y,rfl⟩

def run (b : Bool) (xs : List Input) (e : Event) :=
  (FordScene.stems b xs).flatMap (clause e)

theorem exact (b : Bool) (xs : List Input) (e : Event) (w : Sight.Sentence) :
    w ∈ run b xs e ↔ Good e ∧ ∃ x ∈ xs, ∃ s p, FordScene.Licenses b x s ∧
      Nominal.BaseOf s p ∧ w = spell e p := by
  simp only [run,List.mem_flatMap,FordScene.selection,clause_iff]
  exact ⟨fun ⟨s,⟨x,h,r⟩,g,p,t,u⟩ => ⟨g,x,h,s,p,r,t,u⟩,
    fun ⟨g,x,h,s,p,r,t,u⟩ => ⟨s,⟨x,h,r⟩,g,p,t,u⟩⟩

theorem progress {b xs e} (g : Good e) {s} (h : s ∈ FordScene.stems b xs) :
    ∃ w, w ∈ clause e s := by
  obtain ⟨p,y⟩ := FordScene.ready h
  exact ⟨_,(clause_iff ..).mpr ⟨g,p,y,rfl⟩⟩

def sample (i : Gomati.Item) : Event :=
  ⟨8,(PresentGrade.sample .see).time,Gomati.sample i,⟨4,1⟩,⟨7,1⟩⟩

open FordScene (river other conventional) in
theorem examples :
    run true [river] (sample .cow) = [("gomatī","avatāram","paśyati")] ∧
    run false [river] (sample .cow) = [] ∧
    run false [river,other] (sample .cow) = [("gomatī","avastāram","paśyati")] ∧
    run true [river] {sample .cow with patient := ⟨4,1⟩} = [] ∧
    run true [river] {sample .cow with agent := ⟨6,1⟩} = [] ∧
    run true [river] {sample .cow with patient := ⟨7,2⟩} = [] ∧
    run false [conventional] (sample .tree) = [("vṛkṣavatī","avatāram","paśyati")] := by
  decide +kernel

end Panini.Whole.FordSight
