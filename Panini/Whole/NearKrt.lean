import Panini.Certified.Absolutives
import Panini.Certified.ClassMarkers
import Panini.Certified.Coordination
import Panini.Whole.BhujSuffix

/-!
# From a dependent and two events to the ṇamul structures of 3.4.47–51

Kāśikā on [3.4.47–51](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/)
supplies the cases, lexical distinctions, constructions and sample analyses.
Here upa-daṃś is biting, samāsatti is proximity and pramāṇa is length.
For the resumption of anteriority with a common agent, see
[Bālamanoramā 3368](https://sa.wikisource.org/wiki/सिद्धान्तकौमुदी_(बालमनोरमा_उत्तर-४)).
The locative in the prescription and the actual case of its referent
are distinct per [3.1.92](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/).
The two constructions follow [2.2.19–21](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/).

The request supplies an analysed root with immediate preverb last, a
nominal token before compounding, directed semantic dependencies from
dependents to verbal tokens, finite-token flags, event phases and readings.
The verbal citation is a display key for the same occurrence. Root tests
use the lexical address. A morphological instrumental need not be an
instrument of the earlier act. In 47 the radish may itself be bitten.

The output stops at marked attachment, the audible suffix and structural
choice. Independent ktvā via vā asarūpa, other ṇamul prescriptions,
case assignment, stem alternation, sandhi and realization of the main verb
are outside this slice. Each successful source licenses the same ṇamul.
We record every supporting source and emit each structure once.
-/

namespace Panini.Whole.NearKrt

open Batch Certified Absolutives

structure Event where
  agent : Nat
  phase : Nat
  patient : Option Nat := none

structure Request where
  root : Verb
  citation : String
  site : Nat
  nominal : ClassMarkers.Word
  links : List (Nat × Nat)
  finite : List Nat := []
  first : Event
  main : Event
  sense : Construal := .ordinary
  measure : Option Dimension := none

inductive Reason where
  | bite | harm | upa | contact | length
  deriving DecidableEq

def number : Reason → Nat
  | .bite => 47
  | .harm => 48
  | .upa => 49
  | .contact => 50
  | .length => 51

/-! ## Conditions stated on the request alone -/

def CaseOK (x : Request) : Reason → Prop
  | .bite | .harm => x.nominal.actual = .third
  | _ => x.nominal.actual = .third ∨ x.nominal.actual = .seventh

def Reading (x : Request) : Reason → Prop
  | .bite => x.root.key = .damsh ∧ ∃ ws, x.root.pre = ws ++ ["upa"]
  | .harm => x.sense = .injureLiving ∧
      ∃ p, x.first.patient = some p ∧ x.main.patient = some p
  | .upa => (∃ ws, x.root.pre = ws ++ ["upa"]) ∧
      (x.root.key = .pid ∨ x.root.key = .rudh ∨ x.root.key = .karsati)
  | .contact => x.sense = .closeContact
  | .length => x.measure = some .length

def Ground (x : Request) (r : Reason) :=
  x.first.agent = x.main.agent ∧ x.first.phase < x.main.phase ∧
  CaseOK x r ∧ Reading x r

def Linked (x : Request) :=
  x.nominal.token ≠ x.site ∧ (x.nominal.token,x.site) ∈ x.links ∧
  x.nominal.token ∉ x.finite ∧ x.site ∉ x.finite

def SourceOK (x : Request) (r : Reason) := Linked x ∧ Ground x r

def StructureOK (x : Request) (p : Coordination.Plan) :=
  p = .join .tatpurusa [x.nominal.token,x.site] ∨
  p = .separate [x.nominal.token,x.site]

structure Result where
  marked : List Piece
  audible : List Char
  plan : Coordination.Plan
  deriving DecidableEq

def Realizes (x : Request) (y : Result) :=
  (∃ r, SourceOK x r) ∧ StructureOK x y.plan ∧
  y.marked = (x.root.pre.map Piece.pre ++ [.dhatu x.root.key x.root.index]) ++ [.krt .namul] ∧
  y.audible = ['a','m']

/-! ## Generate the attachment once for the proposed occurrence -/

def grammatical : ClassMarkers.Case → B063.Case
  | .first => .nom
  | .second => .acc
  | .third => .instr
  | .fourth => .dat
  | .fifth => .abl
  | .sixth => .gen
  | .seventh => .loc

def vibhakti : B063.Case → B023.Vibhakti
  | .nom => .nom
  | .acc => .acc
  | .instr => .ins
  | .dat => .dat
  | .abl => .abl
  | .gen => .gen
  | .loc => .loc

theorem third (c : ClassMarkers.Case) : grammatical c = .instr ↔ c = .third := by
  cases c <;> simp [grammatical]

theorem seventh (c : ClassMarkers.Case) : grammatical c = .loc ↔ c = .seventh := by
  cases c <;> simp [grammatical]

def trial (x : Request) : Earlier :=
  { c := {verb := x.root, word := Absolutives.attach x.root .namul}
    agent := x.first.agent, mainAgent := x.main.agent
    time := x.first.phase, mainTime := x.main.phase
    gramCase := some (grammatical x.nominal.actual), lemma := x.nominal.lemma
    object := x.first.patient, mainObject := x.main.patient
    construal := x.sense, measured := x.measure }

def offer (x : Request) : Reason → Bool
  | .bite => bite (trial x)
  | .harm => injury (trial x)
  | .upa => upaThree (trial x)
  | .contact => Absolutives.close (trial x)
  | .length => lengthMeasure (trial x)

theorem offer_iff (x : Request) (r : Reason) : offer x r = true ↔ Ground x r := by
  cases r <;>
    simp [offer, exactBite.iff_spec, exactInjury.iff_spec, exactUpa.iff_spec,
      exactClose.iff_spec, exactLength.iff_spec, BiteSpec, InjurySpec, UpaSpec,
      CloseSpec, LengthSpec, TwoCases, Gerund, Anterior, Takes, Governed, trial,
      Absolutives.attach, Ground, Reading, CaseOK, third, seventh, List.append_assoc,
      and_assoc, and_left_comm, and_comm]

/-! ## Construct the grammatical dependency and the compound query -/

def mentionedCases : Reason → List ClassMarkers.Case
  | .bite | .harm => [.third]
  | _ => [.third,.seventh]

def environment (x : Request) (r : Reason) : ClassMarkers.Environment :=
  { rule := ⟨3,4,number r⟩, verb := x.site, links := x.links
    mentions := [⟨.seventh, if (mentionedCases r).contains x.nominal.actual
                             then [x.nominal] else []⟩]
    result := ("upapada",x.nominal) }

theorem heading (r : Reason) : Obligation.AfterHeading ⟨3,4,number r⟩ := by
  rw [← Obligation.inScope_iff]
  cases r <;> decide

theorem designation_iff (x : Request) (r : Reason) :
    ClassMarkers.designate (environment x r) = true ↔
      (x.nominal.token,x.site) ∈ x.links ∧ CaseOK x r := by
  rw [ClassMarkers.exactUpapada.iff_spec]
  have h : x.nominal.actual ∈ mentionedCases r ↔ CaseOK x r := by
    cases r <;> simp [mentionedCases, CaseOK]
  simp [ClassMarkers.Designate, environment, heading, h]

def governor (x : Request) (r : Reason) : Coordination.Governor :=
  let noun : Coordination.Word :=
    ⟨x.nominal.token,x.nominal.lemma,some (vibhakti (grammatical x.nominal.actual))⟩
  let head : Coordination.Word := ⟨x.site,x.citation,none⟩
  ⟨⟨⟨noun,head,x.links⟩,x.finite⟩,
    if ClassMarkers.designate (environment x r) then [(noun.id,head.id)] else []⟩

theorem governor_iff (x : Request) (r : Reason) :
    Coordination.Upapada (governor x r) ↔ Linked x ∧ CaseOK x r := by
  have h : ((x.nominal.token,x.site) ∈ (governor x r).upapadaOf) ↔
      (x.nominal.token,x.site) ∈ x.links ∧ CaseOK x r := by
    rw [← designation_iff]
    cases e : ClassMarkers.designate (environment x r) <;> simp [governor,e]
  change Coordination.Compatible (governor x r).context ∧
    (x.nominal.token,x.site) ∈ (governor x r).upapadaOf ↔ _
  rw [h]
  constructor
  · rintro ⟨⟨ne,_,a,b⟩,link,c⟩
    exact ⟨⟨ne,link,a,b⟩,c⟩
  · rintro ⟨⟨ne,link,a,b⟩,c⟩
    exact ⟨⟨ne,.inl link,a,b⟩,link,c⟩

/-- Use the sounds remaining after marker deletion. The indeclinable flag
comes from the designation by the end of this same suffix. -/
def ending : Coordination.Suffix := ⟨"ṇamul",(Bhuj.suffixText .namul).toList⟩

theorem ending_eq : ending.audible = ['a','m'] := by
  have h := (Bhuj.affix .namul).2.2.2.2.2.1
  change (Bhuj.suffixText .namul).toList = _
  rw [h]
  rfl

def proposal (x : Request) (r : Reason) : Coordination.Gerund :=
  ⟨governor x r, if Bhuj.avyaya .namul then [x.site] else [],
    .thirdFourth (number r),[ending],ending⟩

theorem in_series (x : Request) (r : Reason) :
    Coordination.Series (proposal x r).source := by
  rw [← Coordination.series_iff]
  change Coordination.inSeries (.thirdFourth (number r)) = true
  cases r <;> decide

theorem plan_iff (x : Request) (r : Reason) (p : Coordination.Plan) :
    Coordination.upapadaDecision ⟨proposal x r,p⟩ = true ↔
      (Linked x ∧ CaseOK x r) ∧ StructureOK x p := by
  have avy : (proposal x r).frame.context.words.y.id ∈ (proposal x r).indeclinables := by
    change x.site ∈ (if Bhuj.avyaya .namul then [x.site] else [])
    rw [if_pos (Bhuj.stable .namul).2.2.1]
    exact .head _
  rw [Coordination.both_in_series _ avy (in_series x r) (.inl ending_eq)]
  have chosen : (proposal x r).selected ∈ (proposal x r).joint := .head _
  rw [Coordination.Bound, and_iff_left (And.intro avy chosen)]
  change Coordination.Upapada (governor x r) ∧
    Coordination.Choice .tatpurusa [x.nominal.token,x.site] p ↔ _
  rw [governor_iff, Coordination.Choice, StructureOK, or_comm]

/-! ## Exhaust all grounds for both structures without duplicating outputs

All recursion is structural over finite lists. The search tests two plans,
with five possible sources per plan, even with repeated dependency edges.
-/

def reasons : List Reason := [.bite,.harm,.upa,.contact,.length]

theorem all_reasons (r : Reason) : r ∈ reasons := by cases r <;> decide

def sources (x : Request) (p : Coordination.Plan) : List Reason :=
  reasons.filter fun r =>
    offer x r && Coordination.upapadaDecision ⟨proposal x r,p⟩

theorem sources_iff (x : Request) (p : Coordination.Plan) (r : Reason) :
    r ∈ sources x p ↔ SourceOK x r ∧ StructureOK x p := by
  rw [sources, List.mem_filter, and_iff_right (all_reasons r), Bool.and_eq_true,
    offer_iff, plan_iff]
  exact ⟨fun ⟨g,⟨l,_⟩,a⟩ => ⟨⟨l,g⟩,a⟩,
    fun ⟨⟨l,g⟩,a⟩ => ⟨g,⟨l,g.2.2.1⟩,a⟩⟩

/-- These exclusions are relative to a single analysed root and a single
construal. Distinct analyses can still admit distinct sets of sources. -/
theorem incompatibilities (x : Request) (p : Coordination.Plan) :
    (¬ (.bite ∈ sources x p ∧ .upa ∈ sources x p)) ∧
    (¬ (.harm ∈ sources x p ∧ .contact ∈ sources x p)) := by
  simp only [sources_iff, SourceOK, Ground, Reading]
  constructor
  · rintro ⟨⟨⟨_,_,_,_,e,_⟩,_⟩,⟨⟨_,_,_,_,_,k⟩,_⟩⟩
    simp [e] at k
  · rintro ⟨⟨⟨_,_,_,_,e,_⟩,_⟩,⟨⟨_,_,_,_,k⟩,_⟩⟩
    simp [e] at k

private theorem max_three (f : Reason → Bool)
    (h : (¬ (.bite ∈ reasons.filter f ∧ .upa ∈ reasons.filter f)) ∧
         (¬ (.harm ∈ reasons.filter f ∧ .contact ∈ reasons.filter f))) :
    (reasons.filter f).length ≤ 3 := by
  simp only [List.mem_filter, all_reasons, true_and] at h
  cases a : f .bite <;> cases b : f .harm <;> cases c : f .upa <;>
    cases d : f .contact <;> cases e : f .length <;>
      simp [reasons,a,b,c,d,e] at h ⊢

theorem sources_bound (x : Request) (p : Coordination.Plan) :
    (sources x p).Nodup ∧ (sources x p).length ≤ 3 := by
  have h : reasons.Nodup := by decide
  exact ⟨h.filter _,max_three _ (incompatibilities x p)⟩

def enabled (x : Request) (p : Coordination.Plan) := (sources x p).any (fun _ => true)

theorem enabled_iff (x : Request) (p : Coordination.Plan) :
    enabled x p = true ↔ (∃ r, SourceOK x r) ∧ StructureOK x p := by
  simp [enabled,List.any_eq_true,sources_iff,exists_and_right]

def assemble (x : Request) (p : Coordination.Plan) : Result :=
  ⟨(trial x).c.word, ending.audible, p⟩

def run (x : Request) : List Result :=
  ((Coordination.offers .tatpurusa [x.nominal.token,x.site] .optional).filter
    (enabled x)).map (assemble x)

-- connects: Panini.Certified.Absolutives | Panini.Certified.Coordination | run_iff | Derive ṇamul with a designated upapada and retain exactly the licensed two structural alternatives.
theorem run_iff (x : Request) (y : Result) : y ∈ run x ↔ Realizes x y := by
  rw [run,List.mem_map]
  constructor
  · rintro ⟨p,h,rfl⟩
    obtain ⟨a,s⟩ := (enabled_iff x p).mp (List.mem_filter.mp h).2
    refine ⟨a,s,?_,ending_eq⟩
    simp [assemble, trial, Absolutives.attach, List.append_assoc]
  · rintro ⟨a,s,m,t⟩
    refine ⟨y.plan,List.mem_filter.mpr ⟨?_,(enabled_iff x y.plan).mpr ⟨a,s⟩⟩,?_⟩
    · simpa [Coordination.offers,StructureOK] using s
    · cases y
      simp [assemble,trial,Absolutives.attach,ending_eq,List.append_assoc] at m t ⊢
      exact ⟨m.symm,t.symm⟩

theorem alternatives (x : Request) :
    ((∃ r, SourceOK x r) ∧
      run x = [assemble x (.join .tatpurusa [x.nominal.token,x.site]),
               assemble x (.separate [x.nominal.token,x.site])]) ∨
    ((¬ ∃ r, SourceOK x r) ∧ run x = []) := by
  by_cases h : ∃ r, SourceOK x r
  · left
    refine ⟨h,?_⟩
    simp [run,Coordination.offers,enabled_iff,StructureOK,h]
  · right
    refine ⟨h,?_⟩
    simp [run,Coordination.offers,enabled_iff,h]

theorem no_duplicates (x : Request) : (run x).Nodup ∧ (run x).length ≤ 2 := by
  rcases alternatives x with ⟨_,e⟩ | ⟨_,e⟩ <;> simp [e,assemble]

/-! ## Concrete cases from the Kāśikā and controls -/

private def radish : Request :=
  {root := {key := .damsh,pre := ["upa"]},citation := "daṃś",site := 9
   nominal := ⟨4,"mūlaka",.third⟩,links := [(4,9)]
   first := ⟨2,1,some 5⟩,main := ⟨2,2,some 6⟩}

example : run radish =
    [⟨[.pre "upa",.dhatu .damsh 0,.krt .namul],['a','m'],.join .tatpurusa [4,9]⟩,
     ⟨[.pre "upa",.dhatu .damsh 0,.krt .namul],['a','m'],.separate [4,9]⟩] := by decide

private def herd : Request :=
  {radish with root := {key := .han,pre := ["upa"]},citation := "han"
               nominal := ⟨4,"daṇḍa",.third⟩,sense := .injureLiving
               main := ⟨2,2,some 5⟩}

example : sources herd (.separate [4,9]) = [.harm] ∧
    run {herd with main := ⟨2,2,some 8⟩} = [] ∧
    run {herd with first := ⟨2,1,none⟩,main := ⟨2,2,none⟩} = [] := by decide

private def hand : Request :=
  {radish with root := {key := .karsati,pre := ["upa"]},citation := "kṛṣ"
               nominal := ⟨4,"pāṇi",.seventh⟩}

example : sources hand (.join .tatpurusa [4,9]) = [.upa] ∧
    run {hand with root := {key := .krshati,pre := ["upa"]}} = [] ∧
    run {hand with root := {key := .karsati,pre := ["upa","ud"]}} = [] := by decide

private def hair : Request :=
  {radish with root := {key := .grah},citation := "grah"
               nominal := ⟨4,"keśa",.third⟩,sense := .closeContact}

private def fingers : Request :=
  {hand with root := {key := .karsati,pre := ["ud"]}
             nominal := ⟨4,"dvyaṅgula",.seventh⟩,measure := some .length}

example : sources hair (.separate [4,9]) = [.contact] ∧
    sources fingers (.join .tatpurusa [4,9]) = [.length] ∧
    run {fingers with measure := some .time} = [] ∧
    run {hair with nominal := ⟨4,"keśa",.second⟩} = [] := by decide

/-- Synthetic overlap. Repeated semantic links and two valid grounds
still yield one result per plan. -/
private def overlap : Request :=
  {hand with links := [(4,9),(4,9)],sense := .closeContact}

example : sources overlap (.separate [4,9]) = [.upa,.contact] ∧
    sources overlap (.join .tatpurusa [4,9]) = [.upa,.contact] ∧
    (run overlap).length = 2 ∧ sources overlap (.exclude .tatpurusa [4,9]) = [] ∧
    sources overlap (.join .tatpurusa [9,4]) = [] := by decide

/-- The source bound is attained on a synthetic analysis with an
independent length reading. -/
example : sources {overlap with measure := some .length} (.separate [4,9]) =
    [.upa,.contact,.length] := by decide

example : run {radish with main := ⟨3,2,some 6⟩} = [] ∧
    run {radish with main := ⟨2,1,some 6⟩} = [] ∧
    run {radish with links := [(9,4)]} = [] ∧
    run {radish with finite := [9]} = [] ∧
    run {radish with site := 4,links := [(4,4)]} = [] := by decide

end Panini.Whole.NearKrt
