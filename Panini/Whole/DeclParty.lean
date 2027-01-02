import Panini.Whole.DeclContact
import Panini.Whole.DeclParse
import Panini.Whole.Arguments

/-!
# One overt argument of an event whose agent is already expressed

Use VowelCase's participant convention for all six ordinary kārakas.
For a focused agent, the two records refer to one and the same party,
including its positive cardinal count. For any other focus require a
distinct identity and a positive count. These are restrictions on the
scenes under study. The event's sole prior expression is tiṅ for its
agent. There is no other case prescription or competing expression.

The role and ordinary short-a stem are supplied. See CaseAssignment
on 2.3.1, 2, 13, 18, 28, 36 and CaseOptions on 2.3.46 for the case
and its intrinsic fallback. Apply DeclContact to the selected cell,
including internal retroflexion and the contact with atra or adhunā.
All positive counts of both masculine and neuter stems are in scope.
The six cases obtained exclude the genitive. No verb is generated.
The spelling is at DeclContact's stage, before further optional edits.
-/

namespace Panini.Whole.DeclParty
open Batch Grammar
open B063 (Case Count)
open Paradigm (Gender Cell)
open Personal (Party)
open Certified.CaseAssignment (Role Argument)
open Certified
open FordAdverb (Request Suitable)
open Nominal (BaseOf Numbered)

structure View where
  event : Nat
  actor : Party
  focus : Party
  role : Role
  deriving DecidableEq, Repr

def Coherent (v : View) :=
  0 < v.actor.count ∧ 0 < v.focus.count ∧
    match v.role with
    | .agent => v.focus = v.actor
    | _ => v.focus.id ≠ v.actor.id

def fits (v : View) :=
  0 < v.actor.count && 0 < v.focus.count &&
    if v.role == .agent then v.focus == v.actor else v.focus.id != v.actor.id

theorem fits_iff (v : View) : fits v = true ↔ Coherent v := by
  rcases v with ⟨_,_,_,r⟩
  cases r <;> simp [fits,Coherent,and_assoc]

def context (v : View) : Argument :=
  ⟨⟨v.event,v.focus.id,v.role⟩,[⟨⟨v.event,v.actor.id,.agent⟩,some .ting⟩]⟩

def input (v : View) (stem : String) (g : Gender) : Construction.Input Argument :=
  ⟨context v,stem,g,v.focus.count⟩

def row (r : Role) : Case := if r = .agent then .nom else Arguments.row r

def role? : Case → Option Role
  | .nom => some .agent
  | .acc => some .object
  | .instr => some .instrument
  | .dat => some .recipient
  | .abl => some .source
  | .loc => some .locus
  | .gen => none

theorem role_iff (d : Case) (r : Role) : role? d = some r ↔ d = row r := by
  cases d <;> cases r <;> decide

theorem row_injective {r s : Role} (h : row r = row s) : r = s :=
  Option.some.inj (((role_iff _ r).mpr rfl).symm.trans ((role_iff _ s).mpr h))

theorem pending_iff (v : View) :
    CaseAssignment.pending (context v) = true ↔
      v.role ≠ .agent ∨ v.focus.id ≠ v.actor.id := by
  rw [CaseAssignment.exactScope.iff_spec]
  rcases v with ⟨_,_,_,r⟩
  cases r <;> simp [CaseAssignment.Unexpressed,context,eq_comm]

/-- Retain the technical case citation, including the row when
several cells have the same citation. -/
theorem ordinary_iff (v : View) (h : Coherent v) (n : Count) (d : Case) (u : String) :
    Arguments.ordinary ⟨context v,n,d,u⟩ = true ↔
      d = row v.role ∧ u = B063.sup (row v.role) n := by
  rw [Arguments.ordinary_exact]
  simp only [Arguments.Prescribed,← CaseAssignment.exactScope.iff_spec,pending_iff,
    CaseAssignment.Reads,B063.readSupIff]
  rcases v with ⟨_,a,f,r⟩
  cases r with
  | agent =>
    have k : f = a := h.2.2
    subst f
    simp [context,row,eq_comm]
  | _ => simp [context,row,eq_comm]

theorem permits (v : View) (h : Coherent v) (n : Count) (d : Case) :
    Arguments.simple.plan.permits (context v) n d ↔ d = row v.role := by
  change Arguments.Prescribed ⟨context v,n,d,B063.sup d n⟩ ↔ _
  rw [← Arguments.ordinary_exact,ordinary_iff v h]
  exact ⟨And.left,fun e => ⟨e,by rw [e]⟩⟩

def paths (v : View) (stem : String) (g : Gender) (a : Request) : List (Cell × String) :=
  if fits v then DeclContact.derive Arguments.simple.plan (input v stem g) a else []

def run (v : View) (stem : String) (g : Gender) (a : Request) : List String :=
  (paths v stem g a).map Prod.snd

theorem paths_iff (v : View) (stem : String) (g : Gender) (a : Request)
    (d : Case) (n : Count) (w : String) :
    ((d,n),w) ∈ paths v stem g a ↔ Suitable a ∧ Coherent v ∧ d = row v.role ∧
      Numbered v.focus.count n ∧ ∃ b, BaseOf stem b ∧ w ∈ DeclCode.forms b g d n a.cue := by
  rw [paths,List.mem_ite_nil_right,fits_iff,DeclContact.derive_iff,and_left_comm]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro h
  simp only [input,permits v h,and_left_comm,and_assoc,and_comm]

-- connects: Panini.Whole.Arguments | Panini.Whole.DeclContact | run_iff | One prior expression of the agent selects the focused nominal case before its connected adverb.
theorem run_iff (v : View) (stem : String) (g : Gender) (a : Request) (w : String) :
    w ∈ run v stem g a ↔ Suitable a ∧ Coherent v ∧ ∃ b n,
      BaseOf stem b ∧ Numbered v.focus.count n ∧
      w ∈ DeclCode.forms b g (row v.role) n a.cue := by
  rw [run,List.mem_map]
  constructor
  · rintro ⟨⟨⟨d,n⟩,z⟩,m,rfl⟩
    obtain ⟨ha,hv,rfl,k,b,hb,hw⟩ := (paths_iff ..).mp m
    exact ⟨ha,hv,b,n,hb,k,hw⟩
  · rintro ⟨ha,hv,b,n,hb,k,hw⟩
    exact ⟨((row v.role,n),w),(paths_iff ..).mpr ⟨ha,hv,rfl,k,b,hb,hw⟩,rfl⟩


private theorem rows (v : View) (hv : Coherent v) (n : Count) :
    Arguments.simple.plan.rows (context v) (Roles.nominalCount n) = [row v.role] := by
  have mem (d : Case) :
      d ∈ Arguments.simple.plan.rows (context v) (Roles.nominalCount n) ↔ d = row v.role :=
    (Arguments.simple.plan.exactRows ..).trans (permits v hv n d)
  have nd := Arguments.simple.nodup (context v) (Roles.nominalCount n)
  generalize Arguments.simple.plan.rows (context v) (Roles.nominalCount n) = xs at mem nd ⊢
  cases xs with
  | nil => exact (List.not_mem_nil ((mem _).mpr rfl)).elim
  | cons x xs =>
    have hx := (mem x).mp List.mem_cons_self
    subst x
    have h : xs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro d hd
      obtain rfl := (mem d).mp (List.mem_cons_of_mem _ hd)
      exact (List.nodup_cons.mp nd).1 hd
    rw [h]

/-- Full equality preserves the alternatives in order. Multiple
technical rows sharing one spelling create no repeated output here. -/
theorem outputs (v : View) (stem : String) (g : Gender) (a : Request) (b : String) (n : Count)
    (ha : Suitable a) (hv : Coherent v) (hb : BaseOf stem b) (hn : Numbered v.focus.count n) :
    run v stem g a = DeclCode.forms b g (row v.role) n a.cue := by
  have s : Arguments.simple.plan.select (input v stem g) =
      [((row v.role,n),⟨stem,g,row v.role,v.focus.count⟩)] := by
    rw [Construction.select]
    simp only [input,(Nominal.parse_iff ..).mpr hb,(Nominal.column ..).mpr hn,rows v hv]
    rfl
  rw [run,paths,if_pos ((fits_iff ..).mpr hv),DeclContact.derive,s,List.flatMap_singleton]
  rw [DeclContact.outputs _ a b n hb hn ha]
  simp [Function.comp_def]

theorem progress (v : View) (stem : String) (g : Gender) (a : Request) :
    run v stem g a ≠ [] ↔ Suitable a ∧ Coherent v ∧ ∃ b, BaseOf stem b := by
  constructor
  · intro ne
    obtain ⟨w,m⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨ha,hv,b,_,hb,_⟩ := (run_iff ..).mp m
    exact ⟨ha,hv,b,hb⟩
  · rintro ⟨ha,hv,b,hb⟩
    have k := hv.2.1
    obtain ⟨n,hn⟩ : ∃ n, Numbered v.focus.count n := by
      by_cases one : v.focus.count = 1
      · exact ⟨.sg,one⟩
      by_cases two : v.focus.count = 2
      · exact ⟨.du,two⟩
      exact ⟨.pl,show 3 ≤ v.focus.count by omega⟩
    rw [outputs v stem g a b n ha hv hb hn]
    exact List.ne_nil_of_length_pos (DeclCode.sizes ..).2.1

theorem distinct (v : View) (stem : String) (g : Gender) (a : Request) :
    (run v stem g a).Nodup ∧ (run v stem g a).length ≤ 2 := by
  by_cases e : run v stem g a = []
  · simp [e]
  obtain ⟨w,m⟩ := List.exists_mem_of_ne_nil _ e
  obtain ⟨ha,hv,b,n,hb,hn,_⟩ := (run_iff ..).mp m
  rw [outputs v stem g a b n ha hv hb hn]
  exact ⟨(DeclCode.sizes ..).1,(DeclCode.sizes ..).2.2⟩

-- connects: Panini.Whole.DeclContact | Panini.Whole.DeclParse | read_iff | The parser admits exactly the specified role, number, stem, gender and cue on the licensed construction.
theorem read_iff (v : View) (stem : String) (g : Gender) (a : Request) (w : String) :
    w ∈ run v stem g a ↔ Suitable a ∧ Coherent v ∧ ∃ b n,
      stem = b ++ "a" ∧ Numbered v.focus.count n ∧
      ⟨b,g,row v.role,n,a.cue⟩ ∈ DeclParse.read w := by
  simp only [run_iff,DeclParse.exact]
  constructor
  · rintro ⟨ha,hv,b,n,hb,hn,hw⟩
    have eq : stem = b ++ "a" := String.ext (by rw [String.data_append]; exact hb.1)
    subst stem
    exact ⟨ha,hv,b,n,rfl,hn,hb,hw⟩
  · rintro ⟨ha,hv,b,n,rfl,hn,hb,hw⟩
    exact ⟨ha,hv,b,n,hb,hn,hw⟩


/-- An individual record from the reader also carries the precise
case and number of a generated path, even when the string is shared. -/
theorem recorded (v : View) (a : Request) (w : String) (r : DeclParse.Reading)
    (h : r.cue = a.cue) :
    ((r.cas,r.num),w) ∈ paths v (r.base ++ "a") r.gender a ↔
      Suitable a ∧ Coherent v ∧ role? r.cas = some v.role ∧
      Numbered v.focus.count r.num ∧ r ∈ DeclParse.read w := by
  rw [paths_iff,role_iff,DeclParse.exact,h]
  constructor
  · rintro ⟨ha,hv,d,k,b,hb,m⟩
    have eq := hb.1
    rw [String.data_append] at eq
    have e : r.base = b := String.ext (List.append_cancel_right eq)
    subst b
    exact ⟨ha,hv,d,k,hb,m⟩
  · rintro ⟨ha,hv,d,k,hb,m⟩
    exact ⟨ha,hv,d,k,_,hb,m⟩

open FordAdverb (here now)

private def subject : View := ⟨9,⟨1,1⟩,⟨1,1⟩,.agent⟩
private def other (r : Role) (k : Nat) : View := ⟨9,⟨1,1⟩,⟨2,k⟩,r⟩

theorem examples :
    run subject "rāma" .masc here = ["rāmotra"] ∧
    run (other .object 2) "phala" .neuter here = ["phaleatra"] ∧
    run (other .instrument 1) "rāma" .masc now = ["rāmeṇādhunā"] ∧
    run (other .recipient 1) "rāma" .masc here = ["rāmāyātra"] ∧
    run (other .source 7) "rāma" .masc here = ["rāmebhyotra"] ∧
    run (other .locus 5) "phala" .neuter here = ["phaleṣvatra","phaleṣuatra"] := by
  decide +kernel

theorem shared_dual :
    paths (other .instrument 2) "phala" .neuter here = [((.instr,.du),"phalābhyāmatra")] ∧
    paths (other .recipient 2) "phala" .neuter here = [((.dat,.du),"phalābhyāmatra")] ∧
    paths (other .source 2) "phala" .neuter here = [((.abl,.du),"phalābhyāmatra")] ∧
    Arguments.ordinary ⟨context (other .recipient 2),.du,.instr,"bhyām"⟩ = false := by
  decide +kernel

theorem controls :
    run {subject with focus := ⟨1,2⟩} "rāma" .masc here = [] ∧
    run {subject with role := .source} "rāma" .masc here = [] ∧
    run (other .agent 1) "rāma" .masc here = [] ∧
    run (other .locus 0) "phala" .neuter now = [] ∧
    run {other .object 1 with actor := ⟨1,0⟩} "phala" .neuter here = [] ∧
    run (other .recipient 3) "phala" .neuter {now with connected := false} = [] ∧
    run (other .instrument 2) "phal" .neuter here = [] := by decide +kernel

end Panini.Whole.DeclParty
