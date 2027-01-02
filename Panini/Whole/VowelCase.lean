import Panini.Whole.Agreement
import Panini.Whole.Arguments
import Panini.Whole.VowelDual

/-!
# From an expressed agent to the junction after neuter e

One event has an agent already expressed by tiṅ. The noun in focus
names that agent or a separate object or locus. Use positive cardinal
counts. The same agent must carry the same identity and count in both
records. In this scene an object or locus is distinct from the agent.
These restrictions describe the input, with no general prohibition
on expressions that refer to the same participant in different roles.

Use the ordinary construction of Arguments, with no other expression
records, lexical exceptions or special case prescriptions. See
Certified.CaseAssignment on 2.3.1, 2.3.2 and 2.3.36, and
Certified.CaseOptions on intrinsic content after expression (2.3.46).
The supplied stem is a regular short-a neuter with the body given as
phones. Retain exactly the inflections ending in e, with the ordinary
close contact of VowelDual. The other inflections are outside this
boundary query. The second word is supplied independently. No verb
is generated and no claim about lexical plausibility is made.
-/

namespace Panini.Whole.VowelCase
open Batch Certified
open B063 (Case Count)
open Grammar.Personal (Party)
open VowelDual (Body text held altered)
open WordContact (Next Phrase)
open ShortGrant (Conditions)

inductive Role where
  | agent | object | locus
  deriving DecidableEq, Repr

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
    | .object | .locus => v.focus.id ≠ v.actor.id

def fits (v : View) :=
  0 < v.actor.count && 0 < v.focus.count &&
    if v.role == .agent then v.focus == v.actor else v.focus.id != v.actor.id

theorem fits_iff (v : View) : fits v = true ↔ Coherent v := by
  rcases v with ⟨_,_,_,r⟩
  cases r <;> simp [fits,Coherent,and_assoc]

def Role.slot : Role → CaseAssignment.Role
  | .agent => .agent
  | .object => .object
  | .locus => .locus

def context (v : View) : CaseAssignment.Argument :=
  ⟨⟨v.event,v.focus.id,v.role.slot⟩,[⟨⟨v.event,v.actor.id,.agent⟩,some .ting⟩]⟩

def input (v : View) (xs : Body) : Construction.Input CaseAssignment.Argument :=
  ⟨context v,text xs ++ "a",.neuter,v.focus.count⟩

/-- A tiṅ expression addresses an occurrence, with the participant
identified by its index. A count mismatch is caught separately. -/
theorem pending_iff (v : View) :
    CaseAssignment.pending (context v) = true ↔
      v.role ≠ .agent ∨ v.focus.id ≠ v.actor.id := by
  rw [CaseAssignment.exactScope.iff_spec]
  rcases v with ⟨_,_,_,r⟩
  cases r <;> simp [CaseAssignment.Unexpressed,context,Role.slot,eq_comm]

def Role.row : Role → Case
  | .agent => .nom
  | .object => .acc
  | .locus => .loc

/-- Test the technical affix even where two distinct affixes will
result in the same local spelling. -/
theorem ordinary_iff (v : View) (g : Coherent v) (m : Count) (d : Case) (u : String) :
    Arguments.ordinary ⟨context v,m,d,u⟩ = true ↔
      d = v.role.row ∧ u = B063.sup v.role.row m := by
  rw [Arguments.ordinary_exact]
  simp only [Arguments.Prescribed,← CaseAssignment.exactScope.iff_spec,pending_iff,
    CaseAssignment.Reads,B063.readSupIff]
  rcases v with ⟨_,a,f,r⟩
  cases r with
  | agent =>
    have h : f = a := g.2.2
    subst f
    simp [context,Role.slot,Role.row,eq_comm]
  | _ => simp [context,Role.slot,Role.row,Arguments.row,eq_comm]

def select (v : View) (xs : Body) :=
  if fits v then Arguments.simple.plan.select (input v xs) else []

theorem selected (v : View) (xs : Body) (d : Case) (m : Count) (q : Nominal.Request) :
    ((d,m),q) ∈ select v xs ↔
      Coherent v ∧ VowelDual.Valid xs ∧ Nominal.Numbered v.focus.count m ∧
        d = v.role.row ∧ q = VowelDual.neuter xs d v.focus.count := by
  rw [select,List.mem_ite_nil_right,fits_iff,Construction.select_exact]
  apply and_congr_right
  intro g
  have base : (∃ b, Nominal.BaseOf (text xs ++ "a") b) ↔ VowelDual.Valid xs := by
    constructor
    · rintro ⟨b,h⟩
      have e := h.1
      rw [String.data_append] at e
      have k : text xs = b := String.ext (List.append_cancel_right e)
      subst b
      exact h
    · exact fun h => ⟨_,h⟩
  change ((∃ b, Nominal.BaseOf (text xs ++ "a") b) ∧ Nominal.Numbered v.focus.count m ∧
    Arguments.Prescribed ⟨context v,m,d,B063.sup d m⟩ ∧
    q = VowelDual.neuter xs d v.focus.count) ↔ _
  rw [base,← Arguments.ordinary_exact,ordinary_iff v g]
  by_cases h : d = v.role.row <;> simp [h]

/-! ## Pass the selected nominal request to the boundary -/

def paths (v : View) (xs : Body) (n : Next) (c : Conditions) :=
  (select v xs).flatMap fun p =>
    (VowelDual.runE xs p.2.cas p.2.count n c).map fun ys => (p.1,ys)

def run (v : View) (xs : Body) (n : Next) (c : Conditions) : List Phrase :=
  (paths v xs n c).map Prod.snd

theorem path (v : View) (xs : Body) (n : Next) (c : Conditions) (d : Case) (m : Count)
    (ys : Phrase) :
    ((d,m),ys) ∈ paths v xs n c ↔
      ((d,m),VowelDual.neuter xs d v.focus.count) ∈ select v xs ∧
      ys ∈ VowelDual.runE xs d v.focus.count n c := by
  simp only [paths,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨⟨⟨e,k⟩,q⟩,a,z,b,eq⟩
    cases eq
    obtain ⟨_,_,_,_,rfl⟩ := (selected ..).mp a
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    exact ⟨(_,VowelDual.neuter xs d v.focus.count),a,_,b,rfl⟩

/-- In the independent reading the agent and object share their
boundary behavior but have separate case labels. The locus has no
dual reading of this citation. -/
def Reading (v : View) (xs : Body) (n : Next) (ys : Phrase) :=
  ((v.role = .agent ∨ v.role = .object) ∧ v.focus.count = 2 ∧
    ys = held xs (.listed .e) n) ∨
  (v.role = .locus ∧ v.focus.count = 1 ∧ ys = altered xs n)

-- connects: Panini.Whole.Arguments | Panini.Whole.VowelDual | paths_iff | The event fixes the row of each counted inflection and determines which of its ordinary vowel contacts survive.
theorem paths_iff (v : View) (xs : Body) (n : Next) (c : Conditions)
    (d : Case) (m : Count) (ys : Phrase) :
    ((d,m),ys) ∈ paths v xs n c ↔
      Coherent v ∧ VowelDual.Valid xs ∧ d = v.role.row ∧
        Nominal.Numbered v.focus.count m ∧ Reading v xs n ys := by
  rw [path,selected,VowelDual.runE_iff]
  have dir : VowelDual.Direct v.role.row ↔ v.role = .agent ∨ v.role = .object :=
    by cases v.role <;> simp [VowelDual.Direct,Role.row]
  have loc : v.role.row = .loc ↔ v.role = .locus := by cases v.role <;> simp [Role.row]
  by_cases hd : d = v.role.row
  · subst d
    simp [dir,loc,Reading,and_assoc,and_left_comm,and_comm]
  · simp [hd]

-- connects: Panini.Certified.CaseAssignment | Panini.Whole.VowelDual | run_iff | An already expressed agent contrasts with the open object and locus before vowel resolution at an identical citation.
theorem run_iff (v : View) (xs : Body) (n : Next) (c : Conditions) (ys : Phrase) :
    ys ∈ run v xs n c ↔ Coherent v ∧ VowelDual.Valid xs ∧
      (((v.role = .agent ∨ v.role = .object) ∧ v.focus.count = 2 ∧
        ys = held xs (.listed .e) n) ∨
       (v.role = .locus ∧ v.focus.count = 1 ∧ ys = altered xs n)) := by
  rw [run,List.mem_map]
  constructor
  · rintro ⟨⟨⟨d,m⟩,z⟩,a,rfl⟩
    obtain ⟨g,b,_,_,r⟩ := (paths_iff ..).mp a
    exact ⟨g,b,r⟩
  · rintro ⟨g,b,r⟩
    have num : ∃ m, Nominal.Numbered v.focus.count m := by
      rcases r with ⟨_,k,_⟩ | ⟨_,k,_⟩
      · exact ⟨.du,k⟩
      · exact ⟨.sg,k⟩
    obtain ⟨m,h⟩ := num
    exact ⟨((v.role.row,m),ys),(paths_iff ..).mpr ⟨g,b,rfl,h,r⟩,rfl⟩

/-! ## The affix actually used

Compare the split computation above with a full nominal derivation.
Take its own annotation to the ordinary vowel relation. In particular
one may not borrow a different derivation of the same written word. -/

private theorem continued (xs : Body) (d : Case) (k : Nat) (n : Next) (c : Conditions)
    (ys : Phrase) :
    ys ∈ VowelDual.runE xs d k n c ↔ ∃ h t,
      Nominal.Licenses (VowelDual.neuter xs d k) h (text xs ++ "e") ∧
      VowelEdge.Allows ⟨VowelDual.annotation xs h.2.1,n,c⟩ t ys := by
  rw [VowelDual.runE,List.mem_flatMap]
  constructor
  · rintro ⟨f,a,b⟩
    obtain ⟨⟨h,w⟩,j,p⟩ := List.mem_filterMap.mp a
    simp only [Option.ite_none_right_eq_some,Option.some.injEq] at p
    obtain ⟨rfl,rfl⟩ := p
    obtain ⟨t,s⟩ := (VowelEdge.pass.realizes ..).mp b
    exact ⟨h,t,(Nominal.sound_complete ..).mp j,s⟩
  · rintro ⟨h,t,l,k'⟩
    refine ⟨VowelDual.annotation xs h.2.1,?_,(VowelEdge.pass.realizes ..).mpr ⟨t,k'⟩⟩
    exact List.mem_filterMap.mpr ⟨(h,text xs ++ "e"),(Nominal.sound_complete ..).mpr l,
      by simp⟩

def Cited (v : View) (xs : Body) (n : Next) (c : Conditions)
    (d : Case) (m : Count) (u : String) (ys : Phrase) :=
  Coherent v ∧ ∃ q h t,
    (((d,m),q,h),text xs ++ "e") ∈ (Arguments.simple.plan.derive false).run (input v xs) ∧
    h.2.1.suffix = u ∧ VowelEdge.Allows ⟨VowelDual.annotation xs h.2.1,n,c⟩ t ys

theorem cited_iff (v : View) (xs : Body) (n : Next) (c : Conditions)
    (d : Case) (m : Count) (u : String) (ys : Phrase) :
    Cited v xs n c d m u ys ↔ ((d,m),ys) ∈ paths v xs n c ∧ u = B063.sup d m := by
  rw [path,continued]
  constructor
  · rintro ⟨g,q,h,t,p,rfl,j⟩
    obtain ⟨_,_,z,_⟩ := Arguments.simple.citation p
    obtain ⟨a,b⟩ := (Construction.history_iff ..).mp p
    have s : ((d,m),q) ∈ select v xs := by
      rw [select,if_pos ((fits_iff ..).mpr g)]
      exact (Construction.select_exact ..).mpr a
    obtain ⟨_,_,_,_,rfl⟩ := (selected ..).mp s
    exact ⟨⟨s,h,t,b,j⟩,z⟩
  · rintro ⟨⟨s,h,t,b,j⟩,rfl⟩
    rw [select,List.mem_ite_nil_right,fits_iff,Construction.select_exact] at s
    have p := (Construction.history_iff Arguments.simple.plan false (input v xs)
      ((d,m),VowelDual.neuter xs d v.focus.count,h) (text xs ++ "e")).mpr ⟨s.2,b⟩
    exact ⟨s.1,_,h,t,p,(Arguments.simple.citation p).2.2.1,j⟩

def Role.cell : Role → Case × Count × String
  | .agent => (.nom,.du,"au")
  | .object => (.acc,.du,"auṭ")
  | .locus => (.loc,.sg,"ṅi")

private theorem numbered {v : View} {xs : Body} {n : Next} {ys : Phrase}
    (r : Reading v xs n ys) (d : Case) (m : Count) (u : String) :
    (d = v.role.row ∧ Nominal.Numbered v.focus.count m ∧ u = B063.sup d m) ↔
      (d,m,u) = v.role.cell := by
  rcases r with ⟨h|h,k,_⟩ | ⟨h,k,_⟩
  all_goals
    rw [h,k]
    cases m <;> simp [Role.row,Role.cell,Nominal.Numbered]
  all_goals rintro rfl; rfl

-- connects: Panini.Whole.Cases | Panini.Whole.VowelEdge | technical | The inflection's actual au, auṭ or ṅi and its own word annotation reach the licensed external contact.
theorem technical (v : View) (xs : Body) (n : Next) (c : Conditions)
    (d : Case) (m : Count) (u : String) (ys : Phrase) :
    Cited v xs n c d m u ys ↔ ys ∈ run v xs n c ∧ (d,m,u) = v.role.cell := by
  rw [cited_iff,paths_iff,run_iff]
  constructor
  · rintro ⟨⟨g,b,a,k,r⟩,s⟩
    exact ⟨⟨g,b,r⟩,(numbered r ..).mp ⟨a,k,s⟩⟩
  · rintro ⟨⟨g,b,r⟩,e⟩
    obtain ⟨a,k,s⟩ := (numbered (v := v) (xs := xs) (n := n) (ys := ys) r ..).mpr e
    exact ⟨⟨g,b,a,k,r⟩,s⟩

/-! ## Three readings of phale and rejected controls -/

open VowelDual (phal atra)
open WordContact (oral)

def subject : View := ⟨9,⟨1,2⟩,⟨1,2⟩,.agent⟩
def patient : View := ⟨9,⟨1,1⟩,⟨2,2⟩,.object⟩
def place : View := ⟨9,⟨1,1⟩,⟨2,1⟩,.locus⟩

theorem readings :
    paths subject phal atra {} =
      [((.nom,.du),[.p .ph,.p .a,.p .l,.p .e,.p .a,.p .t,.p .r,.p .a].map oral)] ∧
    paths patient phal atra {} =
      [((.acc,.du),[.p .ph,.p .a,.p .l,.p .e,.p .a,.p .t,.p .r,.p .a].map oral)] ∧
    paths place phal atra {} =
      [((.loc,.sg),[.p .ph,.p .a,.p .l,.p .e,.p .t,.p .r,.p .a].map oral)] ∧
    run place phal (.iti false) {} =
      [[.p .ph,.p .a,.p .l,.p .a,.p .y,.p .i,.p .t,.p .i].map oral] := by
  decide +kernel

/-- The role test alone cannot detect a wrong head count. Even the
correct identity and nominative citation are insufficient. -/
theorem controls :
    Arguments.ordinary ⟨context {subject with actor := ⟨1,1⟩},.du,.nom,"au"⟩ = true ∧
    run {subject with actor := ⟨1,1⟩} phal atra {} = [] ∧
    run {subject with actor := ⟨3,2⟩} phal atra {} = [] ∧
    run {patient with focus := ⟨1,2⟩} phal atra {} = [] ∧
    run {place with focus := ⟨1,1⟩} phal atra {} = [] ∧
    run {patient with actor := ⟨1,0⟩} phal atra {} = [] ∧
    run {patient with focus := ⟨2,3⟩} phal atra {} = [] ∧
    run {place with focus := ⟨2,2⟩} phal atra {} = [] ∧
    run subject [] atra {} = [] ∧
    Arguments.ordinary ⟨context patient,.du,.acc,"au"⟩ = false ∧
    Arguments.ordinary ⟨context patient,.du,.acc,"auṭ"⟩ = true := by
  decide +kernel

end Panini.Whole.VowelCase
