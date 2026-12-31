import Panini.Certified.Absolutives
import Panini.Certified.Coordination
import Panini.Certified.PronounScope
import Panini.Derivation.NamulObjects
import Panini.Whole.Pass

/-!
# From a list of possible accompanying verbs to connected ṇamul compounds

The five sources are exactly 3.4.41–45. 3.4.46 also reaches further back,
but does not itself supply a suffix. The search retains *all* sources, even
when they give identical marked words, and all matching occurrences. Each
occurrence must supply the entire lexical and semantic key. The obligatory
structure is established only for an analysed nonfinite upapada pair with
a semantic link, including in the naming construction. The auxiliary
`licenses_iff` separates suffix selection from that structural restriction.

The caller supplies the two member tokens in the frame, the lexical
address of its second member's root, the first member's underlying role,
any reading of the whole as a binding name, comparison links (standard,
modified token), and the possible external accompanying occurrences in
this construction. In particular the role in a comparison is construed
within the comparison. The lexical address, not the display label on the
second token, identifies the root. Agent and event indices are common
to the two descriptions of the action. Preverbs are retained separately.
There is no analysis of finite endings, grading, compound phonology,
independent ktvā grants, or competing sources from other groups.

Readings and sample lexical pairings follow Kāśikā 3.4.41–46 and the
scope documented in Certified.Absolutives. For the indeclinable and
the exclusive am prescription see Kāśikā 1.1.39 and 2.2.19–21.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
-/

namespace Panini.Whole.SameRoot
open Certified
open Absolutives (Verb Sense Occurrence Role Naming Piece Root)
open Coordination (Governor Plan)

inductive Grant where
  | locus | bindingName | paired | upright | comparison
  deriving DecidableEq

def Grant.number : Grant → Nat
  | .locus => 41
  | .bindingName => 42
  | .paired => 43
  | .upright => 44
  | .comparison => 45

theorem range (r : Grant) : 41 ≤ r.number ∧ r.number ≤ 45 := by
  cases r <;> decide

def grants : List Grant := [.locus,.bindingName,.paired,.upright,.comparison]

structure Input where
  frame : Governor
  verb : Verb
  agent : Nat
  event : Nat
  role : Role
  mains : List Occurrence
  meaning : Sense := .action
  name : Option Naming := none
  standards : List (Nat × Nat) := []

def first (x : Input) := x.frame.context.words.x

def edge (g : Governor) := (g.context.words.x.id,g.context.words.y.id)

def Linked (g : Governor) :=
  (edge g).1 ≠ (edge g).2 ∧
    (edge g ∈ g.context.words.dependencies ∨ (edge g).swap ∈ g.context.words.dependencies) ∧
    (edge g).1 ∉ g.context.finite ∧ (edge g).2 ∉ g.context.finite ∧ edge g ∈ g.upapadaOf

theorem linked_iff (g : Governor) : Coordination.upa g = true ↔ Linked g := by
  simp only [Coordination.upa_iff,Coordination.Upapada,Coordination.Compatible,
    Linked,edge,Prod.swap,and_assoc]

/-- Independent grounds for the four root-restricted grants and the
open comparison grant. The first and second grants can overlap. -/
def Ground (x : Input) : Grant → Prop
  | .locus => x.verb.key = .bandh ∧ x.role = .locus
  | .bindingName => x.verb.key = .bandh ∧ x.name = some .knot
  | .paired =>
    (((first x).key = "jīva" ∧ x.verb.key = .nash) ∨
     ((first x).key = "puruṣa" ∧ x.verb.key = .vah)) ∧ x.role = .agent
  | .upright => x.role = .agent ∧ (first x).key = "ūrdhva" ∧
      (x.verb.key = .shush ∨ x.verb.key = .purIntrans)
  | .comparison => edge x.frame ∈ x.standards ∧ (x.role = .object ∨ x.role = .agent)

def Agrees (x : Input) (m : Occurrence) :=
  m.verb.key = x.verb.key ∧ m.verb.index = x.verb.index ∧
    m.agent = x.agent ∧ m.event = x.event

def spelling (x : Input) : List Piece :=
  (x.verb.pre.map Piece.pre ++ [.dhatu x.verb.key x.verb.index]) ++ [.krt .namul]

/-- Only an actual token link can supply the standard for 45. A second
occurrence of the very same lemma cannot license the queried one. -/
def proposal (x : Input) (m : Occurrence) : Absolutives.Binding :=
  { p := ⟨⟨x.verb,x.meaning,Absolutives.attach x.verb .namul⟩,x.agent,x.event,some m⟩
    word := (first x).key
    role := x.role
    name := x.name
    standards := if x.standards.contains (edge x.frame) then [(first x).key] else [] }

def test : Grant → Absolutives.Binding → Bool
  | .locus => Absolutives.bindAt
  | .bindingName => Absolutives.named
  | .paired => Absolutives.twoAgents
  | .upright => Absolutives.upright
  | .comparison => Absolutives.comparison

def licenses (x : Input) (m : Occurrence) (r : Grant) :=
  let p := proposal x m
  test r p && Absolutives.correspondence ⟨p.p,3,4,r.number⟩

theorem echo_iff (x : Input) (m : Occurrence) :
    Absolutives.Echo (proposal x m).p ↔ Agrees x m := by
  simp [Absolutives.Echo,proposal,Agrees]

theorem takes_iff (x : Input) (m : Occurrence) :
    Absolutives.Takes (proposal x m).p.c .namul ↔ x.meaning = .action := by
  simp [Absolutives.Takes,proposal,Absolutives.attach,List.append_assoc]

theorem standard_iff (x : Input) (m : Occurrence) :
    (proposal x m).word ∈ (proposal x m).standards ↔ edge x.frame ∈ x.standards := by
  by_cases h : edge x.frame ∈ x.standards <;> simp [proposal,h]

theorem local_iff (x : Input) (m : Occurrence) (r : Grant) :
    test r (proposal x m) = true ↔ Ground x r ∧ Absolutives.InGroup (proposal x m) := by
  cases r <;>
    simp only [test,Absolutives.exactBind.iff_spec,Absolutives.exactNamed.iff_spec,
      Absolutives.exactTwoAgents.iff_spec,Absolutives.exactUpright.iff_spec,
      Absolutives.exactComparison.iff_spec,Absolutives.BindSpec,Absolutives.NamedSpec,
      Absolutives.TwoAgentsSpec,Absolutives.UprightSpec,Absolutives.ComparisonSpec,
      standard_iff,Ground,and_assoc] <;> rfl

theorem licenses_iff (x : Input) (m : Occurrence) (r : Grant) :
    licenses x m r = true ↔ Ground x r ∧ x.meaning = .action ∧ Agrees x m := by
  have lo : 34 ≤ r.number := Nat.le_trans (by decide : 34 ≤ 41) (range r).1
  simp only [licenses,Bool.and_eq_true,local_iff,Absolutives.exactCorrespondence.iff_spec,
    Absolutives.CorrespondenceSpec,Absolutives.InGroup,echo_iff,takes_iff,lo,(range r).2,
    true_and]
  exact ⟨fun ⟨⟨h,_⟩,k⟩ => ⟨h,k⟩,fun ⟨h,a,b⟩ => ⟨⟨h,b,a⟩,a,b⟩⟩

structure Build where
  grant : Grant
  frame : Governor
  marked : List Piece

def row (x : Input) (m : Occurrence) : List (Occurrence × Build) :=
  (grants.filter (licenses x m)).map fun r =>
    (m,⟨r,x.frame,(proposal x m).p.c.word⟩)

def proposals (x : Input) :=
  if Coordination.upa x.frame then x.mains.flatMap (row x) else []

def Admitted (x : Input) :=
  Linked x.frame ∧ x.meaning = .action ∧ (∃ r, Ground x r) ∧ ∃ m ∈ x.mains, Agrees x m

def Attested (x : Input) (m : Occurrence) (b : Build) :=
  Linked x.frame ∧ m ∈ x.mains ∧ Ground x b.grant ∧ x.meaning = .action ∧
    Agrees x m ∧ b.frame = x.frame ∧ b.marked = spelling x

theorem row_iff (x : Input) (m k : Occurrence) (b : Build) :
    (k,b) ∈ row x m ↔
      m = k ∧ Ground x b.grant ∧ x.meaning = .action ∧ Agrees x m ∧
        b.frame = x.frame ∧ b.marked = spelling x := by
  have full (r : Grant) : r ∈ grants := by cases r <;> simp [grants]
  have w : (proposal x m).p.c.word = spelling x := by
    simp [proposal,spelling,Absolutives.attach,List.append_assoc]
  rcases b with ⟨r,f,z⟩
  simp only [row,List.mem_map,List.mem_filter,licenses_iff,full,true_and,Prod.mk.injEq,
    Build.mk.injEq,w]
  exact ⟨fun ⟨_,⟨g,a,e⟩,i,rfl,j,l⟩ => ⟨i,g,a,e,j.symm,l.symm⟩,
    fun ⟨i,g,a,e,j,l⟩ => ⟨r,⟨g,a,e⟩,i,rfl,j.symm,l.symm⟩⟩

theorem proposals_iff (x : Input) (m : Occurrence) (b : Build) :
    (m,b) ∈ proposals x ↔ Attested x m b := by
  by_cases h : Linked x.frame
  · simp [proposals,linked_iff,h,List.mem_flatMap,row_iff,Attested]
    exact ⟨fun ⟨_,t,rfl,k⟩ => ⟨t,k⟩,fun ⟨t,k⟩ => ⟨m,t,rfl,k⟩⟩
  · simp [proposals,linked_iff,h,Attested]

def choose : Pass Input Occurrence Build where
  accepts := Admitted
  allows := Attested
  run := proposals
  checked := proposals_iff
  progress := by
    intro x
    constructor
    · rintro ⟨l,a,⟨r,g⟩,m,t,e⟩
      exact ⟨m,⟨r,x.frame,spelling x⟩,l,t,g,a,e,rfl,rfl⟩
    · rintro ⟨m,b,l,t,g,a,e,_⟩
      exact ⟨l,a,⟨b.grant,g⟩,m,t,e⟩

/-!
## From the marked ending to the compound

Use the affix analysis of Derivation.NamulObjects, which omits a
pronunciation vowel in the citation. The same residue goes to the
designation by final sound and to the test for an exclusively am
prescription. The route number is inherited from the first pass.
-/

def tailOk (b : Build) := b.marked.getLast? == some (.krt .namul)

def residue := Derivation.NamulObjects.residue

def sounds : List Sound := residue.filterMap fun
  | 'a' => some .a
  | 'm' => some .m
  | _ => none

def indeclinable := PronounScope.via .byFinal [.primary (.other sounds)]

theorem markers :
    residue = ['a','m'] ∧ sounds = [.a,.m] ∧ indeclinable = true := by
  refine ⟨Derivation.NamulObjects.affix.2.2,rfl,?_⟩
  exact (PronounScope.exactKrtFinal.iff_spec _).mpr
    ⟨[],.other [.a,.m],rfl,.m,by simp,rfl⟩

def handoff (b : Build) : Coordination.Gerund :=
  let affix : Coordination.Suffix := ⟨"ṇamul",residue⟩
  ⟨b.frame,if indeclinable then [b.frame.context.words.y.id] else [],
    .thirdFourth b.grant.number,[affix],affix⟩

def compound (g : Governor) : Plan :=
  .join .tatpurusa [(edge g).1,(edge g).2]

theorem decision_iff (b : Build) (p : Plan) :
    Coordination.upapadaDecision ⟨handoff b,p⟩ = true ↔
      Linked b.frame ∧ p = compound b.frame := by
  have indecl : (handoff b).frame.context.words.y.id ∈ (handoff b).indeclinables := by
    simp [handoff,markers.2.2]
  have earlier : ¬ Coordination.Series (handoff b).source := by
    have hi := (range b.grant).2
    simp [Coordination.Series,handoff]
    omega
  rw [Coordination.before_series _ indecl earlier,← linked_iff,Coordination.upa_iff]
  simp [Coordination.restrictionSpec,Coordination.Bound,handoff,markers.1,markers.2.2,
    compound,Coordination.Pair.ids,edge]

def Ready (b : Build) :=
  Linked b.frame ∧ ∃ stem, b.marked = stem ++ [.krt .namul]

def finish (b : Build) : List (List Char × Plan) :=
  if tailOk b then
    let ps := [compound b.frame,Plan.separate b.frame.context.words.ids]
    (ps.filter fun p => Coordination.upapadaDecision ⟨handoff b,p⟩).map
      fun p => (residue,p)
  else []

theorem finish_iff (b : Build) (cs : List Char) (p : Plan) :
    (cs,p) ∈ finish b ↔ Ready b ∧ cs = ['a','m'] ∧ p = compound b.frame := by
  have t : tailOk b = true ↔ ∃ stem, b.marked = stem ++ [.krt .namul] := by
    simp [tailOk,List.getLast?_eq_some_iff]
  rw [Ready,← t]
  by_cases e : tailOk b = true <;>
    simp [finish,e,List.mem_map,decision_iff,markers.1,eq_comm (a := cs)]
  exact ⟨fun ⟨⟨_,l,h⟩,z⟩ => ⟨l,z,h⟩,fun ⟨l,z,h⟩ => ⟨⟨.inl h,l,h⟩,z⟩⟩

def assemble : Pass Build (List Char) Plan where
  accepts := Ready
  allows b cs p := Ready b ∧ cs = ['a','m'] ∧ p = compound b.frame
  run := finish
  checked := finish_iff
  progress b := by simp

theorem feeds : choose.Feeds assemble := by
  intro x m b h
  change Attested x m b at h
  rcases h with ⟨l,_,_,_,_,f,w⟩
  exact ⟨f.symm ▸ l,_,w⟩

def grammar := choose.chain assemble feeds

/-- No eligible earlier branch is stranded, including cases where
other sources lead to the same compound. -/
theorem continued (x : Input) (m : Occurrence) (b : Build)
    (h : (m,b) ∈ proposals x) :
    ∃ cs p, ((m,b,cs),p) ∈ grammar.run x :=
  choose.continues assemble feeds h

theorem run_iff (x : Input) (m : Occurrence) (b : Build) (cs : List Char) (p : Plan) :
    ((m,b,cs),p) ∈ grammar.run x ↔
      Attested x m b ∧ cs = ['a','m'] ∧ p = compound b.frame := by
  rw [grammar,Pass.checked]
  exact ⟨fun ⟨a,_,d⟩ => ⟨a,d⟩,fun ⟨a,d⟩ => ⟨a,feeds _ _ _ a,d⟩⟩

theorem productive (x : Input) : grammar.run x ≠ [] ↔ Admitted x :=
  (grammar.productive x).symm

/-- Public result. The numeric source is deliberately unrestricted on
the reading side, so an out-of-group source is a meaningful query. -/
structure Answer where
  number : Nat
  main : Occurrence
  marked : List Piece
  ending : List Char
  plan : Plan
  deriving DecidableEq

def answers (x : Input) : List Answer :=
  (grammar.run x).map fun ((m,b,cs),p) => ⟨b.grant.number,m,b.marked,cs,p⟩

def Licensed (x : Input) (a : Answer) :=
  Linked x.frame ∧ x.meaning = .action ∧ a.main ∈ x.mains ∧ Agrees x a.main ∧
  (∃ r : Grant, a.number = r.number ∧ Ground x r) ∧ a.marked = spelling x ∧
  a.ending = ['a','m'] ∧ a.plan = compound x.frame

-- connects: Panini.Certified.Absolutives | Panini.Certified.Coordination | answers_iff | Join all five grants to the actual corresponding occurrence and carry the sole am prescription into the mandatory compound.
theorem answers_iff (x : Input) (a : Answer) :
    a ∈ answers x ↔ Licensed x a := by
  rw [answers,List.mem_map]
  constructor
  · rintro ⟨⟨⟨m,b,cs⟩,p⟩,h,rfl⟩
    obtain ⟨⟨l,t,g,s,e,f,w⟩,c,d⟩ := (run_iff ..).mp h
    exact ⟨l,s,t,e,⟨b.grant,rfl,g⟩,w,c,d.trans (congrArg compound f)⟩
  · rcases a with ⟨n,m,w,cs,p⟩
    rintro ⟨l,s,t,e,⟨r,k,g⟩,u,c,d⟩
    exact ⟨((m,⟨r,x.frame,w⟩,cs),p),(run_iff ..).mpr ⟨⟨l,t,g,s,e,rfl,u⟩,c,d⟩,
      congrArg (fun i => Answer.mk i m w cs p) k.symm⟩

theorem outside {x : Input} {a : Answer} (h : a.number < 41 ∨ 45 < a.number) :
    a ∉ answers x := by
  intro d
  obtain ⟨r,q,_⟩ := ((answers_iff ..).mp d).2.2.2.2.1
  have := range r
  omega

/-- Existence separates into a semantic source and one whole matching
occurrence. A collection of partial key matches does not suffice. -/
theorem has_answer (x : Input) : answers x ≠ [] ↔
    Linked x.frame ∧ x.meaning = .action ∧ (∃ r, Ground x r) ∧ ∃ m ∈ x.mains, Agrees x m := by
  simpa [answers,Admitted] using productive x

/-!
## Termination and multiplicity

Only fixed passes, filters and finite list traversals occur. There are
five source probes per main, followed by two structural probes per
surviving row. At most two grants can coincide. Repeated input entries
still count separately, so the bound does not require a duplicate check.
-/

theorem row_bound (x : Input) (m : Occurrence) : (row x m).length ≤ 2 := by
  have bind (k : x.verb.key = .bandh) :
      licenses x m .paired = false ∧ licenses x m .upright = false := by
    simp [← Bool.not_eq_true,licenses_iff,Ground,k]
  by_cases l : licenses x m .locus = true
  · obtain ⟨k,j⟩ := ((licenses_iff ..).mp l).1
    have c : licenses x m .comparison = false := by
      simp [← Bool.not_eq_true,licenses_iff,Ground,j]
    cases t : licenses x m .bindingName <;>
      simp [row,grants,l,t,(bind k).1,(bind k).2,c]
  by_cases n : licenses x m .bindingName = true
  · have k := ((licenses_iff ..).mp n).1.1
    cases c : licenses x m .comparison <;>
      simp [row,grants,l,n,(bind k).1,(bind k).2,c]
  by_cases a : licenses x m .paired = true
  · have u : licenses x m .upright = false := by
      rcases ((licenses_iff ..).mp a).1.1 with ⟨_,k⟩ | ⟨_,k⟩ <;>
        simp [← Bool.not_eq_true,licenses_iff,Ground,k]
    cases c : licenses x m .comparison <;> simp [row,grants,l,n,a,u,c]
  cases u : licenses x m .upright <;> cases c : licenses x m .comparison <;>
    simp [row,grants,l,n,a,u,c]

theorem finish_bound (b : Build) : (finish b).length ≤ 1 := by
  have free :
      Coordination.upapadaDecision ⟨handoff b,.separate b.frame.context.words.ids⟩ = false := by
    simp [← Bool.not_eq_true,decision_iff,compound]
  cases h : tailOk b <;>
    cases j : Coordination.upapadaDecision ⟨handoff b,compound b.frame⟩ <;>
    simp [finish,h,j,free]

private theorem cap {α β : Type} (f : α → List β) (n : Nat)
    (h : ∀ a, (f a).length ≤ n) (xs : List α) :
    (xs.flatMap f).length ≤ n * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,
      Nat.add_comm (n * xs.length)]
    exact Nat.add_le_add (h a) ih

theorem bound (x : Input) : (answers x).length ≤ 2 * x.mains.length := by
  have firstBound : (proposals x).length ≤ 2 * x.mains.length := by
    unfold proposals
    split
    · exact cap (row x) 2 (row_bound x) x.mains
    · simp
  have secondBound : (grammar.run x).length ≤ 1 * (proposals x).length := by
    dsimp only [grammar,Pass.chain,choose,assemble]
    apply cap
    rintro ⟨m,b⟩
    rw [List.length_map]
    exact finish_bound b
  rw [answers,List.length_map]
  omega

/-! ## Worked readings and rejecting controls -/

private def scene (r : Root) (label word : String) (role : Role) : Input :=
  { frame := ⟨⟨⟨⟨1,word,none⟩,⟨2,label,none⟩,[(2,1)]⟩,[]⟩,[(1,2)]⟩
    verb := ⟨r,7,[]⟩
    agent := 10
    event := 20
    role
    mains := [⟨⟨r,7,[]⟩,10,20⟩] }

private def wheel := scene .bandh "bandh" "cakra" .locus
private def knot := {scene .bandh "bandh" "krauñca" .other with name := some .knot}
private def living := scene .nash "naś" "jīva" .agent
private def man := scene .vah "vah" "puruṣa" .agent
private def tree := scene .shush "śuṣ" "ūrdhva" .agent
private def jar := scene .purIntrans "pūr" "ūrdhva" .agent
private def ghee : Input :=
  {scene .other "dhā" "ghṛta" .object with
    standards := [(1,2)]
    verb := ⟨.other,7,["ni"]⟩
    mains := [⟨⟨.other,7,["ni"]⟩,10,20⟩]}

private def routes (x : Input) := (answers x).map Answer.number

theorem examples :
    routes wheel = [41] ∧ routes knot = [42] ∧
    routes living = [43] ∧ routes man = [43] ∧
    routes tree = [44] ∧ routes jar = [44] ∧
    answers ghee = [⟨45,⟨⟨.other,7,["ni"]⟩,10,20⟩,
      [.pre "ni",.dhatu .other 7,.krt .namul],['a','m'],.join .tatpurusa [1,2]⟩] := by
  decide

/-- Synthetic overlap, without assuming an attested double reading. -/
theorem attained :
    routes {wheel with name := some .knot} = [41,42] ∧
    routes {living with standards := [(1,2)]} = [43,45] := by decide

private def fragments : List Occurrence :=
  [⟨⟨.bandh,8,[]⟩,10,20⟩,⟨⟨.vah,7,[]⟩,10,20⟩,
   ⟨⟨.bandh,7,[]⟩,11,20⟩,⟨⟨.bandh,7,[]⟩,10,21⟩]

theorem controls :
    answers {wheel with mains := []} = [] ∧
    answers {wheel with mains := fragments} = [] ∧
    routes {wheel with mains := fragments ++ wheel.mains} = [41] ∧
    answers {wheel with meaning := .object} = [] ∧
    answers {knot with name := some .other} = [] ∧
    answers {living with verb := man.verb, mains := man.mains} = [] ∧
    answers {jar with role := .object} = [] ∧
    answers {ghee with standards := [(1,9),(3,2)]} = [] ∧
    answers {wheel with frame := {wheel.frame with upapadaOf := [(2,1)]}} = [] ∧
    answers {wheel with frame := {wheel.frame with
      context := {wheel.frame.context with finite := [2]}}} = [] := by
  decide

end Panini.Whole.SameRoot
