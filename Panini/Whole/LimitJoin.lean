import Panini.Whole.ParticleCase
import Panini.Whole.Pass
import Panini.Certified.CompoundClass
import Panini.Certified.PronounScope
import Panini.Certified.RootChanges
import Panini.Certified.Declension

/-!
# Which ablative gets to inflect?

The Kāśikā and Nyāsa on 2.1.11–13 distinguish apa/pari in exclusion
and āṅ with either sort of boundary. The site's first page combines
two rules. Its second supplies the Pāṭaliputra and kumāra contrasts.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.11.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.12.htm
The case competition comes from Particles.choose (1.4.88–90, 2.3.8–10).
The ordinary internal suP disappears at formation. The ending studied
here is either the still external ablative on the separate noun or a
fresh first singular after the whole adverbial compound (1.1.41,
2.4.71, 2.4.82–83). Only the former can feed 7.1.12 as ṅasi.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.41.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.83.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.12.htm

Inputs supply identities, a contextual relation, distinct-token links
to be checked, a lexical base in IAST, and the noun's grammatical number.
Assume ordinary nonpronominal short-a nouns, no aluk, samāsānta or
other change to the final vowel before the ending test. We test the
short a. The particle has a nominal support before elision. We study
one fixed external first-singular site for the adverbial reading,
without deriving external case assignment. Output is the active ending
at the substitution step, before stem adjustment or phonological joining.
No bahis, añc, verbal use, other compound rules or general sentence
rejection. A landmark is included to test a genuine competing pari case.
-/
namespace Panini.Whole.LimitJoin

open Batch Certified
open B063 (Case Count)
open CompoundClass (Result)

inductive Particle where
  | apa | pari | ang
  deriving DecidableEq, Repr

inductive Reading where
  | exclusion | limit (boundary : B017.Boundary) | landmark
  deriving DecidableEq, Repr

structure Input where
  particle : Particle
  reading : Reading
  stem : String
  number : Count
  left : Nat
  right : Nat
  links : B018.Dependencies

def Compatible (x : Input) : Prop :=
  ((x.particle = .apa ∨ x.particle = .pari) ∧ x.reading = .exclusion) ∨
  (x.particle = .ang ∧ ∃ b, x.reading = .limit b)

def Linked (x : Input) : Prop :=
  x.left ≠ x.right ∧ ((x.right,x.left) ∈ x.links ∨ (x.left,x.right) ∈ x.links)

def Short (x : Input) : Prop := ∃ front, x.stem.toList = front ++ ['a']

def Domain (x : Input) : Prop := Compatible x ∧ Linked x ∧ Short x

def word : Particle → B017.Particle
  | .apa => .apa
  | .pari => .pari
  | .ang => .ang

def frame : Reading → B017.Frame
  | .exclusion => .exclusion
  | .limit b => .limit b
  | .landmark => .reference .landmark

def edge (x : Input) : Particles.Edge :=
  ⟨⟨word x.particle,frame x.reading⟩,.base⟩

def governs (x : Input) (c : Case) :=
  Particles.choose.accept (Cases.canonical (edge x) x.number c)

theorem governs_iff (x : Input) (c : Case) :
    governs x c = true ↔ Particles.Named (edge x).use ∧
      c = Particles.prediction (frame x.reading) .base := by
  rw [governs,Particles.choose.agrees]
  change Particles.choose.plan.permits (edge x) x.number c ↔ _
  have ext : Particles.external (edge x).use.meaning = true := by
    cases h : x.reading <;> simp [edge,h,frame,Particles.external]
  rw [Particles.governs,Particles.Active,and_iff_left ext]
  rfl

theorem ablative_iff (x : Input) : governs x .abl = true ↔ Compatible x := by
  rw [governs_iff,Particles.names]
  rcases x with ⟨p,f,s,n,i,j,g⟩
  cases p <;> cases f <;>
    simp [Compatible,edge,word,frame,B017.candidates,B017.referenceParticles,
      Particles.prediction]

def row : Case → Fin 7
  | .nom => 0
  | .acc => 1
  | .instr => 2
  | .dat => 3
  | .abl => 4
  | .gen => 5
  | .loc => 6

def column : Count → B018.Vacana
  | .sg => .eka
  | .du => .dvi
  | .pl => .bahu

def first (x : Input) : B018.Word :=
  ⟨x.left,match x.particle with
    | .apa => "apa"
    | .pari => "pari"
    | .ang => "ā", .sup 0⟩

def second (x : Input) (c : Case) : B018.Word :=
  ⟨x.right,x.stem,.sup (B018.selectSup (row c) (column x.number))⟩

def sense : Reading → CompoundClass.Sense
  | .limit .inclusive => .inclusiveLimit
  | .limit .exclusive => .exclusiveLimit
  | _ => .other

/-- All named uses of the three frames receive the two particle labels.
The very same token pair and the governed slot enter both proposals. -/
def pair (x : Input) (c : Case) : CompoundClass.Analysis :=
  { x := first x, y := second x c, links := x.links, sense := sense x.reading,
    left := if Particles.accepts (edge x).use then [.indeclinable,.karmapravacaniya] else [] }

def joined (x : Input) (c : Case) := Result.joined .avyayibhava (first x) (second x c)
def free (x : Input) (c : Case) := Result.free (first x) (second x c)

def Shape (x : Input) (c : Case) (r : Result) :=
  r = joined x c ∨ r = free x c

def offer (x : Input) (c : Case) (r : Result) :=
  let q : CompoundClass.Query := ⟨pair x c,r⟩
  CompoundClass.run .freeAv CompoundClass.outside q ||
  CompoundClass.run .freeAv CompoundClass.boundary q

private theorem fifth (x : Input) (c : Case) :
    CompoundClass.triplet (pair x c).y 4 ↔ c = .abl := by
  rw [← CompoundClass.row_iff]
  simp only [CompoundClass.hasRow,pair,second,B018.nominalRowSup,beq_iff_eq,
    Option.some.injEq]
  cases c <;> cases x.number <;> decide

private theorem supported (x : Input) (c : Case) :
    CompoundClass.supported (pair x c) ↔ Linked x := by
  simp [CompoundClass.supported,Linked,pair,first,second]

private theorem shape_iff (x : Input) (c : Case) (r : Result) :
    CompoundClass.outcome .freeAv ⟨pair x c,r⟩ ↔ Shape x c r := by
  cases r <;> simp [CompoundClass.outcome,Shape,joined,free,pair,and_comm,
    and_left_comm,and_assoc]

private theorem grounds (x : Input) (c : Case) (n : Particles.Named (edge x).use) :
    (CompoundClass.outsideSpec (pair x c) ∨ CompoundClass.boundarySpec (pair x c)) ↔
      c = .abl := by
  have yes := (Particles.grants _).mpr n
  simp only [CompoundClass.outsideSpec,CompoundClass.boundarySpec,fifth,← and_or_left]
  apply and_iff_left_of_imp
  intro _
  simp only [pair,yes,if_true,first]
  rw [Particles.names] at n
  rcases x with ⟨p,f,s,k,i,j,g⟩
  cases p <;> cases f <;>
    simp [edge,word,frame,B017.candidates,B017.referenceParticles,sense] at n ⊢
  all_goals first | contradiction | (rename_i b; cases b <;> decide)

def permit (x : Input) (c : Case) (r : Result) :=
  governs x c && (x.stem.toList.getLast? == some 'a') && offer x c r

-- connects: Panini.Whole.ParticleCase | Panini.Certified.CompoundClass | permit_iff | Resolve the particle case on the dependency before using its actual triplet for the optional compound and separate supports.
theorem permit_iff (x : Input) (c : Case) (r : Result) :
    permit x c r = true ↔ Domain x ∧ c = .abl ∧ Shape x c r := by
  simp only [permit,Bool.and_eq_true,beq_iff_eq,List.getLast?_eq_some_iff,
    offer,Bool.or_eq_true,CompoundClass.exactOutside.iff_spec,
    CompoundClass.exactBoundary.iff_spec,CompoundClass.spec,supported,shape_iff,
    ← and_or_left,← or_and_right]
  constructor
  · rintro ⟨⟨g,s⟩,l,a,f⟩
    have e := (grounds x c ((governs_iff ..).mp g).1).mp a
    subst c
    exact ⟨⟨(ablative_iff _).mp g,l,s⟩,rfl,f⟩
  · rintro ⟨⟨a,l,s⟩,rfl,f⟩
    have g := (ablative_iff _).mpr a
    exact ⟨⟨g,s⟩,l,(grounds x _ ((governs_iff ..).mp g).1).mpr rfl,f⟩

def forms (x : Input) (c : Case) :=
  [joined x c,free x c].filter (permit x c)

theorem forms_iff (x : Input) (c : Case) (r : Result) :
    r ∈ forms x c ↔ Domain x ∧ c = .abl ∧ Shape x c r := by
  rw [forms,List.mem_filter,permit_iff]
  exact and_iff_right_of_imp fun h => by simpa using (show r = _ ∨ r = _ from h.2.2)

/-! The continuation receives *only* the analysis emitted above. It has
to recover the numeric column from the actual second constituent. -/

def last : Result → B018.Word
  | .joined _ _ b | .free _ b => b

def container : Result → RootChanges.Container
  | .joined .. => .pratipadika
  | .free .. => .external

def layer : Result → PronounScope.Layer
  | .joined .avyayibhava .. => .compound .avyayibhava
  | .joined .tatpurusa .. | .joined .dvigu .. => .compound .tatpurusa
  | .free .. => .other

def count : B018.Vacana → Count
  | .eka => .sg
  | .dvi => .du
  | .bahu => .pl

def internalNumber : Count → RootChanges.Number
  | .sg => .sg
  | .du => .du
  | .pl => .pl

def slotNumber : Count → B161.Count
  | .sg => .sg
  | .du => .du
  | .pl => .pl

def lost (r : Result) (n : Count) :=
  RootChanges.internalLuk ⟨.sup .fifth (internalNumber n),container r,.luk⟩

theorem lost_iff (r : Result) (n : Count) :
    lost r n = true ↔ container r = .pratipadika := by
  rw [lost,RootChanges.exactInternal.iff_spec]
  cases r <;> simp [RootChanges.internalSpec,container]

def outer (r : Result) : RootChanges.Boundary :=
  ⟨if PronounScope.via .byCompound [layer r] then .avyayibhava else .other,
    (last r).stem.toList.getLast? == some 'a',.sup .first .sg,.am⟩

-- connects: Panini.Certified.PronounScope | Panini.Certified.RootChanges | outer_iff | Only the formed avyayībhāva can block outer luk and substitute am at this first-singular site.
theorem outer_iff (r : Result) :
    RootChanges.compoundStep (outer r) = true ↔
      layer r = .compound .avyayibhava ∧
      ∃ front, (last r).stem.toList = front ++ ['a'] := by
  rw [RootChanges.exactCompound.iff_spec]
  simp [RootChanges.compoundSpec,outer,PronounScope.exactAvyayibhava.iff_spec,
    PronounScope.compoundSpec,← List.getLast?_eq_some_iff]

def atTest (r : Result) (n : Count) : Bool :=
  Declension.ShortA.run .triple ⟨(last r).stem.toList,none,.abl,slotNumber n,.replace "āt"⟩

theorem at_iff (r : Result) (n : Count) :
    atTest r n = true ↔
      (∃ front, (last r).stem.toList = front ++ ['a']) ∧ n = .sg := by
  rw [atTest,Declension.orderedObliques.iff_spec]
  cases n <;> simp [Declension.ShortA.triple,Declension.ShortA.short,
    Declension.ShortA.pronoun,slotNumber]

/-- Inside the new stem there is no ṅasi for the oblique test.
On the independent branch only the original affix is available. -/
def emit (r : Result) (n : Count) : List String :=
  if lost r n then
    if RootChanges.compoundStep (outer r) then ["am"] else []
  else [if atTest r n then "āt" else B063.sup .abl n]

def finish (r : Result) : List String :=
  match (last r).ending with
  | .sup i => if B018.caseAt i = 4 then emit r (count (B018.numberAt i.val)) else []
  | _ => []

def freeEnding : Count → String
  | .sg => "āt"
  | .du => "bhyām"
  | .pl => "bhyas"

private theorem recover (x : Input) (r : Result) (h : last r = second x .abl) :
    finish r = emit r x.number := by
  rw [finish,h]
  have rowOK (n : Count) : B018.caseAt (B018.selectSup (row .abl) (column n)) = 4 := by
    cases n <;> rfl
  have colOK (n : Count) :
      count (B018.numberAt (B018.selectSup (row .abl) (column n)).val) = n := by
    cases n <;> rfl
  simp only [second,rowOK,if_true,colOK]

theorem outer_blocks (x : Input) (s : Short x) :
    RootChanges.compoundStep (outer (joined x .abl)) = true ∧
    RootChanges.avyayaBase {outer (joined x .abl) with edit := .luk} = true := by
  have a := (outer_iff (joined x .abl)).mpr ⟨rfl,s⟩
  exact ⟨a,(RootChanges.blocksLuk _ a).2⟩

theorem compound_ending (x : Input) (s : Short x) :
    finish (joined x .abl) = ["am"] := by
  rw [recover x _ rfl,emit,if_pos ((lost_iff ..).mpr rfl),if_pos (outer_blocks x s).1]

-- connects: Panini.Certified.RootChanges | Panini.Certified.Declension | separate_ending | The noninternal ablative feeds the ordered oblique substitution in the singular, retaining its own citation in both nonsingular columns.
theorem separate_ending (x : Input) (s : Short x) :
    finish (free x .abl) = [freeEnding x.number] := by
  have keep : lost (free x .abl) x.number ≠ true := by
    simp [lost_iff,free,container]
  have test : atTest (free x .abl) x.number = true ↔ x.number = .sg :=
    (at_iff ..).trans (and_iff_right s)
  rw [recover x _ rfl,emit,if_neg keep]
  simp only [test]
  cases x.number <;> rfl

abbrev Trace := Case × Result

def run (x : Input) : List (Trace × String) :=
  Cases.allCases.flatMap fun c => (forms x c).flatMap fun r =>
    (finish r).map fun a => ((c,r),a)

def Evidence (x : Input) (t : Trace) (a : String) : Prop :=
  Domain x ∧ t.1 = .abl ∧
    ((t.2 = joined x .abl ∧ a = "am") ∨ (t.2 = free x .abl ∧ a = freeEnding x.number))

theorem reject (x : Input) (h : ¬Domain x) : run x = [] := by
  have e (c : Case) : forms x c = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun r m => h ((forms_iff ..).mp m).1
  simp [run,e]

theorem both (x : Input) (d : Domain x) :
    run x = [((.abl,joined x .abl),"am"),((.abl,free x .abl),freeEnding x.number)] := by
  have other (c : Case) (h : c ≠ .abl) : forms x c = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun r m => h ((forms_iff ..).mp m).2.1
  have branches : forms x .abl = [joined x .abl,free x .abl] := by
    apply List.filter_eq_self.mpr
    intro r m
    exact (permit_iff ..).mpr ⟨d,rfl,by simpa [Shape] using m⟩
  simp [run,Cases.allCases,other,branches,compound_ending x d.2.2,separate_ending x d.2.2]

-- connects: Panini.Certified.CompoundClass | Panini.Certified.Declension | complete | The optional formation controls whether its governed noun still has a live ablative, with full recovery of both supports and the effective ending.
theorem complete (x : Input) (t : Trace) (a : String) :
    (t,a) ∈ run x ↔ Evidence x t a := by
  by_cases d : Domain x
  · rcases t with ⟨c,r⟩
    rw [both x d]
    simp [Evidence,d,and_assoc,and_or_left]
  · simp [reject x d,Evidence,d]

theorem progress (x : Input) : Domain x ↔ ∃ t a, Evidence x t a :=
  ⟨fun d => ⟨(.abl,joined x .abl),"am",d,rfl,.inl ⟨rfl,rfl⟩⟩,
    fun ⟨_,_,h⟩ => h.1⟩

def grammar : Pass Input Trace String := ⟨Domain,Evidence,run,complete,progress⟩

theorem continues (x : Input) (c : Case) (r : Result) :
    r ∈ forms x c ↔ ∃ a, ((c,r),a) ∈ run x := by
  simp only [forms_iff,complete,Evidence]
  constructor
  · rintro ⟨d,rfl,h|h⟩
    · exact ⟨_,d,rfl,.inl ⟨h,rfl⟩⟩
    · exact ⟨_,d,rfl,.inr ⟨h,rfl⟩⟩
  · rintro ⟨_,d,rfl,h⟩
    exact ⟨d,rfl,h.imp And.left And.left⟩

theorem different (x : Input) (d : Domain x) {a b : String}
    (m : ((.abl,joined x .abl),a) ∈ run x)
    (n : ((.abl,free x .abl),b) ∈ run x) : a ≠ b := by
  rw [both x d] at m n
  simp [joined,free] at m n
  rw [m,n]
  cases x.number <;> decide

/-- Seven case proposals, two candidate structures per case, one
nonrecursive ending step per survivor. All link scans are finite.
At most two complete derivations survive. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  by_cases d : Domain x
  · simp [both x d]
  · simp [reject x d]

private def border : Input := ⟨.ang,.limit .exclusive,"pāṭaliputra",.sg,7,9,[(9,7)]⟩
private def country : Input := ⟨.pari,.exclusion,"trigarta",.pl,2,4,[(2,4)]⟩

example : grammar.outputs border = ["am","āt"] := by decide
example : grammar.outputs
    {border with reading := .limit .inclusive, stem := "kumāra", number := .pl} =
    ["am","bhyas"] := by decide
example : grammar.outputs country = ["am","bhyas"] := by decide
example : grammar.outputs {country with particle := .apa} = ["am","bhyas"] := by decide
example : grammar.outputs {border with stem := "kumāra", number := .du} =
    ["am","bhyām"] := by decide

/-- Pari still receives a real designation and an accusative here.
That very difference excludes *both* local alternatives. -/
example : let x := {country with reading := .landmark}
          governs x .acc = true ∧ governs x .abl = false ∧ run x = [] := by decide
example : run {border with links := [(9,2)]} = [] := by decide
example : run {border with right := 7,links := [(7,7)]} = [] := by decide
example : run {border with stem := "giri"} = [] := by decide

end Panini.Whole.LimitJoin
