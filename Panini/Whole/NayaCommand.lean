import Panini.Whole.NayaRestore

/-!
# One imperative occurrence

The active and middle alternatives share the same target. All
substitutions address that token in the loṭ scope, and both
series must satisfy the same ordinary agreement constraints.
-/

namespace Panini.Whole.Naya
open Batch Certified Grammar
open B018 (Pada)

def Eligible (x : Input) :=
  lead ∈ x.bhvadi ∧ x.id ∈ x.links ∧ x.speech.metrical = false ∧ Directive.Addresses x.speech

def admit (x : Input) :=
  ItMarkers.root (catalogue x.bhvadi) && attach x.pre x.id x.links && !x.speech.metrical &&
  Mood.run .direct Mood.directives (Mood.single .lot) (Directive.query x.speech .lot) &&
  (Personal.controller x.speech.actor x.speech.associate == some a) &&
  VerbScopes.scope (scope x.id 78)

theorem accepted (x : Input) : admit x = true ↔ Eligible x := by
  simp only [admit,Bool.and_eq_true,listed,tags,Bool.not_eq_true',Mood.exactDirectiveLot.iff_spec,
    Mood.DirectiveLot,beq_iff_eq,target]
  have k := Directive.personal x.speech
  change Personal.controller x.speech.actor x.speech.associate = some a ↔ _ at k
  simp [k,Eligible,Directive.Addresses,Mood.Verb,Directive.query,and_assoc]

def Scope (x : Input) (p : Pada) :=
  Absolutives.FiniteSpec command ∧
  Agreement.CertifiedChoice x.speech.actor x.speech.associate p (assignment p) ∧
  ∀ k ∈ (if p = .parasmai then [78,87] else [78,80,91]), VerbScopes.Scope (scope x.id k)

theorem in_scope (x : Input) (h : Eligible x) (p : Pada) : Scope x p := by
  refine ⟨(Absolutives.exactFinite.iff_spec _).mp rfl,
    (Agreement.controls ..).mpr ⟨(Directive.personal _).mpr h.2.2.2.2,rfl⟩,fun k m => ?_⟩
  rw [← VerbScopes.exactScope.iff_spec,target]
  cases p <;> simp at m <;> omega

structure Record where
  sense : Bool
  object : Bool
  verb : Bool
  cue : Bool
  deriving DecidableEq, Repr

def record (x : Input) : Record := ⟨special x,internal x,direct x,spoken x⟩

def Records (x : Input) (r : Record) :=
  (r.sense = true ↔ Special x) ∧ (r.object = true ↔ Internal x) ∧
  (r.verb = true ↔ Benefit x ∧ ¬Word x) ∧ (r.cue = true ↔ Word x)

theorem records (x : Input) (r : Record) : Records x r ↔ r = record x := by
  obtain ⟨a,b,c,d⟩ := grounds x
  obtain ⟨s,o,v,w⟩ := r
  rw [Records,← a,← b,← c,← d]
  simp only [← Bool.eq_iff_iff,record,Record.mk.injEq]

structure Trace where
  choice : Pada
  reasons : Record
  before : String
  deriving DecidableEq, Repr

def expected (x : Input) (p : Pada) : Trace := ⟨p,record x,body p⟩
def put (x : Input) (p : Pada) := (expected x p,output x.pre p)

def derive (x : Input) (p : Pada) : List (Trace × String) :=
  (core x.pre p).map fun s =>
    (⟨p,record x,s⟩,speak x.pre x.id x.id s)

def run (x : Input) :=
  if admit x then (series x).flatMap (derive x) else []

theorem single (x : Input) (p : Pada) : derive x p = [put x p] := by
  rw [derive,(stem ..).1,List.map_singleton,(changed ..).mpr (.inl rfl)]
  rfl

theorem enumerate (x : Input) (h : Eligible x) :
    run x = (series x).map (put x) := by
  rw [run,if_pos ((accepted _).mpr h)]
  generalize series x = l
  induction l <;> simp_all [single]

end Panini.Whole.Naya
