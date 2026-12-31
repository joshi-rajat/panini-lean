import Panini.Whole.Arguments

/-!
# Addition versus replacement in the object construction

An independent goal action whose verb is omitted can trigger a mandatory
dative. Testing the exception only on the current proposal would let a
losing accusative through. Inspect the whole row of possibilities first.
For the modeled object of bodily motion a permitted dative instead leaves
the accusative intact. An offering in the marked register can add an
instrumental. The last is a case decision only. All surface spelling uses
the ordinary short-a table, with no claim about Vedic phonology.
-/

namespace Panini.Whole.Cases.Test
open Batch Certified.CaseAssignment
open B063 (Count Case)
variable {I : Type}

/-- A replacement displaces the entire default set at this input and
number whenever any well-formed case can realize the replacement. -/
def overrides (p q : Test I) : Test I where
  accept x := if allCases.any (fun c => p.accept (canonical x.input x.number c)) then
      p.accept x else q.accept x
  allows x := ((∃ c, p.allows (canonical x.input x.number c)) ∧ p.allows x) ∨
    ((∀ c, ¬p.allows (canonical x.input x.number c)) ∧ q.allows x)
  agrees x := by
    split
    · rename_i h
      obtain ⟨c,_,hc⟩ := List.any_eq_true.mp h
      have one := (p.agrees _).mp hc
      rw [p.agrees]
      exact ⟨fun a => .inl ⟨⟨c,one⟩,a⟩,fun h => h.elim And.right (fun k => (k.1 c one).elim)⟩
    · rename_i h
      rw [List.any_eq_true] at h
      have none (c : Case) : ¬p.allows (canonical x.input x.number c) :=
        fun e => h ⟨c,all _,(p.agrees _).mpr e⟩
      rw [q.agrees]
      refine ⟨fun a => .inr ⟨none,a⟩,?_⟩
      rintro (⟨⟨c,hc⟩,_⟩ | ⟨_,a⟩)
      · exact (none c hc).elim
      · exact a

end Panini.Whole.Cases.Test

namespace Panini.Whole.Objects
open Batch Grammar Certified.CaseAssignment Cases Construction
open B063 (Count Case)

def ordinary : Test Clause where
  accept q := q.input.arg.target.predicate == q.input.verb.event &&
    assign [.object] .acc ⟨q.input.arg,q.number,q.row,q.affix⟩
  allows q := ObjectIn q.input ∧ Reads q .acc
  agrees q := by
    simp [exactObject.iff_spec, objectSpec, ObjectIn, Reads, and_assoc, and_left_comm, and_comm]

def alternatives := (ordinary.either (localRule exactMotion)).either (localRule exactOffering)

def plan := (localRule exactEllipsis).overrides alternatives

def Omitted (v : Clause) :=
  v.verb.wording = .omitted ∧ ∃ main, (main,v.verb.event) ∈ v.purposes ∧ main ≠ v.verb.event

def Destination (v : Clause) :=
  v.verb.root = .motion ∧ v.verb.mode = .bodily ∧ v.arg.target.nominal ∉ v.traversed

def Offering (v : Clause) := v.verb.root = .hu ∧ v.register = .chandas

def Allowed (v : Clause) (c : Case) :=
  ObjectIn v ∧ ((Omitted v ∧ c = .dat) ∨
    (¬Omitted v ∧ (c = .acc ∨ (Destination v ∧ c = .dat) ∨ (Offering v ∧ c = .instr))))

theorem exception (v : Clause) (n : Count) (c : Case) :
    ellipsisSpec (canonical v n c) ↔ ObjectIn v ∧ Omitted v ∧ c = .dat := by
  simp only [ellipsisSpec,reads_iff,Omitted]
  simp [canonical,and_assoc]

theorem options (v : Clause) (n : Count) (c : Case) :
    alternatives.allows (canonical v n c) ↔ ObjectIn v ∧
      (c = .acc ∨ (Destination v ∧ c = .dat) ∨ (Offering v ∧ c = .instr)) := by
  simp only [alternatives,Test.either,localRule,ordinary,motionSpec,offeringSpec,reads_iff]
  change ((ObjectIn v ∧ c = .acc ∨
      ObjectIn v ∧ v.verb.root = .motion ∧ v.verb.mode = .bodily ∧
        (∀ road ∈ v.traversed, road ≠ v.arg.target.nominal) ∧ (c = .acc ∨ c = .dat)) ∨
      ObjectIn v ∧ v.verb.root = .hu ∧ v.register = .chandas ∧ (c = .instr ∨ c = .acc)) ↔ _
  have roads : (∀ road ∈ v.traversed, road ≠ v.arg.target.nominal) ↔
      v.arg.target.nominal ∉ v.traversed :=
    ⟨fun h m => h _ m rfl,fun h _ m e => h (e ▸ m)⟩
  rw [roads]
  unfold Destination Offering
  constructor
  · rintro ((⟨o,h⟩ | ⟨o,r,m,t,h|h⟩) | ⟨o,r,g,h|h⟩)
    · exact ⟨o,.inl h⟩
    · exact ⟨o,.inl h⟩
    · exact ⟨o,.inr (.inl ⟨⟨r,m,t⟩,h⟩)⟩
    · exact ⟨o,.inr (.inr ⟨⟨r,g⟩,h⟩)⟩
    · exact ⟨o,.inl h⟩
  · rintro ⟨o,h|⟨⟨r,m,t⟩,h⟩|⟨⟨r,g⟩,h⟩⟩
    · exact .inl (.inl ⟨o,h⟩)
    · exact .inl (.inr ⟨o,r,m,t,.inr h⟩)
    · exact .inr ⟨o,r,g,.inl h⟩

-- coverage: 2.3.2 | permission | Under the object and event constraints retain the default accusative except in the mandatory dative environment.
-- coverage: 2.3.3 | permission | The offering reading adds the instrumental without duplicating the default accusative.
-- coverage: 2.3.12 | permission | An optional dative depends on the actual path list, even if that list contains other roads.
-- coverage: 2.3.14 | permission | A distinct purpose edge and an omitted verb force a dative in this fragment, displacing all the other case choices.
theorem permission (v : Clause) (n : Count) (c : Case) :
    plan.allows (canonical v n c) ↔ Allowed v c := by
  simp only [plan,Test.overrides, localRule,exception,options,Allowed]
  constructor
  · rintro (⟨_,o,e,h⟩ | ⟨none,o,h⟩)
    · exact ⟨o,.inl ⟨e,h⟩⟩
    · exact ⟨o,.inr ⟨fun e => none .dat ⟨o,e,rfl⟩,h⟩⟩
  · rintro ⟨o,⟨e,h⟩|⟨ne,h⟩⟩
    · exact .inl ⟨⟨.dat,o,e,rfl⟩,o,e,h⟩
    · exact .inr ⟨fun _ p => ne p.2.1,o,h⟩

-- connects: Panini.Certified.CaseAssignment | Panini.Whole.Nominal | complete | The same event, matching role, omitted verb and traversed path conditions survive all the way through final spelling and inverse lookup.
theorem complete (s : Bool) (i : Input Clause) (c : Case) (n : Count) (w : String) :
    (∃ x h, (((c,n),x,h),w) ∈ (plan.plan.derive s).run i) ↔
      Nominal.Numbered i.count n ∧ Allowed i.context c ∧
        (c,n) ∈ Paradigm.analyze i.stem i.gender w := by
  rw [Test.full,permission]

end Panini.Whole.Objects
