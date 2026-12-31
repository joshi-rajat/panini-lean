import Panini.Whole.CliticGoverned
import Panini.Whole.CliticGrid

/-!
# Can a destination pronoun distinguish accusative from dative?

Assume the same context when comparing these two cells. The
sentence position, anaphora status and links to either side must
therefore be fixed. The two upstream full-word contours need not
agree. The role is selected by the object solver.
-/

namespace Panini.Whole.Clitic
open Batch Certified SentenceAccent
open B183 (Contour)
open Personal (Cell)
open CaseAssignment (Clause ObjectIn)

abbrev Motion := Demand Clause

def object (d : Motion) (n : B063.Count) : Cell := ⟨d.who,.acc,n⟩
def goal (d : Motion) (n : B063.Count) : Cell := ⟨d.who,.dat,n⟩

theorem object_case (d : Motion) (n : B063.Count) :
    admits Objects.plan d (object d n) ↔
    Nominal.Numbered d.count n ∧ ObjectIn d.facts ∧ ¬Objects.Omitted d.facts := by
  simp [admits,object,Objects.permission,Objects.Allowed]

theorem goal_case (d : Motion) (n : B063.Count) :
    admits Objects.plan d (goal d n) ↔
    Nominal.Numbered d.count n ∧ ObjectIn d.facts ∧
      (Objects.Omitted d.facts ∨ Objects.Destination d.facts) := by
  by_cases a : Objects.Omitted d.facts <;>
    simp [admits,goal,Objects.permission,Objects.Allowed,a]

theorem contrast (d : Motion) (n : B063.Count) :
    canonical (object d n) ≠ canonical (goal d n) ∧
    ((substitute (object d n)).1 = (substitute (goal d n)).1 ↔ n ≠ .sg) := by
  rw [Ne,full_equal,short_equal]
  cases n <;> simp [object,goal,Personal.standard,Personal.group,label]

theorem mixed (d : Motion) (n : B063.Count) :
    Collide d.context (object d n) (goal d n) ↔ Open d.context ∧ n ≠ .sg := by
  obtain ⟨h,k⟩ := contrast d n
  rw [Ne,full_equal] at h
  rw [short_equal] at k
  have one : Eligible (object d n) := .inr (.inr rfl)
  have two : Eligible (goal d n) := .inr (.inl rfl)
  simp [Collide,h,one,two,k]

def Secondary (d : Motion) (n : B063.Count) :=
  Nominal.Numbered d.count n ∧ ObjectIn d.facts ∧ ¬Objects.Omitted d.facts ∧
    Objects.Destination d.facts ∧
    Compatible (object d n) (d.pitches (object d n)) ∧
    Compatible (goal d n) (d.pitches (goal d n))

-- connects: Panini.Whole.Object | Panini.Whole.CliticReading | destination | Characterize the shared spelling of the two cases for an object of bodily motion, including the intervening ellipsis rule.
theorem destination (d : Motion) (n : B063.Count) :
    (∃ w, Reaches Objects.plan d (object d n) w ∧ Reaches Objects.plan d (goal d n) w) ↔
    Secondary d n ∧ Open d.context ∧ n ≠ .sg := by
  simp only [realization,object_case,goal_case,Secondary]
  constructor
  · rintro ⟨w,⟨⟨k,j,m⟩,p,a⟩,⟨⟨_,_,h⟩,u,b⟩⟩
    exact ⟨⟨k,j,m,h.resolve_left m,p,u⟩,(mixed ..).mp ((shared ..).mp ⟨w,a,b⟩)⟩
  · rintro ⟨⟨k,j,m,h,p,u⟩,g⟩
    obtain ⟨w,a,b⟩ := (shared ..).mpr ((mixed ..).mpr g)
    exact ⟨w,⟨⟨k,j,m⟩,p,a⟩,⟨k,j,.inr h⟩,u,b⟩


def Emits (d : Motion) (x : Cell) (o : Form) :=
  ∃ z b, (((x,z),b),o) ∈ governed Objects.plan d

theorem emits (d : Motion) (x : Cell) (o : Form) :
    Emits d x o ↔ admits Objects.plan d x ∧ Compatible x (d.pitches x) ∧
      ∃ b, Active d.context x b ∧ o = candidate x (d.pitches x) b := by
  constructor
  · rintro ⟨z,b,k⟩
    obtain ⟨j,⟨_,t⟩,_,a,e⟩ := (governed_iff ..).mp k
    exact ⟨j,t,b,(active ..).mp ((reading ..).mp a),e⟩
  · rintro ⟨j,t,b,a,rfl⟩
    exact ⟨Personal.history .ordinary x,b,(governed_iff ..).mpr
      ⟨j,⟨⟨j.1,rfl,j.2.1⟩,t⟩,(Personal.replay ..).mpr rfl,
       (reading ..).mpr ((active ..).mpr a),rfl⟩⟩

theorem common_output (d : Motion) (n : B063.Count) (o : Form) :
    (Emits d (object d n) o ∧ Emits d (goal d n) o) ↔
    Secondary d n ∧ Open d.context ∧ n ≠ .sg ∧ o = substitute (object d n) := by
  rw [emits,emits,object_case,goal_case]
  obtain ⟨h,k⟩ := contrast d n
  constructor
  · rintro ⟨⟨⟨u,j,m⟩,p,b,a,rfl⟩,⟨_,_,f⟩,t,z,_,e⟩
    have g := congrArg Prod.fst e
    cases b <;> cases z
    · exact False.elim (h g)
    · exact False.elim (separate _ _ g.symm)
    · exact False.elim (separate _ _ g)
    · change Open _ ∧ _ at a
      exact ⟨⟨u,j,m,f.resolve_left m,p,t⟩,a.1,k.mp g,rfl⟩
  · rintro ⟨⟨u,j,m,f,p,t⟩,a,l,rfl⟩
    refine ⟨⟨⟨u,j,m⟩,p,true,?_,rfl⟩,⟨u,j,.inr f⟩,t,true,?_,?_⟩
    · exact show Open _ ∧ Eligible _ from ⟨a,.inr (.inr rfl)⟩
    · exact show Open _ ∧ Eligible _ from ⟨a,.inr (.inl rfl)⟩
    · exact Prod.ext (k.mpr l) rfl

theorem identical (d : Motion) (n : B063.Count) (s : Secondary d n) :
    (∀ o, Emits d (object d n) o ↔ Emits d (goal d n) o) ↔
    mode d.context = .mandatory ∧ n ≠ .sg := by
  obtain ⟨u,j,m,f,p,t⟩ := s
  have a := (object_case d n).mpr ⟨u,j,m⟩
  have g := (goal_case d n).mpr ⟨u,j,.inr f⟩
  have x : Eligible (object d n) := .inr (.inr rfl)
  have y : Eligible (goal d n) := .inr (.inl rfl)
  constructor
  · intro e
    have short : ¬Active d.context (object d n) false := by
      intro z
      have r := (emits d (object d n) _).mpr ⟨a,p,false,z,rfl⟩
      have v := ((common_output ..).mp ⟨r,(e _).mp r⟩).2.2.2
      exact separate _ _ (congrArg Prod.fst v).symm
    change ¬(¬(Open d.context ∧ Eligible (object d n)) ∨ Optional d.context) at short
    have k : Open d.context := Classical.byContradiction fun b => short (.inl fun h => b h.1)
    have r := (emits d (object d n) _).mpr ⟨a,p,true,show Open _ ∧ _ from ⟨k,x⟩,rfl⟩
    exact ⟨(settings _).2.1.mpr ⟨k,fun q => short (.inr q)⟩,
      ((common_output ..).mp ⟨r,(e _).mp r⟩).2.2.1⟩
  · rintro ⟨b,l⟩ o
    have h : substitute (object d n) = substitute (goal d n) :=
      Prod.ext ((contrast d n).2.mpr l) rfl
    obtain ⟨k,q⟩ := (settings _).2.1.mp b
    rw [emits,emits]
    simp [a,g,p,t,Bool.exists_bool,Active,k,q,x,y,candidate,h]

end Panini.Whole.Clitic
