import Panini.Whole.IntervalContrast
import Panini.Whole.Causee

/-!
# Intervals with causee readings at both ends

A choice between old agent and new object is available for hṛ and kṛ.
Taking the product of the two individual decisions is legitimate at
distinct event occurrences. It does not make the two alternatives into
two simultaneous endpoints for a single participant in one event.
-/

namespace Panini.Whole.Between
open Batch Designation
open Certified.CaseAssignment (Role)
open B063 (Case Count)

theorem no_duplicate {I J : Type} (d : Designator I) (e : Designator J)
    (x : Scene I J) (s : Bool)
    (h : d.event x.left.facts = e.event x.right.facts)
    (k : d.participant x.left.facts = e.participant x.right.facts)
    (no : x.together = []) : (derive d e s).run x = [] := by
  apply Classical.byContradiction
  intro v
  obtain ⟨_,a,b,_,_,j,_⟩ := (total d e s x).mp v
  have p := j h k
  rw [no] at p
  contradiction

abbrev Causes := Scene Causee.InputData Causee.InputData

def choices := derive Causee.plan Causee.plan

theorem distinct {x : Causes} (h : x.left.facts.token ≠ x.right.facts.token)
    (a b : Role) :
    Pairs Causee.plan Causee.plan x a b ↔
      Causee.Offered x.left.facts a ∧ Causee.Offered x.right.facts b ∧
        (x.axis = .time ∨ x.axis = .distance) := by
  simp [Pairs,Joint,proper,Causee.plan,h]

def Available (x : Causee.InputData) :=
  Causee.applies x ∧ (Causee.special x ∨ Causee.ordinary x)

theorem any {x : Causee.InputData} : (∃ a, Causee.Offered x a) ↔ Available x := by
  constructor
  · rintro ⟨_,p,⟨h,_⟩|⟨_,h,_⟩⟩
    · exact ⟨p,.inl h⟩
    · exact ⟨p,.inr h⟩
  · rintro ⟨p,q⟩
    by_cases k : Causee.special x
    · exact ⟨.object,p,.inl ⟨k,.inl rfl⟩⟩
    · exact ⟨.object,p,.inr ⟨k,q.resolve_left k,rfl⟩⟩

-- connects: Panini.Whole.Interval | Panini.Whole.Causee | valid | Check the distinct event occurrences, both causee classifications and both interval cases on either measure axis.
theorem valid (x : Causes) (s : Bool) (h : x.left.facts.token ≠ x.right.facts.token) :
    (choices s).run x ≠ [] ↔ Well x ∧ Available x.left.facts ∧ Available x.right.facts ∧
      (x.axis = .time ∨ x.axis = .distance) := by
  rw [choices,total,← any,← any]
  simp only [distinct h]
  exact and_congr_right' ⟨fun ⟨a,b,p,q,u⟩ => ⟨⟨a,p⟩,⟨b,q⟩,u⟩,
    fun ⟨⟨a,p⟩,⟨b,q⟩,u⟩ => ⟨a,b,p,q,u⟩⟩

def recover (w : String) : Option Role :=
  if (CaseSets.labels w).contains .instr then some .agent
  else if (CaseSets.labels w).contains .acc then some .object else none

theorem side {i : Input Causee.InputData} {a l v}
    (h : i.marks = []) (p : Causee.Offered i.facts a) (b : Side Causee.plan i a l v) :
    recover v = some a := by
  obtain ⟨⟨_,m⟩,u⟩ := b
  have c := ((row_iff ..).mp u).trans (bare Causee.plan i a h)
  have pos : CaseSets.possible v (Arguments.row a) := by
    rw [← c]
    exact ⟨i.entry,l.2,(Unknown.identify_iff ..).mpr m⟩
  have k : a = .object ∨ a = .agent := p.2.elim And.right (fun t => .inl t.2.2)
  rcases k with rfl|rfl
  · have ne : ¬CaseSets.possible v .instr := CaseSets.separates pos
    simp [recover,CaseSets.labels_iff,ne,show CaseSets.possible v .acc from pos]
  · simp [recover,CaseSets.labels_iff,show CaseSets.possible v .instr from pos]

theorem recorded {x : Causes} {s a b l m r v w z}
    (p : Realized Causee.plan Causee.plan s x a b l m r v w z)
    (h : x.left.marks = []) (k : x.right.marks = []) :
    recover v = some a ∧ read w = some m.1 ∧ recover z = some b := by
  obtain ⟨_,j,f,_,_,g⟩ := (inverse ..).mp p
  exact ⟨side h j.1 f,decode _ _ p,side k j.2.1 g⟩


def Ambivalent (x : Causee.InputData) := Causee.applies x ∧ Causee.special x

def cube : List (Role × Case × Role) :=
  [Role.agent,.object].flatMap fun a => [Case.abl,.loc].flatMap fun c =>
    [Role.agent,.object].map fun b => (a,c,b)

theorem eight : cube.length = 8 ∧ cube.Nodup := by decide

theorem corners (a b : Role) (c : Case) :
    (a,c,b) ∈ cube ↔
      (a = .agent ∨ a = .object) ∧ (c = .loc ∨ c = .abl) ∧
      (b = .agent ∨ b = .object) := by
  cases a <;> cases b <;> cases c <;> decide

def Decode (v w z : String) (a b : Role) (c : Case) :=
  recover v = some a ∧ read w = some c ∧ recover z = some b

def Unmarked (x : Causes) :=
  Well x ∧ x.left.facts.token ≠ x.right.facts.token ∧
  (x.axis = .time ∨ x.axis = .distance) ∧ Ambivalent x.left.facts ∧
  Ambivalent x.right.facts ∧ x.left.marks = [] ∧ x.right.marks = []

theorem offers {x : Causee.InputData} (h : Ambivalent x) (a : Role) :
    Causee.Offered x a ↔ a = .agent ∨ a = .object := by
  simp [Causee.Offered,h.1,h.2,or_comm]

-- connects: Panini.Whole.IntervalWords | Panini.Whole.Causee | exact_cube | Eight observable labels when both endpoints have the two causee readings. The middle label is the case of the interval.
theorem exact_cube {x : Causes} (k : Unmarked x) (s : Bool) (a b : Role) (c : Case) :
    (∃ v w z, (v,w,z) ∈ (choices s).outputs x ∧ Decode v w z a b c) ↔
      (a,c,b) ∈ cube := by
  obtain ⟨h,e,y,u,i,t,q⟩ := k
  rw [corners,← offers u,← offers i]
  constructor
  · rintro ⟨v,w,z,m,d⟩
    obtain ⟨⟨⟨⟨a',b'⟩,j,⟨l,p,p'⟩,⟨⟨c',n⟩,r,r'⟩,⟨o,f,f'⟩⟩,_⟩,m,rfl⟩ :=
      List.mem_map.mp m
    have v' : Realized Causee.plan Causee.plan s x a' b' l (c',n) o v w z :=
      ⟨j,p,p',r,r',f,f',m⟩
    obtain ⟨ha,hc,hb⟩ := recorded v' t q
    obtain rfl := Option.some.inj (ha.symm.trans d.1)
    obtain rfl := Option.some.inj (hb.symm.trans d.2.2)
    obtain rfl := Option.some.inj (hc.symm.trans d.2.1)
    obtain ⟨_,g,_,_,l,_⟩ := (inverse ..).mp v'
    exact ⟨g.1,l,g.2.1⟩
  · rintro ⟨p,r,f⟩
    have j := (distinct e a b).mpr ⟨p,f,y⟩
    obtain ⟨l,o,v,z,all⟩ := both_cases _ _ s x a b h j
    obtain ⟨n,w,m⟩ := (all c).mpr r
    have d := recorded m t q
    obtain ⟨j,p,p',r,r',f,f',g⟩ := m
    exact ⟨v,w,z,List.mem_map.mpr ⟨_,g,rfl⟩,d⟩

end Panini.Whole.Between
