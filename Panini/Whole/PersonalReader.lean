import Panini.Whole.PersonalWords

/-!
# Inverting a personal pronoun at pause

The first matching cell has a simple description. Nondual forms
identify the case. For the dual there are three case groups, or
four when the Vedic form of the nominative is used.
-/

namespace Panini.Whole.Personal
open Batch Certified
open B063 (Case Count)
open B169 (Person Register Letters)
open Declension.Personal (Op Change Region replacement)

def cells : List Cell :=
  [Person.hearer,.speaker].flatMap fun p =>
    Cases.allCases.flatMap fun c => [Count.sg,.du,.pl].map fun n => ⟨p,c,n⟩

theorem covers (x : Cell) : x ∈ cells := by
  obtain ⟨p,c,n⟩ := x
  exact List.mem_flatMap.mpr ⟨p,by cases p <;> decide,
    List.mem_flatMap.mpr ⟨c,Cases.all c,List.mem_map.mpr ⟨n,by cases n <;> decide,rfl⟩⟩⟩

def read (r : Register) (w : String) :=
  cells.filter (fun x => other r x == w)

theorem reader (r : Register) (x : Cell) (w : String) :
    x ∈ read r w ↔ other r x = w := by simp [read,covers]

theorem inverse_word (r : Register) (i : Input) (w : String) :
    w ∈ (grammar r).outputs i ↔ ∃ x ∈ read r w, CellOf i x := by
  simp only [word,reader]
  exact ⟨fun ⟨x,t,e⟩ => ⟨x,e.symm,t⟩,fun ⟨x,e,t⟩ => ⟨x,t,e.symm⟩⟩

def group (r : Register) : Case → Case
  | .nom => .nom
  | .acc => if r = .ordinary then .nom else .acc
  | .instr | .dat | .abl => .instr
  | .gen | .loc => .gen

def standard (r : Register) (x : Cell) :=
  {x with row := if x.number = Count.du then group r x.row else x.row}

def recover (r : Register) (w : String) :=
  cells.find? fun x => other r x == w

theorem standard_iff (r : Register) (x : Cell) :
    recover r (other r x) = some (standard r x) ∧
    other r (standard r x) = other r x := by
  obtain ⟨p,c,n⟩ := x
  cases p <;> cases c <;> cases n <;> cases r <;> decide +kernel

theorem equivalent (r : Register) (x y : Cell) :
    other r x = other r y ↔ standard r x = standard r y := by
  constructor
  · intro e
    have a := (standard_iff r x).1
    rw [e,(standard_iff r y).1] at a
    exact (Option.some.inj a).symm
  · intro e
    rw [← (standard_iff r x).2,e,(standard_iff r y).2]

def common (r : Register) (n : Count) (c d : Case) :=
  if n = .du then group r c = group r d else c = d

theorem same_spelling (r : Register) (x y : Cell) :
    other r x = other r y ↔
      x.person = y.person ∧ x.number = y.number ∧ common r x.number x.row y.row := by
  rw [equivalent,standard,standard,Cell.mk.injEq]
  by_cases e : x.number = y.number
  · simp [e,common]
    split <;> simp_all
  · simp [e]

theorem sound (r : Register) (x y : Cell) (h k : History)
    (a : Replay r x h) (b : Replay r y k) :
    render x h = render y k ↔
      x.person = y.person ∧ x.number = y.number ∧ common r x.number x.row y.row := by
  rw [agreement _ _ _ a,agreement _ _ _ b,same_spelling]

end Panini.Whole.Personal
