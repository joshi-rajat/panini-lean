import Panini.Whole.CliticReading

/-!
# A single context classification suffices for all 42 cells

Re-evaluate the same eligible genitive in the same context to recover
the block and option settings. The result can be reused across the
grid, even if the other cells are themselves outside the three cases.
-/

namespace Panini.Whole.Clitic
open Batch Certified SentenceAccent
open B183 (Contour)
open Personal (Cell)

inductive Mode where
  | fullOnly | mandatory | optional
  deriving DecidableEq, Repr

def sample : Cell := ⟨.speaker,.gen,.sg⟩

def available (c : Context) := branch (useFrame c sample) sample ("mama",high)

def mode (c : Context) :=
  if (available c).contains true then
    if (available c).contains false then Mode.optional else .mandatory
  else .fullOnly

theorem settings (c : Context) :
    (mode c = .fullOnly ↔ ¬ Open c) ∧
    (mode c = .mandatory ↔ Open c ∧ ¬ Optional c) ∧
    (mode c = .optional ↔ Open c ∧ Optional c) := by
  have a (b : Bool) : (available c).contains b = true ↔ Active c sample b := by
    rw [List.contains_iff_mem,available,useFrame,branch_iff]
    exact active ..
  have j : Eligible sample := .inl rfl
  have u := a true
  have v := a false
  simp [Active,j] at u v
  unfold mode
  simp only [List.contains_iff_mem]
  by_cases h : Open c
  · rw [if_pos (u.mpr h)]
    by_cases k : Optional c
    · simp [h,k,v]
    · simp [h,k,v]
  · rw [if_neg (mt u.mp h)]
    simp [h]

def eligible (x : Cell) := [B063.Case.gen,.dat,.acc].contains x.row

def variants (m : Mode) (x : Cell) : List Bool :=
  if eligible x then
    match m with
    | .fullOnly => [false]
    | .mandatory => [true]
    | .optional => [true,false]
  else [false]

theorem variants_iff (c : Context) (x : Cell) (b : Bool) :
    b ∈ variants (mode c) x ↔ Active c x b := by
  have k : eligible x = true ↔ Eligible x := by simp [eligible,Eligible]
  obtain ⟨j,z,q⟩ := settings c
  unfold variants
  split
  · rename_i a
    have y := k.mp a
    cases t : mode c with
    | fullOnly => cases b <;> simp [Active,j.mp t]
    | mandatory => cases b <;> simp [Active,y,(z.mp t).1,(z.mp t).2]
    | optional => cases b <;> simp [Active,y,(q.mp t).1,(q.mp t).2]
  · rename_i a
    cases b <;> simp [Active,mt k.mpr a]

def entries (m : Mode) :=
  Personal.cells.flatMap fun x => (variants m x).map fun b => (x,b,name x b)

theorem recorded (c : Context) (x : Cell) (b : Bool) (w : String) :
    (x,b,w) ∈ entries (mode c) ↔ Active c x b ∧ w = name x b := by
  simp only [entries,List.mem_flatMap,Personal.covers,true_and,List.mem_map,
    variants_iff,Prod.mk.injEq]
  exact ⟨fun ⟨_,_,k,rfl,rfl,j⟩ => ⟨k,j.symm⟩,fun ⟨k,j⟩ => ⟨_,_,k,rfl,rfl,j.symm⟩⟩

def forms (m : Mode) := Unknown.unique ((entries m).map (·.2.2))

theorem inventory (c : Context) (w : String) :
    w ∈ forms (mode c) ↔ ∃ i, Read c i w := by
  rw [forms,Unknown.mem_unique,List.mem_map]
  constructor
  · rintro ⟨⟨x,b,u⟩,j,rfl⟩
    exact ⟨source x,(at_cell ..).mpr ⟨b,(recorded ..).mp j⟩⟩
  · rintro ⟨i,p⟩
    obtain ⟨x,b,_,j,k⟩ := (read_iff ..).mp p
    exact ⟨(x,b,w),(recorded ..).mpr ⟨j,k⟩,rfl⟩

def tally (m : Mode) := ((entries m).length,(forms m).length)


def lookup (m : Mode) (w : String) :=
  ((entries m).filter (fun z => z.2.2 == w)).map Prod.fst

theorem lookup_iff (c : Context) (x : Cell) (w : String) :
    x ∈ lookup (mode c) w ↔ Read c (source x) w := by
  rw [lookup,List.mem_map,at_cell]
  constructor
  · rintro ⟨⟨z,b,y⟩,j,rfl⟩
    obtain ⟨m,e⟩ := List.mem_filter.mp j
    have eq : y = w := beq_iff_eq.mp e
    subst y
    exact ⟨b,(recorded ..).mp m⟩
  · rintro ⟨b,g⟩
    exact ⟨(x,b,w),List.mem_filter.mpr ⟨(recorded ..).mpr g,beq_self_eq_true w⟩,rfl⟩

def frequencies (m : Mode) (n : Nat) :=
  ((forms m).filter (fun w => (lookup m w).length == n)).length

theorem grid (m : Mode) :
    (entries m).Nodup ∧ (forms m).Nodup ∧
    tally m = (match m with
      | .fullOnly => (42,34)
      | .mandatory => (42,30)
      | .optional => (60,42)) := by
  refine ⟨?_,Unknown.nodup _,?_⟩ <;> cases m <;> decide +kernel

end Panini.Whole.Clitic
