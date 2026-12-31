import Panini.Whole.NayaGrounds

/-!
# A residual selection with three independent grounds

Keep all earlier mandatory reasons, even if several prescribe
the same ending. A spelling is selected once per series.
-/

namespace Panini.Whole.Naya
open Batch Certified
open B018 (Pada)
open RemainingVoices (Residual)

def required (x : Input) :=
  [(36,special x),(37,internal x),(72,direct x)].filterMap fun (i,b) => if b then some i else none

def residual (x : Input) : Residual :=
  ⟨{occurrence := x.id,facts := [],grounds := (required x).map fun i => ⟨x.id,i,.atmane,[]⟩},
   {member := .ting (idx .parasmai)}⟩

def Must (x : Input) := Special x ∨ Internal x ∨ (Benefit x ∧ ¬Word x)

def Permits (x : Input) : Pada → Prop
  | .parasmai => ¬Special x ∧ ¬Internal x ∧ (¬Benefit x ∨ Word x)
  | .atmane => Special x ∨ Internal x ∨ Benefit x

def series (x : Input) : List Pada :=
  if RemainingVoices.defaultRun (residual x) then
    if spoken x then [.parasmai,.atmane] else [.parasmai]
  else [.atmane]

theorem responsible (x : Input) (i : Nat) :
    i ∈ required x ↔ i = 36 ∧ Special x ∨ i = 37 ∧ Internal x ∨
      i = 72 ∧ Benefit x ∧ ¬Word x := by
  obtain ⟨a,b,c,_⟩ := grounds x
  have basic (n : Nat) (v : Bool) :
      (if v then some n else none) = some i ↔ i = n ∧ v = true := by
    cases v <;> simp [eq_comm]
  rw [required,List.mem_filterMap]
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left,
    basic,a,b,c]

theorem residue (x : Input) :
    RemainingVoices.defaultRun (residual x) = true ↔ ¬Must x := by
  rw [RemainingVoices.exactResidual.iff_spec]
  have h : RemainingVoices.acceptP (residual x).test :=
    ⟨rfl,rfl,.inl ⟨idx .parasmai,rfl,by decide⟩⟩
  rw [RemainingVoices.defaultSpec,and_iff_left h]
  have j : (∀ i, i ∉ required x) ↔ ¬Must x := by
    constructor
    · intro k
      rintro (u|u|u)
      · exact k 36 ((responsible ..).mpr (.inl ⟨rfl,u⟩))
      · exact k 37 ((responsible ..).mpr (.inr (.inl ⟨rfl,u⟩)))
      · exact k 72 ((responsible ..).mpr (.inr (.inr ⟨rfl,u⟩)))
    · intro k i m
      rcases (responsible x i).mp m with ⟨_,u⟩|⟨_,u⟩|⟨_,u⟩
      · exact k (.inl u)
      · exact k (.inr (.inl u))
      · exact k (.inr (.inr u))
  rw [← j]
  constructor
  · intro k i m
    obtain ⟨y,v,_⟩ := k ⟨x.id,i,.atmane,[]⟩
      ⟨List.mem_map.mpr ⟨i,m,rfl⟩,rfl,rfl,by simp [residual]⟩
    contradiction
  · intro k g m
    obtain ⟨i,z,_⟩ := List.mem_map.mp m.1
    exact (k i z).elim

theorem cue (x : Input) (h : Word x) : Benefit x := by
  obtain ⟨i,j,_⟩ := h
  exact ⟨i,j⟩

-- connects: Panini.Certified.Voices | Panini.Certified.RemainingVoices | voices | Feed separate grants for ṇīñ into the residue test before exercising the beneficiary option.
theorem voices (x : Input) (p : Pada) : p ∈ series x ↔ Permits x p := by
  have j := (grounds x).2.2.2
  unfold series
  classical
  simp only [residue,j]
  cases p <;> by_cases a : Special x <;> by_cases b : Internal x <;>
    by_cases c : Word x <;> by_cases d : Benefit x <;>
    simp_all [Permits,Must] <;> exact (d (cue x c)).elim

theorem forced (x : Input) (h : Special x ∨ Internal x) :
    series x = [.atmane] := by
  have k : Must x := h.elim Or.inl (fun j => .inr (.inl j))
  rw [series,if_neg (mt (residue x).mp (fun z => z k))]

theorem two (x : Input) :
    series x = [.parasmai,.atmane] ↔ ¬Special x ∧ ¬Internal x ∧ Word x := by
  unfold series
  classical
  simp only [residue,(grounds x).2.2.2]
  by_cases a : Word x <;> simp [Must,a] <;> split <;> simp_all

end Panini.Whole.Naya
