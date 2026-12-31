import Panini.Whole.AdhyaAcc

/-!
# Why the end is -am rather than -ām

The two short a vowels at the stem and case boundary satisfy
6.1.101. Accusative am supplies the narrower rule, 6.1.107.
Keep that conflict visible independently of the nominal procedure.
-/

namespace Panini.Whole.Adhya
open Batch Certified
open Sandhi (Letter basic)
open Nitya (Level)

def meet (z : List Letter) : Sandhi.Window := ⟨basic .a,basic .a,true,z⟩

theorem long (z : List Letter) :
    Sandhi.Homogeneous (meet z) ↔ z = [Sandhi.aa] := by
  rw [← Sandhi.exactHomogeneous.iff_spec]
  change (true && true && [[Sandhi.aa]].contains z) = true ↔ _
  simp

theorem short (z : List Letter) :
    Sandhi.Accusative ⟨meet z,.am,false⟩ ↔ z = [basic .a] := by
  rw [← Sandhi.exactAm.iff_spec]
  change (true && true && [[basic .a]].contains z) = true ↔ _
  simp

def Wins (z : List Letter) := Sandhi.Accusative ⟨meet z,.am,false⟩ ∨
  (Sandhi.Homogeneous (meet z) ∧ ¬∃ y, Sandhi.Accusative ⟨meet y,.am,false⟩)

theorem conflict (z : List Letter) :
    (Wins z ↔ z = [basic .a]) ∧ ¬ (Wins z ∧ Sandhi.Homogeneous (meet z)) := by
  simp [Wins,short,long]
  rintro rfl
  decide

def count : Quality → Level → Nat
  | .wealthy,.bare => 2
  | .delicate,.bare => 4
  | .wealthy,_ => 4
  | .delicate,_ => 6

def query (x : Input) (l : Level) : Vipsa.Query :=
  ⟨x.scene,form x.quality l ++ "m",x.tones⟩

def key (x : Input) : Vipsa.Key :=
  ⟨x.command.id,.action,x.command.pre.text ++ " " ++ Naya.lead.entry⟩

def unit (x : Input) : Repetition.Form :=
  {key := x.quality.name,ending := ["am"],tones := x.tones}

def copy (x : Input) (l : Level) := Vipsa.withDegree (unit x) (suffix l)

def echo (x : Input) (l : Level) := Echo.pair (copy x l)

def good (x : Input) (l : Level) :=
  Vipsa.accepts x.scene (key x) (unit x) (suffix l) (echo x l) &&
    Vipsa.consistent (query x l)

theorem echoes (x : Input) (l : Level) :
    good x l = true ↔ Vipsa.Covers x.scene (key x) ∧ Vipsa.Aligned (query x l) := by
  rw [good,Bool.and_eq_true,Vipsa.accepted,Vipsa.aligned]
  exact and_congr (and_iff_left rfl) Iff.rfl

theorem inside (x : Input) (l : Level) (h : good x l = true) :
    Echo.Copies ⟨4,copy x l,[]⟩ (copy x l) (echo x l) ∧
    (copy x l).ending = suffix l ++ ["am"] ∧
    (echo x l).copies.outer = [] ∧
    (l ≠ .bare →
      ¬ Repetition.RepeatedActsSpec ⟨Vipsa.site x.scene (key x) (unit x) (suffix l),
        Repetition.repeatForm (unit x) [] (suffix l)⟩) := by
  refine ⟨(Echo.presentation ..).mpr ⟨by simp [Echo.scope],by simp,rfl⟩,rfl,rfl,?_⟩
  rw [← Repetition.exactRepeatedActs.iff_spec,Vipsa.local_rule]
  have k₀ := (echoes ..).mp h
  simp only [k₀.1,true_and]
  intro j k
  have z := congrArg Repetition.Result.outer k
  change suffix l = [] at z
  cases l <;> contradiction

def lengths (q : Quality) (l : Level) :=
  (Grammar.Phonemes.readIAST (form q l ++ "m")).map
    (fun s => B132.nuclei (Grammar.Phonemes.slp s))

theorem scans (q : Quality) (l : Level) :
    lengths q l = if q = .wealthy then [count q l,count q l] else [count q l] := by
  cases q <;> cases l <;> decide

theorem tones (x : Input) (l : Level) :
    Vipsa.Aligned (query x l) ↔ x.tones.length = count x.quality l := by
  rw [← Vipsa.aligned]
  have k : Vipsa.consistent (query x l) =
      (lengths x.quality l).any (· == x.tones.length) := by
    simp [Vipsa.consistent,query,lengths,List.any_map,Function.comp_def]
  rw [k,scans]
  split <;> simp <;> exact eq_comm

end Panini.Whole.Adhya
