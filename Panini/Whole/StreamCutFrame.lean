import Panini.Whole.LiquidReplay

/-!
# Unknown sentence boundaries in the open object language

This is an experiment in loss of information. Independently pronounce
each Liquid clause, then erase the separator. No new phonology across
clauses is proposed. Count divisions of the resulting string, ignoring
the gender and other alternatives inside each reading.

A spelling must contain a known initial span, then an arbitrary string
in the alphabet, then a known final span. These conditions are derived
from the lexical parser and its proof against the forward grammar.
-/

namespace Panini.Whole.StreamCut
open Liquid Integration
open DrinkGrade (Cue)

abbrev Text := List Char
def start (i : Gomati.Item) (d : Bool) :=
  i.expected.data ++ [if d then 'd' else 'j']
def stop (c : Cue) (m g : Bool) := (span c m g).data

def Initial (p : Text) := ∃ i d, p = start i d
def Final (e : Text) := ∃ c m g, e = stop c m g

def Licensed (s : Text) := ∃ x : Input, String.mk s ∈ run x
def accepts (s : Text) := (parse (String.mk s)).isSome

-- connects: Panini.Whole.LiquidReplay | Panini.Whole.LiquidSplit | read | One analyzer call decides the existence of all underlying noun and contact choices.
theorem read (s : Text) : accepts s = true ↔ Licensed s := by
  rw [accepts,Option.isSome_iff_exists]
  constructor
  · rintro ⟨r,h⟩
    exact ⟨_,Liquid.replay h .neuter⟩
  · rintro ⟨x,h⟩
    obtain ⟨_,r,k,_⟩ := (Liquid.recover ..).mp h
    exact ⟨_,k⟩

def Frame (s : Text) :=
  s.all Retroflex.iast = true ∧
    ∃ p b e : Text, Initial p ∧ Final e ∧ s = p ++ b ++ e

theorem left_letters {p : Text} (h : Initial p) : p.all Retroflex.iast = true := by
  obtain ⟨i,d,rfl⟩ := h
  cases i <;> cases d <;> decide +kernel

theorem right_letters {e : Text} (h : Final e) : e.all Retroflex.iast = true := by
  obtain ⟨c,m,g,rfl⟩ := h
  cases c <;> cases m <;> cases g <;> decide +kernel

theorem frame (s : Text) : Licensed s ↔ Frame s := by
  rw [← read,accepts,Option.isSome_iff_exists]
  simp only [parse_iff]
  constructor
  · rintro ⟨⟨i,⟨_|⟨a,b⟩⟩,c,m,g⟩,⟨h,z⟩,t⟩
    · simp at z
    · change a = 'j' ∨ a = 'd' at z
      change String.mk s = _ at t
      have q : s = i.expected.data ++ ((a::b) ++ stop c m g) := by
        rw [← String.mk.injEq]
        exact t
      have p : Initial (i.expected.data ++ [a]) := by
        rcases z with rfl|rfl
        · exact ⟨i,false,rfl⟩
        · exact ⟨i,true,rfl⟩
      have e : Final (stop c m g) := ⟨c,m,g,rfl⟩
      have u : s = (i.expected.data ++ [a]) ++ b ++ stop c m g := by simp [q]
      refine ⟨?_,_,b,_,p,e,u⟩
      have k : b.all Retroflex.iast = true := (Bool.and_eq_true _ _).mp h |>.2
      simp only [u,List.all_append,k,left_letters p,right_letters e,Bool.and_self]
  · rintro ⟨h,_,b,_,⟨i,d,rfl⟩,⟨c,m,g,rfl⟩,rfl⟩
    refine ⟨⟨i,String.mk ((if d then 'd' else 'j') :: b),c,m,g⟩,⟨?_,?_⟩,?_⟩
    · simp only [start,List.all_append,Bool.and_eq_true] at h
      change ((if d then 'd' else 'j') :: b).all Retroflex.iast = true
      exact (Bool.and_eq_true _ _).mpr ⟨by cases d <;> decide,h.1.2⟩
    · cases d <;> simp
    · apply String.ext
      simp [start,stop,render,String.data_append]

theorem nonempty (s : Text) (h : Licensed s) : s ≠ [] := by
  obtain ⟨_,_,b,e,⟨i,d,rfl⟩,_,rfl⟩ := (frame s).mp h
  simp [start]

theorem append {s t : Text} (h : Licensed s) (k : Licensed t) :
    Licensed (s ++ t) := by
  rw [frame]
  obtain ⟨a,p,b,e,f,_,q⟩ := (frame s).mp h
  obtain ⟨u,r,v,w,_,j,z⟩ := (frame t).mp k
  exact ⟨by simp [a,u],p,b ++ e ++ r ++ v,w,f,j,by simp [q,z]⟩

end Panini.Whole.StreamCut
