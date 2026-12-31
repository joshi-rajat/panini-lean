import Panini.Whole.RecitalFamily
import Panini.Total

/-!
# What does a position store?

Keep the original inventory and its resolved endpoints for interpreting
a name. Allow a *competing* interval to store one representative per
position and apply the unmarked family test to each representative.
One interval must answer every question about its class. Normalizing a
competitor is length preserving, even if both liquids occur many times.
-/

namespace Panini.Whole.Recital
open Certified Technical

def timeOf (x : Sound) :=
  if [Sound.e,.o,.ai,.au].contains x then 4 else if (decode .a 4).contains x then 2 else 1

def Answers (p : Code) (q : Phone) :=
  ∃ x, rangeSpec (query p (closing p) x) ∧ expands x q (timeOf x) = true

def Reads (xs : List Sound) (lo hi : Nat) (q : Phone) :=
  ∃ x ∈ (xs.take hi).drop lo, expands x q (timeOf x) = true

def Faithful (xs : List Sound) (ms : List Nat) :=
  ∀ p ∈ inventory, ∃ lo hi, hi ∈ ms ∧ ∀ q, Answers p q ↔ Reads xs lo hi q

def alphabet := sounds.dropLast.erase Sound.«ḷ»

theorem unchanged {x : Sound} (h : x ≠ .«ḷ») : rep x = x := by
  cases x <;> first | rfl | contradiction

theorem avoids (x : Sound) : rep x ≠ .«ḷ» := by cases x <;> decide

theorem targets {p : Code} (h : p ∈ inventory) (q : Phone) :
    Answers p q ↔ denote p (rep q.sound) := by
  rw [Answers,invariant h,eq_self,true_and]
  exact exchange h (normalized _).symm

theorem member_eq (xs : List Sound) (lo hi : Nat) (q : Phone) :
    Reads xs lo hi q ↔ rep q.sound ∈ ((xs.map rep).take hi).drop lo := by
  simp only [Reads,expansion,← List.map_take,← List.map_drop,List.mem_map]

def Window (xs : List Sound) (p : Code) (lo hi : Nat) :=
  ∀ x : Sound, x ≠ .«ḷ» →
    (denote p x ↔ x ∈ ((xs.map rep).take hi).drop lo)

theorem windows_iff (xs : List Sound) (ms : List Nat) :
    Faithful xs ms ↔ ∀ p ∈ inventory, ∃ lo hi, hi ∈ ms ∧ Window xs p lo hi := by
  unfold Faithful
  constructor
  · intro f p h
    obtain ⟨lo,hi,m,e⟩ := f p h
    refine ⟨lo,hi,m,fun x ne => ?_⟩
    have z := e (phone x 2)
    rw [targets h,member_eq] at z
    simpa only [phone,unchanged ne] using z
  · intro f p h
    obtain ⟨lo,hi,m,e⟩ := f p h
    refine ⟨lo,hi,m,fun q => ?_⟩
    rw [targets h,member_eq]
    exact e _ (avoids _)

theorem sample {xs : List Sound} {ms : List Nat} (f : Faithful xs ms) :
    TotalProof.Sample (xs.map rep) ms alphabet := by
  have u := (windows_iff xs ms).mp f
  refine ⟨by decide,?_,?_⟩
  · intro x hx
    obtain ⟨lo,hi,_,k⟩ := u (.a,14) (by decide)
    have ne := (sounds_drop_last_nodup.mem_erase_iff.mp hx).1
    obtain ⟨i,_,_,o⟩ := mem_slice_iff.mp ((k x ne).mp (aL_all x))
    exact List.mem_of_getElem? (i := i) o
  · intro p hp
    obtain ⟨lo,hi,m,e⟩ := u p hp
    exact ⟨lo,hi,m,fun x ne => (e x ne).trans mem_slice_iff⟩

-- connects: Panini.Whole.RecitalFamily | Panini.Total | lower | The sound and marker bound survives with one fewer independently stored letter under the joint reading.
theorem lower {xs : List Sound} {ms : List Nat} (f : Faithful xs ms) :
    42 ≤ xs.length ∧ 56 ≤ xs.length + ms.length := by
  have t := sample f
  have bound := TotalProof.projected_lower_bound t
  have copies := length_lt_of_repeat t.nodup t.cover
    (fun nd => TotalProof.forced_h t (single_of_nodup nd .h))
  have size : alphabet.length = 41 := by decide
  rw [size,List.length_map] at bound copies
  omega

end Panini.Whole.Recital
