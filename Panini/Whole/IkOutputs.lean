import Panini.Whole.IkSwap
import Panini.Whole.IkSlideScan
import Panini.Whole.IkMergeScan
import Panini.Whole.IkBudget
import Panini.Whole.IkChainCount
import Panini.Whole.IkChainExamples
import Panini.Whole.Unknown

/-!
# Every final output, without enumerating orders of application

In the two-rule IkChain system every finished history can be replaced
by one with all its contractions before all its glides. The first phase
is allowed to stop early. Greedily taking every contraction would lose
the right-first answer to i + i + a. The proof does not assert that
all legal orders agree or that a historical reading permits all orders.

The computed set forgets multiplicities, the order of edits and their
history. The number of edits can nevertheless be recovered for each
answer, since either operation consumes one vowel.
-/
namespace Panini.Whole.IkOutputs
open Batch.B126 IkPhases

def candidates (w : Form) :=
  (IkMergeScan.scan w).flatMap IkSlideScan.scan

def outputs (w : Form) :=
  Unknown.unique ((candidates w).filter fun u => (IkChain.choices u).isEmpty)

theorem distinct (w : Form) : (outputs w).Nodup := Unknown.nodup _

private theorem dedup_length (xs : List Form) : (Unknown.unique xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [Unknown.unique]
    split <;> simp only [List.length_cons] <;> omega

theorem bound (w : Form) :
    (outputs w).length ≤ (candidates w).length ∧
    (candidates w).length ≤ 2 ^ (w.length - 1) :=
  ⟨Nat.le_trans (dedup_length _) (List.length_filter_le ..),IkBudget.total w⟩

theorem scan (w u : Form) : u ∈ outputs w ↔ Phased w u := by
  simp only [outputs,Unknown.mem_unique,List.mem_filter,candidates,List.mem_flatMap,
    IkMergeScan.scan_iff,IkSlideScan.scan_iff,List.isEmpty_iff,IkChain.stopped,Phased]
  exact ⟨fun ⟨⟨v,a,b⟩,f⟩ => ⟨v,a,b,f⟩,fun ⟨v,a,b,f⟩ => ⟨⟨v,a,b⟩,f⟩⟩

-- connects: Panini.Whole.IkSwap | Panini.Whole.IkSlideScan | complete | Contracting selected blocks before looking for glides preserves every final spelling of every finite input.
theorem complete (w u : Form) :
    u ∈ outputs w ↔ ∃ ms, (ms,u) ∈ IkChain.search w :=
  (scan w u).trans (phases IkSwap.swap w u)

theorem sound_complete (w u : Form) :
    u ∈ outputs w ↔ ∃ ms, IkChain.Derivation w ms u := by
  simp only [complete,IkChain.sound_complete]

theorem productive (w : Form) : outputs w ≠ [] := by
  obtain ⟨ms,u,t⟩ := IkChain.progress w
  exact List.ne_nil_of_mem ((sound_complete ..).mpr ⟨ms,t⟩)

def summary (w : Form) :=
  (outputs w).map fun u => (IkChain.vowels w - IkChain.vowels u,u)

theorem summary_iff (w u : Form) (n : Nat) :
    (n,u) ∈ summary w ↔ (n,u) ∈ IkChain.summaries w := by
  rw [summary,List.mem_map,IkChain.summaries_iff]
  constructor
  · rintro ⟨v,h,k⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    obtain ⟨ms,d⟩ := (sound_complete ..).mp h
    have a := (IkChain.accounting d).1
    exact ⟨ms,d,by omega⟩
  · rintro ⟨ms,d,rfl⟩
    have a := (IkChain.accounting d).1
    exact ⟨u,(sound_complete ..).mpr ⟨ms,d⟩,Prod.ext (by dsimp; omega) rfl⟩

theorem collapse (w : Form) (h : IkChain.OnlyI w) (n : 2 ≤ w.length) :
    outputs w = [[.ii]] ∧ (IkChain.search w).length = Line.factorial (w.length - 1) := by
  refine ⟨?_,IkChain.maximal w h⟩
  have sole (u) (m : u ∈ outputs w) : u = [.ii] := by
    obtain ⟨_,d⟩ := (sound_complete ..).mp m
    exact IkChain.common_end h n d
  have nodup := distinct w
  have existsOutput := productive w
  cases e : outputs w with
  | nil => exact (existsOutput e).elim
  | cons u us =>
    rw [e] at sole nodup
    have hu := sole u List.mem_cons_self
    have he : us = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t m
      have eq := (sole t (List.mem_cons_of_mem u m)).trans hu.symm
      exact (List.nodup_cons.mp nodup).1 (eq ▸ m)
    rw [he,hu]

theorem optional_stop :
    outputs IkChain.sameStart = [IkChain.rightFirst,IkChain.leftFirst] ∧
    (IkChain.choices IkChain.sameStart).length = 2 ∧
    outputs [] = [[]] ∧ outputs [.p .k,.p .i,.p .k] = [[.p .k,.p .i,.p .k]] := by
  decide +kernel

end Panini.Whole.IkOutputs
