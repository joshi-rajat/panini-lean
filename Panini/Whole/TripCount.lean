import Panini.Whole.TripReader

/-!
# Counting distinct sentences before generation

For fixed inputs there is no collision between the two suffixes,
nor between the surviving choices in the continuous tail. The initial
compound checks the very same agent and clock as every later block.
-/

namespace Panini.Whole.Trip
open Lyap (Suffix)

def family (x : Request) (k : Suffix) :=
  (Bhuj.grammar.outputs (onward x)).map fun r =>
    initial (x.lead.owner.item,k) ++ r

theorem predict (x : Request) (h : Carrier.Eligible x.lead) :
    grammar.outputs x =
      if x.lead.vedic then family x .ktva ++ family x .lyap else family x .lyap := by
  change ((run x).map Prod.snd) = _
  rw [run,Carrier.predict _ h]
  cases x.lead.vedic <;>
    simp [family,Pass.outputs,Bhuj.grammar,List.map_map,Function.comp_def,join,
      Carrier.pack,initial]

theorem distinct (x : Request) (k : Suffix) : (family x k).Nodup := by
  rw [family,List.Nodup,List.pairwise_map]
  exact (Bhuj.distinct _).imp fun h e => h (disjoint e).2

def factor (x : Request) := if x.lead.vedic then 2 else 1

theorem count (x : Request) (h : Eligible x) :
    (grammar.outputs x).Nodup ∧
    (grammar.outputs x).length = factor x * 5 ^ Bhuj.repetitions x.blocks := by
  have size (k : Suffix) : (family x k).length = 5 ^ Bhuj.repetitions x.blocks := by
    rw [family,List.length_map,(Bhuj.number _).2,Bhuj.count,
      if_pos ((Bhuj.preflight_iff _).mpr h.2)]
    rfl
  rw [predict _ h.1,factor]
  cases x.lead.vedic with
  | false => exact ⟨distinct .., by simp [size]⟩
  | true =>
    simp only [if_true,List.length_append,size,Nat.two_mul,and_true]
    rw [List.Nodup,List.pairwise_append]
    refine ⟨distinct ..,distinct ..,?_⟩
    intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    intro q
    have f := congrArg Prod.snd (disjoint q).1
    contradiction

theorem allAgents (x : Request) (w : String) (h : w ∈ grammar.outputs x) :
    x.lead.first.agent = x.lead.owner.bearer ∧
    x.lead.first.phase < x.lead.last.whenHere.start ∧
    ∀ b ∈ x.blocks, ∀ e ∈ Bhuj.events b,
      e.who = x.lead.owner.bearer ∧ e.last < x.lead.last.whenHere.start := by
  obtain ⟨p,_,r,_,v,_⟩ := (surface ..).mp h
  have a := Carrier.same x.lead p
  obtain ⟨cs,d⟩ := (Bhuj.outputs ..).mp v
  have g := (Bhuj.grammar.progress (onward x)).mpr ⟨cs,r,d⟩
  refine ⟨a.1,a.2.1,?_⟩
  intro b m e u
  have t := (g.2 b m).2.2.2.1 e u
  exact ⟨t.1.trans p.2.2.1.symm,t.2⟩

theorem rejects (x : Request) (h : ¬ Eligible x) : run x = [] :=
  Classical.byContradiction fun b => h ((grammar.productive x).mpr b)

end Panini.Whole.Trip
