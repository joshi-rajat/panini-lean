import Panini.Whole.PariSharp

/-!
# Can a second pari be read as the beginning of a noun?

A spelling experiment on concatenated citation forms. Leave all
letters intact and erase just the boundaries. No external vowel sandhi
is performed in this representation.
-/

namespace Panini.Whole.Pari
open Batch Certified.CaseAssignment Nouns Particles
open B063 (Case Count)

open Integration Capacity
open Grammar.Paradigm (Gender)

theorem prefix_base {s b : String} (p : Retroflex.base? s = some b) :
    Retroflex.base? ("pari" ++ s) = some ("pari" ++ b) := by
  obtain ⟨v,_,k⟩ := Retroflex.accepted_iff.mp p
  rw [Retroflex.accepted_iff]
  have a : "pari".data ≠ [] := by decide
  have j : "pari".data.all Retroflex.iast = true := by decide
  refine ⟨by simp [String.data_append,v],by simp,?_⟩
  simp only [Retroflex.supported,String.data_append,List.all_append,j,k,Bool.true_and]
  exact k

theorem prefix_abl {s : String} {f : Gender} {n : Count} {w : String}
    (h : (Entry.ordinary s f,.abl,n) ∈ Unknown.identify w) (u : Gender) :
    (Entry.ordinary ("pari" ++ s) u,.abl,n) ∈ Unknown.identify ("pari" ++ w) := by
  cases hs : Retroflex.base? s with
  | none => simp [Unknown.identify_iff,Nouns.analyze,Grammar.Paradigm.analyze,hs] at h
  | some b =>
    rw [Collision.inverse_form hs] at h
    rw [Collision.inverse_form (prefix_base hs)]
    obtain ⟨z,p,rfl⟩ := List.mem_map.mp h
    refine List.mem_map.mpr ⟨z,?_,String.append_assoc ..⟩
    have same (a b : Gender) (x y : Bool) (m : Count) :
        Grammar.Paradigm.tails a x .abl m = Grammar.Paradigm.tails b y .abl m := by
      cases a <;> cases b <;> cases x <;> cases y <;> cases m <;> decide
    rw [same _ f _ (Retroflex.nasalAfter b == 'R')]
    exact p

private theorem apart :
    ∀ a ∈ grid, a.2.2.1 = .abl →
      ∀ b ∈ envelope ("pari" ++ a.1), b.2.1 ≠ .acc ∧ b.2.1 ≠ .abl := by
  decide +kernel

theorem open_only {e f : Entry} {c : Case} {n m : Count} {w : String}
    (b : (e,.abl,n) ∈ Unknown.identify w)
    (j : (f,c,m) ∈ Unknown.identify ("pari" ++ w)) (r : c = .acc ∨ c = .abl) :
    ∃ s v, e = .ordinary s v := by
  cases e with
  | ordinary s v => exact ⟨_,_,rfl⟩
  | alternating _ =>
    have a := apart _ (alternating b) rfl _ (cover _ j)
    exact (r.elim a.1 a.2).elim

theorem shared (g : Graph Edge) (t : Pitch) (w : String) :
    (parse g t (true,w) ≠ [] ∧ parse g t (false,"pari" ++ w) ≠ []) ↔
      Related g Excludes ∧ Regular w := by
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨⟨x,e,c,n⟩,k⟩ := List.exists_mem_of_ne_nil _ p
    obtain ⟨⟨y,f,b,m⟩,l⟩ := List.exists_mem_of_ne_nil _ q
    obtain ⟨a,z,h⟩ := (parses ..).mp k
    obtain ⟨u,rfl⟩ := z.resolve_right fun j => Bool.noConfusion j.2.1
    obtain ⟨s,v,rfl⟩ := open_only h ((parses ..).mp l).2.2 (rows l).symm
    exact ⟨⟨x,a,u⟩,s,n,change_gender h _⟩
  · rintro ⟨⟨x,a,b⟩,s,n,h⟩
    exact ⟨List.ne_nil_of_mem ((abl g t true w x _ n).mpr ⟨a,b,h⟩),
      List.ne_nil_of_mem ((abl g t false _ x _ n).mpr ⟨a,b,prefix_abl h .masc⟩)⟩

end Panini.Whole.Pari
