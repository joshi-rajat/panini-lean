import Panini.Whole.PariGrammar
import Panini.Whole.AccAbl

/-!
# Reading back from the particle count and the noun spelling

Compute the nominal analyses once. For each distinct relevant edge,
filter by the actual recovered case and number. No dictionary,
count, semantic choice or case is supplied to the nominal inverse.
-/

namespace Panini.Whole.Pari
open Batch Certified.CaseAssignment Nouns Particles
open B063 (Case Count)

abbrev Analysis := Edge × Unknown.Reading

def parse (g : Graph Edge) (t : Pitch) (o : Output) : List Analysis :=
  let rs := Unknown.identify o.2
  Unknown.unique <| (Unknown.unique (targets g)).flatMap fun x =>
    if permit x t o.1 then
      (rs.filter fun r => choose.accept (Cases.canonical x r.2.2 r.2.1)).map (x,·)
    else []

theorem unique (g : Graph Edge) (t : Pitch) (o : Output) :
    (parse g t o).Nodup := Unknown.nodup _

theorem parses (g : Graph Edge) (t : Pitch) (d : Bool) (w : String)
    (x : Edge) (e : Entry) (c : Case) (n : Count) :
    (x,e,c,n) ∈ parse g t (d,w) ↔
      Supports g x ∧ Reading x d c ∧ (e,c,n) ∈ Unknown.identify w := by
  simp only [parse,Unknown.mem_unique,List.mem_flatMap,target,Supports,← joint x t d n]
  constructor
  · rintro ⟨y,v,b⟩
    split at b
    · rename_i j
      obtain ⟨r,h,f⟩ := List.mem_map.mp b
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
      obtain ⟨m,z⟩ := List.mem_filter.mp h
      exact ⟨v,⟨j,(choose.agrees _).mp z⟩,m⟩
    · contradiction
  · rintro ⟨v,⟨p,r⟩,h⟩
    refine ⟨x,v,?_⟩
    rw [if_pos p]
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨h,(choose.agrees _).mpr r⟩,rfl⟩

-- connects: Panini.Whole.PariGrammar | Panini.Whole.Unknown | inverse | A single count-free analysis accounts for all and only the complete joint derivations at every raw count.
theorem inverse (s : Bool) (g : Graph Edge) (t : Pitch) (d : Bool) (w : String)
    (x : Edge) (e : Entry) (c : Case) (n : Count) (k : Nat) :
    ((x,e,c,n) ∈ parse g t (d,w) ∧ Nominal.Numbered k n) ↔
      ∃ q h, ((x,(c,n),q,h),d,w) ∈ run s ⟨g,t,e,k⟩ := by
  rw [parses,Unknown.identify_iff,← joint x t d n]
  simp only [checked,exists_and_left,Nouns.inverse,Nouns.read_iff]
  exact ⟨fun ⟨⟨v,⟨p,r⟩,m⟩,k⟩ => ⟨v,p,k,m,r⟩,
    fun ⟨v,p,k,m,r⟩ => ⟨⟨v,⟨p,r⟩,m⟩,k⟩⟩

theorem generates (s : Bool) (i : Input) (d : Bool) (w : String) :
    (d,w) ∈ (grammar s).outputs i ↔
      ∃ x c n, (x,i.noun,c,n) ∈ parse i.edges i.tones (d,w) ∧ Nominal.Numbered i.number n := by
  cases i
  simp only [inverse s,grammar,Pass.outputs,List.mem_map,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨x,c,n,q,h,_,_,r,rfl,rfl⟩
    exact ⟨x,c,n,q,h,r⟩
  · rintro ⟨x,c,n,q,h,r⟩
    exact ⟨x,c,n,q,h,_,_,r,rfl,rfl⟩

theorem stable (s r : Bool) (i : Input) (u : Pitch) (o : Output) :
    o ∈ (grammar s).outputs i ↔ o ∈ (grammar r).outputs {i with tones := u} := by
  cases o
  simp only [generates,parses]

end Panini.Whole.Pari
