import Panini.Whole.DeclCode
import Panini.Whole.DeclBefore
import Panini.Whole.DeclVowel
import Panini.Whole.DeclSibilant
import Panini.Whole.DeclStops
import Panini.Whole.VowelScene

/-!
# From the complete short-a declension into the following adverb

Use the actual stem and ending prior to pause, with the internal
retroflexion test and the number recorded on the attached affix.
The adverb request supplies the sounds after short a. The three
contact procedures only see the resulting pieces, with no access
to the requested case or gender. This makes the shared e in the
neuter dual and locative singular a test of retained information.

Both genders, seven cases and three numbers are included. Each
adverb is taken in the ordinary connected environment of FordAdverb.
The output is the first joined spelling in the respective passes,
prior to any further optional glide or consonant operations. Alternatives
from different readings are collected locally. Combining different
schools into a single historical analysis is outside this claim.
-/

namespace Panini.Whole.DeclContact
open Batch Grammar
open B063 (Case Count)
open Paradigm (Gender Cell)
open DrinkGrade (Cue)
open FordAdverb (Request Suitable)
open Nominal (BaseOf Numbered)
open DeclCode (forms core)

def decode (r : B126.Form) : Option Cue :=
  if r = DrinkGrade.rest .place then some .place
  else if r = DrinkGrade.rest .time then some .time else none

def right (a : Request) := (FordAdverb.rights a).filterMap decode

theorem right_eq (a : Request) : right a = if Suitable a then [a.cue] else [] := by
  rw [right,FordAdverb.rights_eq]
  split
  · cases a.cue <;> rfl
  · rfl

def join (du : Bool) (s : String) (q : Cue) :=
  DeclVowel.run du s q ++ DeclSibilant.run s q ++ DeclStops.run s q

private theorem compare (live : Bool) (g : Gender) (d : Case) (n : Count) (q : Cue) :
    let t := Nominal.writes live (Nominal.underlying g d n)
    DeclVowel.table (n == .du) t q ++ DeclSibilant.table t q ++ DeclStops.table t q =
      (core live g d n).map fun x => x ++ DrinkGrade.tail q := by
  cases live <;> cases g <;> cases d <;> cases n <;> cases q <;> rfl

theorem joined (b : String) (g : Gender) (d : Case) (n : Count) (q : Cue) :
    (join (n == .du) (DeclBefore.ending b g d n) q).map (b ++ ·) = forms b g d n q := by
  rw [join,DeclVowel.exact,DeclSibilant.exact,DeclStops.exact,DeclBefore.ending,compare]
  simp [forms,List.map_map,Function.comp_def,String.append_assoc]

def run (x : Nominal.Request) (a : Request) : List String :=
  (right a).flatMap fun q =>
    (DeclBefore.run x).flatMap fun z => (join z.2.2 z.2.1 q).map (z.1 ++ ·)

def Trace (x : Nominal.Request) (a : Request) (b s : String) (du : Bool) (w : String) :=
  ∃ q ∈ right a, (b,s,du) ∈ DeclBefore.run x ∧ w ∈ (join du s q).map (b ++ ·)

-- connects: Panini.Whole.DeclBefore | Panini.Whole.DeclStops | history | The internal and final treatments must be licensed in one and the same nominal derivation.
theorem history (x : Nominal.Request) (a : Request) (b s : String) (du : Bool) (w : String) :
    Trace x a b s du w ↔ Suitable a ∧ BaseOf x.stem b ∧ ∃ n, Numbered x.count n ∧
      DeclBefore.Spells b (Nominal.underlying x.gender x.cas n) s ∧ du = (n == .du) ∧
      w ∈ forms b x.gender x.cas n a.cue := by
  simp only [Trace,right_eq,List.mem_ite_nil_right,List.mem_singleton,DeclBefore.licensed]
  constructor
  · rintro ⟨_,⟨ha,rfl⟩,⟨hb,n,k,r,rfl⟩,j⟩
    rw [(DeclBefore.spells_iff hb ..).mp r,joined] at j
    exact ⟨ha,hb,n,k,r,rfl,j⟩
  · rintro ⟨ha,hb,n,k,r,rfl,j⟩
    refine ⟨_,⟨ha,rfl⟩,⟨hb,n,k,r,rfl⟩,?_⟩
    rwa [(DeclBefore.spells_iff hb ..).mp r,joined]

theorem paths (x : Nominal.Request) (a : Request) (w : String) :
    w ∈ run x a ↔ ∃ b s du, Trace x a b s du w := by
  simp only [run,List.mem_flatMap,Trace]
  exact ⟨fun ⟨q,j,⟨b,s,d⟩,h,m⟩ => ⟨b,s,d,q,j,h,m⟩,
    fun ⟨b,s,d,q,j,h,m⟩ => ⟨q,j,(b,s,d),h,m⟩⟩

-- connects: Panini.Whole.DeclBefore | Panini.Whole.FordAdverb | outputs | Derive the actual affix and right context before checking the entire list, including all permitted alternatives.
theorem outputs (x : Nominal.Request) (a : Request) (b : String) (n : Count)
    (hb : BaseOf x.stem b) (hn : Numbered x.count n) (ha : Suitable a) :
    run x a = forms b x.gender x.cas n a.cue := by
  rw [run,right_eq,if_pos ha,DeclBefore.run_eq x b n hb hn]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,joined]

theorem exact (x : Nominal.Request) (a : Request) (w : String) :
    w ∈ run x a ↔ Suitable a ∧ ∃ b n, BaseOf x.stem b ∧ Numbered x.count n ∧
      w ∈ forms b x.gender x.cas n a.cue := by
  simp only [paths,history]
  constructor
  · rintro ⟨b,_,_,g,hb,n,hn,_,_,h⟩
    exact ⟨g,b,n,hb,hn,h⟩
  · rintro ⟨g,b,n,hb,hn,h⟩
    exact ⟨b,_,_,g,hb,n,hn,(DeclBefore.spells_iff hb ..).mpr rfl,rfl,h⟩

theorem progress (x : Nominal.Request) (a : Request) :
    run x a ≠ [] ↔ Suitable a ∧ Nominal.Domain x := by
  constructor
  · intro g
    obtain ⟨w,h⟩ := List.exists_mem_of_ne_nil _ g
    obtain ⟨p,b,n,t,k,_⟩ := (exact ..).mp h
    exact ⟨p,⟨b,t⟩,by cases n <;> simp [Numbered] at k <;> omega⟩
  · rintro ⟨p,⟨b,t⟩,k⟩
    have claim : ∃ n, Numbered x.count n := by
      match x.count, k with
      | 1, _ => exact ⟨.sg,rfl⟩
      | 2, _ => exact ⟨.du,rfl⟩
      | j+3, _ => exact ⟨.pl,Nat.le_add_left ..⟩
    obtain ⟨n,hn⟩ := claim
    rw [outputs x a b n t hn p]
    exact List.ne_nil_of_length_pos (DeclCode.sizes ..).2.1

theorem distinct (x : Nominal.Request) (a : Request) :
    (run x a).Nodup ∧ (run x a).length ≤ 2 := by
  by_cases g : run x a = []
  · simp [g]
  obtain ⟨w,h⟩ := List.exists_mem_of_ne_nil _ g
  obtain ⟨p,b,n,t,k,_⟩ := (exact ..).mp h
  rw [outputs x a b n t k p]
  exact ⟨(DeclCode.sizes ..).1,(DeclCode.sizes ..).2.2⟩

variable {I : Type} (p : Construction I)

def derive (i : Construction.Input I) (a : Request) :=
  (p.select i).flatMap fun y => (run y.2 a).map fun w => (y.1,w)

-- connects: Panini.Whole.Construction | Panini.Whole.DeclBefore | derive_iff | Case selection and the pre-pause nominal history must agree on the same number in every emitted pair.
theorem derive_iff (i : Construction.Input I) (a : Request) (d : Case) (n : Count) (w : String) :
    ((d,n),w) ∈ derive p i a ↔ Suitable a ∧ Numbered i.count n ∧
      p.permits i.context n d ∧ ∃ b, BaseOf i.stem b ∧ w ∈ forms b i.gender d n a.cue := by
  simp only [derive,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨z,x⟩,j,_,h,rfl,rfl⟩
    obtain ⟨_,k,f,rfl⟩ := (p.select_exact ..).mp j
    obtain ⟨r,b,m,t,l,y⟩ := (exact ..).mp h
    obtain rfl := Construction.number_unique k l
    exact ⟨r,k,f,b,t,y⟩
  · rintro ⟨r,k,f,b,t,y⟩
    exact ⟨((d,n),_),(p.select_exact ..).mpr ⟨⟨_,t⟩,k,f,rfl⟩,_,
      (exact ..).mpr ⟨r,b,n,t,k,y⟩,rfl,rfl⟩

end Panini.Whole.DeclContact
