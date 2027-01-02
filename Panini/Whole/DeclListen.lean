import Panini.Whole.VowelPrint
import Panini.Whole.DeclChunk
import Panini.Whole.DeclChartUnique
import Panini.Whole.DeclProduct

/-!
# Listen to an unspaced argument list without its length

Recover the paused verb, then the surviving tail of the adverb.
The initial a of the adverb has already contributed to the preceding
junction. The remaining substring is divided into nonempty spans.
Each span includes the contribution of the following short a. The
first span alone must include its own initial sound. Its meaning
therefore uses the first-word version of the scanner.

A result records the grammatical numbers, without individual identities
or exact plural populations. It requires at least one nominal.
-/
namespace Panini.Whole.DeclListen
open Batch
open B063 (Count)
open Sight (Event)
open DrinkGrade (Cue tail)
open DeclChunk (Tag)
open VowelWritten (strip strip_iff)

def right (p : String) : Option (String × Cue) :=
  let q := VowelPrint.cueOf p
  (strip p (tail q)).map (·,q)

theorem right_iff (p u : String) (q : Cue) : right p = some (u,q) ↔ p = u ++ tail q := by
  rw [right]
  simp only [Option.map_eq_some',Prod.mk.injEq,strip_iff]
  constructor
  · rintro ⟨_,e,rfl,rfl⟩
    exact e.symm
  · rintro rfl
    have e : VowelPrint.cueOf (u ++ tail q) = q := by
      rw [VowelPrint.cueOf,String.data_append,List.reverse_append]
      cases q <;> rfl
    exact ⟨_,by rw [e],rfl,e⟩

abbrev Header := String × Cue × Event × Count

def header (w : String) : Option Header :=
  (VerbTail.read w).bind fun z => (right z.1).map fun y => (y.1,y.2,z.2)

theorem header_iff (w u : String) (q : Cue) (e : Event) (m : Count) :
    header w = some (u,q,e,m) ↔
      VerbTail.read w = some (u ++ tail q,e,m) := by
  simp only [header,Option.bind_eq_some,Option.map_eq_some',Prod.mk.injEq]
  constructor
  · rintro ⟨⟨p,y,k⟩,h,⟨z,b⟩,r,rfl,rfl,f⟩
    cases f
    rw [← (right_iff ..).mp r]
    exact h
  · exact fun h => ⟨(_,e,m),h,(u,q),(right_iff ..).mpr rfl,rfl,rfl,rfl⟩

def blocks (m : Count) (first : Bool) (u : String) :=
  DeclChart.read (DeclChunk.read m) first u.data

theorem empty (m : Count) (first : Bool) (u : String) :
    [] ∈ blocks m first u ↔ u = "" := by
  rw [blocks,DeclChart.empty]
  exact ⟨fun h => String.ext h,fun e => by rw [e]⟩

theorem cons (m : Count) (first : Bool) (u : String) (z : Tag) (zs : List Tag) :
    z :: zs ∈ blocks m first u ↔ ∃ w t : String, u = w ++ t ∧
      z ∈ DeclChunk.read m first w ∧ zs ∈ blocks m false t := by
  rw [blocks,DeclChart.cons]
  constructor
  · rintro ⟨p,t,_,e,h,r⟩
    exact ⟨String.mk p,String.mk t,String.ext (by simpa using e),h,r⟩
  · rintro ⟨w,t,rfl,h,r⟩
    exact ⟨w.data,t.data,fun eq => DeclChunk.nonempty h (String.ext eq),
      String.data_append ..,h,r⟩

theorem exclusive (m : Count) (first : Bool) (p q : List Char) (z : Tag)
    (a : z ∈ DeclChunk.read m first (String.mk p))
    (b : z ∈ DeclChunk.read m first (String.mk q)) (h : p <+: q) : p = q := by
  obtain ⟨s,⟨⟨_,_,n,k,r⟩,_⟩,e⟩ := (DeclChunk.exact _ _ _ _ 0).mp a
  obtain ⟨t,⟨⟨_,_,n',k',r'⟩,_⟩,f⟩ := (DeclChunk.exact _ _ _ _ 0).mp b
  obtain rfl := Construction.number_unique k k'
  obtain ⟨v,j⟩ := h
  have l : z.body ++ s ++ String.mk v = z.body ++ t ++ "" := by
    rw [← e,← f,String.append_empty]
    exact String.ext (by simpa using j)
  obtain ⟨rfl,_⟩ := DeclProduct.recover r r' l
  exact String.mk.inj (e.trans f.symm)

theorem no_repeats (m : Count) (first : Bool) (u : String) : (blocks m first u).Nodup :=
  DeclChartUnique.unique _ (DeclChunk.nodup m) (exclusive m) first u.data

abbrev Reading := List Tag × Cue × Event × Count

def read (w : String) : List Reading :=
  (header w).toList.flatMap fun h =>
    if h.1 = "" then [] else (blocks h.2.2.2 true h.1).map (·,h.2)

theorem read_iff (w : String) (zs : List Tag) (q : Cue) (e : Event) (m : Count) :
    (zs,q,e,m) ∈ read w ↔ zs ≠ [] ∧ ∃ u,
      VerbTail.read w = some (u ++ tail q,e,m) ∧ zs ∈ blocks m true u := by
  simp only [read,List.mem_flatMap,Option.mem_toList,List.mem_ite_nil_left,
    List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u,a,b,c⟩,h,ne,_,k,rfl,f⟩
    cases f
    exact ⟨fun j => ne ((empty ..).mp (j ▸ k)),u,(header_iff ..).mp h,k⟩
  · rintro ⟨ne,u,p,h⟩
    refine ⟨(u,q,e,m),(header_iff ..).mpr p,?_,_,h,rfl,rfl⟩
    intro j
    change u = "" at j
    rw [j] at h
    exact ne (List.mem_singleton.mp h)

theorem distinct (w : String) : (read w).Nodup := by
  unfold read
  cases header w with
  | none => simp
  | some p =>
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    split
    · simp
    · exact List.pairwise_map.mpr ((no_repeats ..).imp fun ne h => ne (congrArg Prod.fst h))

theorem bound {w : String} {zs : List Tag} {q : Cue} {e : Event} {m : Count}
    (h : (zs,q,e,m) ∈ read w) :
    0 < zs.length ∧ zs.length + (tail q).data.length + (Sight.finite e m).data.length ≤
      w.data.length := by
  obtain ⟨ne,u,p,k⟩ := (read_iff ..).mp h
  rw [(VerbTail.read_iff ..).mp p,String.data_append,String.data_append,
    List.length_append,List.length_append]
  exact ⟨List.length_pos_iff.mpr ne,Nat.add_le_add_right
    (Nat.add_le_add_right (DeclChart.positive _ _ _ _ k) _) _⟩

end Panini.Whole.DeclListen
