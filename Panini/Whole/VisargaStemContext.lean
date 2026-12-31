import Panini.Whole.VisargaStemReader

/-!
# Carry case evidence through the wider spelling interface

The parser has no vocabulary input. At most the same eighteen entries
are inspected regardless of the length of the given form.
-/

namespace Panini.Whole.VisargaStem
open Batch Integration Grammar
open Nouns (Entry Context Request History Path)
open B063 (Case Count)

variable {I : Type} (p : Construction I)

def derives (s : Bool) (x : Context I) : List (Path × String) :=
  (NumberCase.number? x.count).toList.flatMap fun n =>
    (p.rows x.facts (Roles.nominalCount n)).flatMap fun c =>
      ((inflect s).run (x.ask c)).map fun (h,w) => (((c,n),x.ask c,h),w)

def Licensed (x : Context I) (t : Path) (w : String) :=
  Nominal.Numbered x.count t.1.2 ∧ p.permits x.facts t.1.2 t.1.1 ∧
    t.2.1 = x.ask t.1.1 ∧ Legal t.2.1 t.2.2 w

theorem full (s : Bool) (x : Context I) (t : Path) (w : String) :
    (t,w) ∈ derives p s x ↔ Licensed p x t w := by
  obtain ⟨⟨c,n⟩,y,h⟩ := t
  simp only [derives,List.mem_flatMap,List.mem_map,Option.mem_toList,Option.mem_def,
    Nominal.column,p.exactRows,Prod.mk.injEq,Licensed]
  constructor
  · rintro ⟨_,a,_,b,⟨_,_⟩,j,⟨⟨rfl,rfl⟩,rfl,rfl⟩,rfl⟩
    exact ⟨a,b,rfl,(exact ..).mp j⟩
  · rintro ⟨a,b,rfl,l⟩
    exact ⟨_,a,_,b,(h,w),(exact ..).mpr l,⟨⟨rfl,rfl⟩,rfl,rfl⟩,rfl⟩

def Valid (x : Context I) :=
  Available x.noun ∧ ∃ n c, Nominal.Numbered x.count n ∧ p.permits x.facts n c

theorem each (s : Bool) (x : Context I) (n : Count) (c : Case)
    (a : Available x.noun) (k : Nominal.Numbered x.count n) (l : p.permits x.facts n c) :
    ∃ h w, (((c,n),x.ask c,h),w) ∈ derives p s x ∧ Nouns.citation h = B063.sup c n := by
  obtain ⟨h,w,f⟩ := ((inflect s).progress (x.ask c)).mp
    ⟨a,(Alternating.has_number _).mpr ⟨n,k⟩⟩
  exact ⟨h,w,(full ..).mpr ⟨k,l,rfl,f⟩,issued _ _ _ _ k f⟩

def contextual (s : Bool) : Pass (Context I) Path String where
  accepts := Valid p
  allows := Licensed p
  run := derives p s
  checked := full p s
  progress x := by
    constructor
    · rintro ⟨a,n,c,b,f⟩
      obtain ⟨h,w,d,_⟩ := each p s x n c a b f
      exact ⟨_,_,(full ..).mp d⟩
    · rintro ⟨⟨⟨c,n⟩,y,h⟩,w,b,f,e,l⟩
      change y = x.ask c at e
      subst y
      exact ⟨(((inflect s).progress (x.ask c)).mpr ⟨h,w,l⟩).1,n,c,b,f⟩

def resolve (i : I) (w : String) :=
  (identify w).filter fun r => (p.rows i (Roles.nominalCount r.2.2)).contains r.2.1

theorem resolve_iff (i : I) (w : String) (e : Entry) (c : Case) (n : Count) :
    (e,c,n) ∈ resolve p i w ↔ (c,n) ∈ analyze e w ∧ p.permits i n c := by
  simp [resolve,readings,p.exactRows]

theorem every (s : Bool) (x : Context I) (c : Case) (n : Count) (w : String) :
    (∃ h, (((c,n),x.ask c,h),w) ∈ derives p s x) ↔
      Nominal.Numbered x.count n ∧ (x.noun,c,n) ∈ resolve p x.facts w := by
  rw [resolve_iff]
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨a,l,_,f⟩ := (full ..).mp k
    have v := ((inflect s).realizes (x.ask c) w).mpr ⟨h,f⟩
    obtain ⟨m,b,t⟩ := (reverse ..).mp v
    obtain rfl := Construction.number_unique a b
    exact ⟨a,t,l⟩
  · rintro ⟨a,t,l⟩
    have v := (reverse s (x.ask c) w).mpr ⟨n,a,t⟩
    obtain ⟨h,f⟩ := ((inflect s).realizes ..).mp v
    exact ⟨h,(full ..).mpr ⟨a,l,rfl,f⟩⟩

theorem preserved (i : I) (w : String) (h : Unknown.identify w ≠ []) :
    resolve p i w = Unknown.resolve p i w := by
  rw [resolve,conservative w h]
  rfl

end Panini.Whole.VisargaStem
