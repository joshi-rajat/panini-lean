import Panini.Whole.DeclOrigins
import Panini.Whole.DeclProgram
import Panini.Whole.DeclBound

/-!
# Retaining the realized ending of each recovered noun

Work in the 28-entry inventory of DeclOrigins. The additional field
stores the contribution from the end of the base through contact with
the following short a. No cut or ending is supplied to the reader.
-/

namespace Panini.Whole.DeclSpans
open Batch Certified
open B063 (Count)
open DeclChunk (Tag)
open DeclLexicon (entry entries machine start Plan)
open DeclOrigins (book)
open Sight (Event)
open DrinkGrade (Cue)

abbrev Line := List (Tag × String)

def tags (xs : Line) := xs.map Prod.fst

def Fits (m : Count) : Bool → String → Line → Prop
  | _,u,[] => u = ""
  | first,u,(z,s) :: xs =>
    entry first z ∈ book false ∧ z ∈ DeclChunk.read m first (z.body ++ s) ∧
      ∃ r, u = z.body ++ s ++ r ∧ Fits m false r xs

theorem unfold_one {z : Tag} {m : Count} {first : Bool} {s : String}
    (h : z ∈ DeclChunk.read m first (z.body ++ s)) : DeclDigits.Allowed z s := by
  obtain ⟨t,g,e,_⟩ := DeclBound.chunk h
  have q := congrArg String.data e
  simp only [String.data_append] at q
  have f : s = t := String.ext (List.append_cancel_left q)
  exact f.symm ▸ g

theorem masculine {first : Bool} {z : Tag} (h : entry first z ∈ book false) :
    z.gender = .masc := by
  obtain ⟨_,_,_,e,_⟩ := (DeclOrigins.member ..).mp h
  exact (Nouns.Entry.ordinary.inj e).2

theorem sound {m : Count} {first : Bool} {u : String} {xs : Line} (h : Fits m first u xs) :
    tags xs ∈ DeclListen.blocks m first u ∧ entries first (tags xs) ⊆ book false := by
  induction xs generalizing first u with
  | nil => exact ⟨(DeclListen.empty ..).mpr h,List.nil_subset _⟩
  | cons v xs ih =>
    obtain ⟨z,s⟩ := v
    obtain ⟨g,a,r,rfl,t⟩ := h
    obtain ⟨l,k⟩ := ih t
    exact ⟨(DeclListen.cons ..).mpr ⟨_,_,rfl,a,l⟩, List.cons_subset.mpr ⟨g,k⟩⟩

theorem restore {m : Count} {first : Bool} {u : String} {zs : List Tag}
    (h : zs ∈ DeclListen.blocks m first u) (v : entries first zs ⊆ book false) :
    ∃ xs : Line, Fits m first u xs ∧ zs = tags xs := by
  induction zs generalizing first u with
  | nil => exact ⟨[],(DeclListen.empty ..).mp h,rfl⟩
  | cons z zs ih =>
    rw [entries,List.cons_subset] at v
    obtain ⟨p,r,rfl,b,k⟩ := (DeclListen.cons ..).mp h
    obtain ⟨s,_,rfl,_⟩ := DeclBound.chunk b
    obtain ⟨xs,l,rfl⟩ := ih k v.2
    exact ⟨(z,s) :: xs,⟨v.1,b,r,rfl,l⟩,rfl⟩

theorem populated {m : Count} {first : Bool} {u : String} {xs : Line}
    (h : Fits m first u xs) : tags xs ≠ [] ↔ u ≠ "" := by
  have b := (sound h).1
  constructor
  · rintro d rfl
    exact d (List.mem_singleton.mp b)
  · rintro d e
    rw [e] at b
    exact d ((DeclListen.empty ..).mp b)

def read (p : Plan) (w : String) := DeclQuery.read (machine (book false) p) start w

theorem read_iff (p : Plan) (w : String) (zs : List Tag) (q : Cue) (e : Event) (m : Count) :
    (zs,q,e,m) ∈ read p w ↔ DeclLexicon.Fits p (zs.map Tag.role) ∧
      ∃ u xs, DeclListen.header w = some (u,q,e,m) ∧ u ≠ "" ∧
        Fits m true u xs ∧ zs = tags xs := by
  simp only [read,DeclQuery.read,List.mem_filter,DeclLexicon.allows,DeclListen.read_iff]
  constructor
  · rintro ⟨⟨ne,u,k,h⟩,v,f⟩
    obtain ⟨xs,a,rfl⟩ := restore h v
    exact ⟨f,u,xs,(DeclListen.header_iff ..).mpr k,(populated a).mp ne,a,rfl⟩
  · rintro ⟨f,u,xs,k,ne,a,rfl⟩
    obtain ⟨h,v⟩ := sound a
    exact ⟨⟨(populated a).mpr ne,u,(DeclListen.header_iff ..).mp k,h⟩,v,f⟩

/-- The analysis from a complete scene retains an ending for each
mention even when several endings share one role or one spelling. -/
-- connects: Panini.Whole.DeclProgram | Panini.Whole.DeclBound | cuts | The ordered cuts of a lexical reading carry actual ending evidence through the full clause.
theorem cuts (p : Plan) (t : Tense.Calendar) (ht : Tense.Present t) (w : String)
    (zs : List Tag) (q : Cue) (e : Event) (m : Count) :
    (∃ y : DeclProgram.Input, y.time = t ∧ DeclProgram.interpretation y zs q e m ∧
        ∀ order, DeclProgram.Scheduled y order →
          w ∈ DeclProgram.run (book false) p y order) ↔
      DeclLexicon.Fits p (zs.map Tag.role) ∧
      ∃ u xs, DeclListen.header w = some (u,q,e,m) ∧ u ≠ "" ∧
        Fits m true u xs ∧ zs = tags xs := by
  rw [← DeclProgram.inverse _ _ t ht,← read_iff]
  simp only [read,DeclProgram.get,DeclQuery.at_index,List.mem_iff_getElem?]

end Panini.Whole.DeclSpans
