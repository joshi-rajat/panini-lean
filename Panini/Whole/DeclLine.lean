import Panini.Whole.DeclOpen
import Panini.Whole.DeclPhones
import Panini.Whole.DeclClause

/-!
# A finite list of overt arguments, an adverb and a finite verb

The first noun has an arbitrary regular short-a base. Every additional
noun begins with the short a processed by the noun to its left. Store
the rest of its base in the item. Finish from right to left, passing
the actual remaining sounds of the entire continuation. The first
noun is overt. No bound is put on the number of additional mentions.

All mentions share the same event and agent. This level checks each
mention against that agent. It permits repeated mentions, without an
additional global test of coreference, valency or word order. The
internal bases use the DeclPhones alphabet. The first base only needs
the ordinary IAST stem test. The final adverb and verb use the same
conventions as DeclClause.
-/
namespace Panini.Whole.DeclLine
open Batch Grammar Certified
open CaseAssignment (Role)
open Personal (Party)
open Paradigm (Gender)
open B063 (Count)
open DrinkGrade (Cue)
open DeclOpen (Piece)

structure Frame where
  event : Nat
  actor : Party
  deriving DecidableEq, Repr

structure Item where
  focus : Party
  role : Role
  body : String
  gender : Gender
  deriving DecidableEq

def view (f : Frame) (x : Item) : DeclParty.View := ⟨f.event,f.actor,x.focus,x.role⟩

def base (first : Bool) (x : Item) :=
  if first then x.body else "a" ++ x.body

def Good (f : Frame) (first : Bool) (x : Item) :=
  DeclParty.Coherent (view f x) ∧
  Nominal.BaseOf (base first x ++ "a") (base first x) ∧
  (first = false → BodyCount.known x.body = true)

def Segment (f : Frame) (first : Bool) (x : Item) (s : String) :=
  Piece (view f x) (base first x) x.gender s ∧
  (first = false → BodyCount.known x.body = true)

theorem ready (f : Frame) (first : Bool) (x : Item) :
    (∃ s, Segment f first x s) ↔ Good f first x := by
  simp only [Segment,exists_and_right,DeclOpen.inhabited,Good,and_assoc]

def remove (first : Bool) (w : String) := if first then w else String.mk w.data.tail

theorem remove_a (first : Bool) (x : Item) (s t : String) :
    remove first (base first x ++ s ++ t) = x.body ++ s ++ t := by
  cases first
  · apply String.ext
    simp [remove,base,String.data_append]
  · rfl

/-- The right input here is the remainder after the identified short a.
The scan decides whether it can be delivered as phones. -/
def add (f : Frame) (first : Bool) (x : Item) (tail : String) : List String :=
  if first || BodyCount.known x.body then
    (DeclPhones.choose tail).toList.flatMap fun t =>
      (DeclOpen.run (view f x) (base first x) x.gender t).map (remove first)
  else []

theorem item (f : Frame) (first : Bool) (x : Item) (t w : String) :
    w ∈ add f first x t ↔ BodyCount.known t = true ∧
      ∃ s, Segment f first x s ∧ w = x.body ++ s ++ t := by
  have guard : (first || BodyCount.known x.body) = true ↔
      (first = false → BodyCount.known x.body = true) := by cases first <;> simp
  simp only [add,List.mem_ite_nil_right,guard,List.mem_flatMap,Option.mem_toList,
    List.mem_map,DeclOpen.exact]
  constructor
  · rintro ⟨g,z,p,_,⟨s,h,rfl⟩,rfl⟩
    have a := DeclPhones.spell p
    exact ⟨(DeclPhones.exists_iff _).mp (by rw [p]; rfl),s,⟨h,g⟩,
      by rw [remove_a,a]⟩
  · rintro ⟨k,s,⟨h,g⟩,rfl⟩
    obtain ⟨z,p⟩ := Option.isSome_iff_exists.mp ((DeclPhones.exists_iff ..).mpr k)
    exact ⟨g,z,p,_,⟨s,h,rfl⟩,by rw [remove_a,DeclPhones.spell p]⟩

def join (f : Frame) (q : Cue) : Bool → List Item → List String
  | _,[] => [DrinkGrade.tail q]
  | first,x :: xs => (join f q false xs).flatMap (add f first x)

/-- A separate account of the entire result by its successive pieces. -/
def Pieces (f : Frame) (q : Cue) : Bool → List Item → String → Prop
  | _,[],w => w = DrinkGrade.tail q
  | first,x :: xs,w =>
    ∃ s t, Segment f first x s ∧ Pieces f q false xs t ∧ w = x.body ++ s ++ t

theorem encoded {f : Frame} {q : Cue} {xs : List Item} {w : String}
    (h : Pieces f q false xs w) : BodyCount.known w = true := by
  induction xs generalizing w with
  | nil => rw [Pieces] at h; exact h.symm ▸ DeclPhones.tail_known q
  | cons x xs ih =>
    rw [Pieces] at h
    obtain ⟨_,t,⟨⟨_,_,_,_,j⟩,g⟩,b,rfl⟩ := h
    simp only [DeclPhones.known_append,g rfl,DeclPhones.core_known j,ih b,Bool.and_self]

-- connects: Panini.Whole.DeclPhones | Panini.Whole.DeclOpen | exact | The sounds emitted at every inner contact provide the full input to the next outer one.
theorem exact (f : Frame) (q : Cue) (first : Bool) (xs : List Item) (w : String) :
    w ∈ join f q first xs ↔ Pieces f q first xs w := by
  induction xs generalizing w first with
  | nil => simp [join,Pieces]
  | cons x xs ih =>
    rw [join,List.mem_flatMap,Pieces]
    constructor
    · rintro ⟨t,k,h⟩
      obtain ⟨_,s,p,e⟩ := (item ..).mp h
      exact ⟨s,t,p,(ih ..).mp k,e⟩
    · rintro ⟨s,t,p,k,e⟩
      exact ⟨_,(ih ..).mpr k,(item ..).mpr ⟨encoded k,s,p,e⟩⟩

theorem continue_at {f : Frame} {q : Cue} {x : Item} {xs : List Item} {t : String}
    (k : t ∈ join f q false xs) (first : Bool) :
    add f first x t ≠ [] ↔ Good f first x := by
  rw [← ready]
  constructor
  · intro h
    obtain ⟨_,m⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨_,s,p,_⟩ := (item ..).mp m
    exact ⟨s,p⟩
  · rintro ⟨s,p⟩
    exact List.ne_nil_of_mem ((item ..).mpr ⟨encoded ((exact ..).mp k),s,p,rfl⟩)

def Valid (f : Frame) : Bool → List Item → Prop
  | _,[] => True
  | first,x :: xs => Good f first x ∧ Valid f false xs

theorem progress (f : Frame) (q : Cue) (first : Bool) (xs : List Item) :
    join f q first xs ≠ [] ↔ Valid f first xs := by
  induction xs generalizing first with
  | nil => simp [join,Valid]
  | cons x xs ih =>
    rw [join,Valid]
    constructor
    · intro h
      obtain ⟨_,m⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨t,k,l⟩ := List.mem_flatMap.mp m
      exact ⟨(continue_at k first).mp (List.ne_nil_of_mem l),(ih _).mp (List.ne_nil_of_mem k)⟩
    · rintro ⟨hx,hs⟩
      obtain ⟨_,k⟩ := List.exists_mem_of_ne_nil _ ((ih _).mpr hs)
      obtain ⟨_,j⟩ := List.exists_mem_of_ne_nil _ ((continue_at k first).mpr hx)
      exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨_,k,j⟩)

def run (f : Frame) (x : Item) (xs : List Item) (a : FordAdverb.Request)
    (e : Sight.Event) (t : Tense.Calendar) :=
  (DeclContact.right a).flatMap fun q =>
    (VowelVerb.run e t f.actor.id f.actor.count).flatMap fun v =>
      (join f q true (x :: xs)).map (· ++ v)

-- connects: Panini.Whole.DeclOpen | Panini.Whole.VerbTail | complete | One observed finite word must express the same agent at every supplied nominal occurrence.
theorem complete (f : Frame) (x : Item) (xs : List Item) (a : FordAdverb.Request)
    (e : Sight.Event) (t : Tense.Calendar) (w : String) :
    w ∈ run f x xs a e t ↔ FordAdverb.Suitable a ∧ Tense.Present t ∧
      ∃ p m, Nominal.Numbered f.actor.count m ∧ VerbTail.read w = some (p,e,m) ∧
        Pieces f a.cue true (x :: xs) p := by
  simp only [run,DeclContact.right_eq,List.mem_flatMap,List.mem_ite_nil_right,
    List.mem_singleton,VowelVerb.run_iff,VowelVerb.parse_iff,List.mem_map,exact,
    VerbTail.read_iff]
  constructor
  · rintro ⟨_,⟨a1,rfl⟩,_,⟨k,m,h,rfl⟩,p,g,rfl⟩
    exact ⟨a1,k,p,m,h,rfl,g⟩
  · rintro ⟨a1,k,p,m,h,rfl,g⟩
    exact ⟨_,⟨a1,rfl⟩,_,⟨k,m,h,rfl⟩,p,g,rfl⟩

end Panini.Whole.DeclLine
