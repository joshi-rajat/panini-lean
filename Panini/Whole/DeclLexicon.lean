import Panini.Whole.DeclState
import Panini.Whole.DeclInverse
import Panini.Whole.Nouns

/-!
# Stems and overt participants in a joined utterance

A reader may have a vocabulary and evidence about which arguments
were spoken. These are independent restrictions on DeclInverse.
They do not assert that Sanskrit requires an overt agent or object.

The entry includes gender and the final thematic a. Restore the
initial short a of a noninitial mention, already processed by its
left neighbour. We count readings of the words, so several reasons
for including the same entry in a vocabulary count only once.
-/

namespace Panini.Whole.DeclLexicon
open Batch Certified
open DeclChunk (Tag)
open DeclLine (Item)
open CaseAssignment (Role)
open Nouns (Entry)

abbrev Book := List Entry

def entry (first : Bool) (z : Tag) : Entry :=
  .ordinary (DeclLine.base first (z.item 0) ++ "a") z.gender

def entries : Bool → List Tag → Book
  | _,[] => []
  | first,z :: zs => entry first z :: entries false zs

def nouns : Bool → List Item → Book
  | _,[] => []
  | first,x :: xs =>
    .ordinary (DeclLine.base first x ++ "a") x.gender :: nouns false xs

theorem recover {zs : List Tag} {xs : List Item} (d : DeclRepresent.Matches zs xs)
    (first : Bool) : entries first zs = nouns first xs ∧ zs.map Tag.role = xs.map Item.role := by
  induction zs generalizing xs first with
  | nil => cases xs <;> simp_all [DeclRepresent.Matches,nouns,entries]
  | cons z zs ih =>
    cases xs with
    | nil => exact False.elim d
    | cons x xs =>
      obtain ⟨⟨b,g,r,_⟩,k⟩ := d
      obtain ⟨l,h⟩ := ih k false
      simp [nouns,entries,entry,DeclLine.base,Tag.item,b,g,r,l,h]

inductive Plan where
  | free
  | pair
  | core
  deriving DecidableEq, Repr

/-- The pair plan permits exactly the two participants. The core plan
allows additional mentions in any of the four other roles. -/
def Fits (p : Plan) (rs : List Role) :=
  p = .free ∨ (rs.count .agent = 1 ∧ rs.count .object = 1 ∧
    (p = .pair → ∀ r ∈ rs, r = .agent ∨ r = .object))

abbrev Need := Bool × Bool

def start : Need := (true,true)

def advance (p : Plan) (s : Need) (r : Role) : Option Need :=
  if p = .free then some s
  else match r with
  | .agent => if s.1 then some (false,s.2) else none
  | .object => if s.2 then some (s.1,false) else none
  | _ => if p = .pair then none else some s

def machine (b : Book) (p : Plan) : DeclState.Machine Tag Need where
  states := [start,(true,false),(false,true),(false,false)]
  covers := by rintro ⟨_|_,_|_⟩ <;> decide
  step := fun s first z => if entry first z ∈ b then advance p s z.role else none
  accept := fun s => p == .free || (!s.1 && !s.2)

def Required (p : Plan) (s : Need) (rs : List Role) :=
  p = .free ∨ (rs.count .agent = s.1.toNat ∧ rs.count .object = s.2.toNat ∧
    (p = .pair → ∀ r ∈ rs, r = .agent ∨ r = .object))

theorem update (p : Plan) (s : Need) (r : Role) (rs : List Role) :
    Required p s (r :: rs) ↔ ∃ t, advance p s r = some t ∧ Required p t rs := by
  by_cases f : p = .free
  · simp [Required,advance,f]
  cases r with
  | agent =>
    cases s with | mk a b =>
      cases a <;> simp [Required,advance,f,List.count_cons]
  | object =>
    cases s with | mk a b =>
      cases b <;> simp [Required,advance,f,List.count_cons]
  | _ =>
    by_cases h : p = .pair <;> simp [Required,advance,h,f,List.count_cons]

theorem criterion (b : Book) (p : Plan) (s : Need) (first : Bool) (zs : List Tag) :
    DeclState.allows (machine b p) s first zs = true ↔
      entries first zs ⊆ b ∧ Required p s (zs.map Tag.role) := by
  induction zs generalizing s first with
  | nil =>
    rcases s with ⟨_|_,_|_⟩ <;> simp [DeclState.allows,machine,Required,entries]
  | cons z zs ih =>
    rw [DeclState.allows,entries,List.cons_subset,List.map_cons,update]
    have eq : (machine b p).step s first z =
        if entry first z ∈ b then advance p s z.role else none := rfl
    rw [eq]
    by_cases h : entry first z ∈ b
    · cases a : advance p s z.role <;> simp [h,a,ih]
    · simp [h]

theorem allows (b : Book) (p : Plan) (zs : List Tag) :
    DeclState.allows (machine b p) start true zs = true ↔
      entries true zs ⊆ b ∧ Fits p (zs.map Tag.role) := criterion ..

end Panini.Whole.DeclLexicon
