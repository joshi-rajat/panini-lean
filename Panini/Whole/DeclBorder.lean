import Panini.Whole.DeclOrigins
import Panini.Whole.DeclRoles

/-!
# Locating one nominal boundary in the FordCatalog vocabulary

Use DeclOrigins' masculine convention and the full contact inventory
for all six roles, in either nasal environment. A later nominal has
already contributed its initial short a to the preceding contact.
The remaining body begins with d or v in this vocabulary. Thus the
next character, if present, distinguishes e from longer endings.

Compare the bases before inspecting the endings. The sole overlap of
a strict base extension with an ending is ākh plus āna against ākhān
plus an ending beginning with a. No masculine ending can spell that
residual a and stop at an admissible boundary. The roles themselves
can still be ambiguous.
-/

namespace Panini.Whole.DeclBorder

open Batch Grammar Certified
open B063 (Count)
open DeclChunk (Tag)
open CaseAssignment (Role)

def Label (first : Bool) (z : Tag) (s : String) :=
  DeclLexicon.entry first z ∈ DeclOrigins.book false ∧ DeclDigits.Allowed z s

def Next (p : List Char) := p = [] ∨ p.head? = some 'd' ∨ p.head? = some 'v'

instance (p : List Char) : Decidable (Next p) := by unfold Next; infer_instance

private def bases := FordCatalog.catalog.map fun s => s.data.dropLast

private def onset (first : Bool) : List Char := if first then [] else ['a']

private theorem lexical {first : Bool} {z : Tag} {s : String} (h : Label first z s) :
    onset first ++ z.body.data ∈ bases ∧ z.gender = .masc := by
  have e := h.1
  rw [DeclOrigins.vocabulary] at e
  obtain ⟨b,hb,hz⟩ := List.mem_map.mp e
  obtain ⟨rfl,g⟩ := Nouns.Entry.ordinary.inj hz
  refine ⟨List.mem_map.mpr ⟨_,hb,?_⟩,g.symm⟩
  rw [String.data_append]
  change (_ ++ ['a']).dropLast = _
  rw [List.dropLast_concat]
  cases first <;> rfl

theorem masculine {first : Bool} {z : Tag} {s : String} (h : Label first z s) :
    z.gender = .masc := (lexical h).2

private theorem initials : ∀ b ∈ bases, b.head? = some 'a' →
    b.tail.head? = some 'd' ∨ b.tail.head? = some 'v' := by
  rw [bases,FordCatalog.inventory.1]
  decide +kernel

theorem medial {z : Tag} {s : String} {p : List Char} (a : Label false z s) :
    Next ((z.body ++ s).data ++ p) := by
  have h : z.body.data.head? = some 'd' ∨ z.body.data.head? = some 'v' :=
    initials _ (lexical a).1 rfl
  rw [String.data_append]
  cases e : z.body.data with
  | nil => simp [e] at h
  | cons c cs => exact Or.inr (e ▸ h : (c :: cs).head? = some 'd' ∨ (c :: cs).head? = some 'v')

/-- The generators need only be covered by this small list. -/
private def endings := ["o","ama","āva","āya","āa","āna","eṇā","enā","āyā",
  "āda","e","ābhyāma","ayora","aira","ebhyo","eṣva","eṣua"].map String.data

private theorem cover (live : Bool) (r : Role) (n : Count) :
    ∀ s ∈ DeclCode.core live .masc (DeclParty.row r) n, s.data ∈ endings := by
  cases live <;> cases r <;> cases n <;> decide +kernel

private theorem ending {first : Bool} {z : Tag} {s : String} (h : Label first z s) :
    s.data ∈ endings := by
  obtain ⟨live,k⟩ := h.2
  rw [masculine h] at k
  exact cover live _ _ _ k

private def extensions := ["ik","ikavak","an","ān","ar","anik","anikavak","avak"].map String.data

private theorem strict : ∀ b ∈ bases, ∀ c ∈ bases, b <+: c → b ≠ c →
    c.drop b.length ∈ extensions := by
  rw [bases,FordCatalog.inventory.1]
  decide +kernel

private theorem only_overlap : ∀ r ∈ extensions, ∀ s ∈ endings,
    (r <+: s ∨ s <+: r) → r = ['ā','n'] ∧ s = ['ā','n','a'] := by
  decide +kernel

private def meets (x y : List Char) :=
  (x <+: y ∧ Next (y.drop x.length)) ∨ (y <+: x ∧ Next (x.drop y.length))

private instance (x y : List Char) : Decidable (meets x y) := by unfold meets; infer_instance

private theorem separate : ∀ s ∈ endings, ∀ t ∈ endings, meets s t → s = t := by
  decide +kernel

private theorem residual : ∀ t ∈ endings, ¬ meets ['a'] t := by decide +kernel

private theorem comparable {x y p q : List Char} (h : x ++ p = y ++ q) :
    x <+: y ∨ y <+: x :=
  List.prefix_or_prefix_of_prefix (List.prefix_append x p) ⟨_,h.symm⟩

private theorem leftover {x y p q : List Char} (h : x ++ p = y ++ q)
    (hp : Next p) (k : x <+: y) : Next (y.drop x.length) := by
  obtain ⟨r,rfl⟩ := k
  rw [List.drop_left]
  rw [List.append_assoc] at h
  rw [List.append_cancel_left h] at hp
  cases r with
  | nil => exact .inl rfl
  | cons c cs => simpa [Next] using hp

private theorem joined {x y p q : List Char} (h : x ++ p = y ++ q)
    (hp : Next p) (hq : Next q) : meets x y := by
  rcases comparable h with k|k
  · exact .inl ⟨k,leftover h hp k⟩
  · exact .inr ⟨k,leftover h.symm hq k⟩

private theorem no_extension {x y s t p q : List Char} (hx : x ∈ bases) (hy : y ∈ bases)
    (hs : s ∈ endings) (ht : t ∈ endings) (h : x ++ (s ++ p) = y ++ (t ++ q))
    (hp : Next p) (hq : Next q) (k : x <+: y) : x = y := by
  by_cases e : x = y
  · exact e
  have f := strict x hx y hy k e
  obtain ⟨r,rfl⟩ := k
  rw [List.drop_left] at f
  rw [List.append_assoc] at h
  have g := List.append_cancel_left h
  obtain ⟨rfl,rfl⟩ := only_overlap r f s hs (comparable g.symm)
  have a : ['a'] ++ p = t ++ q := (List.cons.inj (List.cons.inj g).2).2
  exact (residual t ht (joined a hp hq)).elim

private theorem boundary {first : Bool} {z y : Tag} {s t : String} {p q : List Char}
    (a : Label first z s) (b : Label first y t)
    (h : (z.body ++ s).data ++ p = (y.body ++ t).data ++ q)
    (hp : Next p) (hq : Next q) : z.body = y.body ∧ s = t ∧ p = q := by
  have l := (lexical a).1
  have r := (lexical b).1
  have hs := ending a
  have ht := ending b
  have h' : (onset first ++ z.body.data) ++ (s.data ++ p) =
      (onset first ++ y.body.data) ++ (t.data ++ q) := by
    simp only [String.data_append,List.append_assoc] at h ⊢
    exact congrArg (onset first ++ ·) h
  have e : onset first ++ z.body.data = onset first ++ y.body.data := by
    rcases comparable h' with k|k
    · exact no_extension l r hs ht h' hp hq k
    · exact (no_extension r l ht hs h'.symm hq hp k).symm
  rw [e] at h'
  have g := List.append_cancel_left h'
  have d := separate _ hs _ ht (joined g hp hq)
  rw [d] at g
  exact ⟨String.ext (List.append_cancel_left e),String.ext d,List.append_cancel_left g⟩

/-- Equality of the unsegmented output forces the headword, ending,
number and remaining input to agree at this position. -/
-- connects: Panini.Whole.DeclOrigins | Panini.Whole.DeclRoles | split | A bound on the next initial eliminates false cuts in the lexical inventory, so the masculine ending determines the number.
theorem split {first : Bool} {z y : Tag} {s t : String} {p q : List Char}
    (a : Label first z s) (b : Label first y t)
    (h : (z.body ++ s).data ++ p = (y.body ++ t).data ++ q) (hp : Next p) (hq : Next q) :
    z.body = y.body ∧ s = t ∧ z.num = y.num ∧ p = q := by
  obtain ⟨u,rfl,v⟩ := boundary a b h hp hq
  exact ⟨u,rfl,DeclRoles.same_number (masculine a) (masculine b) a.2 b.2,v⟩

/-- Dropping the next-initial condition would allow a false border
between two different headwords and different numbers. -/
example :
    Label true ⟨"ākh",.masc,.object,.pl⟩ "āna" ∧
    Label true ⟨"ākhān",.masc,.object,.sg⟩ "ama" ∧
    ("ākh" ++ "āna").data ++ ['m','a'] = ("ākhān" ++ "ama").data ++ [] ∧
    ¬ Next ['m','a'] := by
  refine ⟨⟨?_,false,List.mem_cons_self⟩,⟨?_,false,List.mem_cons_self⟩,rfl,by decide⟩ <;>
    rw [DeclOrigins.vocabulary,FordCatalog.inventory.1] <;> decide +kernel

end Panini.Whole.DeclBorder
