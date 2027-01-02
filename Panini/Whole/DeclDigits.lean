import Panini.Whole.DeclChunk

/-!
# One ternary digit per written character of a nominal ending

Use the six roles of DeclChunk and every short-a contact spelling in
DeclCode, allowing either retroflexion environment. Only the ending is
encoded here. The decoder has both the written characters and the digits.

In particular, the masculine nominative singular o can also be the last
letter of the dative or ablative plural ebhyo. Give those two endings
different last digits. In the other cells a gender digit and, where
needed, a role digit separate the readings of a shared spelling.
No ending finishes in 2, leaving that digit available for body characters.
-/

namespace Panini.Whole.DeclDigits
open Batch Grammar Certified
open B063 (Count)
open Paradigm (Gender)
open CaseAssignment (Role)
open DeclChunk (Tag)

def Allowed (z : Tag) (s : String) : Prop :=
  ∃ live, s ∈ DeclCode.core live z.gender (DeclParty.row z.role) z.num

private def gender : Gender → Fin 3
  | .masc => 0
  | .neuter => 1

private def kind : Role → Fin 3
  | .agent | .instrument | .locus => 0
  | .object | .recipient => 1
  | .source => 2

def code (z : Tag) (s : String) : List (Fin 3) :=
  if s = "o" then [0]
  else if s = "ebhyo" then [2,2,gender z.gender,kind z.role,1]
  else if s = "e" then [gender z.gender]
  else List.replicate (s.data.length - 2) 2 ++ [kind z.role,gender z.gender]

theorem ending (z : Tag) (s : String) : ∃ a d, code z s = a ++ [d] ∧ d ≠ 2 := by
  have h : gender z.gender ≠ 2 := by cases z.gender <;> decide
  unfold code
  split
  · exact ⟨[],0,rfl,by decide⟩
  split
  · exact ⟨[2,2,gender z.gender,kind z.role],1,rfl,by decide⟩
  split
  · exact ⟨[],_,rfl,h⟩
  · exact ⟨List.replicate (s.data.length - 2) 2 ++ [kind z.role],_,by rw [List.append_assoc]; rfl,h⟩

/- The finite check forgets the body but never assumes a bound on its length. -/
private def strip (z : Tag) : Tag := {z with body := ""}

private def slots : List Tag :=
  [Gender.masc,.neuter].flatMap fun g =>
    [Role.agent,.object,.instrument,.recipient,.source,.locus].flatMap fun r =>
      [Count.sg,.du,.pl].map fun n => ⟨"",g,r,n⟩

private def keys : List (Tag × String) :=
  slots.flatMap fun z =>
    let endings (live : Bool) := DeclCode.core live z.gender (DeclParty.row z.role) z.num
    (Unknown.unique (endings false ++ endings true)).map fun s => (z,s)

variable {z z' : Tag} {s t : String}

private theorem covers (hs : Allowed z s) : (strip z,s) ∈ keys := by
  have hz : strip z ∈ slots := by
    rcases z with ⟨_,g,r,n⟩
    change Tag.mk "" g r n ∈ slots
    cases g <;> cases r <;> cases n <;> decide
  obtain ⟨live,h⟩ := hs
  refine List.mem_flatMap.mpr ⟨_,hz,List.mem_map.mpr ⟨s,?_,rfl⟩⟩
  rw [Unknown.mem_unique,List.mem_append]
  cases live
  · exact Or.inl h
  · exact Or.inr h

private theorem sizes :
    ∀ k ∈ keys, (code k.1 k.2).length = k.2.data.length := by decide +kernel

theorem length (hs : Allowed z s) : (code z s).length = s.data.length :=
  sizes _ (covers hs)

private def overlap {α : Type} [BEq α] (xs ys : List α) : Bool :=
  xs.isSuffixOf ys || ys.isSuffixOf xs

private theorem overlap_of_eq {α : Type} [BEq α] [LawfulBEq α] {p q xs ys : List α}
    (h : p ++ xs = q ++ ys) : overlap xs ys = true := by
  have l : xs <:+ q ++ ys := ⟨p,h⟩
  simpa only [overlap,Bool.or_eq_true,List.isSuffixOf_iff_suffix] using
    List.suffix_or_suffix_of_suffix l (List.suffix_append q ys)

private theorem separate : ∀ x ∈ keys, ∀ y ∈ keys,
    overlap x.2.data y.2.data = true →
    overlap (code x.1 x.2) (code y.1 y.2) = true → x = y := by
  decide +kernel

/-- Independent unknown prefixes of both streams are allowed. -/
theorem unique (hs : Allowed z s) (ht : Allowed z' t)
    {p q : List Char} {a b : List (Fin 3)}
    (txt : p ++ s.data = q ++ t.data) (bits : a ++ code z s = b ++ code z' t) :
    s = t ∧ z.gender = z'.gender ∧ z.role = z'.role ∧ z.num = z'.num := by
  have e := separate _ (covers hs) _ (covers ht) (overlap_of_eq txt) (overlap_of_eq bits)
  obtain ⟨h,k⟩ := Prod.mk.inj e
  exact ⟨k,(Tag.mk.inj h).2⟩

end Panini.Whole.DeclDigits
