import Panini.Identification
import Panini.LocalCoverage

/-!
# How many certificates can a single-answer lookup retrieve?

Give each of the 3,983 citations one turn as the intended answer.
A deterministic function of the literal Sanskrit text alone can return
the right citation at most 3,914 times. Returning the first matching
entry attains that bound for any complete block. With the text of the
nearest source of carried wording (or its absence), a lookup retrieves
the same entry as lookup by number for every valid citation.

The second string comes from the edition's editorial links. These
results concern identification. They cannot reconstruct a missing link,
establish a reading, or infer all its inherited conditions.
-/

namespace Panini.TextLookup
open Catalog CertificateIndex Identification

variable {lo hi size : Nat}

def wording (r : Ref) := text (ordinal r)
def pair (r : Ref) := (wording r, context (ordinal r))

/-- Count a correct answer to each numbered query once. A missing answer
scores zero, even when the wording is ambiguous. -/
def hits (answer : String → Option Ref) :=
  refs.filter fun r => answer (wording r) == some r

theorem mem_hits (answer : String → Option Ref) (r : Ref) :
    r ∈ hits answer ↔ valid r ∧ answer (wording r) = some r := by
  simp [hits,mem_refs]

theorem text_bound (answer : String → Option Ref) : (hits answer).length ≤ 3914 := by
  have h : (hits answer).length ≤ (dictionary.filterMap answer).length := by
    apply length_le_of_cover (List.Pairwise.filter _ refs_nodup)
    intro r hr
    obtain ⟨hv,ha⟩ := (mem_hits answer r).mp hr
    have hd := (exactly.2.2 (wording r)).mpr ⟨_, (ordinal_spec hv).1, rfl⟩
    exact List.mem_filterMap.mpr ⟨_,hd,ha⟩
  have le := Nat.le_trans h (List.length_filterMap_le _ _)
  rwa [exactly.1] at le

/-- Pick the first entry with matching text, even when other entries match. -/
def firstMatch (b : Block lo hi size) (s : String) : Option Entry :=
  b.entries.find? fun e => wording e.ref == s

def firstNumber (b : Block lo hi size) (s : String) :=
  (firstMatch b s).map Entry.ref

private theorem finds {α : Type u} (xs : List α) (p : α → Bool)
    {x : α} (hx : x ∈ xs) (hp : p x = true) :
    ∃ y, xs.find? p = some y ∧ y ∈ xs ∧ p y = true := by
  cases h : xs.find? p with
  | none => exact (List.find?_eq_none.mp h x hx hp).elim
  | some y => exact ⟨y,rfl,List.mem_of_find?_eq_some h,List.find?_some h⟩

theorem text_optimal (b : Block lo hi size) (hs : size = 3983) :
    (hits (firstNumber b)).length = 3914 := by
  apply Nat.le_antisymm (text_bound _)
  have cover : dictionary.length ≤ ((hits (firstNumber b)).map wording).length := by
    apply length_le_of_cover exactly.2.1
    intro s h
    obtain ⟨i,hi,rfl⟩ := (exactly.2.2 s).mp h
    obtain ⟨hv,he⟩ := atOrdinal_spec hi
    obtain ⟨e,hm,hr⟩ := b.every_number_iff.mpr hs _ hv
    obtain ⟨y,hy,_,hk⟩ := finds b.entries (fun z : Entry => wording z.ref == text i)
      hm (by simp [wording,hr,he])
    have eq : wording y.ref = text i := beq_iff_eq.mp hk
    refine List.mem_map.mpr ⟨y.ref,(mem_hits _ _).mpr ⟨y.good,?_⟩,eq⟩
    rw [eq,firstNumber,firstMatch,hy]
    rfl
  rwa [exactly.1,List.length_map] at cover

/-- Neither a catalog number nor a chapter is supplied to this lookup. -/
def withContext (b : Block lo hi size) (key : String × Option String) :=
  b.entries.find? fun e => pair e.ref == key

theorem retrieval (b : Block lo hi size) (hs : size = 3983)
    (r : Ref) (hr : valid r) :
    ∃ e, withContext b (pair r) = some e ∧ b.lookup r = some e ∧
      e.ref = r ∧ RuleExact (cite r) e.run e.spec := by
  obtain ⟨x,hx,ex⟩ := b.every_number_iff.mpr hs r hr
  obtain ⟨e,he,hm,hk⟩ := finds b.entries (fun z : Entry => pair z.ref == pair r)
    hx (by simp [ex])
  have eq : pair e.ref = pair r := beq_iff_eq.mp hk
  have er := (numbered e.good hr).mp (Prod.mk.inj eq)
  exact ⟨e,he,(b.lookup_iff _ _).mpr ⟨hm,er⟩,er,er ▸ e.verified⟩

end Panini.TextLookup
