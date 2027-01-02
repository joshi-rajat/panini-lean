import Panini.Whole.DeclChunk
import Panini.Whole.DeclIdentity

/-!
# Which participant information is needed to hear a line?

In the ordinary six-role setting of DeclParty, keep each body's spelling,
gender, role and grammatical number. The recorded body excludes the
initial a on inner mentions, as in DeclLine. Use the singular, dual and
plural columns of Nominal.Numbered (1.4.21–22). A plural representative
has count three. The active agent has index zero. Give each other mention
a fresh positive index even if two descriptions in the source refer to
the same party.

This construction certifies existence of an interpretation. The input
must still pass its own local checks. The reconstructed identities need
not reproduce coreference or the exact sizes of the original groups.
See DeclIdentity.no_surface_filter for the relevance of this distinction.
-/
namespace Panini.Whole.DeclRepresent
open Batch Certified
open B063 (Count)
open DeclChunk (Tag frame)
open DeclLine (Item Frame Pieces Segment view)
open Nominal (Numbered)
open DrinkGrade (Cue)
open VowelClause (size)

def items : Nat → List Tag → List Item
  | _,[] => []
  | i,z :: zs => z.item i :: items (i+1) zs

def Describes (z : Tag) (x : Item) :=
  z.body = x.body ∧ z.gender = x.gender ∧ z.role = x.role ∧ Numbered x.focus.count z.num

def Matches : List Tag → List Item → Prop
  | [],[] => True
  | z :: zs,x :: xs => Describes z x ∧ Matches zs xs
  | _,_ => False

theorem canonical (i : Nat) (zs : List Tag) : Matches zs (items i zs) := by
  induction zs generalizing i with
  | nil => trivial
  | cons z zs ih =>
    rw [items,Matches]
    exact ⟨⟨rfl,rfl,rfl,DeclChunk.number _⟩,ih _⟩

/-- Forget participant indices. Refuse a zero count in any position. -/
def tags : List Item → Option (List Tag)
  | [] => some []
  | x :: xs => (Integration.NumberCase.number? x.focus.count).bind fun n =>
    (tags xs).map (Tag.mk x.body x.gender x.role n :: ·)

theorem tags_iff (xs : List Item) (zs : List Tag) : tags xs = some zs ↔ Matches zs xs := by
  induction xs generalizing zs with
  | nil => cases zs <;> simp [tags,Matches]
  | cons x xs ih =>
    cases zs with
    | nil => simp [tags,Matches,Option.bind_eq_some,Option.map_eq_some']
    | cons z zs =>
      rcases z with ⟨b,g,r,n⟩
      simp only [tags,Option.bind_eq_some,Option.map_eq_some',List.cons.injEq,
        Tag.mk.injEq,Nominal.column,ih,Matches,Describes]
      constructor
      · rintro ⟨k,h,_,d,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
        exact ⟨⟨rfl,rfl,rfl,h⟩,d⟩
      · rintro ⟨⟨rfl,rfl,rfl,h⟩,d⟩
        exact ⟨n,h,zs,d,⟨rfl,rfl,rfl,rfl⟩,rfl⟩

theorem roundtrip (i : Nat) (zs : List Tag) : tags (items i zs) = some zs :=
  (tags_iff ..).mpr (canonical i zs)

variable {f : Frame} {m : Count} {z : Tag} {zs : List Tag} {x : Item} {xs : List Item}
  {q : Cue} {first : Bool} {w : String}

theorem agreement (hm : Numbered f.actor.count m) (d : Describes z x)
    (c : DeclParty.Coherent (view f x)) : z.role = .agent → z.num = m := by
  intro h
  have e := c.2.2
  simp [view,d.2.2.1.symm.trans h] at e
  have n := d.2.2.2
  rw [e] at n
  exact Construction.number_unique n hm

theorem segment (hm : Numbered f.actor.count m) (d : Describes z x)
    (c : DeclParty.Coherent (view f x)) (i : Nat) (s : String) :
    Segment f first x s ↔ Segment (frame m) first (z.item i) s := by
  have a := (DeclChunk.coherent m z i).mpr (agreement hm d c)
  have b : DeclLine.base first (z.item i) = DeclLine.base first x := by
    simp only [DeclLine.base,Tag.item,d.1]
  have n (k : Count) : Numbered x.focus.count k ↔ Numbered (size z.num) k := by
    constructor
    · intro h
      rw [Construction.number_unique h d.2.2.2]
      exact DeclChunk.number _
    · intro h
      rw [Construction.number_unique h (DeclChunk.number z.num)]
      exact d.2.2.2
  simp only [Segment,DeclOpen.Piece,c,a,true_and,b]
  simp only [view,Tag.item,d.1,d.2.1,d.2.2.1,n]

theorem localViews (h : Pieces f q first xs w) :
    ∀ x ∈ xs, DeclParty.Coherent (view f x) := by
  induction xs generalizing first w with
  | nil => simp
  | cons x xs ih =>
    rw [Pieces] at h
    obtain ⟨_,_,p,k,_⟩ := h
    exact List.forall_mem_cons.mpr ⟨p.1.1,ih k⟩

theorem pieces (hm : Numbered f.actor.count m) (d : Matches zs xs)
    (c : ∀ x ∈ xs, DeclParty.Coherent (view f x)) (i : Nat) :
    Pieces f q first xs w ↔ Pieces (frame m) q first (items i zs) w := by
  induction zs generalizing xs first w i with
  | nil =>
    cases xs with
    | nil => simp only [items,Pieces]
    | cons x xs => contradiction
  | cons z zs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [Matches] at d
      obtain ⟨a,k⟩ := List.forall_mem_cons.mp c
      rw [items,Pieces,Pieces]
      have b : (z.item i).body = x.body := d.1.1
      simp only [segment hm d.1 a i,ih d.2 k (i+1),b]

theorem transfer (hm : Numbered f.actor.count m) (d : Matches zs xs)
    (h : Pieces f q first xs w) (i : Nat) :
    Pieces (frame m) q first (items i zs) w :=
  (pieces hm d (localViews h) i).mp h

theorem describe (h : Pieces f q first xs w) : ∃ zs, Matches zs xs := by
  induction xs generalizing first w with
  | nil => exact ⟨[],trivial⟩
  | cons x xs ih =>
    rw [Pieces] at h
    obtain ⟨_,_,⟨⟨_,_,n,e,_⟩,_⟩,t,_⟩ := h
    obtain ⟨zs,d⟩ := ih t
    refine ⟨⟨x.body,x.gender,x.role,n⟩ :: zs,?_⟩
    rw [Matches]
    exact ⟨⟨rfl,rfl,rfl,e⟩,d⟩

theorem represent (hm : Numbered f.actor.count m) (h : Pieces f q first xs w) (i : Nat) :
    ∃ zs, Matches zs xs ∧ Pieces (frame m) q first (items i zs) w := by
  obtain ⟨zs,d⟩ := describe h
  exact ⟨zs,d,transfer hm d h i⟩

/-- In a suffix beginning at index i, only the agent can have a
participant identifier at most i. -/
theorem fresh {i : Nat} (h : x ∈ items i zs) : x.focus.id = 0 ∨ i < x.focus.id := by
  induction zs generalizing i with
  | nil => contradiction
  | cons z zs ih =>
    rw [items,List.mem_cons] at h
    rcases h with rfl|k
    · simp only [Tag.item]
      split
      · exact Or.inl rfl
      · exact Or.inr (Nat.lt_succ_self _)
    · exact (ih k).imp_right (Nat.lt_trans (Nat.lt_succ_self i))

/-- Use position i+1 as a fresh key at each non-agent mention.
The actor occupies zero, outside all these keys. -/
private def counts (m : Count) : Nat → List Tag → Nat → Nat
  | _,[],_ => size m
  | i,z :: zs,k => if k = i+1 then size z.num else counts m (i+1) zs k

private theorem zero (m : Count) (i : Nat) (zs : List Tag) : counts m i zs 0 = size m := by
  induction zs generalizing i with
  | nil => rfl
  | cons z zs ih => simp [counts,ih]

private theorem assigned {i : Nat}
    (c : ∀ x ∈ items i zs, DeclParty.Coherent (view (frame m) x)) :
    ∀ y ∈ items i zs, counts m i zs y.focus.id = y.focus.count := by
  induction zs generalizing i with
  | nil => simp [items]
  | cons z zs ih =>
    rw [items,List.forall_mem_cons] at c ⊢
    constructor
    · by_cases a : z.role = .agent
      · have k := (DeclChunk.coherent m z i).mp c.1 a
        simp only [Tag.item,a,if_true,zero,k]
      · simp [Tag.item,a,counts]
    · intro y h
      have e : y.focus.id ≠ i+1 := by
        rcases fresh h with j|j
        · simp [j]
        · exact Nat.ne_of_gt j
      rw [counts,if_neg e]
      exact ih c.2 y h

theorem identity (h : Pieces (frame m) q first (z.item 0 :: items 1 zs) w) :
    DeclIdentity.Coherent (frame m) (z.item 0) (items 1 zs) := by
  change Pieces (frame m) q first (items 0 (z :: zs)) w at h
  exact ⟨counts m 0 (z :: zs),zero ..,assigned (localViews h)⟩

/-- Reconstructing identities preserves the observed forms even if
the original assignment would have failed the global check. -/
-- connects: Panini.Whole.DeclIdentity | Panini.Whole.DeclChunk | clause | Fresh indices and representative counts pass the identity test and preserve all locally licensed nominal contacts and the finite verb.
theorem clause (hm : Numbered f.actor.count m) (d : Matches (z :: zs) (x :: xs))
    (c : ∀ y ∈ x :: xs, DeclParty.Coherent (view f y)) (a : FordAdverb.Request)
    (e : Sight.Event) (t : Tense.Calendar) (w : String) :
    w ∈ DeclLine.run f x xs a e t ↔
      w ∈ DeclIdentity.run (frame m) (z.item 0) (items 1 zs) a e t := by
  rw [DeclLine.complete,DeclIdentity.complete]
  constructor
  · rintro ⟨b,p,u,k,n,v,h⟩
    have eq := Construction.number_unique n hm
    subst k
    have j : Pieces (frame m) a.cue true (z.item 0 :: items 1 zs) u :=
      transfer hm d h 0
    exact ⟨identity j,b,p,u,m,DeclChunk.number _,v,j⟩
  · rintro ⟨_,b,p,u,k,n,v,h⟩
    have eq := Construction.number_unique n (DeclChunk.number m)
    subst k
    exact ⟨b,p,u,m,hm,v,(pieces hm d c 0).mpr h⟩

section Examples
open DeclIdentity (scene deva amara now)

private def firstObject : Tag := ⟨"dev",.masc,.object,.pl⟩
private def secondObject : Tag := ⟨"mar",.masc,.object,.pl⟩

theorem plural :
    tags [deva,amara 3] = some [firstObject,secondObject] ∧
    tags [deva,amara 4] = some [firstObject,secondObject] ∧
    tags [deva,amara 0] = none ∧
    DeclIdentity.diagnose scene deva [amara 4] = some (1,2) ∧
    DeclIdentity.diagnose (frame .sg) (firstObject.item 0) [secondObject.item 1] = none := by
  decide +kernel

/-- The heard form in DeclIdentity.heard has a consistent witness
even when the two supplied counts for one identity differed. -/
theorem restored :
    "devānamarānatrapaśyati" ∈ DeclIdentity.run (frame .sg) (firstObject.item 0)
      [secondObject.item 1] FordAdverb.here .see now := by
  have d := (tags_iff ..).mp plural.2.1
  have c : ∀ y ∈ [deva,amara 4], DeclParty.Coherent (view scene y) := by
    simp [DeclParty.Coherent,view,scene,deva,amara]
  have h : "devānamarānatrapaśyati" ∈ DeclLine.run scene deva [amara 4]
      FordAdverb.here .see now := by
    rw [DeclIdentity.heard.2.1]
    exact List.mem_cons_self
  exact (clause (f := scene) (m := .sg) rfl d c FordAdverb.here .see now
    "devānamarānatrapaśyati").mp h

end Examples

end Panini.Whole.DeclRepresent
