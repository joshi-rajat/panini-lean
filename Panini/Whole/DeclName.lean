import Panini.Whole.DeclLexicon
import Panini.Whole.Designation

/-!
# Choosing names and roles for an ordered list of participants

Use the vocabulary and role offers attached to each participant ID.
Keep both ID and count at every occurrence. A later nominal must have
an initial short a in its base as in DeclLine. Store only the body that
remains after this initial sound is accounted for.

Reconstruction of the supplied entry is the entire spelling test here.
Even a malformed base or a zero count survives this stage when the
entry and role match. Checks of morphology, coherent participants and
actual utterances belong to the later derivation.
-/

namespace Panini.Whole.DeclName

open Grammar.Personal (Party)
open Certified.CaseAssignment (Role)
open DeclLexicon (Book nouns)
open DeclLine (Item)
open Nouns (Entry)

def name (first : Bool) (x : Item) : Entry :=
  .ordinary (DeclLine.base first x ++ "a") x.gender

variable (vocab : Nat → Book) (offer : Nat → Role → Bool)

def Permits : Bool → List Party → List Item → Prop
  | _, [], [] => True
  | first, a :: ps, x :: xs =>
    x.focus = a ∧ name first x ∈ vocab a.id ∧ offer a.id x.role = true ∧
      Permits false ps xs
  | _, _, _ => False

private def body (first : Bool) (stem : String) :=
  DeclLine.remove first (String.mk stem.data.dropLast)

private theorem undo (first : Bool) (x : Item) :
    body first (DeclLine.base first x ++ "a") = x.body := by
  rw [body,String.data_append,show "a".data = ['a'] from rfl,List.dropLast_concat]
  cases first <;> rfl

/-- Both dropped sounds must be recovered exactly. In particular a
different final vowel cannot be silently changed to short a. -/
def make (first : Bool) (a : Party) (r : Role) : Entry → Option Item
  | .ordinary stem g =>
    let x : Item := ⟨a,r,body first stem,g⟩
    if name first x = .ordinary stem g then some x else none
  | .alternating _ => none

theorem make_iff (first : Bool) (a : Party) (r : Role) (e : Entry) (x : Item) :
    make first a r e = some x ↔ x.focus = a ∧ x.role = r ∧ name first x = e := by
  constructor
  · cases e with
    | alternating => simp [make]
    | ordinary stem g =>
      simp only [make,Option.ite_none_right_eq_some,Option.some.injEq]
      rintro ⟨eq,rfl⟩
      exact ⟨rfl,rfl,eq⟩
  · rintro ⟨rfl,rfl,rfl⟩
    simp only [name,make,undo,if_true]

/-- Remove repetitions locally so that the product never expands two
copies of a choice from a repeated vocabulary entry. -/
def choices (first : Bool) (a : Party) : List Item :=
  Unknown.unique ((Designation.roles.filter (offer a.id)).flatMap fun r =>
    (vocab a.id).filterMap (make first a r))

theorem choice (first : Bool) (a : Party) (x : Item) :
    x ∈ choices vocab offer first a ↔
      x.focus = a ∧ name first x ∈ vocab a.id ∧ offer a.id x.role = true := by
  have all : x.role ∈ Designation.roles := by cases x.role <;> decide
  simp only [choices,Unknown.mem_unique,List.mem_flatMap,List.mem_filter,
    List.mem_filterMap,make_iff]
  exact ⟨by rintro ⟨_,⟨_,h⟩,_,m,k,rfl,rfl⟩; exact ⟨k,m,h⟩,
    fun ⟨k,m,h⟩ => ⟨_,⟨all,h⟩,_,m,k,rfl,rfl⟩⟩

def enumerate : Bool → List Party → List (List Item)
  | _, [] => [[]]
  | first, a :: ps =>
    let rest := enumerate false ps
    (choices vocab offer first a).flatMap fun x => rest.map (x :: ·)

theorem exact (first : Bool) (ps : List Party) (xs : List Item) :
    xs ∈ enumerate vocab offer first ps ↔ Permits vocab offer first ps xs := by
  induction ps generalizing xs first with
  | nil => cases xs <;> simp [enumerate,Permits]
  | cons a ps ih =>
    cases xs <;> simp [enumerate,List.mem_flatMap,List.mem_map,ih,Permits]
    simp [choice,and_assoc]

theorem nodup (first : Bool) (ps : List Party) :
    (enumerate vocab offer first ps).Nodup := by
  induction ps generalizing first with
  | nil => simp [enumerate]
  | cons a ps ih =>
    rw [enumerate]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h eq => h (List.cons.inj eq).2) (ih false)
    · have nd : (choices vocab offer first a).Nodup := Unknown.nodup _
      refine List.Pairwise.imp ?_ nd
      intro x y ne u hu v hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      exact fun eq => ne (List.cons.inj eq).1

/-- Count the independent local choices without constructing the lists
of assignments. No case selection or spelling has been attempted. -/
def count : Bool → List Party → Nat
  | _, [] => 1
  | first, a :: ps => (choices vocab offer first a).length * count false ps

theorem size (first : Bool) (ps : List Party) :
    (enumerate vocab offer first ps).length = count vocab offer first ps := by
  induction ps generalizing first with
  | nil => rfl
  | cons a ps ih =>
    rw [enumerate,count,← ih false]
    generalize choices vocab offer first a = ys
    induction ys with
    | nil => simp
    | cons y ys h =>
      rw [List.flatMap_cons,List.length_append,List.length_map,h,List.length_cons,
        Nat.succ_mul,Nat.add_comm]

variable {vocab offer} {first : Bool} {ps : List Party} {xs : List Item}

theorem focus (h : Permits vocab offer first ps xs) : xs.map Item.focus = ps := by
  induction ps generalizing first xs with
  | nil => cases xs <;> simp_all [Permits]
  | cons a ps ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨e,_,_,t⟩ := h
      rw [List.map_cons,e,ih t]

theorem length (h : Permits vocab offer first ps xs) : xs.length = ps.length := by
  rw [← focus h,List.length_map]

theorem subset {b : Book} (h : Permits vocab offer first ps xs) (hv : ∀ i, vocab i ⊆ b) :
    nouns first xs ⊆ b := by
  induction ps generalizing first xs with
  | nil => cases xs <;> simp_all [Permits,nouns]
  | cons a ps ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨_,m,_,t⟩ := h
      exact List.cons_subset.mpr ⟨hv a.id m,ih t⟩

/-- The same participant can recur. Use position to determine which
version of the name is required at the chosen occurrence. -/
theorem per_item (h : Permits vocab offer first ps xs) {pre post : List Item} {x : Item}
    (eq : xs = pre ++ x :: post) :
    name (first && pre.isEmpty) x ∈ vocab x.focus.id ∧ offer x.focus.id x.role = true := by
  subst xs
  induction pre generalizing first ps with
  | nil =>
    cases ps with
    | nil => contradiction
    | cons a ps =>
      obtain ⟨rfl,m,k,_⟩ := h
      simpa using And.intro m k
  | cons y pre ih =>
    cases ps with
    | nil => contradiction
    | cons a ps =>
      obtain ⟨_,_,_,t⟩ := h
      simpa using ih t

theorem offered (h : Permits vocab offer first ps xs) {x : Item} (m : x ∈ xs) :
    offer x.focus.id x.role = true := by
  obtain ⟨_,_,e⟩ := List.append_of_mem m
  exact (per_item h e).2

private def examples : Nat → Book
  | 0 => [.ordinary "rāma" .masc,.alternating (.anStem .king),
      .ordinary "rāma" .masc,.ordinary "hari" .masc]
  | _ => [.ordinary "deva" .masc,.ordinary "avatāra" .masc]

private def propose (i : Nat) (r : Role) :=
  if i = 0 then r == .agent else r == .object || r == .locus

example :
    enumerate examples propose true [⟨0,1⟩,⟨3,2⟩] =
      [[⟨⟨0,1⟩,.agent,"rām",.masc⟩,⟨⟨3,2⟩,.object,"vatār",.masc⟩],
       [⟨⟨0,1⟩,.agent,"rām",.masc⟩,⟨⟨3,2⟩,.locus,"vatār",.masc⟩]] ∧
    enumerate examples propose false [⟨0,1⟩] = [] ∧
    enumerate (fun _ => [.ordinary "a" .masc]) propose true [⟨0,0⟩] =
      [[⟨⟨0,0⟩,.agent,"",.masc⟩]] ∧
    make false ⟨2,2⟩ .source (.ordinary "aa" .neuter) =
      some ⟨⟨2,2⟩,.source,"",.neuter⟩ := by
  decide +kernel

end Panini.Whole.DeclName
