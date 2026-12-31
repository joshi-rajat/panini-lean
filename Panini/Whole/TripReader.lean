import Panini.Whole.TripClause

/-!
# Decoding the two separated forms and the continuous spelling

The item and suffix have a prefix-free code even when the length of
the rest is unknown. The reader below never lists full derivations.
-/

namespace Panini.Whole.Trip
open Gomati (Item)
open Lyap (Suffix)

abbrev Key := Item × Suffix

def initial (p : Key) := start p.1.expected p.2

def keys : List Key :=
  [(.cow,.lyap),(.tree,.lyap),(.barley,.lyap),
   (.cow,.ktva),(.tree,.ktva),(.barley,.ktva)]

theorem present (p : Key) : p ∈ keys := by
  rcases p with ⟨i,k⟩
  cases i <;> cases k <;> decide

theorem unique (p q : Key) (h : (initial p).data <+: (initial q).data) : p = q := by
  have u : keys.all (fun a => keys.all fun b => decide (a = b) ||
      !((initial a).data.isPrefixOf (initial b).data)) = true := by decide +kernel
  simp only [List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',← Bool.not_eq_true,List.isPrefixOf_iff_prefix] at u
  exact (u p (present p) q (present q)).resolve_right (fun z => z h)

def seek (w : String) := keys.find? fun p => (initial p).data.isPrefixOf w.data

theorem matched (w : String) (p : Key) :
    seek w = some p ↔ (initial p).data <+: w.data := by
  have get (q : Key) (h : seek w = some q) : (initial q).data <+: w.data :=
    List.isPrefixOf_iff_prefix.mp (List.find?_some (p := fun t =>
      (initial t).data.isPrefixOf w.data) h)
  refine ⟨get p,?_⟩
  intro h
  cases e : seek w with
  | none => exact ((List.find?_eq_none.mp e) p (present p) (List.isPrefixOf_iff_prefix.mpr h)).elim
  | some q =>
    rcases List.prefix_or_prefix_of_prefix (get q e) h with u | u
    · rw [unique _ _ u]
    · rw [unique _ _ u]

def splitText (w : String) : Option (Key × String) :=
  (seek w).map fun p => (p,String.mk (w.data.drop (initial p).data.length))

private theorem mapped {α β : Type} (f : α → β) (l : Option α) (v : β) :
    l.map f = some v ↔ ∃ a, l = some a ∧ f a = v := Option.map_eq_some

theorem parts (w : String) (p : Key) (s : String) :
    splitText w = some (p,s) ↔ w = initial p ++ s := by
  simp only [splitText,mapped,Prod.mk.injEq,matched]
  constructor
  · rintro ⟨_,⟨l,h⟩,rfl,rfl⟩
    apply String.ext
    rw [String.data_append,← h,List.drop_left]
  · rintro rfl
    exact ⟨p,by rw [String.data_append]; exact List.prefix_append _ _,rfl,by simp [String.data_append]⟩

theorem disjoint {p q : Key} {r s : String}
    (h : initial p ++ r = initial q ++ s) : p = q ∧ r = s := by
  have a := (parts _ p r).mpr h.symm
  have b := (parts _ q s).mpr rfl
  exact Prod.mk.inj (Option.some.inj (a.symm.trans b))

def read (x : Request) (w : String) : Option Trace :=
  (splitText w).bind fun z =>
    if (Carrier.run x.lead).any (fun a => a.1.1 == z.1.2 && x.lead.owner.item == z.1.1)
    then (Bhuj.read (onward x) z.2).map fun cs => (z.1.2,cs)
    else none

theorem checks (x : Carrier.Input) (i : Item) (k : Suffix) :
    (Carrier.run x).any (fun a => a.1.1 == k && x.owner.item == i) = true ↔
      Carrier.Eligible x ∧ Carrier.Allowed x k ∧ x.owner.item = i := by
  simp only [List.any_eq_true,Prod.exists,Carrier.exact,Carrier.Derives,
    Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨_,_,_,_,⟨h,a,_,_,_⟩,rfl,j⟩
    exact ⟨h,a,j⟩
  · rintro ⟨h,a,j⟩
    exact ⟨k,_,_,_,⟨h,a,rfl,rfl,rfl⟩,rfl,j⟩

theorem reader (x : Request) (w : String) (t : Trace) :
    read x w = some t ↔ (t,w) ∈ run x := by
  rcases t with ⟨k,cs⟩
  rw [exact]
  simp only [read,Option.bind_eq_some,Prod.exists,parts,Option.ite_none_right_eq_some,
    checks,mapped,Bhuj.reader,Bhuj.exact,onward,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,s,d,⟨e,a,rfl⟩,_,g,rfl,rfl⟩
    exact ⟨e,a,s,g,d⟩
  · rintro ⟨e,a,s,g,d⟩
    exact ⟨_,k,s,d,⟨e,a,rfl⟩,cs,g,rfl,rfl⟩

end Panini.Whole.Trip
