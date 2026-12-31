import Panini.Whole.PlutaWeight

/-!
# All single protractions, with just one unchanged option

The reference ranges over all decompositions at all vowel positions,
and consults the local test on the entire proposed word. The algorithm
edits a single focus. Declining is recorded once even if several
different positions allow it.
-/

namespace Panini.Whole.Pluta
open Batch Certified Grammar.Phonemes
open B163 (Phone Stem)
open WordEndings (Nucleus Vocalic Line prolong)
open ConsonantChoice (AddressSource Protraction)

def edits : List Beat → List Line
  | [] => []
  | x :: xs =>
    (if eligible x xs then [raised x :: line xs] else []) ++
    ((edits xs).map (note x :: ·))

def Edit (xs : List Beat) (out : Line) :=
  ∃ a x b, xs = a ++ x :: b ∧ Place x b ∧ out = line a ++ raised x :: line b

theorem edits_iff (xs : List Beat) (o : Line) : o ∈ edits xs ↔ Edit xs o := by
  induction xs generalizing o with
  | nil => simp [edits,Edit]
  | cons x xs ih =>
    rw [edits,List.mem_append,List.mem_map]
    constructor
    · rintro (h | ⟨z,g,rfl⟩)
      · split at h
        · rename_i k
          exact ⟨[],x,xs,rfl,(eligible_iff ..).mp k,List.mem_singleton.mp h⟩
        · contradiction
      · obtain ⟨a,y,b,rfl,k,rfl⟩ := (ih z).mp g
        exact ⟨x :: a,y,b,rfl,k,rfl⟩
    · rintro ⟨a,y,b,h,k,rfl⟩
      cases a with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        exact .inl (by rw [if_pos ((eligible_iff ..).mpr k)]; exact List.mem_singleton_self _)
      | cons u a =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        exact .inr ⟨_,(ih _).mpr ⟨a,y,b,rfl,k,rfl⟩,rfl⟩

def Options (s : AddressSource) (xs : List Beat) (o : Line) :=
  ∃ a x b, xs = a ++ x :: b ∧
    ConsonantChoice.single (query s (line a) x b o) = true

theorem terminal {xs : List Beat} (h : xs ≠ []) :
    ∃ a x, xs = a ++ [x] := by
  cases j : xs.reverse with
  | nil => simp at j; contradiction
  | cons x a => exact ⟨a.reverse,x,by simpa using congrArg List.reverse j⟩

theorem option_iff (s : AddressSource) (xs : List Beat) (o : Line) :
    Options s xs o ↔ ConsonantChoice.AddressSite s ∧ xs ≠ [] ∧
      (o = line xs ∨ Edit xs o) := by
  constructor
  · rintro ⟨a,x,b,rfl,h⟩
    obtain ⟨k,t,d⟩ := (allowed ..).mp h
    refine ⟨k,by simp,?_⟩
    rcases d with j|j
    · exact .inl (by simpa [line] using j)
    · exact .inr ⟨a,x,b,rfl,(eligible_iff ..).mp t,j⟩
  · rintro ⟨k,z,(rfl | ⟨a,x,b,rfl,t,rfl⟩)⟩
    · obtain ⟨a,x,rfl⟩ := terminal z
      exact ⟨a,x,[],rfl,(allowed ..).mpr ⟨k,rfl,.inl (by simp [line])⟩⟩
    · exact ⟨a,x,b,rfl,(allowed ..).mpr ⟨k,(eligible_iff ..).mpr t,.inr rfl⟩⟩

def choices (s : AddressSource) (xs : List Beat) : List Line :=
  if ConsonantChoice.addressSite s && !xs.isEmpty then line xs :: edits xs else []

theorem exhaustive (s : AddressSource) (xs : List Beat) (o : Line) :
    o ∈ choices s xs ↔ Options s xs o := by
  rw [option_iff,choices]
  split <;> rename_i h <;> simp [ConsonantChoice.addressSite_iff] at h
  · simp [h,edits_iff]
  · simp [h,and_assoc] <;> exact fun a b => False.elim (b (h a))


def prolonged (o : Line) := (o.filter (·.pluta)).length

theorem original (xs : List Beat) : prolonged (line xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change prolonged (note x :: line xs) = _
    simpa [prolonged,note] using ih

theorem changed {xs : List Beat} {o : Line} (p : Edit xs o) :
    prolonged o = 1 ∧ o.map Nucleus.vowel = (line xs).map Nucleus.vowel := by
  obtain ⟨a,x,b,rfl,_,rfl⟩ := p
  constructor
  · simp only [prolonged,List.filter_append,List.length_append]
    change prolonged (line a) + prolonged (raised x :: line b) = 1
    rw [original]
    have h := original b
    simp [prolonged,raised,prolong] at h ⊢
    exact h
  · simp [line,raised,prolong]

theorem new_sound (xs : List Beat) : line xs ∉ edits xs := by
  intro h
  have k := (changed ((edits_iff ..).mp h)).1
  rw [original] at k
  contradiction

theorem unique (xs : List Beat) : (edits xs).Nodup := by
  induction xs with
  | nil => simp [edits]
  | cons x xs ih =>
    rw [edits]
    have h : ((edits xs).map (note x :: ·)).Nodup :=
      List.pairwise_map.mpr (List.Pairwise.imp (fun z e => z (List.cons.inj e).2) ih)
    split
    · simp only [List.singleton_append,List.nodup_cons,and_iff_left h]
      intro e
      obtain ⟨_,_,k⟩ := List.mem_map.mp e
      exact Bool.false_ne_true (congrArg Nucleus.pluta (List.cons.inj k).1)
    · exact h

def total : List Beat → Nat
  | [] => 0
  | x :: xs => (if eligible x xs then 1 else 0) + total xs

theorem card (xs : List Beat) :
    (edits xs).length = total xs ∧ total xs ≤ xs.length ∧ (total xs = 0 ↔ xs = []) := by
  induction xs with
  | nil => simp [edits,total]
  | cons x xs ih =>
    rw [edits,total,List.length_append,List.length_map,ih.1]
    split
    · simp; omega
    · rename_i e
      have z : xs ≠ [] := by intro j; subst xs; exact e rfl
      have f := mt ih.2.2.mp z
      simp [f]
      omega

theorem count (s : AddressSource) {xs : List Beat}
    (a : ConsonantChoice.AddressSite s) (j : xs ≠ []) :
    (choices s xs).Nodup ∧ (choices s xs).length = total xs + 1 ∧
    2 ≤ (choices s xs).length ∧ (choices s xs).length ≤ xs.length + 1 := by
  obtain ⟨e,k,m⟩ := card xs
  have z := mt m.mp j
  simp [choices,ConsonantChoice.addressSite_iff,a,j,new_sound,unique,e]
  omega

end Panini.Whole.Pluta
