import Panini.Whole.RuData

/-!
# Remove a known right form without knowing the winning rule

Strip the right tail and inspect the last surviving letters.
The turn from o to the preceding body needs special care before
short a. No policy, stem or register is passed to the decoder.
-/

namespace Panini.Whole.Ru
open Batch Certified
open B126 (Phone)
open ConsonantChoice (PlaceInText Seen)

def undo (s : List Char) : List Char :=
  if s.head? = some 'y' ∨ s.head? = some 'ḥ' then s.tail.tail else s.tail

def extract (r : List Phone) (w : String) : String :=
  let a := r.head? == some (.p .a)
  let right := spell (if a then r.tail else r)
  let xs := w.data.reverse.drop right.data.length
  let rest := if a && xs.head? != some 'o' then xs.tail else xs
  String.mk (undo rest).reverse

theorem head_a (r : List Phone) (h : r.head? = some (.p .a)) :
    spell r = "a" ++ spell r.tail := by
  obtain ⟨ys,rfl⟩ := List.head?_eq_some_iff.mp h
  exact Grammar.Phonemes.spell_append [Grammar.Phonemes.from126 (.p .a)] _

theorem absorb_only {i : Site} {p : Policy} (v : Permitted p i .absorb) :
    i.onset = some (.p .a) := by
  rw [← is_a]
  unfold Permitted at v
  cases e : zone i.onset <;> simp [e,Glide] at v
  all_goals first | rfl | contradiction

theorem strip (p : Policy) (i : Site) (t : Treatment) (h : Permitted p i t) :
    extract i.right (write i t) = i.body := by
  have first (u : List Char) (x : String) :
      (x.data.reverse ++ u).drop x.data.length = u := by
    simp
  by_cases a : i.right.head? = some (.p .a)
  · have f := head_a _ a
    have b : (i.right.head? == some (.p .a)) = true := beq_iff_eq.mpr a
    cases t with
    | glide v => cases v <;>
        simp [extract,write,b,f,String.data_append,first,undo]
    | _ => simp [extract,write,b,f,String.data_append,first,undo]
  · cases t with
    | absorb => exact (a (absorb_only h)).elim
    | glide v => cases v <;>
        simp [extract,write,a,String.data_append,first,undo]
    | _ => simp [extract,write,a,String.data_append,first,undo]

theorem recover {p : Policy} {i : Site} {w : String}
    (h : w ∈ (grammar p).outputs i) : extract i.right w = i.body := by
  obtain ⟨t,b,rfl⟩ := (sound_complete ..).mp h
  exact strip p i t b

theorem collision {p q : Policy} {i j : Site} {w : String}
    (h : w ∈ (grammar p).outputs i) (k : w ∈ (grammar q).outputs j)
    (a : i.right = j.right) :
    i.body = j.body ∧ usesO (effective p) (zone i.onset) =
      usesO (effective q) (zone j.onset) := by
  have eq : i.body = j.body := by rw [← recover h,← recover k,a]
  refine ⟨eq,?_⟩
  rw [← observed _ _ _ h,← observed _ _ _ k,vowel,vowel,eq]

end Panini.Whole.Ru
