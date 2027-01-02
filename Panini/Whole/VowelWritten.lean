import Panini.Whole.VowelTail

/-!
# What a joined e still tells us in unsegmented IAST

As in VowelDual take a regular neuter short-a stem and a known
vowel-initial continuation. Retain only the ordinary letters of the
observed phrase. Spell them in the project's precomposed IAST without
spaces or avagraha. The two number endings remain distinguishable at
the right edge. In particular a diphthong of the second word may take
two characters. We compare the entire known continuation.

The reader returns a candidate body string and count. It checks the
written suffix, leaving phone segmentation and stem validity separate.
The characterization against the nominal derivation includes that
validity check. No dictionary membership is asserted. The reader
covers only the ordinary contact outcomes of VowelDual.runE_iff
(1.1.11, 6.1.125 and PlainEc at 6.1.78 and 6.1.109), before later
glide loss. See VowelTail for the corresponding segmented inverse.
-/

namespace Panini.Whole.VowelWritten

open Batch
open WordContact (Next Phrase oral)
open ShortGrant (Conditions)
open VowelDual (Body text Valid Direct held altered runE runE_iff)

def render (ys : Phrase) : String := text (VowelTail.extract ys)

theorem append (ys zs : Phrase) : render (ys ++ zs) = render ys ++ render zs := by
  simp only [render,VowelTail.extract,text,List.filterMap_append,List.map_append,
    Grammar.Phonemes.spell_append]

theorem encode (xs : Body) : render (VowelTail.encode xs) = text xs := by
  rw [render,VowelTail.extract_encode]

def tail (n : Next) := render (n.tail.map oral)
def following (n : Next) := render ((n.onset :: n.tail).map oral)

def dual (n : Next) := "e" ++ following n

def singular (n : Next) := if n.head = .a then "e" ++ tail n else "ay" ++ following n

theorem before_a {n : Next} (h : n.head = .a) : following n = "a" ++ tail n := by
  unfold following tail
  rw [Next.onset,h]
  exact append [oral (.p .a)] _

theorem rendered_dual (xs : Body) (n : Next) :
    render (held xs (.listed .e) n) = text xs ++ dual n := by
  rw [VowelTail.held_eq,append,encode]
  exact congrArg (text xs ++ ·) (append [oral (.p .e)] ((n.onset :: n.tail).map oral))

theorem rendered_singular (xs : Body) (n : Next) :
    render (altered xs n) = text xs ++ singular n := by
  rw [VowelTail.altered_eq,append,encode]
  apply congrArg (text xs ++ ·)
  simp only [VowelTail.ending,show (1 : Nat) ≠ 2 by decide,if_false,altered,
    WordContact.join,VowelDual.locE,Pragrhya.Form.initial,List.map_nil,List.nil_append,singular]
  split
  · exact append [oral (.p .e)] _
  · exact append [oral (.p .a),oral (.p .y)] ((n.onset :: n.tail).map oral)

private theorem different {p q : Char} (h : p ≠ q) (u v t : String) :
    u ++ String.mk [p] ++ t ≠ v ++ String.mk [q] ++ t := by
  intro e
  have eq := congrArg String.data e
  simp only [String.data_append] at eq
  have last := congrArg List.getLast? (List.append_cancel_right eq)
  exact h (by simpa using last)

/-- Before a compare a with e. Otherwise cancel the whole following
word first and compare e with y. Arbitrary material on the left cannot
hide either contrast. -/
theorem separate (n : Next) (u v : String) :
    u ++ dual n ≠ v ++ singular n := by
  unfold dual singular
  by_cases h : n.head = .a
  · rw [if_pos h,before_a h]
    simpa only [String.append_assoc] using
      different (by decide : 'a' ≠ 'e') (u ++ "e") v (tail n)
  · rw [if_neg h]
    simpa only [String.append_assoc] using
      different (by decide : 'e' ≠ 'y') u (v ++ "a") (following n)

def strip (w t : String) : Option String :=
  let body := String.mk (w.data.take (w.data.length - t.data.length))
  if body ++ t = w then some body else none

theorem strip_iff (w t u : String) : strip w t = some u ↔ u ++ t = w := by
  simp only [strip,Option.ite_none_right_eq_some,Option.some.injEq]
  constructor
  · rintro ⟨h,rfl⟩
    exact h
  · rintro rfl
    simp

def read (n : Next) (w : String) : Option (String × Nat) :=
  match strip w (dual n) with
  | some s => some (s,2)
  | none => (strip w (singular n)).map (·,1)

theorem candidate_iff (n : Next) (w s : String) (k : Nat) :
    read n w = some (s,k) ↔
      (k = 2 ∧ s ++ dual n = w) ∨ (k = 1 ∧ s ++ singular n = w) := by
  rw [read]
  cases h : strip w (dual n) with
  | none =>
    have no : s ++ dual n ≠ w := fun e => by
      rw [(strip_iff ..).mpr e] at h
      contradiction
    simp [strip_iff,no,eq_comm (a := k)]
    exact ⟨fun ⟨_,e,rfl,j⟩ => ⟨j,e⟩,fun ⟨j,e⟩ => ⟨s,e,rfl,j⟩⟩
  | some v =>
    obtain rfl := (strip_iff ..).mp h
    have no : s ++ singular n ≠ v ++ dual n := (separate n v s).symm
    simp only [← strip_iff] at no
    simp [← strip_iff,h,no,eq_comm (a := k),and_comm]

theorem writes_iff (n : Next) (w : String) (xs : Body) (d : B063.Case)
    (k : Nat) (c : Conditions) :
    (∃ ys, ys ∈ runE xs d k n c ∧ render ys = w) ↔
      Valid xs ∧ ((Direct d ∧ k = 2 ∧ text xs ++ dual n = w) ∨
        (d = .loc ∧ k = 1 ∧ text xs ++ singular n = w)) := by
  simp only [runE_iff]
  constructor
  · rintro ⟨_,⟨v,⟨a,b,rfl⟩|⟨a,b,rfl⟩⟩,h⟩
    · exact ⟨v,.inl ⟨a,b,(rendered_dual ..).symm.trans h⟩⟩
    · exact ⟨v,.inr ⟨a,b,(rendered_singular ..).symm.trans h⟩⟩
  · rintro ⟨v,⟨a,b,rfl⟩|⟨a,b,rfl⟩⟩
    · exact ⟨_,⟨v,.inl ⟨a,b,rfl⟩⟩,rendered_dual ..⟩
    · exact ⟨_,⟨v,.inr ⟨a,b,rfl⟩⟩,rendered_singular ..⟩

-- connects: Panini.Whole.VowelDual | Panini.Whole.VowelTail | read_iff | Recover the written body and count from rendered oral derivations before checking the ordinary nominal base.
theorem read_iff (n : Next) (w : String) (xs : Body) (k : Nat) (c : Conditions) :
    (read n w = some (text xs,k) ∧ Valid xs) ↔
      ∃ d ys, ys ∈ runE xs d k n c ∧ render ys = w := by
  simp only [candidate_iff,writes_iff]
  constructor
  · rintro ⟨h|h,v⟩
    · exact ⟨.nom,v,.inl ⟨.inl rfl,h⟩⟩
    · exact ⟨.loc,v,.inr ⟨rfl,h⟩⟩
  · rintro ⟨_,v,⟨_,e⟩|⟨_,e⟩⟩
    · exact ⟨.inl e,v⟩
    · exact ⟨.inr e,v⟩

theorem round_trip {n : Next} {xs : Body} {d : B063.Case} {k : Nat} {c : Conditions}
    {ys : Phrase} (h : ys ∈ runE xs d k n c) :
    read n (render ys) = some (text xs,k) :=
  ((read_iff n _ xs k c).mpr ⟨d,ys,h,rfl⟩).1

theorem cell_iff (n : Next) (w : String) (xs : Body) (d : B063.Case)
    (k : Nat) (c : Conditions) :
    (∃ ys, ys ∈ runE xs d k n c ∧ render ys = w) ↔
      read n w = some (text xs,k) ∧ Valid xs ∧ VowelTail.Cell d k := by
  rw [writes_iff,candidate_iff]
  constructor
  · rintro ⟨v,⟨a,b,h⟩|⟨a,b,h⟩⟩
    · exact ⟨.inl ⟨b,h⟩,v,.inl ⟨a,b⟩⟩
    · exact ⟨.inr ⟨b,h⟩,v,.inr ⟨a,b⟩⟩
  · rintro ⟨⟨rfl,h⟩|⟨rfl,h⟩,v,⟨a,b⟩|⟨a,b⟩⟩ <;>
      first | contradiction | exact ⟨v,.inl ⟨a,b,h⟩⟩ | exact ⟨v,.inr ⟨a,b,h⟩⟩

/-- Once a reading has succeeded, all other possible oral analyses
are determined by the body spelling, count and admissible cases.
Validity transports along equality of body spellings. -/
theorem readings {n : Next} {xs : Body} {d : B063.Case} {k : Nat} {c : Conditions}
    {ys : Phrase} (h : ys ∈ runE xs d k n c) (zs : Body) (e : B063.Case)
    (l : Nat) (c' : Conditions) :
    (∃ us, us ∈ runE zs e l n c' ∧ render us = render ys) ↔
      text xs = text zs ∧ k = l ∧ VowelTail.Cell e l := by
  rw [cell_iff,round_trip h,Option.some.injEq,Prod.mk.injEq]
  constructor
  · exact fun ⟨⟨t,a⟩,_,p⟩ => ⟨t,a,p⟩
  · rintro ⟨t,a,p⟩
    have v := ((runE_iff ..).mp h).1
    exact ⟨⟨t,a⟩,by simpa only [Valid,t] using v,p⟩

theorem same_text {n : Next} {xs zs : Body} {d e : B063.Case} {k l : Nat}
    {c c' : Conditions} {ys us : Phrase}
    (h : ys ∈ runE xs d k n c) (g : us ∈ runE zs e l n c') :
    render ys = render us ↔ text xs = text zs ∧ k = l := by
  constructor
  · intro eq
    have t := round_trip h
    rw [eq,round_trip g] at t
    exact Prod.mk.inj (Option.some.inj t.symm)
  · rintro ⟨eq,rfl⟩
    rcases (runE_iff ..).mp h with ⟨_,⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩⟩ <;>
      rcases (runE_iff ..).mp g with ⟨_,⟨_,a,rfl⟩|⟨_,a,rfl⟩⟩ <;>
      first | contradiction | simp [rendered_dual,rendered_singular,eq]

open VowelDual (phal atra)

/-- Segmentation ambiguity in the model, without a claim that the
artificial split of ph is a separate lexical stem. -/
private def splitPh : Body := [.listed .p,.listed .h,.listed .a,.listed .l]

example :
    held phal (.listed .e) atra ∈ runE phal .nom 2 atra {} ∧
    held splitPh (.listed .e) atra ∈ runE splitPh .acc 2 atra {} ∧
    held phal (.listed .e) atra ≠ held splitPh (.listed .e) atra ∧
    render (held phal (.listed .e) atra) = "phaleatra" ∧
    render (held splitPh (.listed .e) atra) = "phaleatra" := by decide +kernel

example :
    read atra "phaleatra" = some ("phal",2) ∧
    read atra "phaletra" = some ("phal",1) ∧
    read (.iti false) "phalayiti" = some ("phal",1) ∧
    read (.iti false) "phaleiti" = some ("phal",2) ∧
    read (.other .ai [] false) "phalayai" = some ("phal",1) ∧
    read (.other .ai [] false) "phaleai" = some ("phal",2) ∧
    read atra "phalayatra" = none ∧ read atra "phaletri" = none := by decide

/-- Matching the written suffix alone does not validate the body. -/
example : read atra "etra" = some ("",1) ∧ ¬ Valid [] := by
  rw [Valid,← Nominal.parse_iff]
  decide

end Panini.Whole.VowelWritten
