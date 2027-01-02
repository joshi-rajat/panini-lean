import Panini.Whole.DeclRepeat
import Panini.Whole.DeclLast
import Panini.Whole.DeclSaturate

/-!
# Which texts reach the maximum?

Equality in the counting bound leaves no unused digit string.
Two of those strings force the final character to be e. For every
permitted shorter code, append 1. Its reading must finish in a
one-character locative with no intervening body, since the preceding
digit cannot be 2. Removing it shows that the prefix has the same
saturation property. This forces the entire spelling after its initial.
-/

namespace Panini.Whole.DeclExtremal
open Batch Certified
open B063 (Count)
open DeclBound (Digits Packed Ends Legal)
open DeclSaturate (Saturated)
open Integration.Retroflex (alphabet)

theorem final_e {cs : List Char} {n : Nat} (h : Saturated cs n) :
    ∃ p, cs = p ++ ['e'] := by
  apply DeclLast.last (n := n)
  · apply h
    · simp
    · rw [List.replicate_succ]; rfl
    · exact ⟨_,1,rfl,by decide⟩
  · apply h
    · simp
    · rfl
    · exact ⟨2 :: List.replicate n 0,1,rfl,by decide⟩

theorem shorten {p : List Char} {ds : Digits} (end_d : Ends ds)
    {zs : List DeclChunk.Tag} {letters : List Char} {digits : Digits}
    (packed : Packed zs letters digits)
    (txt : letters = p ++ ['e']) (k : digits = ds ++ [1]) :
    ∃ ys, Packed ys p ds := by
  cases packed with
  | nil => simp at txt
  | @snoc xs cs ls z s prev h =>
    obtain ⟨rfl,len⟩ := DeclLast.last_e h txt
    have t : cs ++ z.body.data = p := List.append_cancel_right txt
    have d := (List.append_inj' k len).1
    obtain ⟨rfl,zero⟩ := DeclBound.undo (DeclBound.stop prev) (.inr end_d)
      z.body.data.length 0 (by simpa using d)
    rw [List.length_eq_zero_iff.mp zero,List.append_nil] at t
    exact ⟨xs,t ▸ prev⟩

theorem peel {p : List Char} {n : Nat} (h : Saturated (p ++ ['e']) (n+1)) :
    Saturated p n := by
  intro ds l hd fin
  have start : (ds ++ [1]).head? = some 2 := by
    cases ds with
    | nil => contradiction
    | cons => exact hd
  obtain ⟨_,p⟩ := h (ds ++ [1]) (by simp [l]) start ⟨_,1,rfl,by decide⟩
  exact shorten fin p rfl rfl

theorem shape {cs : List Char} {n : Nat} (l : cs.length = n + 2) (h : Saturated cs n) :
    ∃ c, cs = c :: List.replicate (n + 1) 'e' := by
  induction n generalizing cs with
  | zero =>
    obtain ⟨p,rfl⟩ := final_e h
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (show p.length = 1 by simpa using l)
    exact ⟨c,rfl⟩
  | succ n ih =>
    obtain ⟨p,rfl⟩ := final_e h
    obtain ⟨c,rfl⟩ := ih (by simpa using l) (peel h)
    exact ⟨c,by rw [List.cons_append,← List.replicate_succ']⟩

def Form (u : String) (n : Nat) :=
  ∃ c ∈ alphabet, u.data = c :: List.replicate (n+1) 'e'

theorem blocks (m : Count) (u : String) (n : Nat) (l : u.data.length = n + 2) :
    (DeclListen.blocks m true u).length = 2 * 3 ^ n ↔ Form u n := by
  cases u with
  | mk cs =>
    constructor
    · intro eq
      obtain ⟨c,rfl⟩ := shape l (DeclSaturate.full m _ n l eq)
      rw [DeclRepeat.count] at eq
      refine ⟨c,?_,rfl⟩
      split at eq
      · assumption
      · exact ((Nat.ne_of_gt (Nat.mul_pos (by decide : 2 > 0)
          (Nat.pow_pos (by decide : 3 > 0)))) eq.symm).elim
    · rintro ⟨c,h,rfl⟩
      exact DeclRepeat.length m c h n

theorem count (u : String) (n : Nat) (l : u.data.length = n + 2)
    (q : DrinkGrade.Cue) (e : Sight.Event) (m : Count) :
    DeclFast.count (DeclBound.print u q e m) = 2 * 3 ^ n ↔ Form u n := by
  have h : DeclListen.header (DeclBound.print u q e m) = some (u,q,e,m) :=
    (DeclListen.header_iff ..).mpr ((VerbTail.read_iff ..).mpr rfl)
  have ne : u ≠ "" := by rintro rfl; simp at l
  rw [DeclFast.exact,DeclListen.read,h]
  simpa only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    if_neg ne,List.length_map] using blocks m u n l

/-- Equality can be witnessed by any set of sufficiently many different
legal readings. There is no requirement to prove exhaustiveness first. -/
-- connects: Panini.Whole.DeclSaturate | Panini.Whole.DeclInverse | classify | Equality in the reading bound forces a run of e after the first character and every supported initial works.
theorem classify (t : Tense.Calendar) (p : Tense.Present t)
    (u : String) (n : Nat) (l : u.data.length = n + 2)
    (q : DrinkGrade.Cue) (e : Sight.Event) (m : Count) :
    (∃ xs : List DeclListen.Reading, xs.Nodup ∧ xs.length = 2 * 3 ^ n ∧
      ∀ r ∈ xs, Legal t (DeclBound.print u q e m) r) ↔ Form u n := by
  rw [← count u n l q e m]
  constructor
  · rintro ⟨xs,d,h,a⟩
    refine Nat.le_antisymm (DeclBound.upper n u q e m l) ?_
    rw [DeclFast.exact,← h]
    apply DeclCapacity.count _ _ Eq d
    · exact fun r hr => ⟨r,((DeclInverse.inverse ..).mp (a r hr)).2,rfl⟩
    · exact fun _ _ _ _ _ x y => x.trans y.symm
  · intro eq
    rw [DeclFast.exact] at eq
    exact ⟨_,DeclListen.distinct _,eq,fun r h => (DeclInverse.inverse ..).mpr ⟨p,h⟩⟩

end Panini.Whole.DeclExtremal
