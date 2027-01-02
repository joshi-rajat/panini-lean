import Panini.Whole.VowelTail
import Panini.Grammar.Phonemes

/-!
# How many segmented bodies spell a given IAST string?

Use the exact lowercase, precomposed alphabet of Grammar.Phonemes.
A VowelDual body is any sequence of the forty-six phones. The empty
sequence is allowed. This is a spelling inverse before any stem or case test.

Every two-character token is also a pair of one-character tokens.
The final characters of the long tokens are i, u and h. None can
begin another long token. Hence the choices of whether to split
these tokens are independent, and each doubles the count.
-/

namespace Panini.Whole.BodyCount
open Batch Integration
open B163 (Phone Stem)
open Grammar.Phonemes (readIAST token? token_iff to126 from126)
open VowelDual (Body)

def toStem (xs : Body) : Stem := xs.map (from126 ∘ WordContact.phone)
def toBody (ps : Stem) : Body := ps.map (VowelTail.unphone ∘ to126)

theorem toStem_toBody (ps : Stem) : toStem (toBody ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [toStem,toBody,List.map_cons,Function.comp_apply,VowelTail.phone_unphone] at ih ⊢
    rw [ih]
    cases p <;> rfl

theorem toBody_toStem (xs : Body) : toBody (toStem xs) = xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [toStem,toBody,List.map_cons] at ih ⊢
    rw [ih]
    cases p <;> rfl

def bodies (w : String) : List Body := (readIAST w).map toBody

-- connects: Panini.Grammar.Phonemes | Panini.Whole.VowelDual | mem_bodies | All and only the segmented bodies with this unsegmented spelling are recovered.
theorem mem_bodies (xs : Body) (w : String) : xs ∈ bodies w ↔ VowelDual.text xs = w := by
  change xs ∈ (readIAST w).map toBody ↔ Nasal.spell (toStem xs) = w
  rw [List.mem_map,← Grammar.Phonemes.mem_readIAST]
  constructor
  · rintro ⟨ps,p,rfl⟩
    rwa [toStem_toBody]
  · exact fun h => ⟨_,h,toBody_toStem _⟩

private def read (cs : List Char) := readIAST ⟨cs⟩

private def branch (cs : List Char) (rest : List Stem) :=
  match token? cs with
  | none => []
  | some p => rest.map (p :: ·)

private theorem one (a : Char) : read [a] = branch [a] [[]] := rfl

private theorem two (a b : Char) (cs : List Char) :
    read (a :: b :: cs) = branch [a,b] (read cs) ++ branch [a] (read (b :: cs)) := rfl

private theorem unique_branch (cs : List Char) {xs : List Stem} (h : xs.Nodup) :
    (branch cs xs).Nodup := by
  unfold branch
  split
  · exact List.nodup_nil
  · exact List.pairwise_map.mpr (h.imp (fun ne e => ne (List.cons.inj e).2))

private theorem starts {cs : List Char} {xs : List Stem} {u : Stem}
    (h : u ∈ branch cs xs) :
    ∃ p ps, (Nasal.iast p).data = cs ∧ u = p :: ps := by
  unfold branch at h
  split at h
  · contradiction
  · rename_i p e
    obtain ⟨ps,_,rfl⟩ := List.mem_map.mp h
    exact ⟨p,ps,(token_iff ..).mp e,rfl⟩

private theorem unique_read : ∀ cs, (read cs).Nodup
  | [] => by change ([[]] : List Stem).Nodup; simp
  | [a] => by rw [one]; exact unique_branch _ (by simp)
  | a :: b :: cs => by
    rw [two]
    refine List.pairwise_append.mpr
      ⟨unique_branch _ (unique_read cs),unique_branch _ (unique_read (b :: cs)),?_⟩
    intro u m v n e
    obtain ⟨p,_,hp,rfl⟩ := starts m
    obtain ⟨q,_,hq,rfl⟩ := starts n
    obtain rfl := (List.cons.inj e).1
    rw [hp] at hq
    cases hq

theorem distinct (w : String) : (bodies w).Nodup := by
  refine List.pairwise_map.mpr ((unique_read w.data).imp ?_)
  intro xs ys ne e
  apply ne
  simpa only [toStem_toBody] using congrArg toStem e

def letter (c : Char) := (token? [c]).isSome

def pair (a b : Char) := (token? [a,b]).isSome

theorem pair_iff (a b : Char) : pair a b = true ↔
    (a = 'a' ∧ (b = 'i' ∨ b = 'u')) ∨
    (a ∈ ['k','g','c','j','ṭ','ḍ','t','d','p','b'] ∧ b = 'h') := by
  constructor
  · intro h
    obtain ⟨p,e⟩ := Option.isSome_iff_exists.mp h
    have k := (token_iff ..).mp e
    cases p with
    | listed sound => cases sound <;> cases k <;> decide
    | _ => cases k
  · rintro (⟨rfl,rfl|rfl⟩|⟨h,rfl⟩)
    · decide
    · decide
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private def finalChar (c : Char) := ['i','u','h'].contains c

private theorem parts {a b : Char} (h : pair a b = true) :
    letter a = true ∧ letter b = true ∧ finalChar a = false ∧ finalChar b = true := by
  rcases (pair_iff ..).mp h with ⟨rfl,rfl|rfl⟩|⟨m,rfl⟩
  · decide
  · decide
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem disjoint {a b : Char} (h : pair a b = true) (c : Char) : pair b c = false := by
  cases e : pair b c with
  | false => rfl
  | true => exact (Bool.false_ne_true ((parts e).2.2.1.symm.trans (parts h).2.2.2)).elim

def known (w : String) := w.data.all letter

/-- Count every two-character token, advancing by just one character. -/
def count : List Char → Nat
  | [] | [_] => 0
  | a :: b :: cs => count (b :: cs) + if pair a b then 1 else 0

def digraphs (w : String) := count w.data

private theorem skip {a b : Char} (h : pair a b = true) (cs : List Char) :
    count (b :: cs) = count cs := by
  cases cs with
  | nil => rfl
  | cons c cs => rw [count,disjoint h c]; simp

private theorem branch_length (cs : List Char) (xs : List Stem) :
    (branch cs xs).length = if (token? cs).isSome then xs.length else 0 := by
  cases h : token? cs <;> simp [branch,h]

private theorem read_length : ∀ cs,
    (read cs).length = if cs.all letter then 2 ^ count cs else 0
  | [] => rfl
  | [a] => by rw [one,branch_length]; simp [count,letter]
  | a :: b :: cs => by
    rw [two,List.length_append,branch_length,branch_length,read_length cs,
      read_length (b :: cs),count]
    change (if pair a b then _ else _) + (if letter a then _ else _) = _
    cases h : pair a b with
    | false => cases k : letter a <;> simp [k]
    | true =>
      obtain ⟨u,v,_⟩ := parts h
      rw [skip h]
      cases k : cs.all letter <;> simp [u,v,k,Nat.pow_succ,Nat.mul_two]

-- connects: Panini.Grammar.Phonemes | Panini.Whole.VowelTail | length | The disjoint digraphs each double the number of segmented bodies when all characters are known.
theorem length (w : String) :
    (bodies w).length = if known w then 2 ^ digraphs w else 0 := by
  rw [bodies,List.length_map]
  exact read_length w.data

theorem known_iff (w : String) :
    known w = true ↔ ∃ xs, VowelDual.text xs = w := by
  simp only [← mem_bodies,← List.length_pos_iff_exists_mem,length]
  cases known w with
  | false => simp
  | true => exact iff_of_true rfl (Nat.pow_pos (by decide))

theorem known_text (xs : Body) : known (VowelDual.text xs) = true :=
  (known_iff _).mpr ⟨xs,rfl⟩

theorem length_text (xs : Body) :
    (bodies (VowelDual.text xs)).length = 2 ^ digraphs (VowelDual.text xs) := by
  rw [length,if_pos (known_text xs)]

theorem empty_iff (w : String) :
    bodies w = [] ↔ ∃ c ∈ w.data, token? [c] = none := by
  have e : bodies w = [] ↔ known w = false := by
    rw [← List.length_eq_zero_iff,length]
    cases known w with
    | false => simp
    | true => exact iff_of_false (Nat.ne_of_gt (Nat.pow_pos (by decide))) (by decide)
  rw [e,known,List.all_eq_false]
  simp [letter]

theorem unique_iff (w : String) :
    (bodies w).length = 1 ↔ known w = true ∧ digraphs w = 0 := by
  rw [length]
  cases known w with
  | false => simp
  | true =>
    cases digraphs w with
    | zero => simp
    | succ n => simp [Nat.pow_succ]; omega

theorem exact_recovery (xs : Body) :
    bodies (VowelDual.text xs) = [xs] ↔ digraphs (VowelDual.text xs) = 0 := by
  have h := (unique_iff (VowelDual.text xs)).trans (and_iff_right (known_text xs))
  rw [← h,List.length_eq_one_iff]
  constructor
  · exact fun k => ⟨xs,k⟩
  · rintro ⟨ys,e⟩
    have p := (mem_bodies xs (VowelDual.text xs)).mpr rfl
    rw [e,List.mem_singleton] at p
    exact p.symm ▸ e

theorem controls :
    bodies "" = [[]] ∧ bodies "kṛ" = [[.listed .k,.listed .«ṛ»]] ∧
    bodies "phal" = [[.listed .ph,.listed .a,.listed .l],
      [.listed .p,.listed .h,.listed .a,.listed .l]] ∧
    digraphs "aikhṭhau" = 4 ∧ (bodies "aikhṭhau").length = 16 ∧
    bodies "aḥ" = [] ∧ bodies "kh?" = [] := by
  decide

end Panini.Whole.BodyCount
