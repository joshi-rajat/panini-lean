import Panini.Nagari
import Panini.Initial

/-!
# Faithful transcription of printed boundary variants

The edition uses an explicit virāma before an independent vowel twice,
in 2.1.43 कृत्यैर्ऋणे and 7.4.7 उर्ऋत्. These spellings preserve the
difference between र् + ऋ and रृ even when the same two sound tokens
result. The division marks an orthographic fact only. It does not posit
extra words, accents or a spoken pause. Numbering is edition-dependent.
Compare कृत्यैर्ऋणे under 2.1.42 at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.42.htm
and the other spelling उरृत् at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.7.htm
-/
namespace Panini.Script
open Nagari Batch

def independent : List Char → Bool
  | [] => false
  | c :: _ => match glyph c with
    | some (.letter (.sound p)) => B163.vowel p
    | _ => false

def split : List Char → List Char × List (List Char)
  | [] => ([],[])
  | c :: cs =>
    let r := split cs
    if c == '्' && independent cs then ([c],r.1 :: r.2)
    else (c :: r.1,r.2)

def parts (cs : List Char) := (split cs).1 :: (split cs).2

theorem lossless (cs : List Char) : (parts cs).flatten = cs := by
  change (split cs).1 ++ (split cs).2.flatten = cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [split]
    split <;> simp [ih]

abbrev Reading := List (List Token)
def write (xs : Reading) := String.mk ((xs.map fun x => (render x).data).flatten)

def read (s : String) : Option Reading :=
  (parts s.data).mapM (fun cs => parse (String.mk cs))

theorem exact_parts (cs : List (List Char)) (xs : Reading) :
    cs.mapM (fun p => parse (String.mk p)) = some xs ↔
    xs.map (fun x => (render x).data) = cs := by
  induction cs generalizing xs with
  | nil => cases xs <;> simp
  | cons a rest ih =>
    cases xs with
    | nil => simp [List.mapM_cons,Option.bind_eq_some]
    | cons x tail =>
      simp [List.mapM_cons,Option.bind_eq_some,parse_iff,ih,String.ext_iff]

theorem correct (s : String) (xs : Reading) :
    read s = some xs ↔ xs.map (fun x => (render x).data) = parts s.data :=
  exact_parts _ _

theorem reconstruct {s : String} {xs : Reading} (h : read s = some xs) :
    write xs = s := by
  rw [write,(correct _ _).mp h,lossless]

theorem injective {s t : String} {xs : Reading}
    (hs : read s = some xs) (ht : read t = some xs) : s = t :=
  (reconstruct hs).symm.trans (reconstruct ht)

theorem two_spellings :
    (read "उर्ऋत्").map List.flatten = (read "उरृत्").map List.flatten ∧
    read "उर्ऋत्" ≠ read "उरृत्" ∧
    (read "कृत्यैर्ऋणे").map (display ∘ List.flatten) = some "kṛtyairṛṇe" := by decide +kernel

end Panini.Script
