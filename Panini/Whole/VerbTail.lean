import Panini.Whole.VowelVerb

/-!
# Finding the last finite word with no supplied cut

Take the three transitive events of Sight, with ordinary third-person
active present agreement as in VowelVerb. The last word has already
undergone the pause treatment. In particular, the dual has final ḥ.
Assume its left edge survives unchanged. All earlier material is opaque
and may be empty. Nothing here segments or licenses that material.

Work from right to left in precomposed IAST. First take the paused
ending, then the stem immediately adjacent to it. The remaining text
is returned verbatim. The claim concerns this inventory alone, even
when a longer word outside it could end in the same letters.
-/
namespace Panini.Whole.VerbTail
open Batch Certified
open Sight (Event)
open B063 (Count)

def stem : List Char → Option (Event × List Char)
  | 'y' :: 'ś' :: 'a' :: 'p' :: rest => some (.see,rest)
  | 'b' :: 'i' :: 'p' :: rest => some (.drink,rest)
  | 'r' :: 'a' :: 't' :: rest => some (.cross,rest)
  | _ => none

theorem stem_iff (ys : List Char) (e : Event) (xs : List Char) :
    stem ys = some (e,xs) ↔ ys = (PresentGrade.stem e.root).toList.reverse ++ xs := by
  constructor
  · rw [stem.eq_def]
    split
    all_goals first
      | rintro h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl
      | simp
  · rintro rfl
    cases e <;> rfl

def read (w : String) : Option (String × Event × Count) :=
  (VowelVerb.split true w.toList.reverse).bind fun p =>
    (stem p.2).map fun q => (String.mk q.2.reverse,q.1,p.1)

theorem read_iff (w pre : String) (e : Event) (m : Count) :
    read w = some (pre,e,m) ↔ w = pre ++ Sight.finite e m := by
  simp only [read,Option.bind_eq_some,Option.map_eq_some',
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨k,xs⟩,h,⟨f,ys⟩,p,a,rfl,rfl⟩
    rw [VowelVerb.split_iff] at h
    rw [stem_iff] at p
    change xs = _ at p
    rw [← a]
    apply String.ext
    apply List.reverse_inj.mp
    change w.toList.reverse =
      (ys.reverse ++ ((PresentGrade.stem f.root).toList ++ (Sight.ending k).toList)).reverse
    rw [h,p,List.reverse_append,List.reverse_append,List.reverse_reverse,List.append_assoc]
    rfl
  · rintro rfl
    refine ⟨(m,(PresentGrade.stem e.root).toList.reverse ++ pre.toList.reverse),?_,
      (e,pre.toList.reverse),(stem_iff ..).mpr rfl,?_,rfl,rfl⟩
    · rw [VowelVerb.split_iff]
      change (pre.toList ++ ((PresentGrade.stem e.root).toList ++ (Sight.ending m).toList)).reverse = _
      rw [List.reverse_append,List.reverse_append,List.append_assoc]
      rfl
    · simp

theorem unique (pre post : String) (e f : Event) (m n : Count) :
    pre ++ Sight.finite e m = post ++ Sight.finite f n ↔
      pre = post ∧ e = f ∧ m = n := by
  rw [← read_iff,(read_iff _ pre e m).mpr rfl,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq]

/-- Prepending text does not alter any earlier successful reading.
For words of at least eight characters it cannot repair a failed
reading either. The bound concerns the test and counts characters,
not bytes. The implementation reverses the entire input list. -/
theorem window (pre w : String) (h : 8 ≤ w.length) :
    read (pre ++ w) = (read w).map (fun a => (pre ++ a.1,a.2)) := by
  cases r : read w with
  | some a =>
    rcases a with ⟨u,e,m⟩
    rw [(read_iff ..).mp r,← String.append_assoc]
    exact (read_iff ..).mpr rfl
  | none =>
    cases s : read (pre ++ w) with
    | none => rfl
    | some a =>
      rcases a with ⟨u,e,m⟩
      have k := (read_iff ..).mp s
      have v : (Sight.finite e m).data <:+ (pre ++ w).data := by
        rw [k,String.data_append]
        exact List.suffix_append _ _
      have t : w.data <:+ (pre ++ w).data := by
        rw [String.data_append]
        exact List.suffix_append _ _
      have bound : (Sight.finite e m).data.length ≤ 8 := by cases e <;> cases m <;> decide
      obtain ⟨ys,z⟩ := List.suffix_of_suffix_length_le v t (Nat.le_trans bound h)
      have p : w = String.mk ys ++ Sight.finite e m := String.ext z.symm
      rw [(read_iff ..).mpr p] at r
      contradiction

/-- The last seven characters alone cannot decide acceptance.
The missing p could belong to the stem. -/
theorem sharp :
    "aśyataḥ".length = 7 ∧ read "aśyataḥ" = none ∧
      read ("p" ++ "aśyataḥ") = some ("",.see,.du) := by decide

theorem parsed (w pre : String) (e : Event) (m : Count) :
    read w = some (pre,e,m) ↔
      ∃ verb, pre ++ verb = w ∧ VowelVerb.parse verb = some (e,m) := by
  simp only [read_iff,VowelVerb.parse_iff]
  constructor
  · exact fun h => ⟨_,h.symm,rfl⟩
  · rintro ⟨_,p,rfl⟩
    exact p.symm

-- connects: Panini.Whole.VowelVerb | Panini.Whole.SightSentence | run_iff | A single unsegmented string yields the same finite event and controller number as the licensed present at pause.
theorem run_iff (w pre : String) (e : Event) (t : Tense.Calendar) (id count : Nat) :
    (∃ verb, pre ++ verb = w ∧ verb ∈ VowelVerb.run e t id count) ↔
      Tense.Present t ∧ ∃ m, Nominal.Numbered count m ∧ read w = some (pre,e,m) := by
  simp only [VowelVerb.run_iff,parsed]
  constructor
  · rintro ⟨verb,h,p,m,k,r⟩
    exact ⟨p,m,k,verb,h,r⟩
  · rintro ⟨p,m,k,verb,h,r⟩
    exact ⟨verb,h,p,m,k,r⟩

theorem generated (w pre : String) (e : Event) (m : Count) (t : Tense.Calendar)
    (id count : Nat) (p : Tense.Present t) (k : Nominal.Numbered count m) :
    read w = some (pre,e,m) ↔ ∃ verb, pre ++ verb = w ∧ verb ∈ VowelVerb.run e t id count := by
  rw [parsed]
  simp only [VowelVerb.inverse e t id count _ m p k]

/-- Even if two analyses posit different controllers or times, they
cannot change the boundary, the verbal event or the number column.
Different plural cardinalities can occupy the same column. -/
theorem agreement {pre post u v : String} {e f : Event} {s t : Tense.Calendar}
    {i j a b : Nat} (h : u ∈ VowelVerb.run e s i a) (k : v ∈ VowelVerb.run f t j b)
    (z : pre ++ u = post ++ v) :
    pre = post ∧ u = v ∧ e = f ∧ ∃ m, Nominal.Numbered a m ∧ Nominal.Numbered b m := by
  obtain ⟨_,m,p,y⟩ := (VowelVerb.run_iff ..).mp h
  obtain ⟨_,n,q,x⟩ := (VowelVerb.run_iff ..).mp k
  rw [(VowelVerb.parse_iff ..).mp y,(VowelVerb.parse_iff ..).mp x] at z ⊢
  obtain ⟨rfl,rfl,rfl⟩ := (unique ..).mp z
  exact ⟨rfl,rfl,rfl,m,p,q⟩

/-- The reader expects the already pronounced final word. A technical
dual in s cannot be rescued by any choice of preceding text. -/
theorem pause (pre : String) (e : Event) (m : Count) :
    read (pre ++ Sight.technical e m) = if m = .du then none else some (pre,e,m) := by
  cases m with
  | du =>
    cases e <;> simp only [read,String.toList,String.data_append,List.reverse_append] <;>
      rfl
  | sg | pl =>
    rw [if_neg (by decide),read_iff]
    rfl

/-- The two pause prescriptions may inspect the final segment of
the entire uncut string. Their intermediate body must include all
the preceding text, even if that text itself ends in a verb. -/
-- connects: Panini.Certified.Pause | Panini.Whole.SightSentence | dual_at_pause | The two certified pause steps on the complete string yield exactly the dual found by the suffix reader.
theorem dual_at_pause (w pre : String) (e : Event) :
    read w = some (pre,e,.du) ↔
    ∃ xs last ys middle, (pre ++ Sight.technical e .du).data = xs ++ [last] ∧
      Pause.ruRun ⟨xs,last,true,(ys,middle)⟩ = true ∧
      Pause.visargaRun ⟨ys,middle,.pause,w.data⟩ = true := by
  let base := pre.data ++ ((PresentGrade.stem e.root).data ++ ['a','t','a'])
  have before : (pre ++ Sight.technical e .du).data = base ++ ['s'] := by
    simp only [base,String.data_append,List.append_assoc]
    cases e <;> rfl
  have after : (pre ++ Sight.finite e .du).data = base ++ ['ḥ'] := by
    simp only [base,String.data_append,List.append_assoc]
    cases e <;> rfl
  simp only [read_iff,before,Pause.exactRu.iff_spec,Pause.exactVisarga.iff_spec,
    Pause.Ru,Pause.Visarga]
  constructor
  · rintro rfl
    exact ⟨base,'s',base,.ru,rfl,⟨trivial,.inl rfl,rfl,rfl⟩,.inr rfl,.inl rfl,after⟩
  · rintro ⟨xs,last,_,_,a,⟨_,_,rfl,rfl⟩,_,_,z⟩
    rw [← List.append_inj_left' a rfl] at z
    exact String.ext (z.trans after.symm)

theorem samples :
    read "paśyati" = some ("",.see,.sg) ∧
    read "phaleatrapaśyataḥ" = some ("phaleatra",.see,.du) ∧
    read "jalaṃpibanti" = some ("jalaṃ",.drink,.pl) ∧
    read "paśyatitarati" = some ("paśyati",.cross,.sg) ∧
    read "āśīḥtarataḥ" = some ("āśīḥ",.cross,.du) ∧
    read "phaleatrapaśyatas" = none ∧ read "pibatiḥ" = none ∧
    read "tiṣṭhanti" = none ∧ read "tarataḥ " = none ∧ read "" = none := by
  repeat' first | rfl | constructor

end Panini.Whole.VerbTail
