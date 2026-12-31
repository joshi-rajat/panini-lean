import Panini.Whole.PlutaReading

/-!
# Final high protraction and the eastern alternatives

In the default reading the final vowel is always chosen. In the
eastern reading a single nonfinal heavy vowel can be chosen instead,
subject to the liquid exception. The whole change can also be declined.
We test the default at the level of the full sentence as well.
-/

namespace Panini.Whole.Pluta
open Batch Certified Grammar.Phonemes
open B163 (Phone Stem)
open WordEndings (Nucleus Vocalic Line prolong)
open ConsonantChoice (AddressSource Protraction)

def inherited (before xs out : Line) :=
  ConsonantChoice.defaultPitch ⟨⟨3772,by decide⟩,⟨before ++ xs,before ++ out⟩⟩

theorem inherit_iff (before xs out : Line) (e : xs ≠ []) :
    inherited before xs out = true ↔ WordEndings.Last ⟨xs,out⟩ .high := by
  rw [inherited,ConsonantChoice.exactDefaultPitch.iff_spec,
    ConsonantChoice.DefaultPitchSpec,and_iff_right (by change 3770 ≤ 3772; decide),
    and_iff_right (by change 3772 ≤ 3795; decide),
    ← WordEndings.changeLast_iff,← WordEndings.changeLast_iff]
  cases g : xs.reverse with
  | nil => simp at g; contradiction
  | cons x l =>
    simp [WordEndings.changeLast,List.reverse_append,g,WordEndings.changeFirst]

def call (prior : List String) (t : Repetition.Finite.Description) (xs out : Line) :
    WordEndings.Call :=
  {addressed := true,extraEffortNeeded := true,earlier := prior,word := t.word.key,
   vocative := t.word.vocative,span := ⟨xs,out⟩}

def fromCall (prior : List String) (t : Repetition.Finite.Description) :=
  AddressSource.distant t.word.vocative true prior t.word.key []

def core (before : Line) (prior : List String) (t : Repetition.Finite.Description)
    (xs : List Beat) : List Line :=
  ((WordEndings.changeLast .high (line xs)).toList).filter fun o =>
    inherited before (line xs) o && WordEndings.distant (call prior t (line xs) o)

theorem distant_iff (prior : List String) (t : Repetition.Finite.Description)
    (xs o : Line) :
    WordEndings.distant (call prior t xs o) = true ↔
      ConsonantChoice.AddressSite (fromCall prior t) ∧ WordEndings.Last ⟨xs,o⟩ .high := by
  simp [WordEndings.exactDistant.iff_spec,WordEndings.DistantSpec,call,fromCall,
    ConsonantChoice.AddressSite,and_assoc]

theorem core_iff (before : Line) (prior : List String) (t : Repetition.Finite.Description)
    (xs : List Beat) (o : Line) :
    o ∈ core before prior t xs ↔
      ConsonantChoice.AddressSite (fromCall prior t) ∧ WordEndings.Last ⟨line xs,o⟩ .high := by
  rw [core,List.mem_filter,Bool.and_eq_true,distant_iff]
  constructor
  · exact fun a => a.2.2
  · intro h
    have g : line xs ≠ [] := by
      obtain ⟨a,x,k,_⟩ := h.2
      change line xs = a ++ [x] at k
      simp [k]
    exact ⟨Option.mem_toList.mpr ((WordEndings.changeLast_iff ..).mpr h.2),
      (inherit_iff _ _ _ g).mpr h.2,h⟩

theorem final_word {xs : List Beat} (z : xs ≠ []) :
    ∃ o, WordEndings.Last ⟨line xs,o⟩ .high := by
  obtain ⟨a,x,rfl⟩ := terminal z
  exact ⟨line a ++ [raised x],line a,note x,by simp [line],rfl⟩

theorem last_iff (xs : List Beat) (o : Line) :
    WordEndings.Last ⟨line xs,o⟩ .high ↔
    ∃ a x, xs = a ++ [x] ∧ o = line a ++ [raised x] := by
  constructor
  · intro h
    by_cases e : xs = []
    · simp [WordEndings.Last,e,line] at h
    obtain ⟨a,x,rfl⟩ := terminal e
    have u : WordEndings.Last ⟨line (a ++ [x]),line a ++ [raised x]⟩ .high :=
      ⟨line a,note x,by simp [line],rfl⟩
    have j := (WordEndings.changeLast_iff ..).mpr u
    have k := (WordEndings.changeLast_iff ..).mpr h
    exact ⟨a,x,rfl,Option.some.inj (k.symm.trans j)⟩
  · rintro ⟨a,x,rfl,rfl⟩
    exact ⟨line a,note x,by simp [line],rfl⟩

theorem subset (before : Line) (prior : List String) (t : Repetition.Finite.Description)
    (xs : List Beat) (o : Line) (m : o ∈ core before prior t xs) :
    o ∈ choices (fromCall prior t) xs ∧ prolonged o = 1 := by
  obtain ⟨k,g⟩ := (core_iff ..).mp m
  obtain ⟨a,x,rfl,rfl⟩ := (last_iff ..).mp g
  have j : Edit (a ++ [x]) (line a ++ [raised x]) :=
    ⟨a,x,[],rfl,.inl rfl,rfl⟩
  rw [exhaustive,option_iff]
  exact ⟨⟨k,by simp,.inr j⟩,(changed j).1⟩


inductive Reading where
  | finalOnly | eastern
  deriving DecidableEq

def target (r : Reading) (prior : List String) (t : Repetition.Finite.Description)
    (xs : List Beat) :=
  let first := core [] prior t xs
  match r with
  | .finalOnly => first
  | .eastern => if first.isEmpty then [] else choices (fromCall prior t) xs

def Selected (r : Reading) (prior : List String) (t : Repetition.Finite.Description)
    (xs : List Beat) (o : Line) :=
  match r with
  | .finalOnly => WordEndings.distant (call prior t (line xs) o) = true
  | .eastern => Options (fromCall prior t) xs o

theorem present (prior : List String) (t : Repetition.Finite.Description) (xs : List Beat) :
    (core [] prior t xs).isEmpty = false ↔
      ConsonantChoice.AddressSite (fromCall prior t) ∧ xs ≠ [] := by
  rw [List.isEmpty_eq_false_iff]
  constructor
  · intro h
    obtain ⟨o,g⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨k,v⟩ := (core_iff ..).mp g
    obtain ⟨a,x,rfl,_⟩ := (last_iff ..).mp v
    exact ⟨k,by simp⟩
  · rintro ⟨h,z⟩
    obtain ⟨o,g⟩ := final_word z
    exact List.ne_nil_of_mem ((core_iff ..).mpr ⟨h,g⟩)

-- connects: Panini.Whole.PlutaChoices | Panini.Certified.WordEndings | resolve | Resolve the sentence-final default against the one-position options for calls requiring extra effort.
theorem resolve (r : Reading) (prior : List String) (t : Repetition.Finite.Description)
    (xs : List Beat) (o : Line) :
    o ∈ target r prior t xs ↔ Selected r prior t xs o := by
  cases r with
  | finalOnly => exact (core_iff ..).trans (distant_iff ..).symm
  | eastern =>
    change o ∈ (if (core [] prior t xs).isEmpty then [] else _) ↔ Options _ _ _
    split
    · rename_i h
      have b : ¬ (ConsonantChoice.AddressSite (fromCall prior t) ∧ xs ≠ []) := by
        rw [← present,h]; decide
      rw [option_iff,← and_assoc]
      simp [b]
    · exact exhaustive ..

theorem exists_target (r : Reading) (prior : List String) (t : Repetition.Finite.Description)
    (xs : List Beat) :
    (∃ o, Selected r prior t xs o) ↔
      ConsonantChoice.AddressSite (fromCall prior t) ∧ xs ≠ [] := by
  cases r with
  | finalOnly =>
    simp only [Selected,distant_iff]
    constructor
    · rintro ⟨o,k,z⟩
      obtain ⟨_,_,rfl,_⟩ := (last_iff ..).mp z
      exact ⟨k,by simp⟩
    · rintro ⟨k,z⟩
      obtain ⟨o,m⟩ := final_word z
      exact ⟨o,k,m⟩
  | eastern =>
    simp only [Selected,option_iff]
    exact ⟨fun ⟨_,k,z,_⟩ => ⟨k,z⟩,fun ⟨k,z⟩ => ⟨_,k,z,.inl rfl⟩⟩

end Panini.Whole.Pluta
