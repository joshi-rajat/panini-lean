import Panini.Whole.DeclStops

/-!
# An open right context after six nominal endings

Use the joined, post-ṇatva input of DeclStops. A following word starts
with short a and the rest is an arbitrary sequence of B126 phones. No
lexical test on either word belongs to this local pass. Even an empty
remainder leaves a pronounced onset, so this is never pause.

The checks still receive the actual following phones. We prove that
extending the right context past its first phone cannot change any
of the choices made here. Right cancellation then recovers the common
span from the established adverb calculation. No choice of adverb
enters the executable operation.

For the readings of 8.2.39, 8.2.64, 8.3.23, 8.3.32 and 8.4.55–56 see
Whole.DeclStops, Certified.ConsonantChoice and Certified.Sibilants.
The extension lemma concerns just those local instructions, before
any further lexical, consonant or accent operations.
-/

namespace Panini.Whole.DeclOpenStops
open Batch.B126 (Phone Form)
open DeclStops (Final splitEnd join fromM fromN dental_eq copy_iff labial_iff)
open Certified.ConsonantChoice (exactEndM EndMSpec RootM)

def framed (xs : Form) (s : String) (t : Form) : List String :=
  (splitEnd s).toList.flatMap fun a => join (xs ++ a.1) a.2 (.p .a) t

def run (s : String) (t : Form) : List String := framed [] s t

/-- Expected joint span, including the first a of the next word. -/
def core (s : String) : List String :=
  if s = "āt" then ["āda"]
  else if s ∈ ["am","ān","ābhyām","ānām","āṇām"] then [s ++ "a"]
  else []

private theorem spell_append (xs ys : Form) :
    Ru.spell (xs ++ ys) = Ru.spell xs ++ Ru.spell ys := by
  simp only [Ru.spell,List.map_append,Grammar.Phonemes.spell_append]

/-- For these individual operations even a consonant onset suffices
to fix the choice. The nasal queries see the first phone of t, which
can change from absent to present in this comparison. -/
-- connects: Panini.Certified.ConsonantChoice | Panini.Certified.Sibilants | join_append | Once the next onset is known, extending its word preserves the choices for inflectional m, n and t.
theorem join_append (xs : Form) (x : Final) (p : Phone) (t u : Form) :
    join xs x p (t ++ u) = (join xs x p t).map (· ++ Ru.spell u) := by
  have m : fromM none xs p (t ++ u) = fromM none xs p t := by
    have e := Bool.eq_iff_iff.mpr ((labial_iff xs p (t ++ u)).trans (labial_iff xs p t).symm)
    simp [fromM,exactEndM.iff_spec,EndMSpec,RootM,e]
  have n : fromN xs p (t ++ u) = fromN xs p t := by
    have e := Bool.eq_iff_iff.mpr ((copy_iff xs p (t ++ u)).trans (copy_iff xs p t).symm)
    simp only [fromN,e]
  have tail : Ru.spell (p :: (t ++ u)) = Ru.spell (p :: t) ++ Ru.spell u :=
    spell_append (p :: t) u
  cases x <;> simp [join,m,n,dental_eq,tail,String.append_assoc,Function.comp_def]

theorem framed_append (xs : Form) (s : String) (t u : Form) :
    framed xs s (t ++ u) = (framed xs s t).map (· ++ Ru.spell u) := by
  cases e : splitEnd s <;> simp [framed,e,join_append]

/-- The two known adverbs each provide a witness for cancellation. -/
theorem adverb (xs : Form) (s : String) (q : DrinkGrade.Cue) :
    framed xs s (DrinkGrade.rest q) =
      (core s).map (fun z => Ru.spell xs ++ z ++ Ru.spell (DrinkGrade.rest q)) := by
  change DeclStops.framed xs s q = _
  have h : Ru.spell (DrinkGrade.rest q) = DrinkGrade.tail q := by cases q <;> rfl
  rw [DeclStops.framed_exact,h]
  unfold DeclStops.table core
  split
  · simp [String.append_assoc]
  · split <;> simp [String.append_assoc]

theorem span (xs : Form) (s : String) :
    framed xs s [] = (core s).map (Ru.spell xs ++ ·) := by
  let t := DrinkGrade.rest .place
  have cancel (a b : String) (h : a ++ Ru.spell t = b ++ Ru.spell t) : a = b := by
    have d := congrArg String.data h
    simp only [String.data_append] at d
    exact String.ext (List.append_cancel_right d)
  apply (List.map_inj_right (f := (· ++ Ru.spell t)) cancel).mp
  rw [← framed_append,List.nil_append,List.map_map]
  exact adverb xs s .place

theorem framed_exact (xs : Form) (s : String) (t : Form) :
    framed xs s t = (core s).map (fun z => Ru.spell xs ++ z ++ Ru.spell t) := by
  have h := framed_append xs s [] t
  rw [List.nil_append,span,List.map_map] at h
  exact h

theorem exact (s : String) (t : Form) : run s t = (core s).map (· ++ Ru.spell t) := by
  simpa [run,show Ru.spell [] = "" from rfl] using framed_exact [] s t

/-- For a recognized ending, hearing the entire result determines the
spelling of the remainder. Its segmentation can still be ambiguous. -/
theorem same_right (xs : Form) (s : String) (t u : Form) (h : core s ≠ []) :
    framed xs s t = framed xs s u ↔ Ru.spell t = Ru.spell u := by
  rw [framed_exact,framed_exact,List.map_inj_left]
  constructor
  · intro e
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ h
    have d := congrArg String.data (e z hz)
    simp only [String.data_append] at d
    exact String.ext (List.append_cancel_left d)
  · intro he z _
    rw [he]

example : framed [.p .d,.p .e,.p .v] "am" [.p .g,.p .n,.p .i,.p .m] =
    ["devamagnim"] ∧ run "ān" [.p .«ś»,.p .v,.p .a,.p .m] = ["ānaśvam"] := by decide

example : run "āt" [] = ["āda"] ∧ run "ād" [] = [] ∧
    run "āt" [.p .kh] = run "āt" [.p .k,.p .h] := by decide

end Panini.Whole.DeclOpenStops
