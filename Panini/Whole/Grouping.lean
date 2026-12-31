import Panini.Whole.DistinctForests

/-!
# Public entry points for ordinary genitive grouping

Require a nonempty sequence, distinct occurrence identifiers and
nonempty nominal keys. The lexicon, senses, grammatical numbers,
dependency analyses and possible interpretations are still inputs.
Check one submitted grouping directly or enumerate all groupings.
-/

namespace Panini.Whole.Nested
open Integration

def Domain (xs : List Token) :=
  xs ≠ [] ∧ (xs.map Token.id).Nodup ∧ ∀ x ∈ xs, x.stem ≠ ""

def accepts (xs : List Token) :=
  !xs.isEmpty && decide (xs.map Token.id).Nodup && xs.all fun x => x.stem != ""

theorem accepts_iff (xs : List Token) : accepts xs = true ↔ Domain xs := by
  simp [accepts,Domain,and_assoc]

def run (u : Context) (xs : List Token) :=
  if accepts xs then parses u xs else []

def Legal (u : Context) (xs : List Token) (tr : Trace) (fs : Forest) :=
  Domain xs ∧ (rules u).Complete (.active [] xs) tr (.done fs)

theorem run_iff (u : Context) (xs : List Token) (tr : Trace) (fs : Forest) :
    (tr,fs) ∈ run u xs ↔ Legal u xs tr fs := by
  unfold run
  split <;> simp_all [accepts_iff,Legal,runs_iff]

theorem free (u : Context) (xs : List Token) : Spans u xs (xs.map Tree.leaf) := by
  constructor
  · induction xs with
    | nil => rfl
    | cons x xs ih =>
      change [x] ++ flatten (xs.map Tree.leaf) = _
      rw [ih]
      rfl
  · intro t p
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp p
    exact .leaf v

def grammar (u : Context) : Pass (List Token) Trace Forest where
  accepts := Domain
  allows := Legal u
  run := run u
  checked := run_iff u
  progress xs := by
    constructor
    · intro h
      obtain ⟨tr,m⟩ := complete (free u xs)
      exact ⟨tr,_,h,m⟩
    · rintro ⟨_,_,v,_⟩
      exact v

def verify (u : Context) (xs : List Token) (fs : Forest) :=
  accepts xs && flatten fs == xs && fs.all (check u)

theorem verifies (u : Context) (xs : List Token) (fs : Forest) :
    verify u xs fs = true ↔ Domain xs ∧ Spans u xs fs := by
  simp [verify,accepts_iff,check_iff,Spans,Valid,and_assoc]

-- connects: Panini.Whole.Forest | Panini.Whole.Nested | exact_outputs | Directly checking a submitted forest agrees with generating every bracketing, for every length and all supplied dependency and meaning data.
theorem exact_outputs (u : Context) (xs : List Token) (fs : Forest) :
    fs ∈ (grammar u).outputs xs ↔ verify u xs fs = true := by
  rw [Pass.realizes,verifies,← all_forests]
  simp only [grammar,Legal,runs_iff,exists_and_left]

theorem no_duplicates (u : Context) (xs : List Token) : ((grammar u).outputs xs).Nodup := by
  change ((run u xs).map Prod.snd).Nodup
  unfold run
  split
  · exact distinct_forests _ _
  · exact List.nodup_nil

theorem one_trace {u : Context} {xs : List Token} {fs : Forest}
    (v : verify u xs fs = true) :
    ∃ tr, (tr,fs) ∈ run u xs ∧ tr.length + fs.length = 2 * xs.length + 1 ∧
      ∀ b, (b,fs) ∈ run u xs → b = tr := by
  obtain ⟨d,a⟩ := (verifies ..).mp v
  obtain ⟨tr,k⟩ := (all_forests ..).mpr a
  have p : run u xs = parses u xs := if_pos ((accepts_iff _).mpr d)
  rw [p]
  exact ⟨tr,k,exact_length k,fun _ h => unique_history h k⟩

theorem bound {u : Context} {xs : List Token} {tr fs} (m : (tr,fs) ∈ run u xs) :
    tr.length ≤ 2 * xs.length := by
  obtain ⟨a,p⟩ := (run_iff ..).mp m
  have k := exact_length ((runs_iff ..).mpr p)
  have ne : fs ≠ [] := by
    rintro rfl
    exact a.1 (sound p).1.symm
  have pos : fs.length ≠ 0 := mt List.length_eq_zero_iff.mp ne
  omega

theorem tight {u : Context} {xs : List Token} {t : Tree} {tr}
    (m : (tr,[t]) ∈ run u xs) : tr.length = 2 * xs.length := by
  have h := exact_length ((runs_iff ..).mpr ((run_iff ..).mp m).2)
  simpa using h

end Panini.Whole.Nested
