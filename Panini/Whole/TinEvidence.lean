import Panini.Whole.TinLater

namespace Panini.Whole.Tin
open Batch Certified SentenceAccent
open B183 (Contour Tone Treatment nighata realize)

/-- Retain a record of the source of each surviving proposal.
Indices on following words are relative to the right edge of
the verb, starting with zero. -/
inductive Cause where
  | prior (g : Ground)
  | post (i : Nat) (keep : Bool)
  | finalRule (g : Late)
  deriving DecidableEq, Repr

def treatment : Cause → Treatment
  | .prior g => action g
  | .post _ b => if b then .retain else .lower
  | .finalRule g => laterMode g

def source : Cause → Nat
  | .prior g => number g
  | .post .. => 56
  | .finalRule g => rule g

def Holds (c : Analysis) (f : Frame) (p : Contour) : Cause → Prop
  | .prior g => Available g f p
  | .post i b => Behind f i b
  | .finalRule g => LateLive g c f p

def agenda (f : Frame) :=
  early.map Cause.prior ++
  (List.range f.right.length).flatMap (fun i => [Cause.post i true,.post i false]) ++
  later.map Cause.finalRule

def fired (c : Analysis) (f : Frame) : Cause → Bool
  | .prior g => wins g f
  | .post i b => followingAt f i b
  | .finalRule g => receives g c f

def evidence (c : Analysis) (f : Frame) := (agenda f).filter (fired c f)

theorem cause_iff (c : Analysis) (f : Frame) (p : Contour) (r : Cause) :
    fired c f r = true ↔ Holds c f p r := by
  cases r
  · exact winner ..
  · exact behind ..
  · exact receives_iff ..

theorem considered {c : Analysis} {f : Frame} {p : Contour} {r : Cause}
    (a : Holds c f p r) : r ∈ agenda f := by
  cases r with
  | prior g =>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (present g)))
  | post i b =>
    have k := within_right a
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i,List.mem_range.mpr k,?_⟩))
    cases b <;> simp
  | finalRule g =>
    exact List.mem_append_right _ (List.mem_map_of_mem (all_late g))

theorem listed (c : Analysis) (f : Frame) (p : Contour) (r : Cause) :
    r ∈ evidence c f ↔ Holds c f p r := by
  rw [evidence,List.mem_filter,cause_iff _ _ p,and_iff_right_of_imp]
  exact considered

theorem applicable {c : Analysis} {f : Frame} {p : Contour} {r : Cause}
    (h : Holds c f p r) : Candidate f := by
  cases r
  · exact inside h
  · exact h.1
  · exact eligible_late h

theorem scope (c : Analysis) (f : Frame) (a : ¬ Candidate f) : evidence c f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun r h => a (applicable ((listed c f [] r).mp h))

theorem agenda_length (f : Frame) : (agenda f).length = 34 + 2 * f.right.length := by
  have length (xs : List Nat) :
      (xs.flatMap fun i => [Cause.post i true,.post i false]).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons i is ih => simp [ih,Nat.mul_add]
  simp only [agenda,List.length_append,List.length_map,length,List.length_range]
  have u : early.length = 24 := rfl
  have v : later.length = 10 := rfl
  omega

theorem following_bound (c : Analysis) (f : Frame) (xs : List Nat) :
    ((xs.flatMap fun i => [Cause.post i true,.post i false]).filter
      (fired c f)).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i is ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,List.length_cons]
    have u : ([Cause.post i true,.post i false].filter (fired c f)).length ≤ 1 := by
      by_cases h : followingAt f i true = true
      · have a := exclusive ((behind ..).mp h)
        have b : followingAt f i false ≠ true := mt (behind ..).mp a
        simp [fired,h,b]
      · cases k : followingAt f i false <;> simp [fired,h,k]
    omega

theorem bounded (c : Analysis) (f : Frame) :
    (evidence c f).length ≤ 34 + f.right.length := by
  simp only [evidence,agenda,List.filter_append,List.length_append]
  have a := following_bound c f (List.range f.right.length)
  rw [List.length_range] at a
  have b := List.length_filter_le (fired c f) (early.map Cause.prior)
  have d := List.length_filter_le (fired c f) (later.map Cause.finalRule)
  rw [List.length_map,show early.length = 24 from rfl] at b
  rw [List.length_map,show later.length = 10 from rfl] at d
  omega

theorem once (c : Analysis) (f : Frame) : (evidence c f).Nodup := by
  apply List.Pairwise.filter
  simp only [agenda,List.pairwise_append,List.pairwise_flatMap]
  refine ⟨⟨by decide,⟨?_,?_⟩,?_⟩,by decide,?_⟩
  · intro i _
    simp
  · apply List.Pairwise.imp _ List.nodup_range
    intro x y e
    simp [e]
  · simp
    rintro _ _ _ _ _ (rfl|rfl) <;> simp
  · simp
    rintro _ (⟨_,_,rfl⟩|⟨_,_,rfl|rfl⟩) <;> simp

end Panini.Whole.Tin
