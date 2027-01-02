import Panini.Whole.FordTests
import Panini.Whole.FordCounted
import Panini.Whole.FordConsistent

/-!
# Can one treatment of the two contacts explain every observation?

Use a single linked policy for all words of all the examples. Each
example supplies the event, a finite pool of permitted analyses and
one spelling. Explanations of different examples may use different
lexical analyses. The parameter for the river reading is fixed.

The data are positive observations in this fragment. We neither infer
negative judgments from absences nor assume that all historical texts
share one pronunciation. See FordSchools for the policy convention.
-/
namespace Panini.Whole.FordEvidence
open Batch.B200 (Doubling)
open FordTests (Question)

/-- The reader takes no stem or number from the caller. -/
def check (b : Bool) (d : Doubling) (q : Question) : Bool :=
  match FordNumberJoin.read q.z with
  | none => false
  | some (i,p,n) => (FordConsistent.run d i p n).contains q.z &&
      (FordCounted.run b q.xs q.e).contains q.z

def Explains (b : Bool) (d : Doubling) (q : Question) :=
  FordPlural.Good q.e ∧ ∃ x ∈ q.xs, ∃ s p n,
    FordScene.Licenses b x s ∧ Nominal.BaseOf s p ∧ Nominal.Numbered q.e.patient.count n ∧
    FordConsistent.Reading d d q.e.evidence.item p n q.z

theorem replay {b q} (d : Doubling) (t : q.z ∈ FordCounted.run b q.xs q.e)
    {i p n} (r : FordNumberJoin.read q.z = some (i,p,n)) :
    check b d q = true ↔ q.z ∈ FordConsistent.run d i p n := by
  simp [check,r,List.contains_iff_mem,t]

-- connects: Panini.Whole.FordCounted | Panini.Whole.FordConsistent | check_iff | Check the policy against the same object that was licensed by the event before either junction.
theorem check_iff (b : Bool) (d : Doubling) (q : Question) :
    check b d q = true ↔ Explains b d q := by
  constructor
  · intro h
    have a : q.z ∈ FordCounted.run b q.xs q.e := by
      unfold check at h
      split at h
      · contradiction
      · exact List.contains_iff_mem.mp (Bool.and_eq_true _ _ |>.mp h).2
    obtain ⟨g,x,m,s,p,n,l,k,j,f⟩ := (FordCounted.exact ..).mp a
    have r := (FordNumberJoin.reader ..).mpr ((FordNumberJoin.run_iff ..).mpr f)
    exact ⟨g,x,m,s,p,n,l,k,j,(FordConsistent.run_iff ..).mp ((replay d a r).mp h)⟩
  · rintro ⟨g,x,m,s,p,n,l,k,j,f⟩
    have a := (FordConsistent.run_iff ..).mpr f
    have v := FordConsistent.subset d d _ _ _ a
    have t := (FordCounted.exact b q.xs q.e q.z).mpr
      ⟨g,x,m,s,p,n,l,k,j,(FordNumberJoin.run_iff ..).mp v⟩
    exact (replay d t ((FordNumberJoin.reader ..).mpr v)).mpr a

/-- The unrestricted view without the hiatus option contains both
the Śākaṭāyana and the teachers' positive predictions. -/
theorem extend {b d q} (s : d ≠ Doubling.sakalya) (h : Explains b d q) :
    Explains b .unrestricted q := by
  obtain ⟨g,x,m,u,p,n,l,k,j,f⟩ := h
  refine ⟨g,x,m,u,p,n,l,k,j,?_⟩
  have a := (FordConsistent.run_iff ..).mpr f
  have v := FordConsistent.subset d d _ _ _ a
  have y := (FordConsistent.policy d _ _ _ _ v).mp a
  exact (FordConsistent.run_iff ..).mp ((FordConsistent.policy _ _ _ _ _ v).mpr
    ⟨fun t => (s (y.1 t)).elim,fun _ => by decide,fun _ _ => .inl rfl⟩)

def Fits (b : Bool) (qs : List Question) :=
  ∃ d, ∀ q ∈ qs, Explains b d q

def choose (b : Bool) (qs : List Question) :=
  if qs.all (check b .sakalya) then some Doubling.sakalya
  else if qs.all (check b .unrestricted) then some Doubling.unrestricted
  else none

theorem sound {b qs d} (h : choose b qs = some d) : ∀ q ∈ qs, Explains b d q := by
  unfold choose at h
  split at h
  · rename_i a
    obtain rfl := Option.some.inj h
    exact fun q m => (check_iff ..).mp (List.all_eq_true.mp a q m)
  split at h
  · rename_i a
    obtain rfl := Option.some.inj h
    exact fun q m => (check_iff ..).mp (List.all_eq_true.mp a q m)
  contradiction

theorem complete (b : Bool) (qs : List Question) :
    (∃ d, choose b qs = some d) ↔ Fits b qs := by
  constructor
  · exact fun ⟨d,h⟩ => ⟨d,sound h⟩
  · rintro ⟨d,h⟩
    unfold choose
    split
    · exact ⟨_,rfl⟩
    rename_i no
    have s : d ≠ .sakalya := by
      rintro rfl
      exact no (List.all_eq_true.mpr fun q m => (check_iff ..).mpr (h q m))
    have yes : qs.all (check b .unrestricted) = true :=
      List.all_eq_true.mpr fun q m => (check_iff ..).mpr (extend s (h q m))
    exact ⟨_,if_pos yes⟩

/-- A failure can always be exhibited using at most two observations,
including the possibility that one spelling is impossible by itself. -/
theorem pairwise (b : Bool) (qs : List Question) :
    Fits b qs ↔ ∀ q ∈ qs, ∀ r ∈ qs, ∃ d, Explains b d q ∧ Explains b d r := by
  constructor
  · rintro ⟨d,h⟩ q m r n
    exact ⟨d,h q m,h r n⟩
  intro h
  by_cases a : ∀ q ∈ qs, Explains b .sakalya q
  · exact ⟨_,a⟩
  obtain ⟨q,t⟩ := Classical.not_forall.mp a
  obtain ⟨m,x⟩ := Classical.not_imp.mp t
  refine ⟨.unrestricted,fun r n => ?_⟩
  obtain ⟨d,f,g⟩ := h q m r n
  exact extend (fun e => x (e ▸ f)) g

/-- Two scans yield a counterexample without enumerating pairs. -/
def conflict (b : Bool) (qs : List Question) : Option (Question × Question) := do
  let q ← qs.find? (fun t => !check b .sakalya t)
  let r ← qs.find? (fun t => !check b .unrestricted t)
  return (q,r)

theorem counterexample {b qs q r} (h : conflict b qs = some (q,r)) :
    q ∈ qs ∧ r ∈ qs ∧ ¬ Fits b [q,r] := by
  cases m : qs.find? (fun t => !check b .sakalya t)
  · simp [conflict,m] at h
  cases n : qs.find? (fun t => !check b .unrestricted t)
  · simp [conflict,m,n] at h
  simp [conflict,m,n] at h
  obtain ⟨rfl,rfl⟩ := h
  refine ⟨List.mem_of_find?_eq_some m,List.mem_of_find?_eq_some n,?_⟩
  have a := List.find?_some m
  have u := List.find?_some n
  simp only [Bool.not_eq_true',← Bool.not_eq_true,check_iff] at a u
  rintro ⟨d,f⟩
  by_cases s : d = .sakalya
  · subst d
    exact a (f _ (by simp))
  · exact u (extend s (f _ (by simp)))

theorem conflict_free (b : Bool) (qs : List Question) :
    conflict b qs = none ↔ Fits b qs := by
  rw [← complete]
  have clear (d : Doubling) : qs.find? (fun t => !check b d t) = none ↔
      qs.all (check b d) = true := by
    simp [List.find?_eq_none,List.all_eq_true]
  unfold conflict choose
  cases a : qs.find? (fun t => !check b .sakalya t) <;>
    cases u : qs.find? (fun t => !check b .unrestricted t) <;>
    simp [← clear,a,u]

def first : Question := ⟨[FordScene.conventional],FordPlural.sample 2,"gomatiavatāraupaśyati"⟩
def last : Question := ⟨[FordScene.conventional],FordPlural.sample 3,"gomatyavatārānnpaśyati"⟩

theorem sharp :
    choose false [first] = some .sakalya ∧
    choose false [last] = some .unrestricted ∧
    choose false [first,last] = none ∧ choose true [first,last] = none := by
  decide +kernel

end Panini.Whole.FordEvidence
