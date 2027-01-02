import Panini.Whole.DeclResolve

/-!
# Can locations depend on the objects that finally win?

In DeclGround a location edge may start at a principal or an object
candidate. Here the second possibility requires an actual winning
object, including unmentioned participants. Keep all other facts
fixed. This defines simultaneous constraints on the whole event.
We study whether they have a solution, and when evaluating the
original nonrecursive test already gives it.
-/

namespace Panini.Whole.DeclFeedback
open Certified
open CaseAssignment (Role)
open DeclOrders (Rank winner catalog)
open DeclPriority (Profile Proper)
open DeclGround (Facts Principal)
open DeclProfile (profile)

abbrev State := Nat → Bool

def site (f : Facts) (a : Nat) (s : State) (i : Nat) :=
  DeclGround.agent f a && (i != a &&
    Relations.locus ⟨{DeclGround.scene f with objects := f.participants.filter s},
      i,[.adhikarana]⟩)

theorem site_iff (f : Facts) (a : Nat) (s : State) (i : Nat) :
    site f a s i = true ↔ Principal f a ∧ i ∈ f.participants ∧ i ≠ a ∧
      ∃ b, (Principal f b ∨ (b ∈ f.participants ∧ s b = true)) ∧ (b,i) ∈ f.locations := by
  simp only [site,Bool.and_eq_true,DeclGround.agent_iff,bne_iff_ne,
    Relations.exactSupport.iff_spec,Relations.locusSpec,Relations.Support,Relations.Receives,
    DeclGround.scene,List.mem_filter,and_true,Relations.Principal,Principal]
  simp only [and_comm,and_left_comm,and_assoc]

def proposals (f : Facts) (a : Nat) (s : State) (i : Nat) : Profile :=
  {profile f a i with locus := site f a s i}

theorem proper (f : Facts) (a : Nat) (s : State) (i : Nat) :
    Proper (proposals f a s i) := by
  obtain ⟨k,t⟩ := DeclProfile.proper f a i
  refine ⟨k,fun g => ⟨(t g).1,?_,(t g).2.2⟩⟩
  change site f a s i = false
  apply Bool.eq_false_iff.mpr
  intro h
  exact ((site_iff ..).mp h).2.2.1 ((DeclGround.controller
    ((DeclProfile.proposed f a i .agent).mp g)).mpr rfl)

def advance (x : Rank) (f : Facts) (a : Nat) (s : State) : State :=
  fun i => winner x (proposals f a s i) == some .object

def Fixed (x : Rank) (f : Facts) (a : Nat) (s : State) := advance x f a s = s

def initial (f : Facts) (a : Nat) : State := DeclGround.object f a

theorem original (f : Facts) (a i : Nat) :
    proposals f a (initial f a) i = profile f a i := rfl

theorem retained (f : Facts) (a : Nat) (s : State) : advance catalog f a s = initial f a := by
  have k : ∀ p ∈ DeclPriority.profiles,
      (DeclPriority.resolve p == some Role.object) = DeclPriority.proposed p .object := by
    decide +kernel
  funext i
  unfold advance
  rw [DeclOrders.catalog_eq,k _ ((DeclPriority.mem _).mpr (proper ..))]
  change DeclPriority.proposed (profile f a i) .object = DeclGround.object f a i
  apply Bool.eq_iff_iff.mpr
  rw [DeclProfile.proposed,DeclGround.object_iff,DeclGround.Grants]

theorem unique (f : Facts) (a : Nat) (s : State) :
    Fixed catalog f a s ↔ s = initial f a := by
  rw [Fixed,retained,eq_comm]

/-- The simultaneous reading imposes comparisons at every participant,
including those that do not appear in the printed line. -/
def Consistent (f : Facts) (a : Nat) (s : State) :=
  ∀ i, s i = true ↔ DeclPriority.BeatsAll (proposals f a s i) .object

theorem consistent (f : Facts) (a : Nat) (s : State) :
    Consistent f a s ↔ s = initial f a := by
  rw [← unique,Fixed,funext_iff]
  apply forall_congr'
  intro i
  conv =>
    rhs
    rw [Bool.eq_iff_iff,advance,beq_iff_eq,DeclOrders.catalog_eq]
  rw [← DeclPriority.comparisons (proper ..),DeclPriority.single_iff (proper ..)]
  exact iff_comm

def Admissible (r : DeclRoster.Context) (a : Nat) (xs : List DeclLine.Item) (w : String) :=
  DeclRosterExact.Valid r a xs w ∧ ∃ s, Consistent r.facts a s ∧
    ∀ z ∈ xs, DeclPriority.BeatsAll (proposals r.facts a s z.focus.id) z.role

-- connects: Panini.Whole.DeclResolve | Panini.Whole.DeclProfile | exact | The indexed reader implements the simultaneous winning-object interpretation under catalog priority.
theorem exact (r : DeclRoster.Context) (w : String) (a : Nat) (xs : List DeclLine.Item) :
    (∃ i, DeclResolve.get r w i = some (a,xs)) ↔ Admissible r a xs w := by
  rw [DeclResolve.exact]
  simp only [DeclResolve.Resolved,DeclResolve.Selected,Admissible,consistent,
    exists_eq_left,original]

end Panini.Whole.DeclFeedback
