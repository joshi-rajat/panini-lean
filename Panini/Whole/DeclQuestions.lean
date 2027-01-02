import Panini.Whole.DeclResolve
import Panini.Whole.Capacity

/-!
# How many yes/no answers identify the generated language?

Each question gives the reader a roster and a string. Only whether
there is at least one analysis is revealed. Neither the controlling
participant nor the sequence of mentions is specified. The lower
bound also allows adaptive queries.
-/

namespace Panini.Whole.DeclQuestions
open Grammar Certified
open DeclOrders (Rank winner five)
open DeclPriority (Profile)
open CaseAssignment (Role)
open DeclProfile (actor target witness)
open DeclRoster (Context)
open DeclResolve (SameText policy)

def scene (p : Profile) : Context :=
  ⟨witness p,fun _ => 1,fun i => if i = target then [.ordinary "rāma" .masc] else [],
    VowelScene.plain .place,DeclIdentity.now,.free⟩

def choice (p : Profile) : Role :=
  if p.instrument then .instrument else .locus

def query (p : Profile) := (scene p,DeclProbe.spelling (choice p))

def accepts (x : Rank) (q : Context × String) :=
  0 < DeclRosterFilter.count (policy x q.1.facts) q.1 q.2

instance (x : Rank) (q : Context × String) : Decidable (accepts x q) := by
  unfold accepts
  infer_instance

private theorem chart : ∀ p ∈ five,
    DeclRoster.all (scene p) (DeclProbe.spelling (choice p)) =
      [(actor p,[(target,⟨"rām",.masc,choice p,.sg⟩)])] := by
  decide +kernel

def bit (x : Rank) (p : Profile) : Bool := winner x p == some (choice p)

theorem answer (x : Rank) (p : Profile) (h : p ∈ five) :
    decide (accepts x (query p)) = bit x p := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,accepts,DeclRosterFilter.exact]
  simp only [query,chart p h,List.filter_cons,List.filter_nil,DeclRosterFilter.test,
    List.all_cons,List.all_nil,Bool.and_true,policy]
  change 0 < (if (winner x (DeclProfile.profile (witness p) (actor p) target) ==
    some (choice p)) then [_] else []).length ↔ _
  rw [DeclProfile.realizes p (DeclOrders.proper h)]
  simp [bit]
  split <;> simp_all

def answers (x : Rank) := five.map fun p => decide (accepts x (query p))

theorem reduce (x : Rank) : answers x = five.map (bit x) :=
  List.map_congr_left (fun p h => answer x p h)

private theorem pair : ∀ x ∈ DeclOrders.ranks, ∀ y ∈ DeclOrders.ranks,
    ∀ p ∈ five, (bit x p = bit y p ↔ winner x p = winner y p) := by
  decide +kernel

theorem five_iff (x y : Rank) : answers x = answers y ↔ SameText x y := by
  rw [reduce,reduce,List.map_inj_left,← DeclResolve.universal,DeclProbe.classify,
      ← DeclOrders.complete]
  have e := pair x (DeclOrders.all_ranks x) y (DeclOrders.all_ranks y)
  exact ⟨fun a p h => (e p h).mp (a p h),fun a p h => (e p h).mpr (a p h)⟩

/-- An accepting answer reveals no analysis, even for an ambiguous string. -/
-- connects: Panini.Whole.DeclResolve | Panini.Whole.DeclRosterFilter | all_iff | Agreement on acceptance of every input is equivalent to agreement on the output language of every generation request.
theorem all_iff (x y : Rank) :
    (∀ q, accepts x q ↔ accepts y q) ↔ SameText x y := by
  constructor
  · intro h
    rw [← five_iff,answers,answers,List.map_inj_left]
    intro p _
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,h]
  · rintro h ⟨r,w⟩
    unfold accepts
    exact iff_of_eq (congrArg (0 < ·) (DeclResolve.reading h r w).1)

/-- A leaf names one representative of the predicted language.
A branch can use any predicate of the hidden order, with each
successive question depending on the preceding answers. -/
inductive Tree where
  | leaf (label : Rank)
  | branch (question : Rank → Bool) (yes no : Tree)

def Tree.ask (x : Rank) : Tree → Rank
  | .leaf l => l
  | .branch q y n => if q x then y.ask x else n.ask x

def Tree.depth : Tree → Nat
  | .leaf _ => 0
  | .branch _ y n => max y.depth n.depth + 1

def Tree.labels : Tree → List DeclOrders.Answers
  | .leaf l => [DeclOrders.signature l]
  | .branch _ y n => y.labels ++ n.labels

theorem present (x : Rank) (t : Tree) : DeclOrders.signature (t.ask x) ∈ t.labels := by
  induction t with
  | leaf => exact List.mem_cons_self
  | branch q y n a b =>
    rw [Tree.ask,Tree.labels,List.mem_append]
    split
    · exact .inl a
    · exact .inr b

theorem size (t : Tree) : t.labels.length ≤ 2 ^ t.depth := by
  induction t with
  | leaf => exact Nat.le_refl _
  | branch q y n a b =>
    rw [Tree.labels,List.length_append,Tree.depth,Nat.pow_succ,Nat.mul_two]
    exact Nat.add_le_add (Nat.le_trans a (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..)))
      (Nat.le_trans b (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..)))

def Solves (t : Tree) := ∀ x, SameText (t.ask x) x

theorem lower (t : Tree) (h : Solves t) : 5 ≤ t.depth := by
  have cover : DeclOrders.signatures ⊆ t.labels := by
    intro s k
    obtain ⟨x,rfl⟩ := (DeclOrders.signatures_iff s).mp k
    have eq := (DeclOrders.same ..).mpr ((DeclProbe.classify ..).mp
      ((DeclResolve.universal ..).mpr (h x)))
    rw [← eq]
    exact present x t
  have le := Nat.le_trans (Capacity.bound_by_cover DeclOrders.eighteen.1 _ cover) (size t)
  rw [DeclOrders.eighteen.2] at le
  apply Decidable.byContradiction
  intro h'
  have small := Nat.pow_le_pow_right (n := 2) (by decide) (show t.depth ≤ 4 by omega)
  exact (by decide : ¬18 ≤ 2 ^ 4) (Nat.le_trans le small)

def fit (bs : List Bool) :=
  (DeclOrders.ranks.find? fun x => five.map (bit x) == bs).getD DeclOrders.catalog

theorem fit_correct (x : Rank) : SameText (fit (answers x)) x := by
  rw [← five_iff,reduce,reduce x]
  have all : ∀ y ∈ DeclOrders.ranks,
      five.map (bit (fit (five.map (bit y)))) = five.map (bit y) := by decide +kernel
  exact all x (DeclOrders.all_ranks x)

/-- A fixed decision tree. The sequence of questions needs no adaptation. -/
def build (bs : List Bool) : List Profile → Tree
  | [] => .leaf (fit bs)
  | p :: ps => .branch (fun x => decide (accepts x (query p)))
      (build (bs ++ [true]) ps) (build (bs ++ [false]) ps)

theorem ask_build (x : Rank) (ps : List Profile) (bs : List Bool) :
    (build bs ps).ask x = fit (bs ++ ps.map (fun p => decide (accepts x (query p)))) := by
  induction ps generalizing bs with
  | nil => simp [build,Tree.ask]
  | cons p ps ih =>
    rw [build,Tree.ask,List.map_cons]
    cases h : decide (accepts x (query p)) <;> simp [ih]

theorem upper : (build [] five).depth = 5 ∧ Solves (build [] five) := by
  refine ⟨rfl,fun x => ?_⟩
  rw [ask_build,List.nil_append]
  exact fit_correct x

end Panini.Whole.DeclQuestions
