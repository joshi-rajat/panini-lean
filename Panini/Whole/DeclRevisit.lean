import Panini.Whole.DeclDependency
import Panini.Whole.DeclJoint

/-!
# Sequential role updates at any priority on acyclic support graphs

Each complete pass visits every participant. Visits may be repeated,
and their order can change on every pass. A participant settles after
at most as many complete passes as the longest dependency path ending
there has vertices. The starting labels are arbitrary.
-/

namespace Panini.Whole.DeclRevisit
open DeclDependency (Edge Walk Acyclic)
open DeclGround (Facts)
open DeclFeedback (State Fixed)
open DeclOrders (Rank)
open DeclCycle (finalRole)
open DeclSettle (Labels visit pass objects Covers)

variable (x : Rank) (f : Facts) (a : Nat)

def Depth (n i : Nat) := ∀ js, Walk f (i :: js) → js.length < n

theorem before {i j n : Nat} (m : i ∈ f.participants) (e : Edge f j i)
    (d : Depth f (n+1) i) : Depth f n j := by
  intro js w
  have k := d (j :: js) ⟨m,e,w⟩
  rw [List.length_cons] at k
  omega

def Ready (s : State) (n : Nat) (m : Labels) :=
  ∀ i ∈ f.participants, Depth f n i → m i = finalRole x f a s i

variable {s : State} {n : Nat} {m : Labels}

theorem next (fixed : Fixed x f a s) (h : Ready x f a s n m)
    {i : Nat} (p : i ∈ f.participants) (d : Depth f (n+1) i) :
    finalRole x f a (objects m) i = finalRole x f a s i := by
  apply DeclDependency.local_role
  intro j e
  rw [objects,h j e.1 (before f p e d)]
  exact congrFun fixed j

theorem keeps (fixed : Fixed x f a s) (h : Ready x f a s n m) (j : Nat) :
    Ready x f a s n (visit x f a m j) := by
  intro i p d
  rw [visit]
  split
  · exact next x f a fixed h p (fun js w => Nat.lt_succ_of_lt (d js w))
  · exact h i p d

theorem preserves (fixed : Fixed x f a s) (h : Ready x f a s n m) (js : List Nat) :
    Ready x f a s n (pass x f a m js) := by
  induction js generalizing m with
  | nil => exact h
  | cons j js ih => exact ih (keeps x f a fixed h j)

theorem untouched (js : List Nat) (i : Nat) (v : i ∉ js) :
    pass x f a m js i = m i := by
  induction js generalizing m with
  | nil => rfl
  | cons j js ih =>
    change pass x f a (visit x f a m j) js i = _
    rw [ih (fun z => v (List.mem_cons_of_mem j z)),visit,if_neg]
    exact fun e => v (List.mem_cons.mpr (.inl e))

theorem visited (fixed : Fixed x f a s) (h : Ready x f a s n m) (js : List Nat)
    (i : Nat) (p : i ∈ f.participants) (d : Depth f (n+1) i) (b : i ∈ js) :
    pass x f a m js i = finalRole x f a s i := by
  induction js generalizing m with
  | nil => contradiction
  | cons j js ih =>
    change pass x f a (visit x f a m j) js i = _
    by_cases z : i ∈ js
    · exact ih (keeps x f a fixed h j) z
    have e := (List.mem_cons.mp b).resolve_right z
    rw [untouched x f a js i z,visit,if_pos e]
    exact next x f a fixed h p d

theorem rounds (fixed : Fixed x f a s) (rs : List (List Nat))
    (h : Ready x f a s n m) (cover : ∀ js ∈ rs, Covers f js) :
    Ready x f a s (n + rs.length) (pass x f a m rs.flatten) := by
  induction rs generalizing n m with
  | nil => simpa [pass] using h
  | cons js rs ih =>
    have e : Ready x f a s (n+1) (pass x f a m js) :=
      fun i p d => visited x f a fixed h js i p d (cover js List.mem_cons_self p)
    have k := ih e (fun t z => cover t (List.mem_cons_of_mem js z))
    rw [List.length_cons,show n + (rs.length + 1) = n+1 + rs.length by omega,
      List.flatten_cons,pass,List.foldl_append]
    exact k

theorem converges (ac : Acyclic f) (fixed : Fixed x f a s) (start : Labels)
    (rs : List (List Nat)) (cover : ∀ js ∈ rs, Covers f js)
    (many : f.participants.length ≤ rs.length) (rest : List Nat)
    (i : Nat) (p : i ∈ f.participants) :
    pass x f a start (rs.flatten ++ rest) i = finalRole x f a s i := by
  have h : Ready x f a s 0 start := by
    intro j m d
    exact False.elim (Nat.not_lt_zero _ (d [] m))
  have k := preserves x f a fixed (rounds x f a fixed rs h cover) rest
  rw [pass,List.foldl_append]
  apply k i p
  intro js w
  have b := DeclDependency.bounded f ac _ w
  rw [List.length_cons] at b
  omega

theorem one (ac : Acyclic f) :
    ∃ u, Fixed x f a u ∧ ∀ v, Fixed x f a v → v = u := by
  let n := f.participants.length
  have e := DeclDependency.single x f a ac (Nat.le_refl n)
  have m : (DeclEquilibria.bounds x f a n).1 ∈ DeclEquilibria.solve x f a n := by
    rw [e]
    exact List.mem_cons_self
  obtain ⟨u,h,k⟩ := (DeclEquilibria.solutions ..).mp m
  refine ⟨u,h,?_⟩
  intro v g
  apply (DeclEquilibria.distinguish x f a g h).mp
  have p := (DeclEquilibria.solutions x f a n (DeclEquilibria.mask f v)).mpr ⟨v,g,rfl⟩
  rw [e,List.mem_singleton] at p
  exact p.trans k

-- connects: Panini.Whole.DeclDependency | Panini.Whole.DeclJoint | exact | Acyclic support propagates fixed object decisions from earlier visits and gives exactly the same text analyses under every schedule.
theorem exact (r : DeclRoster.Context) (w : String) (xs : List DeclLine.Item)
    (k : Nat) (ac : Acyclic r.facts) (start : Labels) (rs : List (List Nat))
    (cover : ∀ js ∈ rs, Covers r.facts js) (many : r.facts.participants.length ≤ rs.length)
    (rest : List Nat) :
    (a,xs) ∈ DeclJoint.read x k r w ↔
      DeclRosterExact.Valid r a xs w ∧ ∀ z ∈ xs,
        pass x r.facts a start (rs.flatten ++ rest) z.focus.id = some z.role := by
  rw [DeclJoint.exact,DeclJoint.Joint]
  apply and_congr_right
  intro v
  have e := (DeclIntent.names ..).mpr v.1
  have line (u : State) (h : Fixed x r.facts a u) (z : DeclLine.Item) (m : z ∈ xs) :=
    converges x r.facts a ac h start rs cover many rest z.focus.id
      (DeclGround.participant ((DeclGround.exact ..).mp (DeclName.offered e m)))
  constructor
  · rintro ⟨u,h,p⟩ z m
    exact (line u h z m).trans (p z m)
  · intro p
    obtain ⟨u,h,_⟩ := one x r.facts a ac
    exact ⟨u,h,fun z m => (line u h z m).symm.trans (p z m)⟩

end Panini.Whole.DeclRevisit
