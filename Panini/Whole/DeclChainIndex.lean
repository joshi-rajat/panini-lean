import Panini.Whole.DeclChain

/-!
# A suffix table for linked events

Build one block per retained reading of each later line. A block has
a count and a deferred lookup. Each new layer reuses the next layer's
blocks. Searching the index skips all unchosen suffixes by their sizes.
This still enumerates each line's local analyses and the initial
three-clause reports. It does not build their cross product.
-/

namespace Panini.Whole.DeclChainIndex
open Grammar
open DeclChain (Scene Port Report join exitPort options paths)
open DeclInfer (Input)
open DeclStory (Reading)
open DeclChartCount (seek)

abbrev Block (α : Type) := Nat × (Nat → Option α)

variable {α β : Type}

def Correct (b : Block α) (xs : List α) :=
  b.1 = xs.length ∧ ∀ i, b.2 i = xs[i]?

def lift (f : α → β) (b : Block α) : Block β :=
  (b.1,fun i => (b.2 i).map f)

def merge (bs : List (Block α)) : Block α := ((bs.map Prod.fst).sum,seek id bs)

theorem mapped {b : Block α} {xs : List α} (h : Correct b xs) (f : α → β) :
    Correct (lift f b) (xs.map f) := by
  simp only [Correct,lift,List.length_map,List.getElem?_map,h.1,h.2,and_self,implies_true]

private theorem by_map (xs : List α) (f : α → Block β) (k : Nat) :
    seek id (xs.map f) k = seek f xs k := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,seek,id_eq,ih]

theorem merged (xs : List α) (f : α → Block β) (g : α → List β)
    (h : ∀ z ∈ xs, Correct (f z) (g z)) :
    Correct (merge (xs.map f)) (xs.flatMap g) := by
  constructor
  · simp only [merge,List.map_map,List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left (fun z m => (h z m).1))
  · intro k
    simp only [merge,by_map]
    exact DeclChartCount.seek_eq _ _ _ _ (fun z m => (h z m).1) (fun z m => (h z m).2)

abbrev Tail := Block (List Reading)
abbrev Table := Option (List (Reading × Tail))

def suffix (t : Table) (u : Port) : Tail :=
  match t with
  | none => (1,fun k => ([[]] : List (List Reading))[k]?)
  | some zs => merge ((zs.filter fun z => join u z.1).map Prod.snd)

def extend (t : Table) (z : Reading) : Tail :=
  lift (z :: ·) (suffix t (exitPort z.2))

variable (q : Input) (b : Bool)

def table : List Scene → Table
  | [] => none
  | s :: ss =>
    let t := table ss
    some ((options q b s).map fun z => (z,extend t z))

theorem tails (ss : List Scene) (u : Port) :
    Correct (suffix (table q b ss) u) (paths q b ss u) := by
  induction ss generalizing u with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons s ss ih =>
    simp only [table,suffix,List.filter_map,List.map_map,Function.comp_def,paths]
    apply merged
    intro z _
    exact mapped (ih _) _

def build (s : Scene) (ss : List Scene) : Block Report :=
  let t := table q b ss
  merge ((DeclInfer.read q b s.roster s.text).map fun y =>
    lift (y,·) (suffix t (exitPort y.2.2.2)))

theorem correct (s : Scene) (ss : List Scene) :
    Correct (build q b s ss) (DeclChain.read q b s ss) := by
  unfold build DeclChain.read
  apply merged
  intro z _
  exact mapped (tails q b ss _) _

theorem outside (s : Scene) (ss : List Scene) (j : Nat) :
    (build q b s ss).2 j = none ↔ (build q b s ss).1 ≤ j := by
  rw [(correct ..).2,(correct ..).1,List.getElem?_eq_none_iff]

theorem distinct (s : Scene) (ss : List Scene) {i j : Nat} {z : Report}
    (h : (build q b s ss).2 i = some z) (k : (build q b s ss).2 j = some z) : i = j := by
  rw [(correct ..).2] at h k
  exact List.getElem?_inj (List.getElem?_eq_some_iff.mp h).choose
    (DeclChain.unique ..) (h.trans k.symm)

-- connects: Panini.Whole.DeclChain | Panini.Whole.DeclChartCount | exact | The suffix counts and deferred decoders preserve complete multi-clause interpretations in order.
theorem exact (s : Scene) (ss : List Scene) (p : Personal.Party) (i : Gomati.Item)
    (u n a : Nat) (xs : List DeclLine.Item) (zs : List Reading) :
    (∃ j rg, (build q b s ss).2 j = some ((p,⟨i,u,rg⟩,(a,xs)),zs) ∧ rg.contains n = true) ↔
      DeclStory.History (DeclInfer.fill q p) b s.roster s.text i u n a xs ∧
        DeclChain.Follows q b xs ss zs := by
  rw [← DeclChain.exact]
  constructor
  · rintro ⟨j,rg,h,c⟩
    rw [(correct ..).2] at h
    exact ⟨_,List.mem_of_getElem? h,c⟩
  · rintro ⟨rg,h,c⟩
    obtain ⟨j,k⟩ := List.mem_iff_getElem?.mp h
    exact ⟨j,rg,((correct ..).2 j).trans k,c⟩

end Panini.Whole.DeclChainIndex
